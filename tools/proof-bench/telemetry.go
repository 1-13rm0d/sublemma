package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"math/big"
	"os"
	"strings"
)

type powerSample struct {
	Time  *int64 `json:"ts_ms"`
	CPU   exact  `json:"rapl_cpu_watts"`
	GPU   exact  `json:"nvml_gpu_watts"`
	Phase string `json:"phase"`
	Wave  string `json:"wave_id"`
	ID    string `json:"task_id"`
}
type outcome struct {
	ID        string `json:"task_id"`
	Certified *bool  `json:"certified"`
	Attempts  *int   `json:"attempts"`
	Win       *int64 `json:"first_win_ms"`
	Flight    *int64 `json:"in_flight_after_win_ms"`
	Wh        exact  `json:"theorem_wh"`
}
type trace struct {
	Samples  []powerSample `json:"samples"`
	Outcomes []outcome     `json:"outcomes"`
}
type energy struct {
	Wall  int64    `json:"wall_ms"`
	CPU   *big.Rat `json:"cpu_wh"`
	GPU   *big.Rat `json:"gpu_wh"`
	Total *big.Rat `json:"total_wh"`
}

func newEnergy() *energy { return &energy{0, new(big.Rat), new(big.Rat), new(big.Rat)} }
func (e *energy) add(dt int64, cpu, gpu *big.Rat) {
	e.Wall += dt
	e.CPU.Add(e.CPU, cpu)
	e.GPU.Add(e.GPU, gpu)
	e.Total.Add(e.CPU, e.GPU)
}

type node struct {
	*energy
	Phases    map[string]*energy `json:"phases"`
	Tasks     int                `json:"tasks_total"`
	Certified int64              `json:"certified_tasks"`
	Yield     *big.Rat           `json:"certified_proofs_per_wh"`
	PerProof  *big.Rat           `json:"wh_per_certified_proof"`
	Paired    *comparison        `json:"paired,omitempty"`
	tasks     map[string]outcome
}

func (t trace) integrate() (*node, error) {
	if len(t.Samples) < 2 || t.Outcomes == nil {
		return nil, errors.New("require at least two samples and outcomes array")
	}
	n := &node{energy: newEnergy(), Phases: map[string]*energy{}, Tasks: len(t.Outcomes), tasks: map[string]outcome{}}
	for _, p := range []string{"generate", "check", "certify", "reject_retry", "queue_idle"} {
		n.Phases[p] = newEnergy()
	}
	for i, o := range t.Outcomes {
		if strings.TrimSpace(o.ID) == "" || n.tasks[o.ID].Certified != nil || o.Certified == nil || o.Attempts == nil || *o.Attempts < 0 ||
			o.Win != nil && *o.Win < 0 || o.Flight != nil && *o.Flight < 0 || o.Wh.Rat != nil && o.Wh.Sign() < 0 {
			return nil, fmt.Errorf("invalid or duplicate outcome %d", i)
		}
		n.tasks[o.ID] = o
		if *o.Certified {
			n.Certified++
		}
	}
	attributed := map[string]*big.Rat{}
	for i, s := range t.Samples {
		if s.Time == nil || *s.Time < 0 || s.CPU.Rat == nil || s.CPU.Sign() < 0 || s.GPU.Rat == nil || s.GPU.Sign() < 0 || n.Phases[s.Phase] == nil || s.ID != "" && n.tasks[s.ID].Certified == nil {
			return nil, fmt.Errorf("invalid sample %d", i)
		}
		if i == 0 {
			continue
		}
		prev := t.Samples[i-1]
		// Nonnegative int64 timestamps bound both each difference and their sum.
		dt := *s.Time - *prev.Time
		if dt <= 0 {
			return nil, fmt.Errorf("non-increasing timestamp at %d", i)
		}
		factor := big.NewRat(dt, 7200000)
		cpu := product(new(big.Rat).Add(prev.CPU.Rat, s.CPU.Rat), factor)
		gpu := product(new(big.Rat).Add(prev.GPU.Rat, s.GPU.Rat), factor)
		n.add(dt, cpu, gpu)
		n.Phases[prev.Phase].add(dt, cpu, gpu)
		if id := prev.ID; id != "" && n.tasks[id].Wh.Rat == nil {
			if attributed[id] == nil {
				attributed[id] = new(big.Rat)
			}
			attributed[id].Add(attributed[id], cpu).Add(attributed[id], gpu)
		}
	}
	for id, wh := range attributed {
		o := n.tasks[id]
		o.Wh.Rat = wh
		n.tasks[id] = o
	}
	count := big.NewRat(n.Certified, 1)
	if n.Total.Sign() > 0 {
		n.Yield = quotient(count, n.Total)
	}
	if n.Certified > 0 {
		n.PerProof = quotient(n.Total, count)
	}
	return n, nil
}

func readNode(path string) (*node, error) {
	var t trace
	if err := readExact(path, &t); err != nil {
		return nil, err
	}
	return t.integrate()
}

func telemetry(f *flag.FlagSet, args []string) error {
	path := f.String("trace", "", "treatment trace")
	base := f.String("baseline", "", "paired baseline trace")
	compact := f.Bool("json", false, "compact JSON")
	if err := parse(f, args); err != nil {
		return err
	}
	if *path == "" || *path == "-" && *base == "-" {
		return errors.New("require -trace and at most one stdin")
	}
	n, err := readNode(*path)
	if err != nil {
		return err
	}
	if *base != "" {
		b, err := readNode(*base)
		if err != nil {
			return err
		}
		n.Paired, err = compareNodes(b, n)
		if err != nil {
			return err
		}
	}
	enc := json.NewEncoder(os.Stdout)
	if !*compact {
		enc.SetIndent("", "  ")
	}
	return enc.Encode(n)
}
