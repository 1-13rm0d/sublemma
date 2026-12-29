package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"math"
	"reflect"
	"strings"
)

type attempt struct {
	ID         string   `json:"task_id"`
	Toolchain  string   `json:"toolchain"`
	Tier       string   `json:"tier"`
	Shot       int      `json:"shot_idx"`
	Apply      bool     `json:"apply_ok"`
	Check      bool     `json:"check_ok"`
	Cert       bool     `json:"certify_ok"`
	Axioms     []string `json:"axioms"`
	Clean      bool     `json:"forbidden_constants_ok"`
	Wall       int64    `json:"wall_ms"`
	Prompt     int64    `json:"prompt_tokens"`
	Completion int64    `json:"completion_tokens"`
	GPU        float64  `json:"gpu_energy_wh"`
	CPU        float64  `json:"cpu_energy_wh"`
	Cost       float64  `json:"api_cost_usd"`
	CertEnergy float64  `json:"certify_energy_wh,omitempty"`
	Hash       string   `json:"candidate_sha256,omitempty"`
	Model      string   `json:"model,omitempty"`

	Error        string `json:"error_class,omitempty"`
	ErrorMessage string `json:"error_message,omitempty"`
	Time         string `json:"timestamp,omitempty"`
}

const missingOlean = "infra_env_missing_olean"

func isMissingOleanMessage(s string) bool {
	if s == missingOlean {
		return true
	}
	s = strings.ToLower(s)
	return strings.Contains(s, "unknown module prefix") ||
		strings.Contains(s, "object file") && strings.Contains(s, ".olean") && strings.Contains(s, "does not exist")
}

func (a attempt) missingOlean() bool {
	return isMissingOleanMessage(a.Error) || isMissingOleanMessage(a.ErrorMessage)
}

func (a attempt) standard() bool {
	for _, x := range a.Axioms {
		switch x {
		case "propext", "Classical.choice", "Quot.sound":
		default:
			return false
		}
	}
	return true
}

func valid(x float64) bool { return x >= 0 && !math.Signbit(x) && !math.IsInf(x, 0) }

func (a attempt) validate() error {
	if first(a.ID) == "" || first(a.Toolchain) == "" || first(a.Tier) == "" ||
		a.Shot < 1 || a.Wall < 0 || a.Prompt < 0 || a.Completion < 0 || a.Axioms == nil ||
		!valid(a.GPU) || !valid(a.CPU) || !valid(a.Cost) || !valid(a.CertEnergy) ||
		a.Hash != "" && !hexHash.MatchString(a.Hash) {
		return errors.New("invalid attempt fields")
	}
	if a.Check && (!a.Apply || a.missingOlean()) || a.Cert && (!a.Check || !a.Clean || !a.standard()) {
		return errors.New("inconsistent verdict")
	}
	return nil
}

func parseAttempt(b []byte) (attempt, error) {
	var a attempt
	if err := decode(b, &a); err != nil {
		return a, err
	}
	var fields map[string]json.RawMessage
	if err := json.Unmarshal(b, &fields); err != nil {
		return a, err
	}
	if fields["candidate_sha256"] != nil && a.Hash == "" {
		return a, errors.New("empty candidate_sha256")
	}
	for _, f := range reflect.VisibleFields(reflect.TypeOf(a)) {
		name, _, optional := strings.Cut(f.Tag.Get("json"), ",")
		if !optional && fields[name] == nil {
			return a, fmt.Errorf("missing %s", name)
		}
		delete(fields, name)
	}
	if len(fields) > 0 {
		return a, errors.New("unexpected key spelling")
	}
	return a, a.validate()
}

type report struct {
	InfraMissingOlean         int `json:"infra_env_missing_olean"`
	InfraMissingOleanAttempts int `json:"infra_env_missing_olean_attempts"`
	ValidEvaluatedTasks       int `json:"valid_evaluated_tasks"`

	Tasks      int      `json:"tasks_total"`
	Certified  int      `json:"certified_tasks"`
	Attempts   int      `json:"attempts"`
	Apply      float64  `json:"apply@1"`
	Pass1      float64  `json:"pass@1"`
	Pass4      float64  `json:"pass@4"`
	Pass       float64  `json:"pass@any"`
	Dup        float64  `json:"duplicate_candidate_rate"`
	Axioms     int      `json:"non_standard_axiom_leaks"`
	Forbidden  int      `json:"forbidden_constant_leaks"`
	Total      float64  `json:"total_energy_wh"`
	Wh         *float64 `json:"wh_per_proof"`
	Observed   *float64 `json:"observed_wh_per_certified_proof"`
	Efficiency *float64 `json:"certified_proofs_per_wh"`
}

type key struct {
	id   string
	shot int
}

func summarize(rows []attempt, tasks []task) (report, error) {
	var r report
	known := map[string]bool{}
	for _, t := range tasks {
		known[t.ID] = true
	}
	seen := map[key]bool{}
	missing := map[string]bool{}
	solved := map[string]int{}
	var allBase, allCert float64
	for _, a := range rows {
		if err := a.validate(); err != nil {
			return r, err
		}
		k := key{a.ID, a.Shot}
		if seen[k] || len(tasks) > 0 && !known[a.ID] {
			return r, fmt.Errorf("duplicate shot or unknown task %q #%d", a.ID, a.Shot)
		}
		seen[k] = true
		known[a.ID] = true
		allBase += a.GPU + a.CPU
		allCert += a.CertEnergy
		if a.missingOlean() {
			missing[a.ID] = true
			r.InfraMissingOleanAttempts++
		}
		if a.Cert && (solved[a.ID] == 0 || a.Shot < solved[a.ID]) {
			solved[a.ID] = a.Shot
		}
	}
	if !valid(allBase + allCert) {
		return r, errors.New("energy overflow")
	}
	for id := range solved {
		delete(missing, id)
	}
	r.InfraMissingOlean = len(missing)
	r.ValidEvaluatedTasks = len(known) - len(missing)

	// A later certification keeps the whole task in the evaluation.
	hashes := map[[2]string]bool{}
	var base, cert, hashed float64
	for _, a := range rows {
		if missing[a.ID] {
			continue
		}
		if a.Shot == 1 && a.Apply {
			r.Apply++
		}
		if !a.standard() {
			r.Axioms++
		}
		if !a.Clean {
			r.Forbidden++
		}
		if a.Hash != "" {
			h := [2]string{a.ID, a.Hash}
			hashed++
			if hashes[h] {
				r.Dup++
			}
			hashes[h] = true
		}
		base += a.GPU + a.CPU
		cert += a.CertEnergy
	}
	r.Tasks = len(known)
	r.Attempts = len(rows)
	r.Certified = len(solved)
	if r.Tasks == 0 || len(rows) == 0 {
		return r, errors.New("empty attempts")
	}
	if r.ValidEvaluatedTasks == 0 {
		return r, nil
	}
	n, c := float64(r.ValidEvaluatedTasks), float64(r.Certified)
	for _, shot := range solved {
		if shot == 1 {
			r.Pass1++
		}
		if shot <= 4 {
			r.Pass4++
		}
	}
	r.Apply /= n
	r.Pass1 /= n
	r.Pass4 /= n
	r.Pass = c / n
	if hashed > 0 {
		r.Dup /= hashed
	}
	r.Total = base + cert
	if !valid(r.Total) {
		return r, errors.New("energy overflow")
	}
	if c > 0 {
		// Inputs already in Wh, so conversion to joules and back cancels.
		wh, obs := base/c+cert/n, r.Total/c
		r.Wh = &wh
		r.Observed = &obs
	}
	if r.Total > 0 {
		eff := c / r.Total
		if !valid(eff) {
			return r, errors.New("efficiency overflow")
		}
		r.Efficiency = &eff
	}
	return r, nil
}

func score(f *flag.FlagSet, args []string) error {
	file := f.String("attempts", "", "attempts JSONL")
	path := f.String("manifest", "", "sealed JSON")
	machine := f.Bool("json", false, "compact JSON")
	if err := parse(f, args); err != nil {
		return err
	}
	var tasks []task
	if *path != "" {
		m, err := loadManifest(*path)
		if err != nil {
			return err
		}
		tasks = m.Tasks
	}
	b, err := read(*file)
	if err != nil {
		return err
	}
	var rows []attempt
	for i, line := range bytes.Split(bytes.TrimSuffix(b, []byte("\n")), []byte("\n")) {
		a, err := parseAttempt(line)
		if err != nil {
			return fmt.Errorf("line %d: %w", i+1, err)
		}
		rows = append(rows, a)
	}
	r, err := summarize(rows, tasks)
	if err != nil {
		return err
	}
	if *machine {
		return emit(r)
	}
	pretty, err := json.MarshalIndent(r, "", "  ")
	if err != nil {
		return err
	}
	fmt.Println(string(pretty))
	return nil
}
