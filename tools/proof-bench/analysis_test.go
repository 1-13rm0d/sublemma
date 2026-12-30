package main

import (
	"encoding/json"
	"fmt"
	"math/big"
	"strings"
	"testing"
)

func TestStopping(t *testing.T) {
	for _, tc := range []struct {
		solves     []int64
		shadow     int64
		best, stop int64
		monotone   bool
		index      string
	}{
		{[]int64{1, 2, 3}, 0, 1, 1, true, "1"},
		{[]int64{1, 1, 7, 8}, 0, 3, 3, false, "3"},
		{[]int64{1, 1, 7, 8}, 3, 3, 1, false, "3"},
		{[]int64{1, 5, 7, 8}, 2, 2, 2, true, "4"},
		{[]int64{0, 0, 1}, 0, 3, 3, false, "1/2"},
	} {
		var c curve
		if tc.shadow > 0 {
			c.Shadow = exact{big.NewRat(tc.shadow, 1)}
		}
		for i, s := range tc.solves {
			b := exact{big.NewRat(int64(i)+1, 1)}
			c.Points = append(c.Points, point{b, exact{big.NewRat(s, 1)}, b})
		}
		r, err := c.analyze()
		if err != nil || r.Best.Cmp(big.NewInt(tc.best)) != 0 || r.Stop.Cmp(big.NewInt(tc.stop)) != 0 || r.Monotone != tc.monotone || r.Steps[0].Index != tc.index {
			t.Fatal(r, err)
		}
		if tc.solves[1] == 2 && r.Steps[0].Improves {
			t.Fatal("advanced on tie")
		}
	}
}

func TestContinuationOracle(t *testing.T) {
	var c curve
	for i := int64(1); i <= 100; i++ {
		c.Points = append(c.Points, point{exact{big.NewRat(i, 1)}, exact{big.NewRat(i*i%37, 3)}, exact{big.NewRat(i*i, 7)}})
	}
	r, err := c.analyze()
	if err != nil {
		t.Fatal(err)
	}
	for i, s := range r.Steps {
		best := slope(c.Points[i], c.Points[i+1])
		for _, p := range c.Points[i+2:] {
			if v := slope(c.Points[i], p); v.Cmp(best) > 0 {
				best = v
			}
		}
		if s.Index != best.RatString() {
			t.Fatal(i, s, best)
		}
	}
}

const curveJSON = `{"points":[{"budget_b":"1","solves_s":1,"cost_wh":"01/08"},{"budget_b":2,"solves_s":"2","cost_wh":0.25}]}`
const traceJSON = `{"samples":[
{"ts_ms":0,"rapl_cpu_watts":"1/2","nvml_gpu_watts":1,"phase":"generate","task_id":"a"},
{"ts_ms":3600000,"rapl_cpu_watts":1.5,"nvml_gpu_watts":3,"phase":"check","task_id":"b"},
{"ts_ms":5400000,"rapl_cpu_watts":2.5,"nvml_gpu_watts":1,"phase":"certify"},
{"ts_ms":9000000,"rapl_cpu_watts":3.5,"nvml_gpu_watts":3,"phase":"reject_retry"},
{"ts_ms":12600000,"rapl_cpu_watts":4.5,"nvml_gpu_watts":1,"phase":"queue_idle"},
{"ts_ms":16200000,"rapl_cpu_watts":5.5,"nvml_gpu_watts":3,"phase":"generate"}],
"outcomes":[{"task_id":"a","certified":true,"attempts":1},{"task_id":"b","certified":false,"attempts":0}]}`

func TestNode(t *testing.T) {
	dir := t.TempDir()
	path := put(t, dir+"/trace", traceJSON)
	n, err := readNode(path)
	if err != nil {
		t.Fatal(err)
	}
	if n.Wall != 16200000 || n.CPU.RatString() != "14" || n.GPU.RatString() != "9" || n.Total.RatString() != "23" || n.Tasks != 2 || n.Certified != 1 || n.Yield.RatString() != "1/23" || n.PerProof.RatString() != "23" {
		t.Fatal(n)
	}
	for i, name := range []string{"generate", "check", "certify", "reject_retry", "queue_idle"} {
		e := n.Phases[name]
		cpu, gpu, wall := i+1, 2, int64(3600000)
		if i == 1 {
			cpu, gpu, wall = 1, 1, 1800000
		}
		if e.CPU.RatString() != fmt.Sprint(cpu) || e.GPU.RatString() != fmt.Sprint(gpu) || e.Total.RatString() != fmt.Sprint(cpu+gpu) || e.Wall != wall {
			t.Fatal(name, e)
		}
	}
	if n.tasks["a"].Wh.RatString() != "3" || n.tasks["b"].Wh.RatString() != "2" {
		t.Fatal(n.tasks)
	}
	base := strings.ReplaceAll(traceJSON, "true", "false")
	base = strings.Replace(base, `"attempts":1`, `"attempts":1,"theorem_wh":4`, 1)
	base = strings.Replace(base, `"attempts":0`, `"attempts":0,"theorem_wh":1`, 1)
	bp := put(t, dir+"/baseline", base)
	b, err := readNode(bp)
	if err != nil {
		t.Fatal(err)
	}
	pair, err := compareNodes(b, n)
	if err != nil || pair.Gained != 1 || pair.Lost != 0 || pair.Delta != 1 || pair.P.RatString() != "1" || pair.Yield.Relative != nil || pair.Yield.Delta.RatString() != "1/23" || b.PerProof != nil {
		t.Fatal(pair, err)
	}
	w := pair.Wh
	if w.Mean.Sign() != 0 || w.Median.Sign() != 0 || w.Improved != 1 || w.Worsened != 1 || w.Tied != 0 || w.CI[0].RatString() != "-1" || w.CI[1].RatString() != "1" {
		t.Fatal(w)
	}
	if signTest(1, 5).RatString() != "7/32" || signTest(0, 0).RatString() != "1" {
		t.Fatal("binomial tail")
	}
	wantExit(t, 0, "telemetry", "-trace", path, "-baseline", bp, "-json")
	wantExit(t, 0, "stop", "-in", put(t, dir+"/curve", curveJSON))
	wantExit(t, 2, "telemetry", "-trace", path, "-baseline", put(t, bp, strings.ReplaceAll(base, `"b"`, `"z"`)))
}

func TestZeroEnergy(t *testing.T) {
	var tr trace
	if err := json.Unmarshal([]byte(traceJSON), &tr); err != nil {
		t.Fatal(err)
	}
	for i := range tr.Samples {
		tr.Samples[i].CPU.Rat = new(big.Rat)
		tr.Samples[i].GPU.Rat = new(big.Rat)
		tr.Samples[i].ID = ""
	}
	n, err := tr.integrate()
	if err != nil || n.Yield != nil || n.PerProof.Sign() != 0 {
		t.Fatal(n, err)
	}
	c, err := compareNodes(n, n)
	if err != nil || c.Wh != nil || c.Yield.Delta != nil {
		t.Fatal(c, err)
	}
}

func TestInvalidAnalysis(t *testing.T) {
	path := t.TempDir() + "/spec"
	for _, r := range [][2]string{
		{"ts_ms", "Ts_ms"}, {"phase", "other"}, {"generate", "invalid"}, {"3600000", "0"}, {"5400000", "1"}, {`"ts_ms":0`, `"ts_ms":-1`},
		{`"1/2"`, "-1"}, {`"1/2"`, "null"}, {"nvml_gpu_watts", "NVML_gpu_watts"}, {`"b"`, `"a"`},
		{`"certified":true,`, ""}, {`"attempts":1`, `"attempts":-1`}, {`"attempts":1`, `"attempts":1,"theorem_wh":-1`},
	} {
		if _, err := readNode(put(t, path, strings.ReplaceAll(traceJSON, r[0], r[1]))); err == nil {
			t.Error(r)
		}
	}
	for _, r := range [][2]string{
		{"points", "Points"}, {"points", "unknown"}, {`"1"`, "1.1"}, {`"1"`, "0"}, {`"2"`, "-1"}, {`"2"`, "null"}, {"0.25", "0.125"}, {"0.25", "0"}, {"01/08", "1/0"}, {`"points":`, `"shadow_yield":0,"points":`},
	} {
		if err := dispatch([]string{"stop", "-in", put(t, path, strings.Replace(curveJSON, r[0], r[1], 1))}); err == nil {
			t.Error(r)
		}
	}
}

func TestPairedRelativeAndBootstrap(t *testing.T) {
	var tr trace
	if err := json.Unmarshal([]byte(traceJSON), &tr); err != nil {
		t.Fatal(err)
	}
	base, err := tr.integrate()
	if err != nil {
		t.Fatal(err)
	}
	yes := true
	tr.Outcomes[1].Certified = &yes
	treatment, err := tr.integrate()
	if err != nil {
		t.Fatal(err)
	}
	c, err := compareNodes(base, treatment)
	if err != nil || c.Yield.Relative.RatString() != "100" || c.Wh.Tied != 2 {
		t.Fatal(c, err)
	}
	reverse, err := compareNodes(treatment, base)
	if err != nil || reverse.Lost != 1 || reverse.Delta != -1 || reverse.Yield.Relative.RatString() != "-50" {
		t.Fatal(reverse, err)
	}
	d := []*big.Rat{big.NewRat(-3, 1), big.NewRat(-1, 2), big.NewRat(0, 1), big.NewRat(1, 1), big.NewRat(4, 1)}
	a := summarizeWh(d)
	d[0], d[4] = d[4], d[0]
	b := summarizeWh(d)
	if a.Mean.RatString() != "3/10" || a.Median.Sign() != 0 || a.CI[0].Cmp(b.CI[0]) != 0 || a.CI[1].Cmp(b.CI[1]) != 0 {
		t.Fatal(a, b)
	}
}
