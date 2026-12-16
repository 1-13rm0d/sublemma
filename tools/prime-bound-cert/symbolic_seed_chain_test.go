package main

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/1-13rm0d/sublemma/tools/internal/leancore"
)

const (
	cert5704689200685129054721 = `{"n":"5704689200685129054721","base":"3","factors":[{"q":"733803839347","exp":1,"proof":{"n":"733803839347","base":"2","factors":[{"q":"55515497","exp":1,"proof":{"n":"55515497","base":"2","factors":[{"q":"6939437","exp":1,"proof":{"n":"6939437","base":"2","factors":[{"q":"1783","exp":1},{"q":"139","exp":1}]}}]}}]}}]}`
	cert59649589127497217      = `{"n":"59649589127497217","base":"3","factors":[{"q":"116503103764643","exp":1,"proof":{"n":"116503103764643","base":"2","factors":[{"q":"18533742247","exp":1,"proof":{"n":"18533742247","base":"2","factors":[{"q":"1896229","exp":1,"proof":{"n":"1896229","base":"2","factors":[{"q":"52673","exp":1,"proof":{"n":"52673","base":"2","factors":[{"q":"823","exp":1}]}}]}}]}}]}}]}`
	cert13562889751591         = `{"n":"13562889751591","base":"2","factors":[{"q":"57457","exp":1,"proof":{"n":"57457","base":"3","factors":[{"q":"19","exp":1},{"q":"7","exp":1},{"q":"3","exp":3}]}},{"q":"15643","exp":1,"proof":{"n":"15643","base":"2","factors":[{"q":"79","exp":1},{"q":"11","exp":1}]}}]}`
	cert37967                  = `{"n":"37967","base":"2","factors":[{"q":"463","exp":1}]}`
	cert1238926361552897       = `{"n":"1238926361552897","base":"3","factors":[{"q":"3853149761","exp":1,"proof":{"n":"3853149761","base":"2","factors":[{"q":"16747","exp":1,"proof":{"n":"16747","base":"2","factors":[{"q":"2791","exp":1}]}},{"q":"719","exp":1}]}}]}`
	cert206487726925483        = `{"n":"206487726925483","base":"2","factors":[{"q":"611065913","exp":1,"proof":{"n":"611065913","base":"2","factors":[{"q":"75403","exp":1,"proof":{"n":"75403","base":"2","factors":[{"q":"71","exp":1},{"q":"59","exp":1}]}}]}}]}`
	cert4442124751             = `{"n":"4442124751","base":"2","factors":[{"q":"14341","exp":1,"proof":{"n":"14341","base":"2","factors":[{"q":"239","exp":1}]}},{"q":"59","exp":1}]}`
	cert2424833                = `{"n":"2424833","base":"3","factors":[{"q":"37","exp":1},{"q":"2","exp":16}]}`
)

func buildErdos1052ControlSpec(d uint64, thmName string, fixedSeed string, target string, arm0Src string, arm0 []string, arm1Src string, arm1 []string, certJSONs []string) []byte {
	var b strings.Builder
	b.WriteString(`{"mode":"symbolic_seed_chain","theorem_name":`)
	enc, _ := json.Marshal(thmName)
	b.Write(enc)
	b.WriteString(`,"d":`)
	b.WriteString(jsonUint64(d))
	if fixedSeed != "" {
		b.WriteString(`,"fixed_seed":"` + fixedSeed + `"`)
	}
	b.WriteString(`,"target_prime":"` + target + `","arms":[`)
	writeArm := func(src string, ps []string) {
		b.WriteString(`{"seed_source":"` + src + `","primes":[`)
		for i, p := range ps {
			if i > 0 {
				b.WriteByte(',')
			}
			b.WriteString(`"` + p + `"`)
		}
		b.WriteString(`]}`)
	}
	writeArm(arm0Src, arm0)
	b.WriteByte(',')
	writeArm(arm1Src, arm1)
	b.WriteString(`]`)
	if len(certJSONs) > 0 {
		b.WriteString(`,"primality_certs":[` + strings.Join(certJSONs, ",") + `]`)
	}
	b.WriteByte('}')
	return []byte(b.String())
}

func jsonUint64(v uint64) string {
	b, _ := json.Marshal(v)
	return string(b)
}

func TestSymbolicSeedChainErdos1052PositiveControlsLean(t *testing.T) {
	controls := []struct {
		name      string
		d         uint64
		spec      []byte
		wantThm   string
		wantSupp0 string
		wantSupp1 string
	}{
		{
			name: "d128_c7",
			d:    128,
			spec: buildErdos1052ControlSpec(
				128, "erdos1052_d128_c7", "", "7",
				"pow2_plus_one", []string{"5704689200685129054721"},
				"pow2_plus_one", []string{"59649589127497217", "13562889751591", "37967"},
				[]string{cert5704689200685129054721, cert59649589127497217, cert13562889751591, cert37967},
			),
			wantThm:   "PrimeBoundCert.erdos1052_d128_c7",
			wantSupp0: "5704689200685129054721",
			wantSupp1: "37967",
		},
		{
			name: "d256_c17",
			d:    256,
			spec: buildErdos1052ControlSpec(
				256, "erdos1052_d256_c17", "177148", "17",
				"fixed_seed", []string{"67"},
				"pow2_plus_one", []string{"1238926361552897", "206487726925483", "4442124751"},
				[]string{cert1238926361552897, cert206487726925483, cert4442124751},
			),
			wantThm:   "PrimeBoundCert.erdos1052_d256_c17",
			wantSupp0: "67",
			wantSupp1: "4442124751",
		},
		{
			name: "d512_c7",
			d:    512,
			spec: buildErdos1052ControlSpec(
				512, "erdos1052_d512_c7", "177148", "7",
				"fixed_seed", []string{"661", "331", "83"},
				"pow2_plus_one", []string{"2424833", "1259"},
				[]string{cert2424833},
			),
			wantThm:   "PrimeBoundCert.erdos1052_d512_c7",
			wantSupp0: "83",
			wantSupp1: "1259",
		},
	}

	for _, tc := range controls {
		t.Run(tc.name, func(t *testing.T) {
			emitPath := filepath.Join(t.TempDir(), tc.name+".lean")
			var stdout, stderr bytes.Buffer
			if code := run([]string{"-spec", "-", "-format", "json", "-emit", emitPath}, bytes.NewReader(tc.spec), &stdout, &stderr); code != exitOK {
				t.Fatalf("expected exit 0, got %d; out=%s err=%s", code, stdout.String(), stderr.String())
			}
			var res Result
			if err := json.Unmarshal(stdout.Bytes(), &res); err != nil {
				t.Fatalf("decode result: %v\nout=%s", err, stdout.String())
			}
			if !res.OK || res.SymbolicSeedChain == nil {
				t.Fatalf("expected OK symbolic_seed_chain result, got %+v", res)
			}
			if res.SymbolicSeedChain.TerminalSuppliers != [2]string{tc.wantSupp0, tc.wantSupp1} {
				t.Fatalf("unexpected suppliers: got %v, want [%s %s]", res.SymbolicSeedChain.TerminalSuppliers, tc.wantSupp0, tc.wantSupp1)
			}
			rawLean, err := os.ReadFile(emitPath)
			if err != nil {
				t.Fatalf("read emitted lean: %v", err)
			}
			if strings.Contains(string(rawLean), "native_decide") || strings.Contains(string(rawLean), "sorry") {
				t.Fatalf("emitted Lean contains forbidden token")
			}
			t.Logf("%s emitted %d bytes", tc.name, len(rawLean))
			checkedLean := string(rawLean) + "\nexample (a : Nat) (InP : Nat → Prop) (h : PrimeBoundCert.ssc_BalanceFacts " +
				jsonUint64(tc.d) + " a InP) : False := " + tc.wantThm + " a InP h\n"
			leancore.Verify(t, tc.name+".lean", checkedLean)
		})
	}
}

func TestSymbolicSeedChainNegativeControls(t *testing.T) {
	// 18+ semantic rejections across all 3 Erdős 1052 rows.
	rejectCases := []struct {
		name       string
		spec       []byte
		wantReason string
	}{
		{
			name: "d128_wrong_congruence_2d",
			spec: buildErdos1052ControlSpec(
				256, "bad_d128_2d", "", "7",
				"pow2_plus_one", []string{"5704689200685129054721"},
				"pow2_plus_one", []string{"59649589127497217", "13562889751591", "37967"},
				[]string{cert5704689200685129054721, cert59649589127497217, cert13562889751591, cert37967},
			),
			wantReason: "seed_not_divisible",
		},
		{
			name: "d128_duplicate_arm",
			spec: buildErdos1052ControlSpec(
				128, "bad_d128_dup", "", "7",
				"pow2_plus_one", []string{"5704689200685129054721"},
				"pow2_plus_one", []string{"5704689200685129054721"},
				[]string{cert5704689200685129054721},
			),
			wantReason: "duplicate_arm",
		},
		{
			name: "d128_target_c3",
			spec: buildErdos1052ControlSpec(
				128, "bad_d128_c3", "", "3",
				"pow2_plus_one", []string{"5704689200685129054721"},
				"pow2_plus_one", []string{"59649589127497217", "13562889751591", "37967"},
				[]string{cert5704689200685129054721, cert59649589127497217, cert13562889751591, cert37967},
			),
			wantReason: "excluded_target_prime",
		},
		{
			name: "d128_target_c2",
			spec: buildErdos1052ControlSpec(
				128, "bad_d128_c2", "", "2",
				"pow2_plus_one", []string{"5704689200685129054721"},
				"pow2_plus_one", []string{"59649589127497217", "13562889751591", "37967"},
				[]string{cert5704689200685129054721, cert59649589127497217, cert13562889751591, cert37967},
			),
			wantReason: "excluded_target_prime",
		},
		{
			name: "d128_truncated_second_arm",
			spec: buildErdos1052ControlSpec(
				128, "bad_d128_trunc", "", "7",
				"pow2_plus_one", []string{"5704689200685129054721"},
				"pow2_plus_one", []string{"59649589127497217", "13562889751591"},
				[]string{cert5704689200685129054721, cert59649589127497217, cert13562889751591},
			),
			wantReason: "collision_not_divisible",
		},
		{
			name: "d128_unproved_big_prime",
			spec: buildErdos1052ControlSpec(
				128, "bad_d128_unproved", "", "7",
				"pow2_plus_one", []string{"5704689200685129054721"},
				"pow2_plus_one", []string{"59649589127497217", "13562889751591", "37967"},
				[]string{cert59649589127497217, cert13562889751591, cert37967},
			),
			wantReason: "unproved_prime",
		},
		{
			name: "d256_wrong_congruence_2d",
			spec: buildErdos1052ControlSpec(
				512, "bad_d256_2d", "177148", "17",
				"fixed_seed", []string{"67"},
				"pow2_plus_one", []string{"1238926361552897", "206487726925483", "4442124751"},
				[]string{cert1238926361552897, cert206487726925483, cert4442124751},
			),
			wantReason: "seed_not_divisible",
		},
		{
			name: "d256_duplicate_arm",
			spec: buildErdos1052ControlSpec(
				256, "bad_d256_dup", "177148", "17",
				"fixed_seed", []string{"67"},
				"fixed_seed", []string{"67"},
				nil,
			),
			wantReason: "duplicate_arm",
		},
		{
			name: "d256_truncated_second_arm",
			spec: buildErdos1052ControlSpec(
				256, "bad_d256_trunc", "177148", "17",
				"fixed_seed", []string{"67"},
				"pow2_plus_one", []string{"1238926361552897", "206487726925483"},
				[]string{cert1238926361552897, cert206487726925483},
			),
			wantReason: "collision_not_divisible",
		},
		{
			name: "d512_wrong_congruence_2d",
			spec: buildErdos1052ControlSpec(
				1024, "bad_d512_2d", "177148", "7",
				"fixed_seed", []string{"661", "331", "83"},
				"pow2_plus_one", []string{"2424833", "1259"},
				[]string{cert2424833},
			),
			wantReason: "seed_not_divisible",
		},
		{
			name: "d512_duplicate_arm",
			spec: buildErdos1052ControlSpec(
				512, "bad_d512_dup", "177148", "7",
				"fixed_seed", []string{"661", "331", "83"},
				"fixed_seed", []string{"661", "331", "83"},
				nil,
			),
			wantReason: "duplicate_arm",
		},
		{
			name: "d512_identical_terminal_suppliers_different_prefix",
			spec: buildErdos1052ControlSpec(
				512, "bad_d512_same_term", "177148", "7",
				"fixed_seed", []string{"661", "331", "83"},
				"pow2_plus_one", []string{"2424833", "83"},
				[]string{cert2424833},
			),
			wantReason: "identical_terminal_suppliers",
		},
		{
			name: "d512_target_c3",
			spec: buildErdos1052ControlSpec(
				512, "bad_d512_c3", "177148", "3",
				"fixed_seed", []string{"661", "331", "83"},
				"pow2_plus_one", []string{"2424833", "1259"},
				[]string{cert2424833},
			),
			wantReason: "excluded_target_prime",
		},
		{
			name: "d512_target_c2",
			spec: buildErdos1052ControlSpec(
				512, "bad_d512_c2", "177148", "2",
				"fixed_seed", []string{"661", "331", "83"},
				"pow2_plus_one", []string{"2424833", "1259"},
				[]string{cert2424833},
			),
			wantReason: "excluded_target_prime",
		},
		{
			name: "d512_truncated_second_arm",
			spec: buildErdos1052ControlSpec(
				512, "bad_d512_trunc", "177148", "7",
				"fixed_seed", []string{"661", "331", "83"},
				"pow2_plus_one", []string{"2424833"},
				[]string{cert2424833},
			),
			wantReason: "collision_not_divisible",
		},
		{
			name: "d512_incremented_second_head_not_prime_or_div",
			spec: buildErdos1052ControlSpec(
				512, "bad_d512_inc", "177148", "7",
				"fixed_seed", []string{"661", "331", "83"},
				"pow2_plus_one", []string{"2424839", "1259"},
				nil,
			),
			wantReason: "unproved_prime",
		},
		{
			name: "d512_broken_edge",
			spec: buildErdos1052ControlSpec(
				512, "bad_d512_edge", "177148", "7",
				"fixed_seed", []string{"661", "83"},
				"pow2_plus_one", []string{"2424833", "1259"},
				[]string{cert2424833},
			),
			wantReason: "edge_not_divisible",
		},
		{
			name: "d512_composite_small_node",
			spec: buildErdos1052ControlSpec(
				512, "bad_d512_comp", "177148", "7",
				"fixed_seed", []string{"661", "331", "83"},
				"pow2_plus_one", []string{"2424833", "15"},
				[]string{cert2424833},
			),
			wantReason: "composite_prime",
		},
		{
			name: "d512_excluded_arm_node_3",
			spec: buildErdos1052ControlSpec(
				512, "bad_d512_node3", "177148", "7",
				"fixed_seed", []string{"661", "3", "83"},
				"pow2_plus_one", []string{"2424833", "1259"},
				[]string{cert2424833},
			),
			wantReason: "excluded_arm_prime",
		},
		{
			name: "d512_duplicate_arm_node",
			spec: buildErdos1052ControlSpec(
				512, "bad_d512_dupnode", "177148", "7",
				"fixed_seed", []string{"661", "331", "661", "83"},
				"pow2_plus_one", []string{"2424833", "1259"},
				[]string{cert2424833},
			),
			wantReason: "duplicate_arm_node",
		},
		{
			name: "d512_unused_invalid_primality_cert",
			spec: buildErdos1052ControlSpec(
				512, "bad_d512_unused", "177148", "7",
				"fixed_seed", []string{"661", "331", "83"},
				"pow2_plus_one", []string{"2424833", "1259"},
				[]string{cert2424833, `{"n":"999999","base":"2","factors":[{"q":"3","exp":1}]}`},
			),
			wantReason: "unused_primality_cert",
		},
		{
			name: "d256_conflicting_nested_cert_top_first",
			spec: buildErdos1052ControlSpec(
				256, "bad_d256_conflict1", "177148", "17",
				"fixed_seed", []string{"67"},
				"pow2_plus_one", []string{"1238926361552897", "206487726925483", "4442124751"},
				[]string{
					`{"n":"14341","base":"2","factors":[{"q":"239","exp":1}]}`,
					cert1238926361552897,
					cert206487726925483,
					`{"n":"4442124751","base":"2","factors":[{"q":"14341","exp":1,"proof":{"n":"14341","base":"3","factors":[{"q":"239","exp":1}]}},{"q":"59","exp":1}]}`,
				},
			),
			wantReason: "conflicting_primality_cert",
		},
		{
			name: "d256_conflicting_nested_cert_nested_first",
			spec: buildErdos1052ControlSpec(
				256, "bad_d256_conflict2", "177148", "17",
				"fixed_seed", []string{"67"},
				"pow2_plus_one", []string{"1238926361552897", "206487726925483", "4442124751"},
				[]string{
					cert1238926361552897,
					cert206487726925483,
					`{"n":"4442124751","base":"2","factors":[{"q":"14341","exp":1,"proof":{"n":"14341","base":"3","factors":[{"q":"239","exp":1}]}},{"q":"59","exp":1}]}`,
					`{"n":"14341","base":"2","factors":[{"q":"239","exp":1}]}`,
				},
			),
			wantReason: "conflicting_primality_cert",
		},
	}

	for _, tc := range rejectCases {
		t.Run(tc.name, func(t *testing.T) {
			emitPath := filepath.Join(t.TempDir(), "should_not_exist.lean")
			var stdout, stderr bytes.Buffer
			if code := run([]string{"-spec", "-", "-format", "json", "-emit", emitPath}, bytes.NewReader(tc.spec), &stdout, &stderr); code != exitRejected {
				t.Fatalf("expected exit %d, got %d; out=%s err=%s", exitRejected, code, stdout.String(), stderr.String())
			}
			if _, err := os.Stat(emitPath); !os.IsNotExist(err) {
				t.Fatalf("expected no emitted file on rejection, stat err=%v", err)
			}
			var res Result
			if err := json.Unmarshal(stdout.Bytes(), &res); err != nil {
				t.Fatalf("decode result: %v\nout=%s", err, stdout.String())
			}
			if res.OK || res.Reason != tc.wantReason {
				t.Fatalf("expected OK=false reason=%q, got OK=%v reason=%q detail=%q", tc.wantReason, res.OK, res.Reason, res.Detail)
			}
		})
	}

	// Usage/schema rejections (exit 2).
	invalidSpecs := []struct {
		name string
		spec string
	}{
		{"missing_d", `{"mode":"symbolic_seed_chain","target_prime":"7","arms":[{"seed_source":"pow2_plus_one","primes":["5"]},{"seed_source":"pow2_plus_one","primes":["11"]}]}`},
		{"zero_d", `{"mode":"symbolic_seed_chain","d":0,"target_prime":"7","arms":[{"seed_source":"pow2_plus_one","primes":["5"]},{"seed_source":"pow2_plus_one","primes":["11"]}]}`},
		{"missing_fixed_seed", `{"mode":"symbolic_seed_chain","d":512,"target_prime":"7","arms":[{"seed_source":"fixed_seed","primes":["661"]},{"seed_source":"pow2_plus_one","primes":["11"]}]}`},
		{"one_arm", `{"mode":"symbolic_seed_chain","d":512,"target_prime":"7","arms":[{"seed_source":"pow2_plus_one","primes":["5"]}]}`},
		{"reserved_prefix", `{"mode":"symbolic_seed_chain","theorem_name":"ssc_evil","d":512,"target_prime":"7","arms":[{"seed_source":"pow2_plus_one","primes":["5"]},{"seed_source":"pow2_plus_one","primes":["11"]}]}`},
		{"bad_seed_source", `{"mode":"symbolic_seed_chain","d":512,"target_prime":"7","arms":[{"seed_source":"magic","primes":["5"]},{"seed_source":"pow2_plus_one","primes":["11"]}]}`},
		{"cross_mode_field", `{"mode":"symbolic_seed_chain","d":512,"target_prime":"7","lo":2,"arms":[{"seed_source":"pow2_plus_one","primes":["5"]},{"seed_source":"pow2_plus_one","primes":["11"]}]}`},
	}
	for _, tc := range invalidSpecs {
		t.Run("invalid_"+tc.name, func(t *testing.T) {
			var stdout, stderr bytes.Buffer
			if code := run([]string{"-spec", "-"}, strings.NewReader(tc.spec), &stdout, &stderr); code != exitUsage {
				t.Fatalf("expected exit %d, got %d; out=%s err=%s", exitUsage, code, stdout.String(), stderr.String())
			}
		})
	}
}

func TestSymbolicSeedChainLeanTamperControls(t *testing.T) {
	specBytes := buildErdos1052ControlSpec(
		512, "erdos1052_d512_tamper", "177148", "7",
		"fixed_seed", []string{"661", "331", "83"},
		"pow2_plus_one", []string{"2424833", "1259"},
		[]string{cert2424833},
	)
	spec, err := ParseSpec(specBytes)
	if err != nil {
		t.Fatalf("ParseSpec: %v", err)
	}
	res := Verify(spec, specBytes, "deadbeef")
	if !res.OK {
		t.Fatalf("Verify failed: %+v", res)
	}
	leanSrc, err := EmitLean(spec, res)
	if err != nil {
		t.Fatalf("EmitLean: %v", err)
	}
	leancore.Verify(t, "erdos1052_d512_tamper.lean", leanSrc)

	tampers := []struct {
		name string
		old  string
		new  string
	}{
		{"wrong_d_in_theorem", "ssc_BalanceFacts 512 a InP", "ssc_BalanceFacts 1024 a InP"},
		{"wrong_quotient_661_to_331", "⟨2, by decide⟩", "⟨3, by decide⟩"},
		{"wrong_target_prime_7_to_11", "facts.unique_supplier 7 83 1259", "facts.unique_supplier 11 83 1259"},
		{"wrong_pocklington_factor_product", "ssc_pocklington_bare 2424833 3 2424832", "ssc_pocklington_bare 2424833 3 2424831"},
		{"wrong_pocklington_fermat_step", "ssc_mod_pow_sq 3 1212416 2424832 2424832 2424833 1", "ssc_mod_pow_sq 3 1212416 2424832 2424832 2424833 2"},
	}
	for _, tc := range tampers {
		leancore.AssertTamperRejected(t, leanSrc, tc.old, tc.new)
	}
}
