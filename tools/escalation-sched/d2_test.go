package main

import (
	"encoding/json"
	"fmt"
	"reflect"
	"slices"
	"strings"
	"testing"
)

func TestIronman(t *testing.T) {
	r, err := run([]string{"d2", "--in", "-"}, strings.NewReader(`{"p":0.4,"s":1,"q":0.5,"v_pos":10,"v_neg":0,"c_pos":5,"m":2,"b":0}`))
	if err != nil {
		t.Fatal(err)
	}
	d := r.(decision)
	if d.Policy != "abstain" || d.Utilities["abstain"] != "0" || d.Utilities["prove"] != "-1" || d.Utilities["refute_then_prove"] != "-3/2" {
		t.Fatal(d)
	}
}

func TestEnvelope(t *testing.T) {
	for _, spec := range []string{
		`{"s":0.75,"q":0.5,"alpha_t":0.3,"alpha_f":0.2,"beta_t":0.1,"c":2,"m":1,"c_pos_t":3,"c_pos_f":5,"v_pos":10,"v_neg":6}`,
		`{"s":1,"q":1,"m":1,"c_pos":1,"v_pos":2,"v_neg":2,"b":0}`,
		`{"s":1,"q":0,"c_pos":0,"v_pos":0,"v_neg":0}`,
	} {
		var x d2Spec
		if err := decode([]byte(spec), &x); err != nil {
			t.Fatal(err)
		}
		for i := int64(0); i <= 1000; i++ {
			x.Priors = append(x.Priors, num(i).div(num(1000)))
		}
		res, err := x.evaluate()
		if err != nil {
			t.Fatal(err)
		}
		if err := x.validate(); err != nil {
			t.Fatal(err)
		}
		for i, r := range res.(map[string]any)["results"].([]decision) {
			p := x.Priors[i]
			f := num(1).sub(p)
			d := f.mul(x.Q)
			a := p.mul(x.AlphaT).add(f.mul(x.AlphaF))
			b := x.B
			if b.Rat == nil {
				b = p.mul(x.Beta).add(f.mul(x.AlphaF))
			}
			plus := p.mul(x.S.mul(x.Pos).sub(x.T)).sub(f.mul(x.F))
			minus := d.mul(x.Neg).sub(x.M).sub(x.C.mul(d.add(a)))
			u := []rat{num(0), plus, minus, minus.add(plus).add(d.mul(x.F)), plus.add(d.mul(x.Neg)).sub(num(1).sub(p.mul(x.S)).mul(x.M)).sub(x.C.mul(d.add(b)))}
			best := slices.MaxFunc(u, rat.cmp)
			var ties []string
			for j, v := range u {
				if r.Utilities[policies[j]] != v.RatString() {
					t.Fatalf("%d: %v != %v", i, r, u)
				}
				if v.cmp(best) == 0 {
					ties = append(ties, policies[j])
				}
			}
			if !slices.Equal(r.Ties, ties) || r.Policy != ties[0] {
				t.Fatal(i, r, ties)
			}
		}
	}
}

func TestShadow(t *testing.T) {
	check := func(values string) any {
		r, err := run([]string{"d2"}, strings.NewReader(fmt.Sprintf(`{"priors":[0,"1/3",1],"s":0.5,"q":0.25,"c_pos":1,"alpha_t":0.4,"alpha_f":0.2,"beta_t":0.1,"c":3,%s}`, values)))
		if err != nil {
			t.Fatal(err)
		}
		if _, err := json.Marshal(r); err != nil {
			t.Fatal(err)
		}
		return r
	}
	if !reflect.DeepEqual(check(`"y_star":"2/3"`), check(`"v_pos":1.5,"v_neg":"3/2"`)) {
		t.Fatal("shadow mismatch")
	}
}

func TestD2Reject(t *testing.T) {
	const base = `{"p":1,"s":1,"q":0.5,"y_star":1,"c_pos":0}`
	for _, field := range []string{`"P":1`, `"other":1`, `"p":null`, `"p":-1`, `"p":2`, `"priors":[]`, `"p":1,"priors":[1]`, `"alpha_f":0.6`, `"alpha_t":0.2`, `"alpha_t":2,"beta_t":0`, `"b":0.1`, `"alpha_t":0.3,"b":0.2`, `"beta_t":0,"b":0`, `"beta_t":0.2`, `"alpha_t":0.3,"beta_t":0.1`, `"m":-1`, `"c_pos_t":0`, `"v_pos":1`, `"priors":[0,1],"alpha_t":0.5,"alpha_f":0.5,"b":0.1`} {
		in := strings.Replace(base, `"p":1`, field, 1)
		if !strings.Contains(field, `"p"`) && !strings.Contains(field, "priors") && !strings.Contains(field, `"P"`) {
			in = strings.Replace(in, "{", `{"p":1,`, 1)
		}
		if _, err := run([]string{"d2"}, strings.NewReader(in)); err == nil {
			t.Error(in)
		}
	}
	for _, v := range []string{`"y_star":0`, `"y_star":-1`, `"v_neg":0`, `"v_neg":0,"v_pos":-1`} {
		if _, err := run([]string{"d2"}, strings.NewReader(strings.Replace(base, `"y_star":1`, v, 1))); err == nil {
			t.Error(v)
		}
	}
	for _, bad := range []string{
		`{"p":1,"s":0,"q":0,"alpha_t":0.5,"beta_t":0,"c":10,"m":0,"c_pos":0,"v_pos":0,"v_neg":0}`,
		`{"p":0,"s":0.5,"q":0.25,"c_pos":1,"alpha_t":0.4,"alpha_f":0.2,"b":0.1,"y_star":1}`,
		`{"p":1,"s":0.2,"q":0,"c_pos":1,"alpha_t":0.5,"b":0.2,"y_star":1}`,
	} {
		if _, err := run([]string{"d2"}, strings.NewReader(bad)); err == nil {
			t.Error(bad)
		}
	}
}
