package main

import (
	"errors"
	"fmt"
	"math/big"
)

type d2Spec struct {
	P      rat   `json:"p"`
	Priors []rat `json:"priors"`
	S      rat   `json:"s"`
	Q      rat   `json:"q"`
	AlphaT rat   `json:"alpha_t"`
	AlphaF rat   `json:"alpha_f"`
	B      rat   `json:"b"`
	Beta   rat   `json:"beta_t"`
	M      rat   `json:"m"`
	C      rat   `json:"c"`
	Cost   rat   `json:"c_pos"`
	T      rat   `json:"c_pos_t"`
	F      rat   `json:"c_pos_f"`
	Y      rat   `json:"y_star"`
	Pos    rat   `json:"v_pos"`
	Neg    rat   `json:"v_neg"`
}

var policies = [...]string{"abstain", "prove", "refute", "refute_then_prove", "prove_then_refute"}

func (x *d2Spec) validate() error {
	one := num(1)
	for _, r := range []*rat{&x.AlphaT, &x.AlphaF, &x.M, &x.C} {
		if r.Rat == nil {
			*r = num(0)
		}
	}
	for _, r := range []rat{x.S, x.Q, x.AlphaT, x.AlphaF} {
		if r.Rat == nil || r.Sign() < 0 || r.cmp(one) > 0 {
			return errors.New("require s, q and valid probabilities")
		}
	}
	if x.Q.add(x.AlphaF).cmp(one) > 0 {
		return errors.New("q + alpha_f exceeds one")
	}
	if x.B.Rat != nil {
		if x.Beta.Rat != nil || x.B.Sign() < 0 {
			return errors.New("invalid b or conflict with beta_t")
		}
	} else {
		if x.Beta.Rat == nil && x.AlphaT.Sign() == 0 {
			x.Beta = num(0)
		}
		if x.Beta.Rat == nil || x.Beta.Sign() < 0 || x.Beta.cmp(x.AlphaT) > 0 || x.Beta.add(x.S).cmp(one) > 0 || x.Beta.add(x.S).cmp(x.AlphaT) < 0 {
			return errors.New("missing or invalid beta_t")
		}
	}
	if x.Y.Rat != nil {
		if !x.Y.positive() || x.Pos.Rat != nil || x.Neg.Rat != nil {
			return errors.New("require positive y_star alone")
		}
		x.Pos = one.div(x.Y)
		x.Neg = x.Pos
	}
	if x.Cost.Rat != nil {
		if x.T.Rat != nil || x.F.Rat != nil {
			return errors.New("conflicting prover costs")
		}
		x.T, x.F = x.Cost, x.Cost
	}
	for _, r := range []rat{x.T, x.F, x.Pos, x.Neg, x.M, x.C} {
		if r.Rat == nil || r.Sign() < 0 {
			return errors.New("missing or negative cost or value")
		}
	}
	return nil
}

// Condition on truth or falsity once. The last two rows are feasibility
// slacks for b, so constant-b inputs need only be feasible at requested priors.
func (x d2Spec) endpoint(truth bool) [7]rat {
	zero, one := num(0), num(1)
	success, d, a, b, cost := zero, x.Q, x.AlphaF, x.AlphaF, x.F
	loB, hiB := x.AlphaF, x.AlphaF
	if truth {
		success, d, a, b, cost = x.S, zero, x.AlphaT, x.Beta, x.T
		loB = x.AlphaT.sub(x.S)
		if loB.Sign() < 0 {
			loB = zero
		}
		hiB = x.AlphaT
		if rem := one.sub(x.S); rem.cmp(hiB) < 0 {
			hiB = rem
		}
	}
	if x.B.Rat != nil {
		b = x.B
	}
	prove := success.mul(x.Pos).sub(cost)
	refute := d.mul(x.Neg).sub(x.M).sub(x.C.mul(d.add(a)))
	rp := refute.add(prove).add(d.mul(x.F))
	pr := prove.add(d.mul(x.Neg)).sub(one.sub(success).mul(x.M)).sub(x.C.mul(d.add(b)))
	return [7]rat{zero, prove, refute, rp, pr, b.sub(loB), hiB.sub(b)}
}

type envelope struct {
	den   *big.Int
	coeff [2][7]*big.Int
}

func scaleEnvelope(x d2Spec) envelope {
	ends := [2][7]rat{x.endpoint(true), x.endpoint(false)}
	den := big.NewInt(1)
	for _, end := range ends {
		for _, r := range end {
			gcd := new(big.Int).GCD(nil, nil, den, r.Denom())
			den.Quo(den, gcd).Mul(den, r.Denom())
		}
	}
	e := envelope{den: den}
	for i, end := range ends {
		for j, r := range end {
			factor := new(big.Int).Quo(den, r.Denom())
			e.coeff[i][j] = factor.Mul(factor, r.Num())
		}
	}
	return e
}

type decision struct {
	P         rat               `json:"p"`
	Policy    string            `json:"policy"`
	Ties      []string          `json:"tied_policies"`
	Utilities map[string]string `json:"utilities"`
}

func (e *envelope) at(p rat) (decision, error) {
	var out decision
	if p.Sign() < 0 || p.Num().Cmp(p.Denom()) > 0 {
		return out, errors.New("prior outside [0,1]")
	}
	complement := new(big.Int).Sub(p.Denom(), p.Num())
	var values [7]big.Int
	for i := range values {
		values[i].Mul(e.coeff[0][i], p.Num())
		values[i].Add(&values[i], new(big.Int).Mul(e.coeff[1][i], complement))
	}
	if values[5].Sign() < 0 || values[6].Sign() < 0 {
		return out, errors.New("b outside feasible probability bounds")
	}
	best := 0
	for i, name := range policies {
		switch values[i].Cmp(&values[best]) {
		case 1:
			best = i
			out.Ties = []string{name}
		case 0:
			out.Ties = append(out.Ties, name)
		}
	}
	out.P, out.Policy = p, policies[best]
	den := new(big.Int).Mul(e.den, p.Denom())
	out.Utilities = make(map[string]string)
	for i, name := range policies {
		out.Utilities[name] = new(big.Rat).SetFrac(&values[i], den).RatString()
	}
	return out, nil
}

func (x d2Spec) evaluate() (any, error) {
	if err := x.validate(); err != nil {
		return nil, err
	}
	e := scaleEnvelope(x)
	if x.P.Rat != nil && x.Priors == nil {
		return e.at(x.P)
	}
	if x.P.Rat != nil || len(x.Priors) == 0 {
		return nil, errors.New("require p or nonempty priors")
	}
	results := make([]decision, len(x.Priors))
	for i, p := range x.Priors {
		r, err := e.at(p)
		if err != nil {
			return nil, fmt.Errorf("priors[%d]: %w", i, err)
		}
		results[i] = r
	}
	return map[string]any{"results": results}, nil
}
