package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"io"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

type gramResult struct {
	OK       bool     `json:"ok"`
	Status   string   `json:"status"`
	Witness  []string `json:"witness,omitempty"`
	QuadForm string   `json:"quad_form,omitempty"`
}

func runRefute(args []string, in io.Reader, out io.Writer) error {
	fs := flag.NewFlagSet("refute", flag.ContinueOnError)
	spec := fs.String("spec", "", "Gram matrix file or -")
	format := fs.String("format", "json", "json or text")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 || *spec == "" || (*format != "json" && *format != "text") {
		return fmt.Errorf("expected refute -spec FILE [-format json|text]")
	}
	data, _, _, err := safefile.ReadSpec(*spec, in, maxSpecBytes)
	if err != nil {
		return err
	}
	var obj map[string][][]string
	if err := strictjson.DecodeBytes(data, &obj, strictjson.Options{MaxBytes: maxSpecBytes, RejectNulls: true, MaxDepth: 4}); err != nil {
		return err
	}
	g := obj["gram"]
	if len(obj) != 1 || len(g) == 0 {
		return fmt.Errorf("expected nonempty gram matrix")
	}
	original, err := (Spec{Mode: "quadratic", Dim: len(g), Q: g}).prepare()
	if err != nil {
		return err
	}

	// pivotedLDLT stores L columns in original coordinates, so its reverse
	// solve already undoes the permutation. It exhausts positive pivots
	// before testing off-diagonals, leaving both block diagonals zero.
	_, v := pivotedLDLT(original.Q)
	result := gramResult{OK: true, Status: "PSD_CERTIFIED"}
	if v != nil {
		q := form(original.Q, v)
		if q.Sign() >= 0 {
			return fmt.Errorf("invalid negative direction")
		}
		result.Status = "REFUTED"
		result.QuadForm = q.RatString()
		for _, x := range v {
			result.Witness = append(result.Witness, x.RatString())
		}
	}
	if *format == "json" {
		return json.NewEncoder(out).Encode(result)
	}
	if v == nil {
		_, err = fmt.Fprintln(out, result.Status)
	} else {
		_, err = fmt.Fprintf(out, "%s witness=%v quad_form=%s\n", result.Status, result.Witness, result.QuadForm)
	}
	return err
}
