package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"io"
	"math/big"
	"os"
	"regexp"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
)

type exact struct{ *big.Rat }

var rationalSyntax = regexp.MustCompile(`^[+-]?[0-9]+(/[0-9]+|([.][0-9]+)?([eE][+-]?[0-9]{1,4})?)$`)

func (x *exact) UnmarshalJSON(b []byte) error {
	s := string(b)
	if b[0] == '"' {
		if err := json.Unmarshal(b, &s); err != nil {
			return err
		}
	}
	if len(s) > 1024 || !rationalSyntax.MatchString(s) {
		return errors.New("invalid rational")
	}
	if a, d, ok := strings.Cut(s, "/"); ok {
		n, _ := new(big.Int).SetString(a, 10)
		den, _ := new(big.Int).SetString(d, 10)
		if den.Sign() == 0 {
			return errors.New("zero denominator")
		}
		x.Rat = new(big.Rat).SetFrac(n, den)
	} else {
		r, ok := new(big.Rat).SetString(s)
		if !ok {
			return errors.New("invalid decimal")
		}
		x.Rat = r
	}
	return nil
}

var lowerKey = regexp.MustCompile(`^[a-z_]+$`)

func readExact(path string, v any) error {
	b, _, _, err := safefile.ReadSpec(path, os.Stdin, limit)
	if err != nil {
		return err
	}
	if err := decode(b, v); err != nil {
		return err
	}
	// Disallow encoding/json's case folding at every nesting depth.
	d := json.NewDecoder(bytes.NewReader(b))
	d.UseNumber()
	for {
		tok, err := d.Token()
		if err == io.EOF {
			return nil
		}
		if err != nil {
			return err
		}
		if s, ok := tok.(string); ok && !lowerKey.MatchString(s) {
			rest := bytes.TrimLeft(b[d.InputOffset():], " \t\r\n")
			if len(rest) > 0 && rest[0] == ':' {
				return errors.New("invalid key spelling")
			}
		}
	}
}

func difference(a, b *big.Rat) *big.Rat { return new(big.Rat).Sub(a, b) }
func quotient(a, b *big.Rat) *big.Rat   { return new(big.Rat).Quo(a, b) }
func product(a, b *big.Rat) *big.Rat    { return new(big.Rat).Mul(a, b) }
