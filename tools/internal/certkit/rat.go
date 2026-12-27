package certkit

import (
	"encoding/json"
	"errors"
	"fmt"
	"math/big"
	"strconv"
	"strings"
)

const (
	// DefaultMaxDigits is the default digit cap on parsed integer/rational strings.
	DefaultMaxDigits = 1024
	// DefaultMaxBitLen is the default numerator/denominator bit-length cap.
	DefaultMaxBitLen = 65_536
)

// ParseBigInt parses an exact integer from json.Number, string, int, int64,
// uint64, or *big.Int. maxDigits bounds textual (string/json.Number) inputs
// before parsing; maxBits bounds the resulting integer bit length across all
// accepted types.
func ParseBigInt(val any, field string, maxDigits, maxBits int) (*big.Int, error) {
	if maxDigits <= 0 {
		return nil, fmt.Errorf("%s: maxDigits must be positive, got %d", field, maxDigits)
	}
	if maxBits <= 0 {
		return nil, fmt.Errorf("%s: maxBits must be positive, got %d", field, maxBits)
	}
	if val == nil {
		return nil, fmt.Errorf("%s: missing integer value", field)
	}

	var z *big.Int
	switch v := val.(type) {
	case *big.Int:
		if v == nil {
			return nil, fmt.Errorf("%s: nil *big.Int", field)
		}
		if v.BitLen() > maxBits {
			return nil, fmt.Errorf("%s: integer bit length %d exceeds limit %d", field, v.BitLen(), maxBits)
		}
		z = new(big.Int).Set(v)
	case int:
		z = big.NewInt(int64(v))
	case int64:
		z = big.NewInt(v)
	case uint64:
		z = new(big.Int).SetUint64(v)
	case json.Number:
		var err error
		z, err = parseASCIIInt(string(v), field, maxDigits)
		if err != nil {
			return nil, err
		}
	case string:
		var err error
		z, err = parseASCIIInt(v, field, maxDigits)
		if err != nil {
			return nil, err
		}
	default:
		return nil, fmt.Errorf("%s: expected exact integer, got %T", field, val)
	}

	if z.BitLen() > maxBits {
		return nil, fmt.Errorf("%s: integer bit length %d exceeds limit %d", field, z.BitLen(), maxBits)
	}
	return z, nil
}

func parseASCIIInt(s, field string, maxDigits int) (*big.Int, error) {
	if s == "" {
		return nil, fmt.Errorf("%s: empty integer string", field)
	}
	digits := s
	if digits[0] == '-' {
		digits = digits[1:]
		if digits == "" {
			return nil, fmt.Errorf("%s: invalid integer %q", field, s)
		}
	}
	if len(digits) > maxDigits {
		return nil, fmt.Errorf("%s: integer digit count %d exceeds limit %d", field, len(digits), maxDigits)
	}
	for i := 0; i < len(digits); i++ {
		if digits[i] < '0' || digits[i] > '9' {
			return nil, fmt.Errorf("%s: invalid integer %q", field, s)
		}
	}
	z, ok := new(big.Int).SetString(s, 10)
	if !ok {
		return nil, fmt.Errorf("%s: invalid integer %q", field, s)
	}
	return z, nil
}

// ParseRat parses an exact rational from:
//   - json.Number or string ("42", "-3/7", or finite decimal "0.125")
//   - canonical object {"num": <int>, "den": <pos int>} (exact 2 keys, den > 0)
//   - int, int64, uint64, *big.Int, or *big.Rat
//
// Floating-point float64 values are rejected to prevent precision loss.
// For unreduced inputs (strings, json.Number, and {"num", "den"} objects),
// operand bit-length caps are enforced before fraction reduction; pre-reduced
// *big.Rat inputs are checked against maxBits as supplied.
func ParseRat(val any, field string, maxDigits, maxBits int) (*big.Rat, error) {
	if maxDigits <= 0 {
		return nil, fmt.Errorf("%s: maxDigits must be positive, got %d", field, maxDigits)
	}
	if maxBits <= 0 {
		return nil, fmt.Errorf("%s: maxBits must be positive, got %d", field, maxBits)
	}
	if val == nil {
		return nil, fmt.Errorf("%s: missing rational value", field)
	}

	var r *big.Rat
	switch v := val.(type) {
	case *big.Rat:
		if v == nil {
			return nil, fmt.Errorf("%s: nil *big.Rat", field)
		}
		if _, err := CheckRatBits(v, field, maxBits); err != nil {
			return nil, err
		}
		r = new(big.Rat).Set(v)
	case *big.Int:
		if v == nil {
			return nil, fmt.Errorf("%s: nil *big.Int", field)
		}
		if v.BitLen() > maxBits {
			return nil, fmt.Errorf("%s: integer bit length %d exceeds limit %d", field, v.BitLen(), maxBits)
		}
		r = new(big.Rat).SetInt(v)
	case int:
		r = new(big.Rat).SetInt64(int64(v))
	case int64:
		r = new(big.Rat).SetInt64(v)
	case uint64:
		r = new(big.Rat).SetInt(new(big.Int).SetUint64(v))
	case json.Number:
		var err error
		r, err = parseASCIIRat(string(v), field, maxDigits, maxBits)
		if err != nil {
			return nil, err
		}
	case string:
		var err error
		r, err = parseASCIIRat(v, field, maxDigits, maxBits)
		if err != nil {
			return nil, err
		}
	case map[string]any:
		if len(v) != 2 {
			return nil, fmt.Errorf("%s: rational object must have exactly keys \"num\" and \"den\"", field)
		}
		numRaw, hasNum := v["num"]
		denRaw, hasDen := v["den"]
		if !hasNum || !hasDen {
			return nil, fmt.Errorf("%s: rational object must have keys \"num\" and \"den\"", field)
		}
		num, err := ParseBigInt(numRaw, field+".num", maxDigits, maxBits)
		if err != nil {
			return nil, err
		}
		den, err := ParseBigInt(denRaw, field+".den", maxDigits, maxBits)
		if err != nil {
			return nil, err
		}
		if den.Sign() <= 0 {
			return nil, fmt.Errorf("%s.den: denominator must be positive, got %s", field, den.String())
		}
		r = new(big.Rat).SetFrac(num, den)
	default:
		return nil, fmt.Errorf("%s: expected exact rational, got %T", field, val)
	}

	return CheckRatBits(r, field, maxBits)
}

func parseASCIIRat(s, field string, maxDigits, maxBits int) (*big.Rat, error) {
	if s == "" {
		return nil, fmt.Errorf("%s: empty rational string", field)
	}
	if numStr, denStr, ok := strings.Cut(s, "/"); ok {
		if strings.ContainsRune(denStr, '/') {
			return nil, fmt.Errorf("%s: invalid rational %q", field, s)
		}
		num, err := parseASCIIInt(numStr, field+".num", maxDigits)
		if err != nil {
			return nil, err
		}
		if num.BitLen() > maxBits {
			return nil, fmt.Errorf("%s.num: integer bit length %d exceeds limit %d", field, num.BitLen(), maxBits)
		}
		den, err := parseASCIIInt(denStr, field+".den", maxDigits)
		if err != nil {
			return nil, err
		}
		if den.BitLen() > maxBits {
			return nil, fmt.Errorf("%s.den: integer bit length %d exceeds limit %d", field, den.BitLen(), maxBits)
		}
		if den.Sign() <= 0 {
			return nil, fmt.Errorf("%s: rational denominator must be positive in %q", field, s)
		}
		return new(big.Rat).SetFrac(num, den), nil
	}

	if intPart, fracPart, ok := strings.Cut(s, "."); ok {
		if intPart == "" || fracPart == "" || strings.ContainsRune(fracPart, '.') {
			return nil, fmt.Errorf("%s: invalid decimal rational %q", field, s)
		}
		neg := false
		if intPart[0] == '-' {
			neg = true
			intPart = intPart[1:]
			if intPart == "" {
				return nil, fmt.Errorf("%s: invalid decimal rational %q", field, s)
			}
		}
		if len(intPart)+len(fracPart) > maxDigits {
			return nil, fmt.Errorf("%s: decimal digit count %d exceeds limit %d", field, len(intPart)+len(fracPart), maxDigits)
		}
		for i := 0; i < len(intPart); i++ {
			if intPart[i] < '0' || intPart[i] > '9' {
				return nil, fmt.Errorf("%s: invalid decimal rational %q", field, s)
			}
		}
		for i := 0; i < len(fracPart); i++ {
			if fracPart[i] < '0' || fracPart[i] > '9' {
				return nil, fmt.Errorf("%s: invalid decimal rational %q", field, s)
			}
		}
		combined := intPart + fracPart
		num, ok := new(big.Int).SetString(combined, 10)
		if !ok {
			return nil, fmt.Errorf("%s: invalid decimal rational %q", field, s)
		}
		if neg {
			num.Neg(num)
		}
		if num.BitLen() > maxBits {
			return nil, fmt.Errorf("%s.num: decimal numerator bit length %d exceeds limit %d", field, num.BitLen(), maxBits)
		}
		den := new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(len(fracPart))), nil)
		if den.BitLen() > maxBits {
			return nil, fmt.Errorf("%s.den: decimal denominator bit length %d exceeds limit %d", field, den.BitLen(), maxBits)
		}
		return new(big.Rat).SetFrac(num, den), nil
	}

	z, err := parseASCIIInt(s, field, maxDigits)
	if err != nil {
		return nil, err
	}
	if z.BitLen() > maxBits {
		return nil, fmt.Errorf("%s: integer bit length %d exceeds limit %d", field, z.BitLen(), maxBits)
	}
	return new(big.Rat).SetInt(z), nil
}

// ParseCanonicalRat parses an exact rational from either:
//   - json.Number containing a canonical decimal integer ("0" or "-?[1-9][0-9]*")
//   - string containing a canonical decimal integer or canonical fraction "p/q"
//     where p is a canonical decimal integer and q is a positive canonical
//     decimal integer ("[1-9][0-9]*").
//
// It rejects "-0", "-0/q", "+5", leading zeros ("007", "1/02"), whitespace,
// decimals, exponents, floats, and JSON objects. maxDigits bounds numerator
// and denominator decimal digits before parsing; maxBits bounds bit lengths
// both before and after fraction reduction.
func ParseCanonicalRat(val any, field string, maxDigits, maxBits int) (*big.Rat, error) {
	if maxDigits <= 0 {
		return nil, fmt.Errorf("%s: maxDigits must be positive, got %d", field, maxDigits)
	}
	if maxBits <= 0 {
		return nil, fmt.Errorf("%s: maxBits must be positive, got %d", field, maxBits)
	}
	if val == nil {
		return nil, fmt.Errorf("%s: missing rational value", field)
	}
	switch v := val.(type) {
	case json.Number:
		s := string(v)
		if !isCanonicalSignedInt(s) {
			return nil, fmt.Errorf("%s: invalid canonical integer %q", field, s)
		}
		return parseCanonicalIntAsRat(s, field, maxDigits, maxBits)
	case string:
		return ParseCanonicalRatString(v, field, maxDigits, maxBits)
	default:
		return nil, fmt.Errorf("%s: expected canonical integer or \"p/q\" rational string, got %T", field, val)
	}
}

// ParseCanonicalRatString parses a canonical decimal integer ("0", "-3", "42")
// or canonical fraction ("-3/5", "7/2") string with digit and bit-length caps.
// It rejects "-0", "-0/q", "+5", leading zeros ("007", "1/02"), whitespace,
// decimals, and non-positive denominators.
func ParseCanonicalRatString(s, field string, maxDigits, maxBits int) (*big.Rat, error) {
	if maxDigits <= 0 {
		return nil, fmt.Errorf("%s: maxDigits must be positive, got %d", field, maxDigits)
	}
	if maxBits <= 0 {
		return nil, fmt.Errorf("%s: maxBits must be positive, got %d", field, maxBits)
	}
	if s == "" {
		return nil, fmt.Errorf("%s: empty rational string", field)
	}
	if numStr, denStr, hasSlash := strings.Cut(s, "/"); hasSlash {
		if !isCanonicalSignedInt(numStr) || !isCanonicalPosInt(denStr) {
			return nil, fmt.Errorf("%s: invalid canonical rational %q", field, s)
		}
		numDigits := len(numStr)
		if numStr[0] == '-' {
			numDigits--
		}
		if numDigits > maxDigits {
			return nil, fmt.Errorf("%s.num: digit count %d exceeds limit %d", field, numDigits, maxDigits)
		}
		if len(denStr) > maxDigits {
			return nil, fmt.Errorf("%s.den: digit count %d exceeds limit %d", field, len(denStr), maxDigits)
		}
		num, ok := new(big.Int).SetString(numStr, 10)
		if !ok {
			return nil, fmt.Errorf("%s: invalid rational numerator %q", field, s)
		}
		if num.BitLen() > maxBits {
			return nil, fmt.Errorf("%s.num: integer bit length %d exceeds limit %d", field, num.BitLen(), maxBits)
		}
		den, ok := new(big.Int).SetString(denStr, 10)
		if !ok || den.Sign() <= 0 {
			return nil, fmt.Errorf("%s: invalid rational denominator %q", field, s)
		}
		if den.BitLen() > maxBits {
			return nil, fmt.Errorf("%s.den: integer bit length %d exceeds limit %d", field, den.BitLen(), maxBits)
		}
		return CheckRatBits(new(big.Rat).SetFrac(num, den), field, maxBits)
	}
	if !isCanonicalSignedInt(s) {
		return nil, fmt.Errorf("%s: invalid canonical rational %q", field, s)
	}
	return parseCanonicalIntAsRat(s, field, maxDigits, maxBits)
}

func parseCanonicalIntAsRat(s, field string, maxDigits, maxBits int) (*big.Rat, error) {
	digits := len(s)
	if s[0] == '-' {
		digits--
	}
	if digits > maxDigits {
		return nil, fmt.Errorf("%s: digit count %d exceeds limit %d", field, digits, maxDigits)
	}
	z, ok := new(big.Int).SetString(s, 10)
	if !ok {
		return nil, fmt.Errorf("%s: invalid integer %q", field, s)
	}
	if z.BitLen() > maxBits {
		return nil, fmt.Errorf("%s: integer bit length %d exceeds limit %d", field, z.BitLen(), maxBits)
	}
	return CheckRatBits(new(big.Rat).SetInt(z), field, maxBits)
}

func isCanonicalSignedInt(s string) bool {
	if s == "0" {
		return true
	}
	if s == "" {
		return false
	}
	if s[0] == '-' {
		s = s[1:]
	}
	return isCanonicalPosInt(s)
}

func isCanonicalPosInt(s string) bool {
	if s == "" || s[0] < '1' || s[0] > '9' {
		return false
	}
	for i := 1; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return false
		}
	}
	return true
}

// CheckRatBits verifies that r is non-nil and both numerator and denominator
// fit within maxBits.
func CheckRatBits(r *big.Rat, field string, maxBits int) (*big.Rat, error) {
	if maxBits <= 0 {
		return nil, fmt.Errorf("%s: maxBits must be positive, got %d", field, maxBits)
	}
	if r == nil {
		return nil, fmt.Errorf("%s: nil rational", field)
	}
	if r.Num().BitLen() > maxBits || r.Denom().BitLen() > maxBits {
		return nil, fmt.Errorf(
			"%s: rational bit length (%d/%d) exceeds limit %d",
			field, r.Num().BitLen(), r.Denom().BitLen(), maxBits,
		)
	}
	return r, nil
}

// FormatRat formats a reduced rational as "p" when integral or "p/q" otherwise.
func FormatRat(r *big.Rat) string {
	if r == nil {
		return "<nil>"
	}
	if r.IsInt() {
		return r.Num().String()
	}
	return r.RatString()
}

// LeanRat renders an exact rational expression in Lean 4 core syntax, failing
// closed if r is nil.
func LeanRat(r *big.Rat) (string, error) {
	if r == nil {
		return "", errors.New("LeanRat: nil rational")
	}
	numStr := leanIntAtom(r.Num())
	if r.IsInt() {
		return "(" + numStr + " : Rat)", nil
	}
	return "((" + numStr + " : Rat) / (" + r.Denom().String() + " : Rat))", nil
}

func leanIntAtom(z *big.Int) string {
	if z.Sign() < 0 {
		return "(-" + new(big.Int).Abs(z).String() + ")"
	}
	return z.String()
}

// RatPow computes base^exp with bit-length checks on base (including when
// exp == 0) and after every squaring and multiplication step. Negative
// exponents on zero base fail closed.
func RatPow(base *big.Rat, exp int, maxBits int) (*big.Rat, error) {
	if base == nil {
		return nil, fmt.Errorf("RatPow: nil base")
	}
	if maxBits <= 0 {
		return nil, fmt.Errorf("RatPow: maxBits must be positive, got %d", maxBits)
	}
	if _, err := CheckRatBits(base, "RatPow.base", maxBits); err != nil {
		return nil, err
	}
	if exp == 0 {
		return big.NewRat(1, 1), nil
	}

	b := new(big.Rat).Set(base)
	var u uint64
	if exp < 0 {
		if b.Sign() == 0 {
			return nil, fmt.Errorf("RatPow: zero raised to negative exponent %s", strconv.Itoa(exp))
		}
		b.Inv(b)
		// Avoid signed overflow at math.MinInt by computing magnitude in uint64.
		u = uint64(-(exp + 1)) + 1
	} else {
		u = uint64(exp)
	}

	acc := big.NewRat(1, 1)
	for u > 0 {
		if u&1 == 1 {
			acc.Mul(acc, b)
			if _, err := CheckRatBits(acc, "RatPow.acc", maxBits); err != nil {
				return nil, err
			}
		}
		u >>= 1
		if u > 0 {
			b.Mul(b, b)
			if _, err := CheckRatBits(b, "RatPow.sq", maxBits); err != nil {
				return nil, err
			}
		}
	}
	return acc, nil
}
