package strictjson

import "io"

// KeySet records the top-level names in a validated JSON object, including
// fields with null or zero values. Its zero value is an empty set.
type KeySet struct {
	names map[string]string
}

// Has reports whether a key matches name under strings.EqualFold, as used
// for case-insensitive struct field matching by encoding/json.
func (k KeySet) Has(name string) bool {
	_, ok := k.Raw(name)
	return ok
}

// Raw looks up name like Has and returns the original spelling after JSON
// escape decoding, preserving case and Unicode characters.
func (k KeySet) Raw(name string) (string, bool) {
	raw, ok := k.names[foldKey(name)]
	return raw, ok
}

// Len returns the number of top-level keys.
func (k KeySet) Len() int { return len(k.names) }

// TopLevelKeys validates a single JSON object and returns its keys.
// DisallowUnknownFields has no effect without a destination schema.
// Use DecodeObjectWithKeys to enforce it when decoding into a struct.
func TopLevelKeys(buf []byte, opts Options) (KeySet, error) {
	maxBytes, maxDepth, err := normalizeLimits(opts)
	if err != nil {
		return KeySet{}, err
	}
	var keys KeySet
	if err := validateDocument(buf, maxBytes, maxDepth, opts, &keys); err != nil {
		return KeySet{}, err
	}
	return keys, nil
}

// DecodeObjectWithKeys works like DecodeBytes but requires a top-level
// object and returns its keys on success. Errors return an empty set.
//
// Certificate emitters should test replay by marshaling each valid mode,
// decoding into a fresh value with the replay options, and checking both
// field presence and semantic validation. With omitzero, a zero-value
// struct or nil map is omitted, while an empty non-nil map or a non-nil
// pointer to an empty struct emits {}. Use a pointer when an explicitly
// empty object must remain distinguishable from an absent field.
func DecodeObjectWithKeys(buf []byte, dst any, opts Options) (KeySet, error) {
	var keys KeySet
	if err := decodeBytes(buf, dst, opts, &keys); err != nil {
		return KeySet{}, err
	}
	return keys, nil
}

// DecodeObjectReaderWithKeys is the bounded reader form of DecodeObjectWithKeys.
func DecodeObjectReaderWithKeys(r io.Reader, dst any, opts Options) (KeySet, error) {
	var keys KeySet
	if err := decodeReader(r, dst, opts, &keys); err != nil {
		return KeySet{}, err
	}
	return keys, nil
}
