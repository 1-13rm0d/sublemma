package main

import (
	"bytes"
	"encoding/binary"
	"errors"
	"strconv"
	"unicode/utf16"
)

func escape(b []byte, r rune) []byte {
	const hex = "0123456789abcdef"
	return append(b, '\\', 'u', hex[r>>12], hex[r>>8&15], hex[r>>4&15], hex[r&15])
}

var shortEscapes = [...]byte{8: 'b', 9: 't', 10: 'n', 12: 'f', 13: 'r'}

func quote(b []byte, s string) []byte {
	b = append(b, '"')
	for _, r := range s {
		switch r {
		case '"', '\\':
			b = append(b, '\\', byte(r))
		case '\b', '\f', '\n', '\r', '\t':
			b = append(b, '\\', shortEscapes[r])
		default:
			switch {
			case r >= 32 && r <= 126:
				b = append(b, byte(r))
			case r <= 65535:
				b = escape(b, r)
			default:
				h, l := utf16.EncodeRune(r)
				b = escape(escape(b, h), l)
			}
		}
	}
	return append(b, '"')
}

func indices(b []byte, ids []uint32) []byte {
	b = append(b, '[')
	for i, id := range ids {
		if i > 0 {
			b = append(b, ',')
		}
		b = strconv.AppendUint(b, uint64(id), 10)
	}
	return append(b, ']')
}

func (g graph) wire() ([]byte, error) {
	b := []byte(`{"nodes":[`)
	for i, k := range g.Nodes {
		if i > 0 {
			b = append(b, ',')
		}
		switch k.Tag {
		case TagConst:
			b = quote(append(b, `{"const":`...), g.Symbols[k.Aux])
		case TagApp:
			b = indices(append(b, `{"app":`...), k.children())
		default:
			return nil, errors.New("wire requires constants and applications only")
		}
		b = append(b, '}')
	}
	b = indices(append(b, `],"roots":`...), g.Roots)
	if len(b) >= maxBytes {
		return nil, errors.New("wire exceeds size limit")
	}
	return append(b, '}'), nil
}

func frame(b []byte) []byte { return append(binary.BigEndian.AppendUint64(nil, uint64(len(b))), b...) }
func VerifyWireBinary(b []byte) (graph, error) {
	if len(b) < 8 || len(b) > maxBytes+8 || binary.BigEndian.Uint64(b) != uint64(len(b)-8) {
		return graph{}, errors.New("invalid frame length")
	}
	return VerifyWireJSON(b[8:])
}

func VerifyWireJSON(b []byte) (graph, error) {
	d, err := decode(b)
	if err != nil {
		return graph{}, err
	}
	g, err := raw(d, true)
	if err != nil {
		return graph{}, err
	}
	// Strict increase within each height certifies minimality by induction.
	heights := make([]int, len(g.Nodes))
	live := make([]bool, len(g.Nodes))
	for _, r := range g.Roots {
		live[r] = true
	}
	for i, k := range g.Nodes {
		if k.Tag == TagApp {
			heights[i] = 1 + max(heights[k.Child0], heights[k.Child1])
		}
		if i > 0 && (heights[i] < heights[i-1] || heights[i] == heights[i-1] && g.compare(g.Nodes[i-1], k) >= 0) {
			return graph{}, errors.New("duplicate or unordered node")
		}
	}
	for i := len(live) - 1; i >= 0; i-- {
		if !live[i] {
			return graph{}, errors.New("unreachable node")
		}
		for _, c := range g.Nodes[i].children() {
			live[c] = true
		}
	}
	canonical, err := g.wire()
	if err != nil || !bytes.Equal(b, canonical) {
		return graph{}, errors.New("noncanonical wire JSON")
	}
	return g, nil
}
