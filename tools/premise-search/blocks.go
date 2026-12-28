package main

import (
	"fmt"
	"math"
	"slices"
)

// End is the exclusive offset in the corresponding flat posting list.
// Empty blocks take no space in the list.
type BlockMaxPostingList struct {
	Block, End uint32
	MaxBM25    float64
}
type ConstBlockMaxList struct {
	Block, End uint32
	MinMass    float64
}
type DocMeta struct{ Mass float64 }

func originBit(origin string) byte {
	if origin == originSublemmaLemma {
		return 1
	}
	return 2
}

func (idx *Index) blockCount() int {
	if len(idx.Docs) == 0 {
		return 0
	}
	return 1 + (len(idx.Docs)-1)/int(idx.BlockWidth)
}

func (idx *Index) buildBlocks(width uint32) {
	idx.BlockWidth = width
	idx.DocMeta = make([]DocMeta, len(idx.Docs))
	idx.OriginMask = make([]byte, idx.blockCount())
	for i, d := range idx.Docs {
		idx.DocMeta[i].Mass = d.ConstWeightSum
		idx.OriginMask[uint32(i)/width] |= originBit(d.Origin)
	}
	idx.TermBlocks = make(map[string][]BlockMaxPostingList, len(idx.TermLists))
	idx.TermMaxBM25 = make(map[string]float64, len(idx.TermLists))
	for k, p := range idx.TermLists {
		idx.TermBlocks[k], idx.TermMaxBM25[k] = idx.termBounds(k, p, nil)
	}
	idx.ConstBlocks = make(map[string][]ConstBlockMaxList, len(idx.ConstLists))
	idx.ConstMinMass = make(map[string]float64, len(idx.ConstLists))
	for k, p := range idx.ConstLists {
		idx.ConstBlocks[k], idx.ConstMinMass[k] = idx.constBounds(p, nil)
	}
}

func (idx *Index) contribution(p Posting, scale, invAvgDL float64) float64 {
	tf := float64(p.TF)
	return scale * tf / (tf + bm25K1*(1.0-bm25B) + bm25K1*float64(idx.Docs[p.DocID].DocLen)*invAvgDL)
}

func (idx *Index) termBounds(k string, posts termList, out []BlockMaxPostingList) ([]BlockMaxPostingList, float64) {
	scale, inv := idx.TermIDF[k]*(bm25K1+1), bm25B/idx.AvgDocLen
	var high float64
	posts.IDs.scan(func(i int, id uint32) {
		p := Posting{id, posts.TF[i]}
		b := p.DocID / idx.BlockWidth
		if len(out) == 0 || out[len(out)-1].Block != b {
			out = append(out, BlockMaxPostingList{Block: b})
		}
		last := &out[len(out)-1]
		last.End = uint32(i + 1)
		last.MaxBM25 = max(last.MaxBM25, idx.contribution(p, scale, inv))
		high = max(high, last.MaxBM25)
	})
	return out, high
}

func (idx *Index) constBounds(posts *EF, out []ConstBlockMaxList) ([]ConstBlockMaxList, float64) {
	low := math.Inf(1)
	posts.scan(func(i int, id uint32) {
		b := id / idx.BlockWidth
		mass := idx.DocMeta[id].Mass
		if len(out) == 0 || out[len(out)-1].Block != b {
			out = append(out, ConstBlockMaxList{Block: b, MinMass: mass})
		}
		last := &out[len(out)-1]
		last.End = uint32(i + 1)
		last.MinMass = min(last.MinMass, mass)
		low = min(low, mass)
	})
	return out, low
}

func (idx *Index) hasBlocks() bool {
	return idx.BlockWidth > 0 && idx.BlockWidth <= math.MaxInt32 &&
		len(idx.DocMeta) == len(idx.Docs) && len(idx.OriginMask) == idx.blockCount() &&
		len(idx.TermBlocks) == len(idx.TermLists) && len(idx.TermMaxBM25) == len(idx.TermLists) &&
		len(idx.ConstBlocks) == len(idx.ConstLists) && len(idx.ConstMinMass) == len(idx.ConstLists)
}

// Recompute one list at a time. Range checks alone would accept a finite
// underestimate and silently prune a winner.
func (idx *Index) validateBlocks() error {
	if !idx.hasBlocks() {
		return fmt.Errorf("invalid block width or metadata dimensions")
	}
	var mask byte
	for i, d := range idx.Docs {
		if idx.DocMeta[i].Mass != d.ConstWeightSum {
			return fmt.Errorf("invalid mass at doc %d", i)
		}
		mask |= originBit(d.Origin)
		if (i+1)%int(idx.BlockWidth) == 0 || i+1 == len(idx.Docs) {
			if idx.OriginMask[uint32(i)/idx.BlockWidth] != mask {
				return fmt.Errorf("invalid origin mask at doc %d", i)
			}
			mask = 0
		}
	}
	var terms []BlockMaxPostingList
	for k, p := range idx.TermLists {
		want, ok := idx.TermMaxBM25[k]
		var high float64
		terms, high = idx.termBounds(k, p, terms[:0])
		if _, found := idx.TermIDF[k]; !found || !ok || len(p.TF) == 0 || !isFiniteNonNeg(high) || high != want || !slices.Equal(terms, idx.TermBlocks[k]) {
			return fmt.Errorf("invalid term bounds for %q", k)
		}
	}
	var constants []ConstBlockMaxList
	for k, p := range idx.ConstLists {
		want, ok := idx.ConstMinMass[k]
		var low float64
		constants, low = idx.constBounds(p, constants[:0])
		if _, found := idx.ConstIDF[k]; !found || !ok || !isFiniteNonNeg(low) || low != want || !slices.Equal(constants, idx.ConstBlocks[k]) {
			return fmt.Errorf("invalid constant bounds for %q", k)
		}
	}
	return nil
}
