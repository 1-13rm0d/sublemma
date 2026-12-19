package main

import (
	"fmt"
	"math"
	"math/bits"
	"sync"
	"sync/atomic"
	"time"
)

// Config controls a repunit pair congruence sieve run.
type Config struct {
	Mod       int // Modulus ell such that candidate bases satisfy r ≡ 1 (mod ell) and r is odd (so r ≡ 1 (mod 2*ell)).
	MaxR      int // Upper bound (inclusive) on candidate prime bases r.
	MaxB      int // Primary upper bound (inclusive, even) on multiplier b for auxiliary primes z = b*r + 1.
	FallbackB int // Optional larger even multiplier b tried only for pairs surviving MaxB.
	MaxZ      int // Optional cap on auxiliary primes z (0 means no cap beyond the computed sieve limit).
	Workers   int // Number of concurrent worker goroutines (>= 1).
}

// Report summarizes a completed sieve run.
type Report struct {
	Mod          int       `json:"mod"`
	MaxR         int       `json:"max_r"`
	MaxB         int       `json:"max_b"`
	FallbackB    int       `json:"fallback_b"`
	MaxZ         int       `json:"max_z"`
	SieveLimit   int       `json:"sieve_limit"`
	Primes       int       `json:"primes"`
	Pairs        int64     `json:"pairs"`
	Survivors    int64     `json:"survivors"`
	SamplePairs  [][2]uint64 `json:"sample_pairs,omitempty"`
	DurationMS   int64     `json:"duration_ms"`
}

// Validate checks configuration bounds and computes the required sieve limit.
func (c Config) Validate() (sieveLimit int, topB int, err error) {
	if c.Mod < 3 || c.Mod%2 == 0 {
		return 0, 0, fmt.Errorf("mod must be an odd integer >= 3, got %d", c.Mod)
	}
	if c.Mod > (math.MaxInt-1)/2 {
		return 0, 0, fmt.Errorf("mod %d overflows step 2*mod", c.Mod)
	}
	if c.MaxR < 3 {
		return 0, 0, fmt.Errorf("max-r must be >= 3, got %d", c.MaxR)
	}
	if c.MaxB < 2 || c.MaxB%2 != 0 {
		return 0, 0, fmt.Errorf("max-b must be an even integer >= 2, got %d", c.MaxB)
	}
	if c.FallbackB < 0 || (c.FallbackB > 0 && c.FallbackB%2 != 0) {
		return 0, 0, fmt.Errorf("fallback-b must be 0 or an even integer >= 2, got %d", c.FallbackB)
	}
	if c.MaxZ < 0 {
		return 0, 0, fmt.Errorf("max-z must be >= 0, got %d", c.MaxZ)
	}
	if c.Workers < 1 {
		return 0, 0, fmt.Errorf("workers must be >= 1, got %d", c.Workers)
	}
	topB = c.MaxB
	if c.FallbackB > topB {
		topB = c.FallbackB
	}
	// Keep z < 2^31 so (z-1)*(z-1) fits strictly inside uint64 without overflow.
	const maxLimit = (1 << 31) - 1
	if int64(c.MaxR) > int64(maxLimit) {
		return 0, 0, fmt.Errorf("max-r %d exceeds 2^31 - 1", c.MaxR)
	}
	// Avoid int64 overflow in c.MaxR * topB + 1 before comparing against maxLimit.
	var lim64 int64
	if int64(c.MaxR) > int64(maxLimit-1)/int64(topB) {
		if c.MaxZ == 0 || c.MaxZ > maxLimit {
			return 0, 0, fmt.Errorf("sieve limit max-r*top-b+1 overflows 2^31 - 1; reduce max-r, max-b, fallback-b, or set max-z <= %d", maxLimit)
		}
		lim64 = int64(c.MaxZ)
	} else {
		lim64 = int64(c.MaxR)*int64(topB) + 1
		if c.MaxZ > 0 && int64(c.MaxZ) < lim64 {
			lim64 = int64(c.MaxZ)
		}
	}
	if lim64 < int64(c.MaxR) {
		lim64 = int64(c.MaxR)
	}
	if lim64 > int64(maxLimit) {
		return 0, 0, fmt.Errorf("sieve limit %d exceeds 2^31 - 1", lim64)
	}
	return int(lim64), topB, nil
}

// Sieve returns a composite table up to limit (isComp[n] == true iff n is not prime).
func Sieve(limit int) []bool {
	isComp := make([]bool, limit+1)
	if limit >= 0 {
		isComp[0] = true
	}
	if limit >= 1 {
		isComp[1] = true
	}
	sq := int(math.Sqrt(float64(limit)))
	for i := 2; i <= sq; i++ {
		if !isComp[i] {
			for j := i * i; j <= limit; j += i {
				isComp[j] = true
			}
		}
	}
	return isComp
}

func gcd(a, b uint64) uint64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func mulMod(a, b, mod uint64) uint64 {
	hi, lo := bits.Mul64(a, b)
	_, rem := bits.Div64(hi, lo, mod)
	return rem
}

func modPow(base, exp, mod uint64) uint64 {
	res := uint64(1)
	base %= mod
	for exp > 0 {
		if exp&1 == 1 {
			res = mulMod(res, base, mod)
		}
		base = mulMod(base, base, mod)
		exp >>= 1
	}
	return res
}

func modInv(a, mod uint64) uint64 {
	t, newT := int64(0), int64(1)
	r, newR := int64(mod), int64(a%mod)
	for newR != 0 {
		q := r / newR
		t, newT = newT, t-q*newT
		r, newR = newR, r-q*newR
	}
	if t < 0 {
		t += int64(mod)
	}
	return uint64(t)
}

// Restr encodes a modular congruence m ≡ Rem (mod Mod).
type Restr struct {
	Mod uint64
	Rem uint64
	OK  bool
}

// Restriction computes the congruence forced on length m in L_m(s) ≡ 1 + r (mod r^2),
// where r and s are distinct odd primes. Returns OK=false if no solution exists.
func Restriction(r, s uint64) Restr {
	if s%r == 1 {
		return Restr{Mod: r, Rem: 1, OK: true}
	}
	d := uint64(1)
	sr := s % r
	if sr == 0 {
		return Restr{OK: false}
	}
	cur := sr
	for cur != 1 {
		cur = (cur * sr) % r
		d++
		if d >= r {
			return Restr{OK: false}
		}
	}
	r2 := r * r
	sd := modPow(s, d, r2)
	w := ((sd - 1) / r) % r
	if w == 0 {
		return Restr{OK: false}
	}
	rhs := (s - 1) % r
	sw := (sr * w) % r
	t := (rhs * modInv(sw, r)) % r
	return Restr{Mod: d * r, Rem: 1 + d*t, OK: true}
}

type hashSet struct {
	keys []uint64
	gen  []uint32
	cur  uint32
	mask uint64
}

func (hs *hashSet) reset(expected uint64) {
	need := uint64(64)
	for need < expected*2+16 {
		need <<= 1
	}
	if uint64(len(hs.keys)) < need {
		hs.keys = make([]uint64, need)
		hs.gen = make([]uint32, need)
		hs.mask = need - 1
		hs.cur = 1
		return
	}
	hs.cur++
	if hs.cur == 0 {
		for i := range hs.gen {
			hs.gen[i] = 0
		}
		hs.cur = 1
	}
	hs.mask = uint64(len(hs.keys)) - 1
}

func (hs *hashSet) insert(k uint64) {
	idx := ((k * 11400714819323198485) >> 32) & hs.mask
	for hs.gen[idx] == hs.cur {
		if hs.keys[idx] == k {
			return
		}
		idx = (idx + 1) & hs.mask
	}
	hs.gen[idx] = hs.cur
	hs.keys[idx] = k
}

func (hs *hashSet) contains(k uint64) bool {
	idx := ((k * 11400714819323198485) >> 32) & hs.mask
	for hs.gen[idx] == hs.cur {
		if hs.keys[idx] == k {
			return true
		}
		idx = (idx + 1) & hs.mask
	}
	return false
}

type workerScratch struct {
	hs    hashSet
	stamp []uint32
	gen   uint32
}

func (ws *workerScratch) nextGen(size uint64) uint32 {
	if uint64(len(ws.stamp)) < size {
		ws.stamp = make([]uint32, size)
		ws.gen = 1
		return 1
	}
	ws.gen++
	if ws.gen == 0 {
		for i := range ws.stamp {
			ws.stamp[i] = 0
		}
		ws.gen = 1
	}
	return ws.gen
}

// pairEliminatedByZ returns true if prime z (< 2^31) proves L_n(r) ≡ L_m(s) (mod z)
// has no solution with n ≡ m (mod lenMod), gcd(n, z-1) = gcd(m, z-1) = 1,
// n ≡ fr.Rem (mod fr.Mod), and m ≡ fs.Rem (mod fs.Mod).
func pairEliminatedByZ(r, s uint64, fr, fs Restr, z uint64, lenMod uint64, maxIters uint64, ws *workerScratch) bool {
	if s%z == 0 || s%z == 1 || r%z == 0 || r%z == 1 {
		return false
	}
	zm1 := z - 1
	stepS := gcd(fs.Mod, zm1)
	stepR := gcd(fr.Mod, zm1)
	iterS := zm1 / stepS
	iterR := zm1 / stepR
	if maxIters > 0 && (iterS > maxIters || iterR > maxIters) {
		return false
	}

	gLen := gcd(lenMod, zm1)
	if iterS > iterR {
		r, s = s, r
		fr, fs = fs, fr
		stepR, stepS = stepS, stepR
		iterR, iterS = iterS, iterR
	}

	rm1 := (r + z - 1) % z
	invS := modInv((s+z-1)%z, z)
	startS := fs.Rem % stepS
	if startS == 0 {
		startS = stepS
	}
	sPowStep := modPow(s, stepS, z)
	sCur := modPow(s, startS, z)

	startR := fr.Rem % stepR
	if startR == 0 {
		startR = stepR
	}
	rPowStep := modPow(r, stepR, z)
	rCur := modPow(r, startR, z)

	tableSize := z * gLen
	if iterS <= 16384 && iterS*16 < tableSize {
		ws.hs.reset(iterS)
		count := 0
		for i := startS; i < zm1; i += stepS {
			if gcd(i, zm1) == 1 {
				val := ((sCur + z - 1) * invS) % z
				target := (1 + val*rm1) % z
				ws.hs.insert(target*gLen + (i % gLen))
				count++
			}
			sCur = (sCur * sPowStep) % z
		}
		if count == 0 {
			return true
		}
		for i := startR; i < zm1; i += stepR {
			if ws.hs.contains(rCur*gLen+(i%gLen)) && gcd(i, zm1) == 1 {
				return false
			}
			rCur = (rCur * rPowStep) % z
		}
		return true
	}

	if tableSize > uint64(32*1024*1024) {
		return false
	}
	gen := ws.nextGen(tableSize)
	count := 0
	for i := startS; i < zm1; i += stepS {
		if gcd(i, zm1) == 1 {
			val := ((sCur + z - 1) * invS) % z
			target := (1 + val*rm1) % z
			ws.stamp[target*gLen+(i%gLen)] = gen
			count++
		}
		sCur = (sCur * sPowStep) % z
	}
	if count == 0 {
		return true
	}
	for i := startR; i < zm1; i += stepR {
		if ws.stamp[rCur*gLen+(i%gLen)] == gen && gcd(i, zm1) == 1 {
			return false
		}
		rCur = (rCur * rPowStep) % z
	}
	return true
}

func pairPossible(r, s uint64, isComp []bool, lenMod uint64, maxB, fallbackB, maxZ int, ws *workerScratch) bool {
	first := Restriction(r, s)
	if !first.OK {
		return false
	}
	second := Restriction(s, r)
	if !second.OK {
		return false
	}
	caps := []uint64{100, 1000, 0}
	for _, capI := range caps {
		for _, base := range [2]uint64{r, s} {
			for b := 2; b <= maxB; b += 2 {
				z := uint64(b)*base + 1
				if int(z) >= len(isComp) || (maxZ > 0 && int(z) > maxZ) {
					break
				}
				if !isComp[z] && pairEliminatedByZ(r, s, second, first, z, lenMod, capI, ws) {
					return false
				}
			}
		}
	}
	if fallbackB > maxB {
		for _, base := range [2]uint64{r, s} {
			for b := maxB + 2; b <= fallbackB; b += 2 {
				z := uint64(b)*base + 1
				if int(z) >= len(isComp) || (maxZ > 0 && int(z) > maxZ) {
					break
				}
				if !isComp[z] && pairEliminatedByZ(r, s, second, first, z, lenMod, 0, ws) {
					return false
				}
			}
		}
	}
	return true
}

// Run executes the sieve across all unordered pairs of distinct primes r ≡ 1 (mod 2*cfg.Mod) up to cfg.MaxR.
func Run(cfg Config) (Report, error) {
	sieveLimit, _, err := cfg.Validate()
	if err != nil {
		return Report{}, err
	}
	start := time.Now()
	isComp := Sieve(sieveLimit)

	var bases []uint64
	step := 2 * cfg.Mod
	for r := 1 + step; r <= cfg.MaxR; r += step {
		if !isComp[r] {
			bases = append(bases, uint64(r))
		}
	}
	totalPairs := int64(len(bases)) * int64(len(bases)-1) / 2

	var survivors int64
	var mu sync.Mutex
	var survList [][2]uint64

	jobs := make(chan int, len(bases))
	for i := range bases {
		jobs <- i
	}
	close(jobs)

	var wg sync.WaitGroup
	for w := 0; w < cfg.Workers; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			ws := &workerScratch{}
			for i := range jobs {
				r := bases[i]
				for j := i + 1; j < len(bases); j++ {
					s := bases[j]
					if pairPossible(r, s, isComp, uint64(cfg.Mod), cfg.MaxB, cfg.FallbackB, cfg.MaxZ, ws) {
						atomic.AddInt64(&survivors, 1)
						mu.Lock()
						if len(survList) < 20 {
							survList = append(survList, [2]uint64{r, s})
						}
						mu.Unlock()
					}
				}
			}
		}()
	}
	wg.Wait()

	return Report{
		Mod:         cfg.Mod,
		MaxR:        cfg.MaxR,
		MaxB:        cfg.MaxB,
		FallbackB:   cfg.FallbackB,
		MaxZ:        cfg.MaxZ,
		SieveLimit:  sieveLimit,
		Primes:      len(bases),
		Pairs:       totalPairs,
		Survivors:   survivors,
		SamplePairs: survList,
		DurationMS:  time.Since(start).Milliseconds(),
	}, nil
}
