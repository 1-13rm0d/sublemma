package main

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"runtime/debug"
)

const (
	certManifestName = "manifest.json"
	certCNFName      = "decisive.cnf"
	certTraceName    = "decisive.lrat"
)

type certRow struct {
	Index  int    `json:"index"`
	Inputs string `json:"inputs"`
	Output int    `json:"output"`
}

type certManifest struct {
	Outcome             string    `json:"outcome"`
	Method              string    `json:"method"`
	Bound               int       `json:"bound"`
	MaxNot              *int      `json:"max_not,omitempty"`
	Inputs              int       `json:"inputs"`
	TotalRows           int       `json:"total_rows"`
	Sparse              bool      `json:"sparse"`
	PruneReapplications bool      `json:"prune_reapplications"`
	SolverCalls         int       `json:"solver_calls"`
	DecisiveRows        []certRow `json:"decisive_rows,omitempty"`
	CNFVars             int       `json:"cnf_vars,omitempty"`
	CNFClauses          int       `json:"cnf_clauses,omitempty"`
	CNFFile             string    `json:"cnf_file,omitempty"`
	CNFSHA256           string    `json:"cnf_sha256,omitempty"`
	TraceFormat         string    `json:"trace_format,omitempty"`
	TraceFile           string    `json:"trace_file,omitempty"`
	TraceSHA256         string    `json:"trace_sha256,omitempty"`
	ToolsetRevision     string    `json:"toolset_revision"`
	ToolsetDirty        bool      `json:"toolset_dirty"`
}

func (s specification) rowBits(row int) string {
	if s.inputs != nil {
		return s.inputs[row]
	}
	buf := make([]byte, s.n)
	for i := 0; i < s.n; i++ {
		if s.bit(row, i) {
			buf[i] = '1'
		} else {
			buf[i] = '0'
		}
	}
	return string(buf)
}

func toolsetRevision() (string, bool) {
	info, ok := debug.ReadBuildInfo()
	if !ok {
		return "unknown", false
	}
	rev := "unknown"
	dirty := false
	for _, s := range info.Settings {
		switch s.Key {
		case "vcs.revision":
			if s.Value != "" {
				rev = s.Value
			}
		case "vcs.modified":
			dirty = s.Value == "true"
		}
	}
	return rev, dirty
}

func checkCertDir(dir string) error {
	if dir == "" {
		return fmt.Errorf("cert-dir must not be empty")
	}
	clean := filepath.Clean(dir)
	info, err := os.Lstat(clean)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return nil
		}
		return err
	}
	if info.Mode()&os.ModeSymlink != 0 {
		return fmt.Errorf("cert-dir %q must not be a symlink", dir)
	}
	if !info.IsDir() {
		return fmt.Errorf("cert-dir %q is not a directory", dir)
	}
	for _, name := range []string{certManifestName, certCNFName, certTraceName} {
		path := filepath.Join(clean, name)
		if _, err := os.Lstat(path); err == nil {
			return fmt.Errorf("cert-dir %q already contains %s", dir, name)
		} else if !errors.Is(err, os.ErrNotExist) {
			return err
		}
	}
	return nil
}

func copyAtomicWithSHA256(srcPath, dstPath string) (string, error) {
	src, err := os.Open(srcPath)
	if err != nil {
		return "", err
	}
	defer src.Close()
	tmp, err := os.CreateTemp(filepath.Dir(dstPath), "."+filepath.Base(dstPath)+".tmp-*")
	if err != nil {
		return "", err
	}
	tmpName := tmp.Name()
	h := sha256.New()
	_, copyErr := io.Copy(io.MultiWriter(tmp, h), src)
	closeErr := tmp.Close()
	if err := errors.Join(copyErr, closeErr); err != nil {
		os.Remove(tmpName)
		return "", err
	}
	if err := os.Chmod(tmpName, 0o644); err != nil {
		os.Remove(tmpName)
		return "", err
	}
	if err := os.Rename(tmpName, dstPath); err != nil {
		os.Remove(tmpName)
		return "", err
	}
	return hex.EncodeToString(h.Sum(nil)), nil
}

func writeBytesAtomic(dstPath string, data []byte) error {
	tmp, err := os.CreateTemp(filepath.Dir(dstPath), "."+filepath.Base(dstPath)+".tmp-*")
	if err != nil {
		return err
	}
	tmpName := tmp.Name()
	_, werr := tmp.Write(data)
	cerr := tmp.Close()
	if err := errors.Join(werr, cerr); err != nil {
		os.Remove(tmpName)
		return err
	}
	if err := os.Chmod(tmpName, 0o644); err != nil {
		os.Remove(tmpName)
		return err
	}
	if err := os.Rename(tmpName, dstPath); err != nil {
		os.Remove(tmpName)
		return err
	}
	return nil
}

func writeCertificate(dir string, spec specification, k int, opts searchOptions, res result, capture *proofCapture) error {
	if err := checkCertDir(dir); err != nil {
		return err
	}
	if res.method == "cegar" && (capture == nil || capture.cnfPath == "" || capture.tracePath == "") {
		return fmt.Errorf("missing captured CNF or LRAT trace for CEGAR UNSAT")
	}
	dir = filepath.Clean(dir)
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return err
	}
	rev, dirty := toolsetRevision()
	m := certManifest{
		Method:              res.method,
		Bound:               k,
		Inputs:              spec.n,
		TotalRows:           len(spec.labels),
		Sparse:              spec.inputs != nil,
		PruneReapplications: opts.pruneReapplications,
		SolverCalls:         res.calls,
		ToolsetRevision:     rev,
		ToolsetDirty:        dirty,
	}
	if opts.hasMaxNot {
		capVal := opts.maxNot
		m.MaxNot = &capVal
	}
	var written []string
	cleanup := func() {
		for _, p := range written {
			os.Remove(p)
		}
	}
	if res.method == "cegar" {
		cnfDst := filepath.Join(dir, certCNFName)
		cnfHash, err := copyAtomicWithSHA256(capture.cnfPath, cnfDst)
		if err != nil {
			return err
		}
		written = append(written, cnfDst)
		traceDst := filepath.Join(dir, certTraceName)
		traceHash, err := copyAtomicWithSHA256(capture.tracePath, traceDst)
		if err != nil {
			cleanup()
			return err
		}
		written = append(written, traceDst)
		rows := make([]certRow, 0, len(res.rowOrder))
		for _, idx := range res.rowOrder {
			outBit := 0
			if spec.labels[idx] {
				outBit = 1
			}
			rows = append(rows, certRow{
				Index:  idx,
				Inputs: spec.rowBits(idx),
				Output: outBit,
			})
		}
		m.Outcome = "unsat_cegar"
		m.DecisiveRows = rows
		m.CNFVars = res.vars
		m.CNFClauses = res.clauses
		m.CNFFile = certCNFName
		m.CNFSHA256 = cnfHash
		m.TraceFormat = "lrat"
		m.TraceFile = certTraceName
		m.TraceSHA256 = traceHash
	} else {
		m.Outcome = "unsat_pre_solver"
	}
	data, err := json.MarshalIndent(m, "", "  ")
	if err != nil {
		cleanup()
		return err
	}
	data = append(data, '\n')
	if err := writeBytesAtomic(filepath.Join(dir, certManifestName), data); err != nil {
		cleanup()
		return err
	}
	return nil
}
