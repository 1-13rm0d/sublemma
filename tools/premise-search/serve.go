package main

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/netip"
	"os"
	"os/signal"
	"path/filepath"
	"strconv"
	"strings"
	"syscall"
	"time"
)

type socketListener struct {
	*net.UnixListener
	path    string
	created os.FileInfo
}

func (ln *socketListener) Close() error {
	if err := ln.UnixListener.Close(); err != nil {
		return err
	}
	current, err := os.Lstat(ln.path)
	if errors.Is(err, os.ErrNotExist) {
		return nil
	}
	if err != nil {
		return err
	}
	if current.Mode()&os.ModeSocket != 0 && os.SameFile(ln.created, current) {
		return os.Remove(ln.path)
	}
	return nil
}

func validateServeAddr(addr string) error {
	if path, unix := strings.CutPrefix(addr, "unix:"); unix {
		if path == "" || strings.HasPrefix(path, "@") || strings.ContainsRune(path, 0) || filepath.Clean(path) != path {
			return errors.New("expected a clean Unix socket path")
		}
		return nil
	}
	host, port, err := net.SplitHostPort(addr)
	if err != nil {
		return err
	}
	if _, err := strconv.ParseUint(port, 10, 16); err != nil {
		return fmt.Errorf("invalid port %q", port)
	}
	if host != "localhost" {
		ip, err := netip.ParseAddr(host)
		if err != nil || !ip.IsLoopback() {
			return errors.New("--serve requires a loopback address")
		}
	}
	return nil
}

func listenLocal(addr string) (net.Listener, error) {
	if err := validateServeAddr(addr); err != nil {
		return nil, err
	}
	if path, unix := strings.CutPrefix(addr, "unix:"); unix {
		// Inspect each ancestor before descending. Bind itself fails if the leaf exists.
		var dirs []string
		for dir := filepath.Dir(path); ; dir = filepath.Dir(dir) {
			dirs = append(dirs, dir)
			if dir == filepath.Dir(dir) {
				break
			}
		}
		for i := len(dirs) - 1; i >= 0; i-- {
			info, err := os.Lstat(dirs[i])
			if err != nil {
				return nil, err
			}
			if !info.IsDir() {
				return nil, fmt.Errorf("invalid socket directory %q", dirs[i])
			}
		}
		if _, err := os.Lstat(path); err == nil {
			return nil, os.ErrExist
		} else if !errors.Is(err, os.ErrNotExist) {
			return nil, err
		}
		ln, err := net.ListenUnix("unix", &net.UnixAddr{Name: path, Net: "unix"})
		if err != nil {
			return nil, err
		}
		// The default unlink-on-close also removes unrelated replacement files.
		ln.SetUnlinkOnClose(false)
		created, err := os.Lstat(path)
		if err != nil || created.Mode()&os.ModeSocket == 0 {
			ln.Close()
			return nil, errors.New("socket path changed during bind")
		}
		return &socketListener{ln, path, created}, nil
	}
	ln, err := net.Listen("tcp", addr)
	if err != nil {
		return nil, err
	}
	if bound, ok := ln.Addr().(*net.TCPAddr); !ok || !bound.IP.IsLoopback() {
		ln.Close()
		return nil, errors.New("listener is not loopback")
	}
	return ln, nil
}

func serveIndex(addr string, idx *Index, defaults SearchQuery, stderr io.Writer) error {
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer stop()
	ln, err := listenLocal(addr)
	if err != nil {
		return err
	}
	fmt.Fprintf(stderr, "listening=%s index_version=%d docs=%d scan_mode=%s\n", ln.Addr(), idx.FormatVersion, len(idx.Docs), defaults.ScanMode)
	return runServer(ctx, ln, idx, defaults)
}

func runServer(ctx context.Context, ln net.Listener, idx *Index, defaults SearchQuery) error {
	defer ln.Close()
	srv := &http.Server{
		Handler:           searchHandler{idx, defaults},
		ReadHeaderTimeout: 5 * time.Second,
		ReadTimeout:       10 * time.Second,
		WriteTimeout:      30 * time.Second,
		IdleTimeout:       60 * time.Second,
		MaxHeaderBytes:    16 << 10,
	}
	done := make(chan error, 1)
	go func() { done <- srv.Serve(ln) }()
	select {
	case err := <-done:
		return err
	case <-ctx.Done():
		shutdown, cancel := context.WithTimeout(context.Background(), 5*time.Second)
		defer cancel()
		if err := srv.Shutdown(shutdown); err != nil {
			srv.Close()
			return err
		}
		if err := <-done; !errors.Is(err, http.ErrServerClosed) {
			return err
		}
		return nil
	}
}

type searchHandler struct {
	idx      *Index
	defaults SearchQuery
}

func (h searchHandler) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	w.Header().Set("Content-Type", "application/json")
	enc := json.NewEncoder(w)
	fail := func(status int, msg string) {
		w.WriteHeader(status)
		enc.Encode(map[string]string{"error": msg})
	}
	var method string
	switch r.URL.Path {
	case "/healthz":
		method = http.MethodGet
	case "/query":
		method = http.MethodPost
	default:
		fail(404, "not found")
		return
	}
	if r.Method != method {
		w.Header().Set("Allow", method)
		fail(405, "method not allowed")
		return
	}
	if method == http.MethodGet {
		enc.Encode(map[string]any{"ok": true, "index_version": h.idx.FormatVersion, "docs": len(h.idx.Docs), "scan_mode": h.defaults.ScanMode})
		return
	}
	body, err := io.ReadAll(http.MaxBytesReader(w, r.Body, 1<<20))
	if err != nil {
		var tooLarge *http.MaxBytesError
		if errors.As(err, &tooLarge) {
			fail(413, "request exceeds 1 MiB")
		} else {
			fail(400, "cannot read request")
		}
		return
	}
	resp, err := h.query(body)
	if err != nil {
		fail(400, err.Error())
		return
	}
	enc.Encode(resp)
}

type serveQuery struct {
	ID                string   `json:"id"`
	Query             string   `json:"query"`
	Toolchain         string   `json:"toolchain"`
	TopK              *int     `json:"top_k"`
	TokenBudget       *int     `json:"token_budget"`
	ScanMode          string   `json:"scan_mode"`
	ExcludeProblemIDs []string `json:"exclude_problem_ids"`
	ExcludeSHA256s    []string `json:"exclude_sha256s"`
}

func (h searchHandler) query(body []byte) (queryResponse, error) {
	q := h.defaults
	in := serveQuery{Toolchain: q.Toolchain, ScanMode: q.ScanMode}
	if err := decodeQueryObject(body, &in); err != nil {
		return queryResponse{}, err
	}
	if strings.TrimSpace(in.Query) == "" {
		return queryResponse{}, errors.New("query is required")
	}
	if in.ScanMode != "bmw" && in.ScanMode != "linear" {
		return queryResponse{}, errors.New("expected scan_mode bmw or linear")
	}
	tc, err := normalizeToolchain(in.Toolchain)
	if err != nil {
		return queryResponse{}, err
	}
	q.ID, q.Query, q.Toolchain, q.ScanMode = in.ID, in.Query, tc, in.ScanMode
	if in.TopK != nil {
		if *in.TopK <= 0 {
			return queryResponse{}, errors.New("top_k must be positive")
		}
		q.TopK = *in.TopK
	}
	if in.TokenBudget != nil {
		q.TokenBudget = *in.TokenBudget
	}
	q.ExcludeProblemIDs = mergeSets(q.ExcludeProblemIDs, in.ExcludeProblemIDs)
	q.ExcludeSHA256s = mergeSets(q.ExcludeSHA256s, in.ExcludeSHA256s)
	start := time.Now()
	hits, err := h.idx.Search(q)
	if err != nil {
		return queryResponse{}, err
	}
	return queryResponse{ID: q.ID, Query: q.Query, Toolchain: tc, ElapsedMS: float64(time.Since(start).Microseconds()) / 1000, ResultCnt: len(hits), Results: hits}, nil
}
