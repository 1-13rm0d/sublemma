package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"net"
	"net/http"
	"net/url"
	"os"
	"strconv"
	"strings"
	"time"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

func endpoint(raw string) error {
	u, err := url.Parse(raw)
	if err != nil || u.Hostname() == "" || u.User != nil || u.RawQuery != "" || u.Fragment != "" || u.ForceQuery {
		return errors.New("invalid endpoint")
	}
	if u.Scheme == "https" || u.Scheme == "http" && (u.Hostname() == "localhost" || net.ParseIP(u.Hostname()).IsLoopback()) {
		return nil
	}
	return errors.New("require HTTPS or loopback HTTP")
}

type runner struct {
	client                   http.Client
	chat, lean, model, token string
	gpu, cpu                 float64
	maxTokens                int
}

func (r *runner) post(path, token string, payload, response any) error {
	b, err := json.Marshal(payload)
	if err != nil {
		return err
	}
	req, err := http.NewRequest("POST", path, bytes.NewReader(b))
	if err != nil {
		return errors.New("bad request URL")
	}
	req.Header.Set("Content-Type", "application/json")
	if token != "" {
		req.Header.Set("Authorization", "Bearer "+token)
	}
	res, err := r.client.Do(req)
	if err != nil {
		return errors.New("HTTP request failed")
	}
	defer res.Body.Close()
	v, isVerdict := response.(*verdict)
	rejected := res.StatusCode == http.StatusUnprocessableEntity && path == r.lean+"/certify" && isVerdict
	if res.StatusCode != http.StatusOK && !rejected {
		return fmt.Errorf("HTTP %d", res.StatusCode)
	}
	if err := strictjson.DecodeReader(res.Body, response, strictjson.Options{MaxBytes: 4 << 20, RejectNullArrayElements: true}); err != nil {
		return err
	}
	if rejected && (v.OK == nil || *v.OK || v.Axioms == nil) {
		return errors.New("invalid /certify rejection")
	}
	return nil
}

type completion struct {
	Choices []struct{ Message *struct{ Content *string } }
	Usage   struct {
		Prompt     int64 `json:"prompt_tokens"`
		Completion int64 `json:"completion_tokens"`
	}
}

type verdict struct {
	Error       string `json:"error"`
	Stderr      string `json:"stderr"`
	Diagnostics []any  `json:"diagnostics"`

	OK        *bool    `json:"ok"`
	Axioms    []string `json:"axioms"`
	Clean     *bool    `json:"forbidden_constants_ok"`
	Constants []string `json:"constants_used"`
}

func missingDiagnostic(value any) bool {
	switch d := value.(type) {
	case string:
		return isMissingOleanMessage(d)
	case map[string]any:
		for _, item := range d {
			if missingDiagnostic(item) {
				return true
			}
		}
	case []any:
		for _, item := range d {
			if missingDiagnostic(item) {
				return true
			}
		}
	}
	return false
}

func (v verdict) missingOlean() bool {
	if isMissingOleanMessage(v.Error) || isMissingOleanMessage(v.Stderr) {
		return true
	}
	return missingDiagnostic(v.Diagnostics)
}

func (v verdict) hasEvidence() bool {
	return v.Clean != nil || v.Constants != nil
}

func (v verdict) clean(forbidden []string) bool {
	if v.Clean != nil && !*v.Clean {
		return false
	}
	for _, f := range forbidden {
		for _, c := range v.Constants {
			if c == f || strings.HasPrefix(c, f+".") {
				return false
			}
		}
	}
	return len(forbidden) == 0 || v.hasEvidence()
}

func (r *runner) try(t task, shot int, temp float64) (attempt, error) {
	start := time.Now()
	a := attempt{
		ID: t.ID, Shot: shot, Tier: "tier1", Toolchain: first(t.Toolchain, "unspecified"), Model: r.model,
		Axioms: []string{}, Clean: len(t.Forbidden) == 0, Time: start.UTC().Format(time.RFC3339Nano),
	}
	header, by := splitHeader(t.Statement)
	header += " :="
	if by {
		header += " by"
	}
	payload := map[string]any{
		"model":       r.model,
		"messages":    []map[string]string{{"role": "user", "content": "Return only the Lean proof body after this header, without fences:\n" + header}},
		"temperature": temp, "max_tokens": r.maxTokens,
	}
	var c completion
	err := r.post(r.chat, r.token, payload, &c)
	a.GPU = r.gpu * time.Since(start).Hours()
	if err != nil {
		return a, fmt.Errorf("completion: %w", err)
	}
	if len(c.Choices) != 1 {
		return a, errors.New("expected one choice")
	}
	a.Prompt = c.Usage.Prompt
	a.Completion = c.Usage.Completion
	message := c.Choices[0].Message
	if message == nil || message.Content == nil {
		return a, errors.New("completion: missing message content")
	}
	body := strings.TrimSpace(*message.Content)
	a.Apply = body != ""
	if !a.Apply {
		a.Error = "empty_completion"
	} else {
		a.Hash = digest(body)
	}
	if a.Apply && r.lean != "" {
		code := header + " " + body
		if by {
			code = header + "\n  " + strings.ReplaceAll(body, "\n", "\n  ")
		}
		req := map[string]any{"lean_code": code, "target_decl": t.Decl}
		if len(t.Forbidden) > 0 {
			req["forbidden_constants"] = t.Forbidden
		}
		if a.Toolchain != "unspecified" {
			req["toolchain"] = a.Toolchain
		}
		for _, phase := range []string{"/check", "/certify"} {
			var v verdict
			before := time.Now()
			err := r.post(r.lean+phase, "", req, &v)
			energy := r.cpu * time.Since(before).Hours()
			if err != nil {
				return a, fmt.Errorf("%s: %w", phase, err)
			}
			if v.OK == nil || phase == "/certify" && v.Axioms == nil {
				return a, fmt.Errorf("invalid %s verdict", phase)
			}
			if v.Axioms != nil {
				a.Axioms = v.Axioms
			}
			// Either phase may supply evidence. A negative check stops here,
			// while an omitted check leaves certification to establish cleanliness.
			if v.hasEvidence() {
				a.Clean = v.clean(t.Forbidden)
			}
			if phase == "/check" {
				a.CPU = energy
				a.Check = *v.OK
				if !a.Check || (v.hasEvidence() && !a.Clean) || !a.standard() {
					a.Error = "check"
				}
			} else {
				a.CertEnergy = energy
				a.Cert = *v.OK && a.Clean && a.standard()
				if !a.Cert {
					a.Error = "certify"
				}
			}
			if a.Error != "" {
				if !*v.OK && v.missingOlean() {
					// An unavailable environment invalidates even a prior successful check.
					a.Check = false
					a.Error = missingOlean
				}
				break
			}
		}
	}
	a.Wall = time.Since(start).Milliseconds()
	return a, a.validate()
}

func run(f *flag.FlagSet, args []string) error {
	var r runner
	path := f.String("manifest", "", "sealed JSON")
	canary := f.Bool("canary-only", false, "only canary tasks")
	f.StringVar(&r.chat, "endpoint", "", "OpenAI base URL")
	f.StringVar(&r.model, "model", "", "model name")
	key := f.String("api-key-env", "", "bearer token variable")
	f.StringVar(&r.lean, "lean-url", "", "Lean worker base URL")
	out := f.String("out-attempts", "", "new attempts JSONL")
	shots := f.Int("shots", 4, "shots per task")
	schedule := f.String("temp-schedule", "0.0,0.6,0.85,1.0", "temperatures")
	f.Float64Var(&r.gpu, "gpu-watts", 72, "estimated decode power")
	f.Float64Var(&r.cpu, "cpu-watts", 35, "estimated worker power")
	f.IntVar(&r.maxTokens, "max-tokens", 512, "output token limit")
	f.DurationVar(&r.client.Timeout, "timeout", time.Minute, "per-request timeout")
	dry := f.Bool("dry-run", false, "validate and print plan only")
	if err := parse(f, args); err != nil {
		return err
	}
	if *shots < 1 || *shots > 10000 || r.maxTokens < 1 || !valid(r.cpu) || !valid(r.gpu) || r.client.Timeout <= 0 {
		return errors.New("invalid run limits")
	}
	var temps []float64
	for _, s := range strings.Split(*schedule, ",") {
		v, err := strconv.ParseFloat(strings.TrimSpace(s), 64)
		if err != nil || !valid(v) || v > 2 {
			return errors.New("invalid temperature")
		}
		temps = append(temps, v)
	}
	if r.chat != "" || !*dry {
		if err := endpoint(r.chat); err != nil {
			return err
		}
	}
	if r.lean != "" {
		if err := endpoint(r.lean); err != nil {
			return err
		}
	}
	r.lean = strings.TrimRight(r.lean, "/")
	r.chat = strings.TrimRight(r.chat, "/")
	if !strings.HasSuffix(r.chat, "/v1/chat/completions") {
		r.chat = strings.TrimSuffix(r.chat, "/v1") + "/v1/chat/completions"
	}
	r.client.CheckRedirect = func(*http.Request, []*http.Request) error { return http.ErrUseLastResponse }
	m, err := loadManifest(*path)
	if err != nil {
		return err
	}
	ids := map[string]bool{}
	for _, id := range m.Canary {
		ids[id] = true
	}
	var tasks []task
	for _, t := range m.Tasks {
		if *canary && !ids[t.ID] {
			continue
		}
		if r.lean != "" && t.Decl == "" {
			return fmt.Errorf("missing declaration for %q", t.ID)
		}
		tasks = append(tasks, t)
	}
	if *dry {
		return emit(map[string]int{"tasks": len(tasks), "shots": *shots})
	}
	if *key != "" {
		r.token = os.Getenv(*key)
		if r.token == "" {
			return errors.New("missing API key")
		}
	}
	if first(r.model) == "" || *out == "" {
		return errors.New("require model and out-attempts")
	}
	if err := safefile.RejectAlias(*path, *out); err != nil {
		return err
	}
	file, err := os.OpenFile(*out, os.O_CREATE|os.O_EXCL|os.O_APPEND|os.O_WRONLY, 0600)
	if err != nil {
		return err
	}
	defer file.Close()
	enc := json.NewEncoder(file)
	var rows []attempt
	for _, t := range tasks {
		for i := 0; i < *shots; i++ {
			a, err := r.try(t, i+1, temps[min(i, len(temps)-1)])
			if err != nil {
				return fmt.Errorf("%q shot %d: %w", t.ID, i+1, err)
			}
			if err := enc.Encode(a); err != nil {
				return err
			}
			rows = append(rows, a)
		}
	}
	if err := file.Sync(); err != nil {
		return err
	}
	rep, err := summarize(rows, tasks)
	if err != nil {
		return err
	}
	return emit(rep)
}
