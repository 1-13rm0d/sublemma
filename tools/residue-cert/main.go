package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"math"
	"os"
	"path/filepath"
	"syscall"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
)

type report struct {
	Order       *orderResult       `json:"order,omitempty"`
	Mode        string             `json:"mode"`
	Status      string             `json:"status"`
	Covering    *coveringResult    `json:"covering,omitempty"`
	Obstruction *obstructionResult `json:"obstruction,omitempty"`
	Search      *searchSummary     `json:"search,omitempty"`
	PowerLift   *powerResult       `json:"power_lift,omitempty"`
}

func main() {
	os.Exit(run(os.Args[1:], os.Stdin, os.Stdout, os.Stderr))
}

func run(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	flags := flag.NewFlagSet("residue-cert", flag.ContinueOnError)
	flags.SetOutput(stderr)
	input := flags.String("spec", "", "JSON spec file or - for standard input")
	format := flags.String("format", "json", "stdout format (json, markdown or lean)")
	emit := flags.String("emit", "", "write the Lean certificate to this file")
	force := flags.Bool("force", false, "replace an existing regular, singly linked output file")
	maxBytes := flags.Int64("max-bytes", 4194304, "maximum bytes read from the spec")
	if err := flags.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}
	if *input == "" || flags.NArg() != 0 || (*force && *emit == "") ||
		(*format != "json" && *format != "markdown" && *format != "lean") ||
		*maxBytes <= 0 || *maxBytes >= int64(math.MaxInt) {
		fmt.Fprintln(stderr, "residue-cert: invalid arguments (see -help)")
		return 2
	}

	err := execute(*input, *format, *emit, *force, *maxBytes, stdin, stdout)
	if err == nil {
		return 0
	}
	fmt.Fprintf(stderr, "residue-cert: %v\n", err)
	var schema inputError
	if errors.As(err, &schema) {
		return 2
	}
	return 1
}

func execute(input, format, emit string, force bool, maxBytes int64, stdin io.Reader, stdout io.Writer) error {
	var info os.FileInfo
	var err error
	inputPath := ""
	if input != "-" {
		inputPath, err = filepath.Abs(input)
		if err != nil {
			return err
		}
		// f.Stat describes the actual inode read, including when -spec uses
		// a directory alias. Never block opening a FIFO supplied as -spec.
		f, err := os.OpenFile(input, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
		if err != nil {
			return err
		}
		defer f.Close()
		info, err = f.Stat()
		if err != nil {
			return err
		}
		if !info.Mode().IsRegular() {
			return fmt.Errorf("spec must be a regular file")
		}
		stdin = f
	} else if f, ok := stdin.(*os.File); ok {
		info, err = f.Stat()
		if err != nil {
			return err
		}
	}
	raw, err := io.ReadAll(io.LimitReader(stdin, maxBytes+1))
	if err != nil {
		return err
	}
	if int64(len(raw)) > maxBytes {
		return budget("spec exceeds -max-bytes")
	}
	spec, err := parseSpec(raw)
	if err != nil {
		return err
	}

	var result report
	switch s := spec.(type) {
	case *coveringSpec:
		result, err = checkCovering(s)
	case *obstructionSpec:
		result, err = checkObstruction(s)
	case *searchObstructionSpec:
		result, err = searchObstruction(s)
	case *powerSpec:
		result, err = checkPower(s)
	case *orderSpec:
		result, err = checkOrder(s)
	}
	if err != nil {
		return err
	}
	var lean string
	if emit != "" || format == "lean" {
		lean, err = renderLean(result)
		if err != nil {
			return err
		}
	}
	if emit != "" {
		opts := safefile.PublishOptions{
			Force:      force,
			Mode:       0o600,
			TempPrefix: ".residue-cert-",
		}
		if inputPath != "" {
			opts.NoAliasPaths = []string{inputPath}
		}
		if info != nil {
			opts.NoAliasInfos = []os.FileInfo{info}
		}
		if err := safefile.PublishAtomic(emit, []byte(lean), opts); err != nil {
			return err
		}
	}
	switch format {
	case "lean":
		_, err = io.WriteString(stdout, lean)
		return err
	case "markdown":
		data, err := json.MarshalIndent(result, "", "  ")
		if err != nil {
			return err
		}
		const fence = "```"
		_, err = fmt.Fprintf(stdout, "# Residue certificate\n\n**%s** · %s\n\n"+fence+"json\n%s\n"+fence+"\n", result.Status, result.Mode, data)
		return err
	default:
		encoder := json.NewEncoder(stdout)
		encoder.SetIndent("", "  ")
		return encoder.Encode(result)
	}
}
