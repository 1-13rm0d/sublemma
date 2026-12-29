package main

import (
	"encoding/json"
	"fmt"
	"io"
	"strings"
)

func inline(s string) string {
	return "`" + strings.NewReplacer("`", "ˋ", "|", "\\|", "\n", " ", "\r", " ").Replace(s) + "`"
}
func render(out io.Writer, format string, r Report) error {
	if format == "json" {
		enc := json.NewEncoder(out)
		enc.SetIndent("", "  ")
		return enc.Encode(r)
	}
	var b strings.Builder
	fmt.Fprintf(&b, "# Consolidation Shortlist\n\n%d entries read · %d eligible · %d excluded · minimum similarity %g · top %d per section\n", r.Total, r.Eligible, r.Excluded, r.Threshold, r.Top)
	fmt.Fprintf(&b, "\nMDL (lines) · header %d · per call %d · minimum gain %d\n", r.CHdr, r.CCall, r.MinGain)
	fmt.Fprintf(&b, "\nRejected clusters · %d losses · %d ties · %d positive gains below threshold · %d lines of bloat prevented\n", r.RejectedBloatClusters, r.RejectedTieClusters, r.RejectedBelowThresholdClusters, r.PreventedBloatLines)
	section := func(title string, cs []Cluster) {
		fmt.Fprintf(&b, "\n## %s\n\n", title)
		if len(cs) == 0 {
			b.WriteString("No matches.\n")
			return
		}
		b.WriteString("| Rank | Pattern | MDL | Roots | Est. lines saved | Destination |\n|---:|---|---:|---:|---:|---|\n")
		for _, c := range cs {
			fmt.Fprintf(&b, "| %d | %s | %d | %d | %d | %s |\n", c.Rank, inline(c.Pattern), c.Score, c.Reuse, c.Saved, c.Dest)
		}
		for _, c := range cs {
			fmt.Fprintf(&b, "\n### %d. %s\n\nMDL %d · %d roots · estimated %d lines saved · mean similarity %.3f\n\n**%s** — %s\n\nToolchains", c.Rank, inline(c.Pattern), c.Score, c.Reuse, c.Saved, c.Average, c.Dest, c.Why)
			if len(c.Chains) == 0 {
				b.WriteString(" unknown")
			}
			for _, v := range c.Chains {
				fmt.Fprintf(&b, " %s", inline(v))
			}
			if c.Mismatch {
				b.WriteString(" **Port check required**")
			}
			b.WriteString("\n\n")
			for _, m := range c.Members {
				fmt.Fprintf(&b, "- %s — %s\n", inline(m.DeclName), inline(fmt.Sprintf("%s:%d-%d", m.SourcePath, m.StartLine, m.EndLine)))
			}
		}
	}
	section("Top-N New Extraction Candidates", r.New)
	section("Already in `lemmas/` (Standalone Inlining Matches)", r.Existing)
	_, err := io.WriteString(out, b.String())
	return err
}
