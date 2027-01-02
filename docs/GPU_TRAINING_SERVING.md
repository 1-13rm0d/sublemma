# L4 training and continuous batching

Use **Standard (on-demand) GPU VMs only**. Never use Spot or preemptible
instances. Reserve the GPU only after the CPU checks pass. Delete it promptly
after exporting the results, including on failed runs.

**GPU image prebake and bootstrap:** Both prebake paths (SSH and `--no-ssh`)
and `--bootstrap` stop, disable, and mask Ubuntu's `apt-daily` and
`apt-daily-upgrade` timers and `unattended-upgrades.service`, and stop and
mask the associated `apt-daily` and `apt-daily-upgrade` services. Each unit is
handled independently before `apt-get update`, so a missing unit does not
prevent the others from being processed. All three paths also disable periodic
APT updates and unattended upgrades when the APT configuration directory is
writable and `20auto-upgrades` is neither a symlink nor a directory. This
reduces the risk of mid-run NVIDIA userspace driver upgrades causing NVML
driver/library version mismatches and `CUDA unknown error` in subsequently
spawned `vllm` processes. Apply security and driver updates between runs,
then reboot or rebuild the image before starting another GPU workload.

## Why continuous batching

The comparison recorded in #138 used a mutex around `transformers.generate()`
(~12 tok/s) as the baseline. vLLM can batch pending requests while other
sequences decode. The historical baseline used **workers=8**.

| Metric | Mutex | vLLM | Change |
| --- | ---: | ---: | ---: |
| Time per task | 74.7s/task | 6.9s/task | 10.8x faster |
| Slice B wall time | 905.7s | 184.8s | 4.9x faster |
| Estimated energy | 71.40 Wh | 27.25 Wh | -61.8% |

These are historical results. The evaluator estimates Wh from elapsed times
and configured watts. Concurrent task times overlap, so compare slice wall
time separately.

## Exp 2 serving results (#158)

The benchmark used `lora-v3-rloo-1.5b/merged-bf16` on a Standard L4 with
vLLM 0.36.0 and 200 goals × K=4 in interleaved blocks. Each row adds to
the previous configuration. APC means automatic prefix caching.

| Arm | Change | Applies/Wh | vs. Arm 0 | Wh | tok/s | Wall time | apply@1 | Observation |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 0 | BF16, w=8, no APC | 66.85 | 1× | 9.963 | 477.5 | 499.29 s | 81.5% | Baseline |
| 1 | +APC, w=32 | 215.54 | 3.22× | — | — | — | — | 75.7% APC hit |
| 2 | +FP8 | 279.87 | 4.19× | — | — | — | — | — |
| 3 | +`ngram(5)` | **472.17** | **7.06×** | 1.398 | 3,397.8 | 70.88 s | 82.5% | 61.3% n-gram acceptance, -86.0% Wh |
| 4 | `nvidia-smi -lgc` at 60/70/80% | — | — | — | — | — | — | After matching cache warmth, +3.6–5.2% over Arm 3 at 60% |

Arm 4 was a **NO-GO** against the +15% threshold. The 72 W TDP limit
already throttled this L4 to 1320–1389 MHz. Use Arm 3 without a clock lock.

- **Cache-warmth parity.** For APC/KV cache A/B tests, restart the server
  or flush the KV cache per arm, or run the same explicit warmup pass.
  Require the analyzer to assert matched `prefix_cache_hit_pct` across
  cache-enabled arms. The `arm4_70` hit rate of 96.9% versus 75.7% produced
  a false GO.
- **Active-load clock verification.** Verify `nvidia-smi -lgc` enforcement
  with NVML `max_sm_clock_mhz` and `mean_sm_clock_mhz` under active load.
  An idle L4 stays at 210 MHz (P8) until CUDA kernels run.

## Wave 8 verified Phase 6 default

Use **Qwen3-8B-FP8 on 1× L4** with unconstrained FP8 decoding, 16-token
automatic prefix caching (APC), plain `ngram(5)` and `B=32`. Pair it with
the #169 pre-decode Gittins-Index + Subgoal-EVSI scheduler in
[`scripts/gpu/gittins_scheduler.py`](../scripts/gpu/gittins_scheduler.py).
`run_gittins_waves` uses `escalation-sched d2` batch `priors` to skip
abstentions, ranks by solve probability per estimated Wh and consults
`proof-bench stop` from the second wave onward. The evaluator returns
newly certified task IDs and incremental Wh for each zero-based wave.
The current CLI selects a stop budget within the supplied curve, so the
`gittins_stop_b <= current_wave_b` rule stops at the second wave if goals
remain. Omit `shadow_yield` for the default threshold. The CLI requires a
positive value when supplied.

W2-T4a measured **1.3451 vs 0.7472 Certified Proofs/Wh (+80.01%)** against
cost-blind PUCT (`K=4`). Total energy fell **44.4%** to 1.4869 Wh from
2.6766 Wh at 92.43% APC. Both arms certified 2/64 with zero proofs lost.
The frozen, length-stratified `warm_lsp` cohort used 32 repair and 32
coldstart goals distributed round-robin across families, `max_tokens=512`
and `enable_thinking=False`. The one-per-family elaboration smoke passed
100% with zero `Unknown identifier` or stripped-definition rows.

**NO-GO gates** remain in effect for the tested configurations.

- Qwen3-30B-A3B-FP8 lost 80.19% and XGrammar lost 100% of Certified Proofs/Wh.
  vLLM 0.36.0 + llguidance 1.7.6 with `structured_outputs.grammar` and
  `ngram(5)` rejected drafted EOS token `[151645]` with HTTP 500. Keep
  post-generation lexical checks and Lean `/check` preflight. T3b/c recorded
  a Turn-2 APC gain of 10.03 pp (79.94% to 89.97%) with an immutable root
  and diagnostic-only append. The formatter uses 64 UTF-8 bytes as a proxy
  for 16 tokens. Actual token boundaries depend on the tokenizer.
- The Re-Pair trie reduced tokens/GPU-Wh by 67.21% standalone and 1.17%
  hybrid. The `-lgc` clamp with minimum-clock idle parking reduced Certified
  Proofs/Wh by 3.91%.

For a remote vLLM daemon or NVML sampler, use the launch pattern
`ssh -n -T "$host" 'nohup command args </dev/null >/dev/null 2>&1 &'`.
Replace `command args` with the foreground command. Closing all three
streams lets SSH return immediately. Stop a managed server with
`scripts/gpu/serve_vllm.sh stop --pid-file "$pid_file"`. On a dedicated
host only, `ssh -n -T "$host" "pkill -f '[v]llm'"` avoids matching the
remote shell's own command line.

## Before provisioning

From the repository root on the operator machine, run this dependency-free
CPU check with Python 3.10 or newer.

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -I scripts/gpu/train_lora.py --synthetic-resume-smoke
```

Require `exact_weight_parity` and `bpe_boundary_parity` both true. The
synthetic run reloads step 2 and compares weights and losses through step 4
against an uninterrupted run. Use a fresh `--output-dir` to retain smoke
checkpoints. Keep them separate from real training.

**SFT invariant.** Render the chat template, check its text prefix, tokenize
the prompt and completion separately, then concatenate IDs. Qwen2.5's
`<|im_start|>assistant\n` followed by `"  have ..."` can merge across the
BPE boundary. The mock forces that prefix mismatch on concatenated text.
The production encoder must mask the prompt with `-100` and supervise the
entire retained completion, including its initial whitespace.

**RLOO pool checks.** Before provisioning a GPU VM, preserve the source
`open` and `namespace` lines in each Lean header and compile 20 sampled
rows through `/check`. Require all 20 to pass. Missing context in the
`cold_mathlib` pool caused 74.5% `unknown_identifier` failures in #141.

At pool build time, tokenize each rendered prompt with the serving tokenizer
and chat template. Drop prompts longer than `max_model_len - max_tokens`
(3,584 tokens for 4,096 and 512). Record HTTP 400s and timeouts per prompt
and continue with the remaining prompts.

Prepare SFT train and validation JSONL rows with exactly the keys
`{"prompt", "completion"}` or `{"failed_code", "repaired_code"}` and no extra
keys. InfoTree rows require `goals_before` and `tactic`; the only optional keys
are `goals_after`, `module`, `decl_name`, `constants_used`, `line`, `col`, and
`sha256`. Keep test rows local.
Export `GCP_PROJECT`, `GCP_ZONE`, a unique `VM_NAME`, and `INFOTREE_JSONL`
pointing to the local InfoTree file. Use an authenticated gcloud CLI and
check L4 quota and image availability in the selected zone.

```bash
# Optional ordered capacity fallback
# export GCP_ZONES=us-central1-a,us-central1-b,us-central1-c
scripts/gpu/bootstrap_gpu_vm.sh --provision --dry-run
scripts/gpu/bootstrap_gpu_vm.sh --provision
```

A nonempty `GCP_ZONES` overrides `GCP_ZONE`. Dry run prints every candidate.
Capacity failures and missing G2 machine types advance to the next zone. Quota or
permission errors stop provisioning. Confirm creation succeeded and export
`GCP_ZONE` with the actual zone shown by gcloud before SSH, copies or teardown.

```bash
gpu=("$VM_NAME" --project="$GCP_PROJECT" --zone="$GCP_ZONE")
gcloud compute ssh "${gpu[@]}" --command='mkdir -p scripts/gpu data'
gcloud compute scp --project="$GCP_PROJECT" --zone="$GCP_ZONE" \
  scripts/gpu/*.sh scripts/gpu/train_lora.py "$VM_NAME:scripts/gpu/"
gcloud compute scp --project="$GCP_PROJECT" --zone="$GCP_ZONE" \
  build/sft-v2-proof-body/{train,val}.jsonl "$VM_NAME:data/"
gcloud compute scp --project="$GCP_PROJECT" --zone="$GCP_ZONE" \
  "$INFOTREE_JSONL" "$VM_NAME:data/info.jsonl"
gcloud compute ssh "${gpu[@]}" -- -L 8081:127.0.0.1:8081
```

## Fast L4 cold start (GCS cache and prebaked image)

To cut ephemeral `1×` Standard L4 cold start from **~12 min** (`~8 min` for
`pip install vllm` + unauthenticated 16 GiB HuggingFace download, `~4 min`
for vLLM startup) toward **~2 min**, mirror model weights to GCS with a
verified `SHA256SUMS` manifest and boot from a versioned prebaked serve-env
disk image (preinstalled vLLM venv, no model weights baked into the image).
Keep all VMs **Standard on-demand only**. Set `BILLING_PROJECT=billing-proj`
to append `--billing-project` to local gcloud calls in either script.
Provisioning and prebaking try the next candidate on capacity errors or
when GCE reports that a G2 machine type `does not exist in zone`. Other
invalid requests, quota errors and permission failures stop immediately.

1. **Mirror weights to GCS (one-time per model revision).** Export
   `SUBLEMMA_MODELS_BUCKET` (or `MODEL_GCS_URI`) and optional `HF_REVISION`,
   then preview and run:

   ```bash
   scripts/gpu/mirror_model_gcs.sh --mirror-model --dry-run
   scripts/gpu/mirror_model_gcs.sh --mirror-model
   ```

   Defaults to `MODEL_REPO=Goedel-LM/Goedel-Prover-V2-8B` and uploads to
   `gs://$SUBLEMMA_MODELS_BUCKET/models/Goedel-Prover-V2-8B` with a
   deterministic sorted `SHA256SUMS` manifest (excluding `.git` and `.cache`).
   Use `SKIP_DOWNLOAD=1` with `STAGING_DIR` to re-hash and rsync an existing
   local copy.

2. **Build a versioned prebaked L4 serve-env image.** Export `GCP_PROJECT`
   and `GCP_ZONE` (or comma-separated `GCP_ZONES`), then preview and run:

   ```bash
   IMAGE_VERSION=20261231 scripts/gpu/mirror_model_gcs.sh --prebake-image --dry-run
   IMAGE_VERSION=20261231 scripts/gpu/mirror_model_gcs.sh --prebake-image
   ```

   This provisions a temporary Standard L4 builder VM, installs Triton
   headers and vLLM under `VENV_ROOT/serve` (default
   `/opt/sublemma-venvs/serve`), creates the versioned image (default
   `sublemma-l4-serve-v<IMAGE_VERSION>`, family `sublemma-l4-serve`), and
   deletes the builder VM (including on failure via an `EXIT` trap).

   Add `--no-ssh` (or set `PREBAKE_NO_SSH=1`) to install via a startup
   script. Give the builder write access to a fresh `PREBAKE_RECEIPT_GCS_URI`
   prefix (default `gs://$SUBLEMMA_MODELS_BUCKET/runs/prebake-$IMAGE_VERSION`).
   Use a unique prefix per run to isolate logs. The operator polls
   for `TERMINATED` every `PREBAKE_POLL_INTERVAL` seconds (default 30) for up
   to `PREBAKE_TIMEOUT` seconds (default 900). Image creation requires
   `receipt.json` with status `ok`, integer `exit_code == 0`, and a nonblank
   vLLM version. The operator verifies that `image_name`, `image_version`,
   `venv_root`, and the per-run `run_id` nonce match. Check `prebake.log`
   under the same prefix on failure.

3. **Provision from the prebaked image and pull verified weights.**

   ```bash
   # Use either PREBAKED_IMAGE_FAMILY or an explicit PREBAKED_IMAGE
   PREBAKED_IMAGE_FAMILY=sublemma-l4-serve \
     scripts/gpu/bootstrap_gpu_vm.sh --provision --dry-run
   PREBAKED_IMAGE_FAMILY=sublemma-l4-serve \
     scripts/gpu/bootstrap_gpu_vm.sh --provision
   # Set PREBAKED_IMAGE_PROJECT if the image lives in a separate project.

   # On the VM (replaces `pip install vllm` and unauthenticated HF download):
   MODEL_LOCAL_DIR="$HOME/models/Goedel-Prover-V2-8B" \
     SUBLEMMA_MODELS_BUCKET="$SUBLEMMA_MODELS_BUCKET" \
     scripts/gpu/bootstrap_gpu_vm.sh --pull-model --dry-run
   MODEL_LOCAL_DIR="$HOME/models/Goedel-Prover-V2-8B" \
     SUBLEMMA_MODELS_BUCKET="$SUBLEMMA_MODELS_BUCKET" \
     scripts/gpu/bootstrap_gpu_vm.sh --pull-model
   ```

   Set `SHA256_JOBS` to 1–16 verification workers (default 1).
   `--pull-model` verifies `SHA256SUMS` strictly (rejecting missing, empty,
   symlinked, malformed, duplicate, or traversal entries and any hash
   mismatch) and **never** falls back to HuggingFace on a checksum or
   manifest failure. Set `ALLOW_HF_FALLBACK=1` only when you want explicit
   fallback to HuggingFace if GCS rsync itself fails or no GCS URI is
   configured. Live L4 boot-to-`/health` latency verification and teardown
   audit are tracked as post-merge validation under #221.

## On the GPU VM

Wait for driver installation. Bootstrap installs `python3.12-dev` for
Triton JIT compilation and `g++` for vLLM's FlashInfer JIT compilation.
Training uses the image's Python 3.12 PyTorch
installation. Serving has its own environment to protect the training pins.

For a 1.5B model at L=2048 on a 22 GiB L4, use the training defaults
`--batch-size 1 --grad-accum 16` and
`PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`. Batch size 2 ran out
of memory at step 0. Both 1 × 16 and the previous 2 × 8 give an effective
batch size of 16. The trainer preserves any explicit allocator setting.

```bash
nvidia-smi
scripts/gpu/bootstrap_gpu_vm.sh --bootstrap
source "$HOME/.venvs/train/bin/activate"
python -c 'import torch; assert torch.cuda.is_available()'
train=(scripts/gpu/train_lora.py --train-jsonl data/train.jsonl \
  --val-jsonl data/val.jsonl --output-dir run --merge-bf16 \
  --craig-coreset --use-rslora --loraplus-profile auto --save-steps 100)
python "${train[@]}" --infotree-jsonl data/info.jsonl --save-coreset run/coreset.jsonl
```

The trainer uses first-fit decreasing (FFD) sequence packing with isolated
document attention (m66se/mathematical#2775), a weighted CRAIG coreset
selected with CELF (#2776), and rsLoRA with LoRA+ parameter groups (#2777).
Wave 4-T3 Stage 0b gathers hidden states where the next label is not
`-100` before applying `lm_head`. Logits scale with supervised tokens
instead of packed length. The weighted loss keeps the same accumulation
window denominator. A batch with no supervised tokens fails.

Only add `--gcs-ckpt-dir "$GCS_CKPT_DIR"` for an authorized GCS destination.
The rsync runs after successful training. Intermediate checkpoints are local.

After an interruption, use the same training arguments and replay the saved
coreset. Set `CHECKPOINT` to a complete `run/checkpoint-N` directory containing
trainer, optimizer, scheduler, RNG and adapter state.

```bash
python "${train[@]}" --load-coreset run/coreset.jsonl --resume-from-checkpoint "$CHECKPOINT"
```

**Pure-math hygiene & coreset format contract:** `scripts/gpu/train_lora.py`
enforces fail-closed lexical pure-math hygiene and bounded strict JSONL
ingestion across `--train-jsonl`, `--val-jsonl`, `--infotree-jsonl`, and
`--load-coreset` before tokenization (rejecting platform-coupled namespaces
such as `Definitions.*`, `OMAStatements.*`, and `PnpStatements.*`, `Def_*`
identifiers, legacy desk wrappers such as `OMA.solution`/`PNP.solution` and
`type_of% @OMA`/`type_of% @PNP`, desk markers, prohibited completion tokens,
and malformed/oversized inputs).

SFT train and validation rows must contain exactly the keys
`{"prompt", "completion"}` or `{"failed_code", "repaired_code"}`, with no
extra keys. InfoTree rows require `goals_before` and `tactic` and allow only
these optional keys: `goals_after`, `module`, `decl_name`, `constants_used`,
`line`, `col`, and `sha256`. The `tactic-mine` exporter may use an empty
`goals_after` list for a closing tactic. Post-tactic goals are subject to the
same pure-math hygiene checks as pre-tactic goals.

`--load-coreset` requires all 8 `_metadata` keys (`seed`, `max_seq_len`,
`ratio`, `pad`, `craig_coreset`, `craig_budget`, `dataset_sha256`, and `stats`)
and all 7 `stats` fields matching the active training settings and producer
sample-size bounds. If an older coreset lacks required metadata fields, leave
the existing coreset and the interrupted run's output/checkpoint directory
untouched. Regenerate with a separate `--output-dir` (e.g., `--output-dir
run-regen`) and a new `--save-coreset` path. Stop that run once the coreset
is written. Compare the old and new `_metadata.dataset_sha256` values before
resuming. If they match, pass the regenerated coreset path to `--load-coreset`
alongside `--resume-from-checkpoint`. If they differ or the old digest is
unavailable, restart training instead of resuming. `--save-coreset` publishes atomically without overwrite
using Linux `O_TMPFILE` and `/proc/self/fd` descriptor-pinned linking, and
fails closed on filesystems or platforms lacking those primitives or when a
destination already exists.

Check the dataset digest, resumed global step and loss history against an
uninterrupted reference with identical seed, inputs and versions. Compare
final evaluation loss and adapter tensors when qualifying GPU parity.
The synthetic CPU check covers only the toy checkpoint and local invariants.

After the merged export passes verification, start the server in the
forwarded SSH session.

```bash
deactivate
source "$HOME/.venvs/serve/bin/activate"
scripts/gpu/serve_vllm.sh --model-dir run/merged-bf16 --served-model-name repair \
  --preset arm3
```

Arm 3 is the default. It sets BF16 dtype, FP8 quantization, APC, five
n-gram speculative tokens, model length 4096, GPU memory utilization 0.9
and 32 sequences. Evaluate with **workers=32**. For baseline debugging,
start this alternative server with serving overrides unset and use workers=8.

```bash
scripts/gpu/serve_vllm.sh --model-dir run/merged-bf16 --served-model-name repair \
  --preset bf16-baseline
```

The baseline leaves the optimization flags and all three limits to vLLM.
Check the server's effective APC setting before reproducing Arm 0.
Explicit flags override environment variables, which override preset defaults.

### Switching between serving and training

For iterative RLOO runs, use this background launch in place of the
foreground command above. In #141, stopping only the wrapper PID left
`EngineCore` holding about 20 GiB of VRAM. The next update ran out of memory.

```bash
serve=scripts/gpu/serve_vllm.sh
"$serve" --model-dir run/merged-bf16 --served-model-name repair \
  --preset arm3 \
  --pid-file run/vllm.pid --log-file run/vllm.log
# Wait for readiness, then collect rollouts before running these checks.
"$serve" stop --pid-file run/vllm.pid --timeout 30 --poll-interval 1 &&
  "$serve" wait-vram-zero --timeout 30 --interval 1 --max-mib 0
```

Keep the PID file in a private run directory. The launcher uses `setsid`
and records the process group leader. `stop` signals the whole group,
escalates from TERM to KILL after the timeout and removes the file once
the group is gone. Start the next update only after both checks succeed.
The second check requires every GPU to report zero MiB by default.

## Before arming the oracle

With vLLM forwarded to local port 8081, use the following IAP mapping for
an existing remote Lean worker. Keep the tunnel open in a separate terminal.

```bash
gcloud compute ssh lean-heavy-spot --zone "$LEAN_ZONE" --tunnel-through-iap -- -N -L 18787:127.0.0.1:8787
```

Run `python3 scripts/gpu/preflight.py --json` before each arm and proceed only
on exit 0. The standalone check requires HTTP 200 from vLLM `/health` on
127.0.0.1:8081 and HTTP 200 with a JSON object containing `"ready": true`
from lean-worker `/healthz` on 127.0.0.1:18787. Redirects and timeouts fail
the check. Use `--lean-worker-url http://127.0.0.1:8787` for a local worker.

For Qwen3/Goedel multi-turn continuations, send the previous prompt and
generated token IDs unchanged as the prefix of the next raw token-ID
`prompt` to `/v1/completions`. Append only the new IDs. This avoids chat-template
re-tokenization and BPE boundary drift across turns, preserving KV prefix
hits with automatic prefix caching (APC).

## Batched proof ladder

[`ladder_runner.run_ladder`](../scripts/gpu/ladder_runner.py) takes a batch
of goals, solver callbacks and explicit closer names. Each rung receives
only the goals left open by earlier rungs. The first certified proof or
disproof stops work on that goal. An empty batch skips all later rungs.

1. **R0** runs the deterministic Go tier-0 solver.
2. **R0.5** tries cheap SavedState closers. The runner rejects `field_simp`.
3. **R1 (Arm C0)** runs Goedel-8B after oracle preflight. Gittins ranks
   active roots and skips abstentions. The default cap is four waves.
   Each wave reports newly certified IDs and positive incremental Wh.
   A failed preflight aborts the run. `R1BurstConfig` (validated before any
   solver runs via `validate_r1_burst_config`) enforces `max_tokens >= 2048`
   for whole-proof `Goedel-Prover-V2-8B` CoT bursts and requires a 16-token
   block-aligned APC root prefix (`format_r1_root_prefix`, wrapping
   `gittins_scheduler.format_apc_aligned_root_prefix` with 64-byte blocks)
   so APC stays high. For raw `/v1/completions` bursts that prefill through
   `:= by\n` (bypassing CoT chatter) or other explicit non-CoT runs, pass
   `prefill_by=True` or `allow_short_completion=True` to permit smaller
   `max_tokens`. Before launching a full burst, pass the first 2–4 decoded
   results and measured `apc_hit_rate` to `check_r1_burst_smoke`, which
   aborts with `ValueError` if `finish_reason == "length"` exceeds `50%`
   or `apc_hit_rate < 50%` (failing closed on empty, invalid, or non-finite
   inputs).
4. **R2 (Headless CLI)** receives remaining roots, including abstentions.
   The `sketch` callback can return directly certified IDs or checked
   decompositions. A decomposition adapter must verify each sketch against
   its parent. Pooled subgoals run through **R0 → R0.5 only**, with no
   second preflight or Arm C0 call. Only a nonempty sketch with every
   subgoal certified closes its parent at R2.
5. **R3 (Deep Research)** uses the optional injected `escalate_r3` hook
   for Professor TTWJ + Prize Student + Moonknight. It receives only hard
   or open bottlenecks surviving R2 and returns newly certified root IDs.
   Without a hook, those roots remain unsolved.

W5-T1 falsified R2b frozen Goedel-8B leaf descent. It closed 0/14 leaves
and wasted +0.975 Wh. Omitting R2b raised efficiency to 2.3543 Pf/Wh.

For direct candidates, set `sketch=make_headless_cli_r2_adapter(certify=certify)`.
The adapter runs `codex exec -s workspace-write` (never `--full-auto`) with
the target statement and context inline on stdin as JSON. Each goal includes
`task_id`, `header_prefix`, `cohort` and `family`. Stdout must be a JSON array
of objects with `task_id`, `verdict` (proof or disproof) and `candidate`
(Lean term). Omit unresolved goals, returning `[]` to abstain on the batch.

The injected `certify(goal, verdict, candidate)` must check the term against
the original goal and requested verdict via `/certify`. The adapter requires
literal `ok: true`, a matching verdict if present, and an explicit axiom
list or tuple containing only `propext`, `Classical.choice` and `Quot.sound`.
Execution failure, timeout, invalid output, captured stdout over 1 MiB or a
rejected certificate aborts the batch with `ValueError`.

Task IDs must be unique across roots and subgoals. The result separates
root certificates, unresolved root IDs, subgoal certificates and the
optional root R1 schedule.

## Local CPU tests

Run `python3 scripts/gpu/run_tests.py` from the repository root. The stdlib
runner executes `scripts/gpu/test_*.py` in separate processes with six workers
and a 120-second timeout per file. Use `--verbose` to see passing output too.

## Evaluate locally

Use plain OpenAI `/v1/chat/completions` with Arm 3 serving and no vLLM-only
client extensions. Have `p1-lean-ladder`, `sublemma-t0` and `proof-bench` on
PATH or set `LADDER_BIN`, `T0_BIN` and `PROOF_BENCH_BIN`. Prepare
`tools/index.json`, the Lean worker on localhost port 8787 and premise
servers for Lean 4.35 and 4.33 on 8788 and 8789 respectively.

```bash
python3 scripts/gpu/rescore_eval.py --model-name repair --out-dir "build/eval-${VM_NAME}" \
  --tier1-url http://127.0.0.1:8081/v1/chat/completions --workers 32 \
  --premise-url-435 http://127.0.0.1:8788 --premise-url-433 http://127.0.0.1:8789 \
  --tier1-max-tokens 512 --tier1-timeout 180s --tier1-max-samples 4 \
  --tier1-temp-schedule 0.0,0.6,0.85,1.0 --t0-budget 30s
```

Keep the verified default `--tier1-max-tokens 512` for the most certified
proofs per Wh in the #139 comparison. Raising the limit to 2048 reduced
certified proofs per Wh by 63.2% and yielded no additional certified proofs.

Use a fresh output directory for each run. Slice A samples 60 repairs from
`build/sft-v2-proof-body/test.jsonl`. Slice B selects 100 tasks including
the 24 canaries from `build/proof-bench-v2/manifest.json`. Use
`--skip-slice-a` or `--skip-slice-b` to omit one slice and its input. Inspect
`combined_summary.json`, per-slice attempts and raw `proof-bench score`
results. Check harness errors and missing oleans before comparing scores.

## Teardown checklist

1. Stop serving, exit SSH and verify exported artifacts locally or in GCS.
2. Delete the ephemeral GPU VM promptly. Its maintenance policy
   `TERMINATE` applies only to the GPU VM.
3. **SUSPEND** the warm Lean worker VM. Never **STOP** or **TERMINATE** it.
   Confirm the worker's separate project, zone and name before running.

```bash
gcloud compute scp --recurse --project="$GCP_PROJECT" --zone="$GCP_ZONE" \
  "$VM_NAME:run" "build/export-${VM_NAME}"
# After verifying the copy and confirming the GPU target
gcloud compute instances delete "$VM_NAME" --project="$GCP_PROJECT" --zone="$GCP_ZONE"
gcloud compute instances suspend "$LEAN_VM_NAME" --project="$LEAN_PROJECT" --zone="$LEAN_ZONE"
```
