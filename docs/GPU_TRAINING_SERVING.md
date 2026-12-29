# L4 training and continuous batching

Use **Standard (on-demand) GPU VMs only**. Never use Spot or preemptible
instances. Reserve the GPU only after the CPU checks pass. Delete it promptly
after exporting the results, including on failed runs.

## Why continuous batching

The comparison recorded in #138 used a mutex around `transformers.generate()`
(~12 tok/s) as the baseline. vLLM can batch pending requests while other
sequences decode. Start with **workers=8** to keep requests in flight.

| Metric | Mutex | vLLM | Change |
| --- | ---: | ---: | ---: |
| Time per task | 74.7s/task | 6.9s/task | 10.8x faster |
| Slice B wall time | 905.7s | 184.8s | 4.9x faster |
| Estimated energy | 71.40 Wh | 27.25 Wh | -61.8% |

These are historical results. The evaluator estimates Wh from elapsed times
and configured watts. Concurrent task times overlap, so compare slice wall
time separately.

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

Prepare train and validation JSONL with `prompt` and `completion` fields,
plus InfoTree rows with `goals_before` and `tactic`. Keep test rows local.
Export `GCP_PROJECT`, `GCP_ZONE`, a unique `VM_NAME`, and `INFOTREE_JSONL`
pointing to the local InfoTree file. Use an authenticated gcloud CLI and
check L4 quota and image availability in the selected zone.

```bash
scripts/gpu/bootstrap_gpu_vm.sh --provision --dry-run
scripts/gpu/bootstrap_gpu_vm.sh --provision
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
Only add `--gcs-ckpt-dir "$GCS_CKPT_DIR"` for an authorized GCS destination.
The rsync runs after successful training. Intermediate checkpoints are local.

After an interruption, use the same training arguments and replay the saved
coreset. Set `CHECKPOINT` to a complete `run/checkpoint-N` directory containing
trainer, optimizer, scheduler, RNG and adapter state.

```bash
python "${train[@]}" --load-coreset run/coreset.jsonl --resume-from-checkpoint "$CHECKPOINT"
```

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
  --max-model-len 4096 --gpu-memory-utilization 0.9 --max-num-seqs 8
```

## Evaluate locally

Use plain OpenAI `/v1/chat/completions` with BF16 serving and no vLLM-only
client extensions. Have `p1-lean-ladder`, `sublemma-t0` and `proof-bench` on
PATH or set `LADDER_BIN`, `T0_BIN` and `PROOF_BENCH_BIN`. Prepare
`tools/index.json`, the Lean worker on localhost port 8787 and premise
servers for Lean 4.35 and 4.33 on 8788 and 8789 respectively.

```bash
python3 scripts/gpu/rescore_eval.py --model-name repair --out-dir "build/eval-${VM_NAME}" \
  --tier1-url http://127.0.0.1:8081/v1/chat/completions --workers 8 \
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
