#!/usr/bin/env python3
"""Resumable packed LoRA SFT. CRAIG training requires NumPy and SciPy."""
import argparse
from collections import Counter, defaultdict
import glob
import hashlib
import heapq
import json
import math
import os
from pathlib import Path
import random
import re
import subprocess
import tempfile
import time


def load_proof_body_rows(path):
    rows = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            r = json.loads(line)
            if "prompt" in r and "completion" in r:
                rows.append({"prompt": r["prompt"], "completion": r["completion"], "source": "repair_trace"})
            elif "failed_code" in r and "repaired_code" in r:
                rows.append({"prompt": r["failed_code"], "completion": r["repaired_code"], "source": "diff"})
    return rows


def info_pool(path, size, seed):
    # Store offsets only. Allocate proportional quotas by largest remainder.
    strata = defaultdict(list)
    with open(path, 'rb') as stream:
        while True:
            offset = stream.tell()
            line = stream.readline()
            if not line:
                break
            if not line.strip():
                continue
            row = json.loads(line)
            tactic = (row.get('tactic') or '').strip()
            if tactic and row.get('goals_before'):
                head = re.match(r"[\w'.!?]+|\S", tactic)[0]
                strata[head].append(offset)
        n = sum(map(len, strata.values()))
        if not n:
            raise ValueError("No eligible InfoTree rows")
        size = min(size, n)
        quotas = {h: size * len(v) // n for h, v in strata.items()}
        order = sorted(strata, key=lambda h: -(size * len(strata[h]) % n))
        for h in order[:size - sum(quotas.values())]:
            quotas[h] += 1
        rng = random.Random(seed)
        offsets = [(i, h) for h, v in strata.items() for i in rng.sample(v, quotas[h])]
        pool = []
        for offset, head in sorted(offsets):
            stream.seek(offset)
            row = json.loads(stream.readline())
            goals = row['goals_before']
            gb = goals if isinstance(goals, str) else '\n'.join(goals)
            prompt = f"Module: {row.get('module','')}\nDeclaration: {row.get('decl_name','')}\nGoal state:\n{gb}\nEmit the next Lean 4 tactic:"
            features = [('head', head)]
            features.extend(('const', c) for c in row.get('constants_used') or [])
            features.extend(('goal', t) for t in re.findall(r"[\w'.]+|[^\s\w]", gb))
            pool.append((dict(prompt=prompt, completion=row['tactic'].strip(), source='infotree'), features))
        rng.shuffle(pool)
        return pool


def cosine_matrix(shard):
    import numpy as np
    from scipy.sparse import csr_matrix

    vocab, cols, values, starts = {}, [], [], [0]
    for _, features in shard:
        for key, count in Counter(features).items():
            cols.append(vocab.setdefault(key, len(vocab)))
            values.append(count)
        starts.append(len(cols))
    x = csr_matrix((values, cols, starts), shape=(len(shard), len(vocab)), dtype=np.float64)
    idf = 1 + np.log((1 + len(shard)) / (1 + np.bincount(cols)))
    x.data *= idf[x.indices]
    norms = np.sqrt(np.asarray(x.multiply(x).sum(axis=1)).ravel())
    x.data /= np.repeat(norms, np.diff(starts))
    sim = np.rint((x @ x.T).toarray() * 1_000_000).astype(np.int32)
    np.fill_diagonal(sim, 1_000_000)
    return sim


def celf(sim, k):
    """Exact lazy greedy. Stale gains are upper bounds by submodularity."""
    n = len(sim)
    if not 1 <= k <= n:
        raise ValueError("Invalid selection count")
    vectorized = hasattr(sim, 'shape')
    if vectorized:
        import numpy as np
        best = np.zeros(n, dtype=np.int32)
        gains = sim.sum(axis=1, dtype=np.int64)
    else:
        best = [0] * n
        gains = map(sum, sim)
    heap = [(-int(g), i, 0) for i, g in enumerate(gains)]
    heapq.heapify(heap)
    chosen, evaluations = [], n
    while len(chosen) < k:
        _, i, stamp = heapq.heappop(heap)
        if stamp != len(chosen):
            if vectorized:
                gain = int(np.maximum(sim[i] - best, 0).sum(dtype=np.int64))
            else:
                gain = sum(max(a - b, 0) for a, b in zip(sim[i], best))
            evaluations += 1
            heapq.heappush(heap, (-gain, i, len(chosen)))
            continue
        chosen.append(i)
        if vectorized:
            np.maximum(best, sim[i], out=best)
        else:
            best = list(map(max, best, sim[i]))

    # Each representative owns itself, even with identical vectors.
    if vectorized:
        owners = sim[chosen].argmax(axis=0)
        owners[chosen] = np.arange(k)
        gamma = np.bincount(owners, minlength=k).tolist()
    else:
        counts = Counter(chosen)
        for j in set(range(n)).difference(chosen):
            counts[max(chosen, key=lambda i: sim[i][j])] += 1
        gamma = [counts[i] for i in chosen]
    assert sum(gamma) == n and min(gamma) >= 1
    return chosen, gamma, evaluations


def select_info(args, sft_count):
    start = time.process_time()
    enabled = args.craig_coreset
    size = args.craig_pool_size if enabled else max(1, round(
        sft_count * args.infotree_ratio / (1 - args.infotree_ratio)))
    pool = info_pool(args.infotree_jsonl, size, args.seed)
    selected, evaluations, possible = [], 0, 0
    for offset in range(0, len(pool), 1500):
        shard = pool[offset:offset + 1500]
        n = len(shard)
        if enabled:
            k = max(1, round(args.craig_budget * n))
            indices, weights, calls = celf(cosine_matrix(shard), k)
            evaluations += calls
            possible += k * n - k * (k - 1) // 2
        else:
            indices, weights = range(n), [1] * n
        selected.extend(dict(shard[i][0], gamma=w) for i, w in zip(indices, weights))
    stats = dict(pool_rows=len(pool), selected_rows=len(selected),
                 total_gamma=sum(r['gamma'] for r in selected),
                 max_gamma=max(r['gamma'] for r in selected), celf_evals=evaluations,
                 celf_skip_frac=1 - evaluations / possible if possible else 0,
                 cpu_sec=time.process_time() - start)
    return selected, stats


def pack_examples(examples, limit, pad):
    # First fit over bins still able to accommodate the smallest document.
    capacity = limit // 8 * 8
    minimum = min(len(d['input_ids']) for d in examples)
    bins, remaining = [], {}
    for doc in sorted(examples, key=lambda d: -len(d['input_ids'])):
        n = len(doc['input_ids'])
        if not 0 < n <= capacity or len(doc['labels']) != n:
            raise ValueError("Invalid document length")
        idx = next((i for i, free in remaining.items() if free >= n), len(bins))
        if idx == len(bins):
            bins.append(dict(input_ids=[], labels=[], weights=[], position_ids=[], doc_ids=[]))
            remaining[idx] = capacity
        b = bins[idx]
        segment = b['doc_ids'][-1] + 1 if b['doc_ids'] else 0
        b['input_ids'].extend(doc['input_ids'])
        b['labels'].extend([-100] + doc['labels'][1:])
        b['position_ids'].extend(range(n))
        b['doc_ids'].extend([segment] * n)
        b['weights'].extend([doc['weight']] * n)
        remaining[idx] -= n
        if remaining[idx] < minimum:
            del remaining[idx]
    tokens = sum(len(b['input_ids']) for b in bins)
    for b in bins:
        pad_bin(b, -len(b['input_ids']) % 8, pad)
    stats = dict(num_examples=len(examples), num_bins=len(bins), total_tokens=tokens,
                 padding_waste_pct=100 * (1 - tokens / sum(len(b['input_ids']) for b in bins)),
                 avg_docs_per_bin=len(examples) / len(bins))
    return bins, stats


def pad_bin(b, count, pad):
    for key, value in dict(input_ids=pad, labels=-100, weights=0.,
                           position_ids=0, doc_ids=-1).items():
        b[key].extend([value] * count)


def allowed(query_doc, key_doc, query_pos, key_pos):
    return (query_doc >= 0) & (query_doc == key_doc) & (key_pos <= query_pos)


def build_loraplus_param_groups(named_params, profile, base_lr=2e-4, weight_decay=0.0):
    rates = {'1.5b': dict(lora_B=base_lr, lora_A_hidden=base_lr / 6,
                          lora_A_down=base_lr * (43 / 280)),
             '3b': dict(lora_B=base_lr, lora_A=base_lr / 8),
             '8b': dict(lora_B=base_lr, lora_A=base_lr / 8),
             'off': dict(all=base_lr)}[profile]
    groups = {key: dict(name=key, params=[], lr=lr, weight_decay=weight_decay)
              for key, lr in rates.items()}
    seen = set()
    for name, p in named_params:
        if not p.requires_grad:
            continue
        if id(p) in seen:
            raise ValueError(f"Duplicate parameter {name}")
        seen.add(id(p))
        parts = name.split('.')
        if profile == 'off':
            key = 'all'
        elif ('lora_B' in parts) == ('lora_A' in parts):
            raise ValueError(f"Unassigned or ambiguous parameter {name}")
        elif 'lora_B' in parts:
            key = 'lora_B'
        elif profile in ('3b', '8b'):
            key = 'lora_A'
        else:
            key = 'lora_A_down' if 'down_proj' in parts else 'lora_A_hidden'
        groups[key]['params'].append(p)
    if not seen or sum(len(g['params']) for g in groups.values()) != len(seen):
        raise ValueError("Incomplete trainable parameter coverage")
    return list(groups.values())


def resolve_profile(args, cfg):
    if args.loraplus_profile != 'auto':
        return args.loraplus_profile
    for name, dims in [('1.5b', (1536, 8960)), ('3b', (2048, 11008)), ('8b', (4096, 12288))]:
        if (cfg.hidden_size, cfg.intermediate_size) == dims:
            return name
    for name in ('1.5b', '3b', '8b'):
        if name in args.base_model.lower():
            return name
    raise ValueError("Unknown model dimensions, specify --loraplus-profile")


def encode_rows(rows, tok, max_seq_len):
    docs = []
    for row in rows:
        msgs = [{"role": "user", "content": row["prompt"]},
                {"role": "assistant", "content": row["completion"]}]
        prompt_text = tok.apply_chat_template(msgs[:1], tokenize=False, add_generation_prompt=True)
        full_text = tok.apply_chat_template(msgs, tokenize=False, add_generation_prompt=False)
        if not prompt_text or not full_text.startswith(prompt_text) or len(full_text) <= len(prompt_text):
            raise ValueError("Expected a prompt prefix and assistant targets")
        prompt = tok(prompt_text, add_special_tokens=False)["input_ids"]
        comp = tok(full_text[len(prompt_text):], add_special_tokens=False)["input_ids"]
        ids = prompt + comp
        if not prompt or ids[:len(prompt)] != prompt or len(ids) <= len(prompt):
            raise ValueError("Expected a prompt prefix and assistant targets")
        width = max_seq_len // 8 * 8
        start = len(prompt)
        if start >= width:
            if row['source'] != 'infotree':
                continue
            # Preserve every representative's mass by trimming long goals
            # from the left, keeping at least one prompt token.
            start = max(1, width - (len(ids) - len(prompt)))
            ids = ids[len(prompt)-start:]
        ids = ids[:width]
        docs.append(dict(input_ids=ids, labels=[-100] * start + ids[start:],
                         weight=row.get('gamma', 1.0)))
    if rows and not docs:
        raise ValueError("No supervised tokens after truncation")
    return docs


def prepare_data(args, tok):
    sft = load_proof_body_rows(args.train_jsonl)
    info, stats, replay = [], {}, None
    if args.load_coreset:
        with open(args.load_coreset, encoding='utf8') as f:
            info = [json.loads(line) for line in f]
        if not info or '_metadata' not in info[0]:
            raise ValueError("Missing coreset metadata")
        replay = info[0].pop('_metadata')
        stats = replay['stats']
        if (len(info) != stats['selected_rows'] or
                any(type(r['gamma']) is not int or r['gamma'] < 1 or
                    r['source'] != 'infotree' for r in info) or
                sum(r['gamma'] for r in info) != stats['total_gamma'] or
                stats['total_gamma'] != stats['pool_rows']):
            raise ValueError("Invalid coreset")
    elif args.infotree_jsonl and args.infotree_ratio:
        info, stats = select_info(args, len(sft))

    def mass(docs):
        return sum(d['weight'] * sum(y != -100 for y in d['labels']) for d in docs)

    train, extra = encode_rows(sft, tok, args.max_seq_len), encode_rows(info, tok, args.max_seq_len)
    if not train:
        raise ValueError("Empty SFT dataset")
    if extra:
        ratio = args.infotree_ratio
        scale = mass(train) * ratio / ((1 - ratio) * mass(extra))
        for d in extra:
            d['weight'] *= scale
        train.extend(extra)
    random.Random(args.seed).shuffle(train)
    digest = hashlib.sha256()
    for doc in train:
        digest.update(json.dumps(doc, separators=(',', ':')).encode())
    meta = dict(seed=args.seed, max_seq_len=args.max_seq_len, ratio=args.infotree_ratio,
                pad=tok.pad_token_id, dataset_sha256=digest.hexdigest(), stats=stats)
    if replay and meta != replay:
        raise ValueError("Coreset replay changed seed, settings or encoded training data")
    if args.save_coreset:
        Path(args.save_coreset).parent.mkdir(parents=True, exist_ok=True)
        with open(args.save_coreset, 'x', encoding='utf8') as f:
            for i, row in enumerate(info):
                print(json.dumps(row if i else dict(row, _metadata=meta)), file=f)
    bins, metrics = pack_examples(train, args.max_seq_len, tok.pad_token_id)
    metrics.update(coreset=stats, dataset_sha256=digest.hexdigest(), seed=args.seed,
                   dropped_examples=len(sft) + len(info) - len(train))
    val = encode_rows(load_proof_body_rows(args.val_jsonl), tok, args.max_seq_len)
    if not val:
        raise ValueError("Empty validation dataset")
    return bins, pack_examples(val, args.max_seq_len, tok.pad_token_id)[0], metrics


def write_json(path, data, mode="w"):
    text = json.dumps(data, indent=2, allow_nan=False) + '\n'
    with path.open(mode, encoding='utf8') as f:
        f.write(text)


def verify_export(directory):
    def checksum(path):
        with path.open('rb') as f:
            digest = hashlib.sha256()
            for block in iter(lambda: f.read(1024 * 1024), b''):
                digest.update(block)
            return digest.hexdigest()

    hashes = {p.relative_to(directory).as_posix(): checksum(p)
              for p in sorted(directory.rglob('*')) if p.is_file()}
    write_json(directory / 'sha256sums.json', hashes)
    (directory / 'SHA256SUMS').write_text(''.join(
        f'{digest}  {name}\n' for name, digest in hashes.items()))
    for name, expected in json.loads((directory / 'sha256sums.json').read_text()).items():
        if checksum(directory / name) != expected:
            raise IOError(f"SHA-256 mismatch for {name}")


def supervised_weights(batch):
    return batch['weights'][:, 1:][batch['labels'][:, 1:] != -100].float()


def normalize_loss(weighted_sum, batch_weight, window_weight=None):
    denominator = batch_weight if window_weight is None else window_weight
    if not denominator > 0:
        raise ValueError("Expected positive supervised weight")
    return weighted_sum / denominator


def resolve_backbone_and_head(model):
    """Unwrap DDP and PEFT LoRA, retaining the injected adapter layers."""
    model = getattr(model, "module", model)
    if hasattr(model, "get_base_model"):
        model = model.get_base_model()
    backbone = getattr(model, "model", None)
    if backbone is None:
        backbone = getattr(model, "base_model", None)
    head = getattr(model, "lm_head", None)
    if backbone is model or not callable(backbone) or not callable(head):
        raise ValueError("expected a transformer backbone and lm_head")
    return backbone, head


def sliced_lm_head_loss(hidden, lm_head, inputs, cross_entropy, window_weight=None,
                        return_outputs=False):
    targets = inputs["labels"][:, 1:]
    active = targets != -100
    rows = hidden[:, :-1][active]
    if len(rows) == 0:
        raise ValueError("no active supervised tokens")
    logits = lm_head(rows)
    losses = cross_entropy(logits.float(), targets[active], reduction="none")
    weights = inputs["weights"][:, 1:][active].float()
    loss = normalize_loss((losses * weights).sum(), weights.sum(), window_weight)
    return (loss, {"logits": logits}) if return_outputs else loss


def configure_checkpointing(model, enabled):
    if enabled:
        model.config.use_cache = False
        model.gradient_checkpointing_enable()
        model.enable_input_require_grads()


def run_torch_training(args):
    os.environ.setdefault("PYTORCH_CUDA_ALLOC_CONF", "expandable_segments:True")
    import torch
    from peft import LoraConfig, PeftModelForCausalLM
    from transformers import AutoConfig, AutoModelForCausalLM, AutoTokenizer, Trainer, TrainingArguments, set_seed

    started = time.monotonic()
    set_seed(args.seed)
    out = Path(args.output_dir)
    out.mkdir(parents=True, exist_ok=True)
    tok = AutoTokenizer.from_pretrained(args.base_model, trust_remote_code=False)
    if tok.pad_token is None:
        tok.pad_token = tok.eos_token
    train_ds, val_ds, metrics = prepare_data(args, tok)
    print(json.dumps(metrics), flush=True)
    write_json(out / 'metrics.json', metrics)

    # Older Qwen constructors don't accept a use_kernels keyword.
    cfg = AutoConfig.from_pretrained(args.base_model)
    cfg.use_kernels = False
    profile = resolve_profile(args, cfg)
    model = AutoModelForCausalLM.from_pretrained(
        args.base_model, config=cfg, torch_dtype=torch.bfloat16,
        device_map="auto", attn_implementation="sdpa")
    configure_checkpointing(model, args.gradient_checkpointing)

    class PackedLora(PeftModelForCausalLM):
        # Keep both trainable stages inside the forward wrapped by DDP/Accelerate.
        def forward(self, *args, packed=None, window_weight=None, return_outputs=False, **kwargs):
            if packed is None:
                return super().forward(*args, **kwargs)
            backbone, head = resolve_backbone_and_head(self)
            outputs = backbone(*args, **kwargs, use_cache=False, return_dict=True)
            return sliced_lm_head_loss(outputs.last_hidden_state, head, packed,
                                       torch.nn.functional.cross_entropy, window_weight,
                                       return_outputs)

    model = PackedLora(model, LoraConfig(
        base_model_name_or_path=args.base_model,
        r=args.lora_r, lora_alpha=args.lora_alpha, use_rslora=args.use_rslora,
        lora_dropout=args.lora_dropout, target_modules=args.target_modules.split(','),
        task_type=args.task_type))

    def collate(rows):
        width = max(len(r['input_ids']) for r in rows)
        batch = []
        for row in rows:
            b = {key: list(v) for key, v in row.items()}
            pad_bin(b, width - len(b['input_ids']), tok.pad_token_id)
            batch.append(b)
        return {key: torch.tensor([b[key] for b in batch]) for key in batch[0]}

    class WeightedPackedTrainer(Trainer):
        def create_optimizer(self):
            if self.optimizer is None:
                groups = build_loraplus_param_groups(
                    self.model.named_parameters(remove_duplicate=False), profile,
                    self.args.learning_rate, self.args.weight_decay)
                self.optimizer = torch.optim.AdamW(groups)
            return self.optimizer

        def get_batch_samples(self, *args, **kwargs):
            batches, _ = super().get_batch_samples(*args, **kwargs)
            # Trainer passes this same denominator to each step in the window.
            return batches, sum(supervised_weights(batch).sum() for batch in batches)

        def compute_loss(self, model, inputs, return_outputs=False, num_items_in_batch=None):
            docs = inputs['doc_ids']
            pos = torch.arange(docs.size(1), device=docs.device)
            keep = allowed(docs[:, :, None], docs[:, None, :], pos[:, None], pos[None, :])
            mask = torch.zeros_like(keep, dtype=torch.bfloat16)
            mask.masked_fill_(~keep, torch.finfo(mask.dtype).min)
            return model(input_ids=inputs['input_ids'], position_ids=inputs['position_ids'],
                         attention_mask=mask[:, None], packed=inputs,
                         window_weight=num_items_in_batch, return_outputs=return_outputs)

    targs = TrainingArguments(
        output_dir=args.output_dir,
        num_train_epochs=args.epochs,
        per_device_train_batch_size=args.batch_size,
        gradient_accumulation_steps=args.grad_accum,
        learning_rate=args.lr,
        warmup_steps=int(args.warmup_steps),
        bf16=True,
        remove_unused_columns=False,
        label_names=["labels"],
        prediction_loss_only=True,
        per_device_eval_batch_size=args.batch_size,
        save_strategy="steps",
        save_steps=args.save_steps,
        save_total_limit=3,
        eval_strategy="steps",
        eval_steps=args.save_steps,
        logging_steps=10,
        report_to="none",
        seed=args.seed,
    )
    trainer = WeightedPackedTrainer(
        model=model,
        args=targs,
        train_dataset=train_ds,
        eval_dataset=val_ds,
        data_collator=collate,
    )
    trainer.model_accepts_loss_kwargs = True
    resume = args.resume_from_checkpoint
    if resume == "auto":
        ckpts = sorted(glob.glob(os.path.join(args.output_dir, "checkpoint-*")), key=os.path.getmtime)
        resume = ckpts[-1] if ckpts else None
    result = trainer.train(resume_from_checkpoint=resume)
    evaluation = trainer.evaluate()
    trainer.save_model(str(out / "adapter"))
    if not trainer.is_world_process_zero():
        return
    metrics.update(wall_sec=time.monotonic() - started, train_loss=result.training_loss,
                   eval_loss=evaluation['eval_loss'], loraplus_profile=profile)
    write_json(out / 'train_metrics.json', metrics)
    if args.merge_bf16:
        dest = out / 'merged-bf16'
        dest.mkdir()
        merged = trainer.model.to(dtype=torch.bfloat16).merge_and_unload(safe_merge=True)
        merged.save_pretrained(dest, safe_serialization=True)
        tok.save_pretrained(dest)
        verify_export(dest)
    sync_to_gcs(args.output_dir, args.gcs_ckpt_dir)


def sync_to_gcs(local_dir, gcs_uri):
    if not gcs_uri:
        return
    subprocess.run(["gcloud", "storage", "rsync", "-r", local_dir, gcs_uri], check=True)


def smoke_packing():
    docs = []
    for i, n in enumerate([740, 1300, 1000, 990, 9]):
        ids = [(j + i) % 3 for j in range(n)]
        docs.append(dict(input_ids=ids, labels=ids[:1] + [-100] + ids[2:], weight=0.5 + i))
    bins, stats = pack_examples(docs, 2048, 7)
    assert stats['num_bins'] == 2
    expected = [[docs[1], docs[0]], [docs[2], docs[3], docs[4]]]

    def term(context, pos, target, w):
        logits = [(context + pos + j) % 5 for j in range(3)]
        return w * (math.log(sum(map(math.exp, logits))) - logits[target]), w

    def mean(terms):
        losses, weights = zip(*terms)
        return math.fsum(losses) / math.fsum(weights)

    reference, packed = [], []
    for doc in docs:
        context = 0
        for j in range(1, len(doc['labels'])):
            context += doc['input_ids'][j-1]
            if doc['labels'][j] != -100:
                reference.append(term(context, j-1, doc['labels'][j], doc['weight']))
    for b, segments in zip(bins, expected):
        ids, ds = b['input_ids'], b['doc_ids']
        assert len(ids) <= 2048 and len(ids) % 8 == 0
        start = 0
        for d, segment in enumerate(segments):
            end = start + len(segment['input_ids'])
            assert ids[start:end] == segment['input_ids']
            assert ds[start:end] == [d] * (end-start)
            assert b['position_ids'][start:end] == list(range(end-start))
            assert b['labels'][start] == -100
            start = end
        assert all(x == 7 for x in ids[start:])
        assert all(x == -100 for x in b['labels'][start:])
        for i, d in enumerate(ds):
            context = 0
            for j, other in enumerate(ds):
                visible = allowed(d, other, i, j)
                assert visible == (d >= 0 and d == other and j <= i)
                if visible:
                    context += ids[j]
            if i+1 < len(ids) and b['labels'][i+1] != -100:
                packed.append(term(context, b['position_ids'][i], b['labels'][i+1], b['weights'][i+1]))
    assert mean(packed) == mean(reference)
    return stats


def smoke_celf():
    for points in ([0, 0, 1, 2, 4, 7, 8, 9], [1, 1, 1], [0, 2, 4]):
        sim = [[1_000_000 - abs(i-j)*100_000 for j in points] for i in points]
        n = len(points)
        greedy = []
        for k in range(1, n+1):
            def objective(i):
                return sum(max(sim[r][j] for r in greedy + [i]) for j in range(n))
            greedy.append(max((i for i in range(n) if i not in greedy), key=objective))
            chosen, gamma, _ = celf(sim, k)
            assert chosen == greedy and sum(gamma) == n
            owners = [j if j in greedy else min(greedy, key=lambda i: abs(points[i]-points[j]))
                      for j in range(n)]
            assert gamma == [owners.count(i) for i in greedy]


def smoke_groups():
    class Param:
        requires_grad = True

    params = [(f'{proj}.lora_{side}.default.weight', Param())
              for proj in ('q_proj', 'k_proj', 'v_proj', 'o_proj', 'gate_proj', 'up_proj', 'down_proj')
              for side in 'AB']
    for profile in ('1.5b', '3b', '8b'):
        groups = build_loraplus_param_groups(params, profile)
        assert len(groups) == (3 if profile == '1.5b' else 2)
        rates = {p: g['lr'] for g in groups for p in g['params']}
        assert len(rates) == sum(len(g['params']) for g in groups) == len(params)
        for name, p in params:
            expected = 2e-4 if 'lora_B' in name else (
                2.5e-5 if profile in ('3b', '8b') else 43/1400000 if 'down_proj' in name else 1/30000)
            assert rates[p] == expected
        for bad in [params[0], ('unassigned', Param())]:
            try:
                build_loraplus_param_groups(params + [bad], profile)
            except ValueError:
                continue
            raise AssertionError("Accepted invalid parameter coverage")


def smoke_bpe_boundary():
    """Model the Qwen2.5 assistant newline/indentation merge with synthetic IDs."""
    header = "<|im_start|>assistant\n"
    completion = "  have h : True := by\n  trivial\n"

    class BoundaryTokenizer:
        def apply_chat_template(self, messages, *, tokenize, add_generation_prompt):
            assert not tokenize
            prefix = messages[0]["content"] + "<|im_end|>\n" + header
            if add_generation_prompt:
                return prefix
            return prefix + messages[1]["content"] + "<|im_end|>\n"

        def __call__(self, text, *, add_special_tokens):
            assert not add_special_tokens
            # Collapse newline + indentation before matching standalone indentation.
            pieces = text.replace(header + "  ", header[:-1] + "①").replace("  ", "②")
            return {"input_ids": list(map(ord, pieces))}

    tok = BoundaryTokenizer()
    row = {"prompt": "Prove True", "completion": completion, "source": "repair_trace"}
    prefix = row["prompt"] + "<|im_end|>\n" + header
    suffix = completion + "<|im_end|>\n"
    prompt_ids = tok(prefix, add_special_tokens=False)["input_ids"]
    target_ids = tok(suffix, add_special_tokens=False)["input_ids"]
    concat_ids = tok(prefix + suffix, add_special_tokens=False)["input_ids"]
    assert concat_ids[:len(prompt_ids)] != prompt_ids
    assert target_ids[0] == ord("②")
    doc, = encode_rows([row], tok, 128)
    assert doc["input_ids"][:len(prompt_ids)] == prompt_ids
    assert doc["input_ids"][len(prompt_ids):] == target_ids
    assert doc["labels"] == [-100] * len(prompt_ids) + target_ids


def run_synthetic_resume_smoke(out_dir):
    """Fast local CPU 2-step -> interrupt -> resume-to-step-4 checkpoint continuity test."""
    out = Path(out_dir)
    if any(path.is_symlink() for path in (out, *out.parents)):
        raise ValueError("Smoke output path must not contain symlinks")
    if out.exists():
        if not out.is_dir() or any(out.iterdir()):
            raise ValueError("Smoke output must be a new or empty directory")
    else:
        out.mkdir(parents=True, exist_ok=False)
    # Deterministic toy linear model: y = w * x + b over 4 synthetic steps
    data = [(1.0, 3.0), (2.0, 5.0), (3.0, 7.0), (4.0, 9.0)]
    lr = 0.05

    def step_sgd(w, b, x, y):
        pred = w * x + b
        err = pred - y
        loss = 0.5 * err * err
        w -= lr * err * x
        b -= lr * err
        return w, b, loss

    # Reference uninterrupted 4-step run
    rw, rb = 0.1, 0.0
    ref_losses = []
    for x, y in data:
        rw, rb, l = step_sgd(rw, rb, x, y)
        ref_losses.append(l)

    # Phase 1: run steps 1..2, save checkpoint, simulate interruption
    w, b = 0.1, 0.0
    p1_losses = []
    for step_idx in range(2):
        x, y = data[step_idx]
        w, b, l = step_sgd(w, b, x, y)
        p1_losses.append(l)
    ckpt_dir = os.path.join(out_dir, "checkpoint-2")
    os.makedirs(ckpt_dir, exist_ok=False)
    ckpt_path = os.path.join(ckpt_dir, "trainer_state.json")
    with open(ckpt_path, "x") as f:
        json.dump({"global_step": 2, "w": w, "b": b, "losses": p1_losses}, f)

    # Phase 2: reload checkpoint-2 and resume steps 3..4
    with open(ckpt_path) as f:
        st = json.load(f)
    assert st["global_step"] == 2
    w2, b2, losses2 = st["w"], st["b"], list(st["losses"])
    for step_idx in range(st["global_step"], 4):
        x, y = data[step_idx]
        w2, b2, l = step_sgd(w2, b2, x, y)
        losses2.append(l)
    ckpt4_dir = os.path.join(out_dir, "checkpoint-4")
    os.makedirs(ckpt4_dir, exist_ok=False)
    with open(os.path.join(ckpt4_dir, "trainer_state.json"), "x") as f:
        json.dump({"global_step": 4, "w": w2, "b": b2, "losses": losses2}, f)

    assert (w2, b2, losses2) == (rw, rb, ref_losses)
    stats = smoke_packing()
    smoke_celf()
    smoke_groups()
    smoke_bpe_boundary()
    stats.update(bpe_boundary_parity=True, celf_parity=True, loraplus_parity=True, packed_loss_parity=True)
    write_json(out / 'metrics.json', stats, mode='x')
    print(json.dumps({
        **stats,
        "smoke": "synthetic_resume_ok",
        "phase1_step": 2,
        "resumed_final_step": 4,
        "exact_weight_parity": True,
        "final_loss": round(losses2[-1], 6),
        "checkpoint_dir": ckpt4_dir,
    }))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--synthetic-resume-smoke", action="store_true")
    ap.add_argument("--base-model", default="Qwen/Qwen2.5-Coder-3B-Instruct")
    ap.add_argument("--train-jsonl", default="")
    ap.add_argument("--val-jsonl", default="")
    ap.add_argument("--infotree-jsonl", default="")
    ap.add_argument("--infotree-ratio", type=float, default=0.25)
    ap.add_argument("--output-dir")
    ap.add_argument("--gcs-ckpt-dir", default="")
    ap.add_argument("--resume-from-checkpoint", default=None)
    ap.add_argument("--max-seq-len", type=int, default=2048)
    ap.add_argument("--epochs", type=float, default=2.0)
    ap.add_argument("--batch-size", type=int, default=1)
    ap.add_argument("--grad-accum", type=int, default=16)
    ap.add_argument("--lr", type=float, default=2e-4)
    ap.add_argument("--warmup-steps", type=int, default=50)
    ap.add_argument("--save-steps", type=int, default=100)
    ap.add_argument("--lora-r", type=int, default=16)
    ap.add_argument("--lora-alpha", type=int, default=8)
    ap.add_argument("--lora-dropout", type=float, default=0.05)
    ap.add_argument("--use-rslora", action=argparse.BooleanOptionalAction, default=True)
    ap.add_argument("--target-modules", default="q_proj,k_proj,v_proj,o_proj,gate_proj,up_proj,down_proj")
    ap.add_argument("--task-type", default="CAUSAL_LM")
    ap.add_argument("--gradient-checkpointing", action="store_true")
    ap.add_argument("--loraplus-profile", choices=["auto", "8b", "3b", "1.5b", "off"], default="auto")
    ap.add_argument("--craig-coreset", action=argparse.BooleanOptionalAction)
    ap.add_argument("--craig-budget", type=float, default=0.25)
    ap.add_argument("--craig-pool-size", type=int, default=12000)
    ap.add_argument("--save-coreset")
    ap.add_argument("--load-coreset")
    ap.add_argument("--merge-bf16", action="store_true")
    ap.add_argument("--seed", type=int, default=42)
    args = ap.parse_args()
    if args.synthetic_resume_smoke:
        if not __debug__:
            ap.error("Smoke checks require assertions enabled")
        if args.output_dir is None:
            with tempfile.TemporaryDirectory() as out_dir:
                run_synthetic_resume_smoke(out_dir)
        else:
            run_synthetic_resume_smoke(args.output_dir)
    else:
        if args.output_dir is None:
            args.output_dir = "./lora-v2-out"
        if args.craig_coreset is None:
            args.craig_coreset = bool(args.infotree_jsonl or args.load_coreset)
        if not 0 < args.craig_budget <= 1 or args.craig_pool_size < 1:
            ap.error("CRAIG requires a positive pool and budget in (0,1]")
        if args.max_seq_len < 8 or not 0 <= args.infotree_ratio < 1:
            ap.error("Require max_seq_len >= 8 and infotree_ratio in [0,1)")
        if args.save_coreset and (args.load_coreset or not args.infotree_jsonl or not args.infotree_ratio):
            ap.error("--save-coreset requires fresh InfoTree selection with positive ratio")
        if args.load_coreset and not args.infotree_ratio:
            ap.error("Coreset replay requires a positive InfoTree ratio")
        run_torch_training(args)


if __name__ == "__main__":
    main()
