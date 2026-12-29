#!/usr/bin/env bash
set -euo pipefail

usage() {
    cat <<'HELP'
Usage: serve_vllm.sh --model-dir DIR [options]
  --model-dir DIR           MODEL_DIR (required merged BF16 export)
  --served-model-name NAME  SERVED_MODEL_NAME (default model directory name)
  --host HOST               HOST (default 127.0.0.1)
  --port PORT               PORT (default 8081)
  --max-model-len N         MAX_MODEL_LEN
  --gpu-memory-utilization FRACTION  GPU_MEMORY_UTILIZATION
  --max-num-seqs N          MAX_NUM_SEQS
  --dry-run                 Print the command without starting vLLM
  --help                    Show this help
Use workers=8 with plain OpenAI /v1/chat/completions for continuous batching.
HELP
}

die() { printf 'error: %s\n' "$*" >&2; exit 2; }
dry_run=false
while (($#)); do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --dry-run) dry_run=true; shift; continue ;;
        --model-dir|--served-model-name|--host|--port|--max-model-len|--gpu-memory-utilization|--max-num-seqs)
            [[ -n ${2:-} && $2 != -* ]] || die "missing value for $1"
            key=${1#--}
            key=${key//-/_}
            printf -v "${key^^}" '%s' "$2"
            shift 2 ;;
        *) die "unsupported option $1" ;;
    esac
done
: "${MODEL_DIR:?set MODEL_DIR or pass --model-dir}"
[[ $MODEL_DIR != -* ]] || die "invalid MODEL_DIR"
if ! "$dry_run" && [[ ! -d $MODEL_DIR ]]; then
    die "model directory does not exist: $MODEL_DIR"
fi
name=${MODEL_DIR%/}
name=${SERVED_MODEL_NAME:-${name##*/}}
host=${HOST:-127.0.0.1}
port=${PORT:-8081}
[[ -n $name && $name != -* && $host != -* ]] || die "invalid served name or host"
[[ $port =~ ^[1-9][0-9]{0,4}$ && $port -le 65535 ]] || die "invalid port"
cmd=(vllm serve "$MODEL_DIR" --dtype bfloat16 --served-model-name "$name" --host "$host" --port "$port")
if [[ -n ${MAX_MODEL_LEN:-} ]]; then cmd+=(--max-model-len="$MAX_MODEL_LEN"); fi
if [[ -n ${GPU_MEMORY_UTILIZATION:-} ]]; then cmd+=(--gpu-memory-utilization="$GPU_MEMORY_UTILIZATION"); fi
if [[ -n ${MAX_NUM_SEQS:-} ]]; then cmd+=(--max-num-seqs="$MAX_NUM_SEQS"); fi
if "$dry_run"; then
    printf '%q ' "${cmd[@]}"
    printf '\n'
else
    exec "${cmd[@]}"
fi
