#!/usr/bin/env bash
set -euo pipefail

usage() {
    cat <<'HELP'
Usage: serve_vllm.sh --model-dir DIR [options]
       serve_vllm.sh stop --pid-file PATH [--timeout SECONDS] [--poll-interval SECONDS]
       serve_vllm.sh wait-vram-zero [--timeout SECONDS] [--interval SECONDS] [--max-mib N]
  --model-dir DIR           MODEL_DIR (required merged BF16 export)
  --served-model-name NAME  SERVED_MODEL_NAME (default model directory name)
  --host HOST               HOST (default 127.0.0.1)
  --port PORT               PORT (default 8081)
  --preset NAME             PRESET (arm3 default, or bf16-baseline)
  --enable-prefix-caching | --no-prefix-caching
                            ENABLE_PREFIX_CACHING (1/true/yes/on or 0/false/no/off)
  --quantization NAME       QUANTIZATION (none, fp8, awq, gptq, bitsandbytes,
                            fp8_marlin, awq_marlin, gptq_marlin)
  --speculative-config JSON SPECULATIVE_CONFIG (non-empty JSON object or none)
  --max-model-len N         MAX_MODEL_LEN
  --gpu-memory-utilization FRACTION  GPU_MEMORY_UTILIZATION
  --max-num-seqs N          MAX_NUM_SEQS
  --pid-file PATH           PID_FILE (background session, required for stop)
  --log-file PATH           LOG_FILE (append stdout and stderr)
  --timeout SECONDS         Wait up to 30 seconds by default
  --poll-interval SECONDS   Check the process group every second by default
  --interval SECONDS        Query NVIDIA_SMI_BIN (default nvidia-smi) every second
  --max-mib N               Allow at most N MiB used per GPU (default 0)
  --dry-run                 Print commands without executing them
  --help                    Show this help
CLI overrides environment, then preset defaults. Arm 3 uses workers=32 for
evaluation, FP8, prefix caching, ngram(5), length 4096, memory 0.9 and 32
sequences. bf16-baseline leaves these vLLM options unset (workers=8).
HELP
}

die() { printf 'error: %s\n' "$*" >&2; exit 2; }
print_cmd() { printf '%q' "$1"; shift; printf ' %q' "$@"; }

mode=serve
case ${1:-} in
    stop|wait-vram-zero) mode=$1; shift ;;
esac
dry_run=false
TIMEOUT=30
POLL_INTERVAL=1
INTERVAL=1
MAX_MIB=0
while (($#)); do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --dry-run) dry_run=true; shift; continue ;;
    esac
    case "$mode:$1" in
        serve:--enable-prefix-caching) ENABLE_PREFIX_CACHING=1; shift ;;
        serve:--no-prefix-caching) ENABLE_PREFIX_CACHING=0; shift ;;
        serve:--preset|serve:--quantization|serve:--speculative-config|\
        serve:--model-dir|serve:--served-model-name|serve:--host|serve:--port|\
        serve:--max-model-len|serve:--gpu-memory-utilization|serve:--max-num-seqs|\
        serve:--log-file|serve:--pid-file|stop:--pid-file|stop:--timeout|\
        stop:--poll-interval|wait-vram-zero:--timeout|wait-vram-zero:--interval|wait-vram-zero:--max-mib)
            [[ -n ${2:-} && $2 != -* ]] || die "missing value for $1"
            key=${1#--}
            key=${key//-/_}
            printf -v "${key^^}" '%s' "$2"
            shift 2 ;;
        *) die "unsupported option $1" ;;
    esac
done

# Linux uptime is monotonic and reported in hundredths of a second.
now() {
    local uptime
    read -r uptime _ </proc/uptime || die "cannot read uptime"
    ticks=$((10#${uptime/./}))
}

duration() {
    [[ $1 =~ ^([0-9]{1,8})(\.([0-9]{1,2}))?$ ]] || die "invalid seconds: $1"
    local fraction=${BASH_REMATCH[3]:-}00
    duration_ticks=$((10#${BASH_REMATCH[1]} * 100 + 10#${fraction:0:2}))
    ((duration_ticks > 0)) || die "seconds must be positive"
}

seconds() { printf '%d.%02d' "$(($1 / 100))" "$(($1 % 100))"; }

pause_poll() {
    now
    ((ticks < deadline)) || return 1
    local remaining=$((deadline - ticks))
    sleep "$(seconds "$((interval < remaining ? interval : remaining))")" || die "sleep failed"
}

if [[ $mode != serve ]]; then
    duration "$TIMEOUT"
    budget=$duration_ticks
    if [[ $mode == stop ]]; then INTERVAL=$POLL_INTERVAL; fi
    duration "$INTERVAL"
    interval=$duration_ticks
fi

if [[ $mode == wait-vram-zero ]]; then
    [[ $MAX_MIB =~ ^[0-9]{1,9}$ ]] || die "invalid --max-mib"
    [[ ${NVIDIA_SMI_BIN:-nvidia-smi} != -* ]] || die "invalid NVIDIA_SMI_BIN"
    query=("${NVIDIA_SMI_BIN:-nvidia-smi}" --query-gpu=memory.used "--format=csv,noheader,nounits")
    if "$dry_run"; then
        printf '%q %s %s' "${query[@]}"
        printf '\n# timeout=%s interval=%s max-mib=%s\n' "$TIMEOUT" "$INTERVAL" "$MAX_MIB"
        exit 0
    fi
    now
    deadline=$((ticks + budget))
    while ((ticks < deadline)); do
        # Preserve blank rows and make embedded NULs fail numeric validation.
        output=$(timeout -s KILL "$(seconds "$((deadline - ticks))")" "${query[@]}" |
            tr '\000' '?' && printf '.') || die "GPU query failed or timed out"
        output=${output%.}
        ready=true
        while IFS= read -r row; do
            [[ $row =~ ^[[:blank:]]*([0-9]{1,9})[[:blank:]]*$ ]] || die "invalid GPU memory reading: $row"
            if ((10#${BASH_REMATCH[1]} > 10#$MAX_MIB)); then ready=false; fi
        done <<<"${output%$'\n'}"
        now
        ((ticks <= deadline)) || break
        if "$ready"; then exit 0; fi
        pause_poll || break
        now
    done
    die "timed out waiting for GPU memory"
fi

pid_file=${PID_FILE:-}
[[ $pid_file != -* ]] || die "invalid PID_FILE"
if [[ -n $pid_file ]]; then
    physical=$(realpath -m -- "$pid_file") || die "cannot resolve PID path"
    logical=$(realpath -ms -- "$pid_file") || die "cannot resolve PID path"
    [[ $physical == "$logical" && ! -L $pid_file ]] || die "symlink in PID path"
fi

pid_identity() {
    stat -c '%d:%i:%h:%s' -- "$pid_file"
}

# comm may contain spaces, newlines and closing parentheses. The suffix
# after its final ')' begins with field 3 (state).
process_identity() {
    local data
    local -a fields
    data=$(cat -- "/proc/$1/stat" 2>/dev/null) || return 1
    read -r -a fields <<<"${data##*)}"
    process_group=${fields[2]:-}
    process_start=${fields[19]:-}
    [[ $process_group =~ ^[0-9]+$ && $process_start =~ ^[0-9]+$ ]]
}

read_boot_id() {
    read -r current_boot </proc/sys/kernel/random/boot_id || die "cannot read boot ID"
    [[ $current_boot =~ ^[0-9a-f]{8}(-[0-9a-f]{4}){3}-[0-9a-f]{12}$ ]] || die "invalid boot ID"
}

group_alive() {
    local error
    if error=$(LC_ALL=C kill -0 -- "-$pgid" 2>&1); then return 0; fi
    [[ $error == *"No such process" ]] || die "$error"
    return 1
}

wait_group() {
    now
    deadline=$((ticks + $1))
    while group_alive; do
        pause_poll || return 1
    done
}

read_record() {
    local LC_ALL=C record=
    [[ -f $pid_file && ! -L $pid_file ]] || die "expected regular PID file"
    identity=$(pid_identity) || die "cannot stat PID file"
    if IFS= read -r -d '' -n 67 record <"$pid_file"; then die "invalid PID file"; fi
    [[ $identity == *":1:${#record}" ]] || die "linked or incomplete PID file"
    record=${record%$'\n'}
    [[ $record =~ ^([1-9][0-9]{0,6})\ (0|[1-9][0-9]{0,19})\ ([0-9a-f-]{36})$ ]] || die "invalid PID record"
    pgid=${BASH_REMATCH[1]}
    start=${BASH_REMATCH[2]}
    boot=${BASH_REMATCH[3]}
    ((pgid > 1 && pgid <= 4194304)) || die "invalid PGID"
    # Compare equal-width decimals lexically to avoid signed arithmetic overflow.
    # shellcheck disable=SC2071
    [[ ${#start} -lt 20 || $start < 18446744073709551616 ]] || die "invalid start time"
    read_boot_id
    [[ $boot == "$current_boot" ]] || die "boot ID mismatch"
}

signal_group() {
    local expected="$identity $pgid $start $boot"
    read_record
    [[ "$identity $pgid $start $boot" == "$expected" ]] || die "PID file changed during stop"
    group_alive || return 0
    if process_identity "$pgid"; then
        [[ $process_group == "$pgid" && $process_start == "$start" ]] || die "process identity mismatch"
    elif [[ $1 != KILL || -e /proc/$pgid/stat ]]; then
        group_alive || return 0
        die "process identity mismatch"
    fi
    kill "-$1" -- "-$pgid" || ! group_alive || die "cannot signal group"
}

if [[ $mode == stop ]]; then
    read_record
    if "$dry_run"; then
        printf 'kill -TERM -- -%s\n# after %ss if still alive: kill -KILL -- -%s\n' "$pgid" "$TIMEOUT" "$pgid"
        exit 0
    fi
    # A stale or misdirected PID file must never signal the caller's group.
    process_identity self || die "cannot identify caller"
    [[ $pgid != "$process_group" ]] || die "refusing to signal own process group"
    if group_alive; then
        signal_group TERM
        if ! wait_group "$budget"; then
            signal_group KILL
            interval=10
            wait_group 300 || die "group $pgid survived SIGKILL"
        fi
    fi
    [[ $(pid_identity) == "$identity" ]] || die "PID file changed during stop"
    unlink -- "$pid_file"
    exit 0
fi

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
case ${PRESET-arm3} in
    arm3)
        : "${QUANTIZATION=fp8}" "${ENABLE_PREFIX_CACHING=1}"
        : "${MAX_MODEL_LEN:=4096}" "${GPU_MEMORY_UTILIZATION:=0.9}" "${MAX_NUM_SEQS=32}"
        if [[ ! -v SPECULATIVE_CONFIG ]]; then
            SPECULATIVE_CONFIG='{"method":"ngram","num_speculative_tokens":5}'
        fi ;;
    bf16-baseline) : "${QUANTIZATION=none}" "${ENABLE_PREFIX_CACHING=0}" "${SPECULATIVE_CONFIG=none}" ;;
    *) die "invalid preset" ;;
esac
case $QUANTIZATION in
    none) ;;
    fp8|awq|gptq|bitsandbytes|fp8_marlin|awq_marlin|gptq_marlin)
        cmd+=(--quantization "$QUANTIZATION") ;;
    *) die "invalid quantization" ;;
esac
case $ENABLE_PREFIX_CACHING in
    1|true|yes|on) cmd+=(--enable-prefix-caching) ;;
    0|false|no|off) ;;
    *) die "invalid ENABLE_PREFIX_CACHING" ;;
esac
if [[ $SPECULATIVE_CONFIG != none ]]; then
    python3 -I -c '
import json, sys

def reject(value):
    raise ValueError(value)

def string(value):
    if "\x00" in value:
        raise ValueError
    return value

def obj(pairs):
    result = {string(k): v for k, v in pairs}
    if len(result) != len(pairs):
        raise ValueError
    return result

def check(value):
    if isinstance(value, str):
        string(value)
    elif isinstance(value, (dict, list)):
        for item in value.values() if isinstance(value, dict) else value:
            check(item)

try:
    config = json.loads(sys.argv[1], parse_constant=reject, object_pairs_hook=obj)
    check(config)
    if not isinstance(config, dict) or not config:
        raise ValueError
except (ValueError, RecursionError):
    sys.exit(1)
' "$SPECULATIVE_CONFIG" || die "invalid speculative config"
    cmd+=(--speculative-config "$SPECULATIVE_CONFIG")
fi
if [[ -n ${MAX_MODEL_LEN:-} ]]; then
    [[ $MAX_MODEL_LEN =~ ^[1-9][0-9]{0,8}$ ]] || die "invalid model length"
    cmd+=(--max-model-len="$MAX_MODEL_LEN")
fi
if [[ -n ${GPU_MEMORY_UTILIZATION:-} ]]; then
    [[ $GPU_MEMORY_UTILIZATION =~ ^(1(\.0+)?|0?\.[0-9]*[1-9][0-9]*)$ ]] || die "invalid GPU memory utilization"
    cmd+=(--gpu-memory-utilization="$GPU_MEMORY_UTILIZATION")
fi
if [[ -v MAX_NUM_SEQS ]]; then
    [[ $MAX_NUM_SEQS =~ ^[1-9][0-9]{0,8}$ ]] || die "invalid sequence count"
    cmd+=(--max-num-seqs="$MAX_NUM_SEQS")
fi
log_file=${LOG_FILE:-}
[[ $log_file != -* ]] || die "invalid LOG_FILE"
if [[ -n $pid_file ]]; then
    [[ ! -e $pid_file ]] || die "PID file already exists"
    [[ $log_file != "$pid_file" ]] || die "PID and log paths must differ"
    cmd=(setsid "${cmd[@]}")
fi
if "$dry_run"; then
    print_cmd "${cmd[@]}"
    if [[ -n $pid_file ]]; then printf ' </dev/null'; fi
    if [[ -n $log_file || -n $pid_file ]]; then printf ' >>%q 2>&1' "${log_file:-/dev/null}"; fi
    if [[ -n $pid_file ]]; then printf ' &\n# record PGID start_time boot_id in %q' "$pid_file"; fi
    printf '\n'
    exit 0
fi
if [[ -z $pid_file ]]; then
    if [[ -n $log_file ]]; then exec >>"$log_file" 2>&1; fi
    exec "${cmd[@]}"
fi

# Disable job control so setsid need not fork and $! remains the group leader.
command -v vllm >/dev/null || die "vllm not found"
set +m
read_boot_id
umask 077
exec {log_fd}>>"${log_file:-/dev/null}"
set -C
exec {pid_fd}>"$pid_file"
identity=$(pid_identity)
"${cmd[@]}" </dev/null >&"$log_fd" 2>&1 {pid_fd}>&- &
pgid=$!
for ((attempt=0; attempt<100; attempt++)); do
    if process_identity "$pgid" && [[ $process_group == "$pgid" ]]; then
        record="$pgid $process_start $current_boot"
        if printf '%s\n' "$record" >&"$pid_fd" &&
            [[ $(pid_identity) == "${identity%:*}:$((${#record} + 1))" ]] &&
            [[ $(cat -- "$pid_file") == "$record" ]]; then
            exit 0
        fi
        break
    fi
    kill -0 "$pgid" 2>/dev/null || break
    sleep 0.01
done
if [[ -n ${record:-} ]] && process_identity "$pgid" &&
    [[ "$process_group $process_start $current_boot" == "$record" ]]; then
    kill -KILL -- "-$pgid" 2>/dev/null || true
else
    kill -KILL "$pgid" 2>/dev/null || true
fi
wait "$pgid" || true
if [[ $(pid_identity) == "${identity%:*}:"* ]]; then unlink -- "$pid_file"; fi
die "could not start session or record PID"
