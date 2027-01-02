#!/usr/bin/env bash
set -euo pipefail

usage() {
    cat <<'HELP'
Usage: mirror_model_gcs.sh (--mirror-model | --prebake-image) [--no-ssh] [--dry-run]
  --mirror-model   Download MODEL_REPO (default Goedel-LM/Goedel-Prover-V2-8B)
                   into STAGING_DIR, generate and verify a deterministic
                   SHA256SUMS manifest, and rsync to MODEL_GCS_URI (or
                   gs://SUBLEMMA_MODELS_BUCKET/models/<name>).
                   Optional HF_REVISION, HF_CLI_BIN, SKIP_DOWNLOAD=1.
  --prebake-image  Build a versioned Standard on-demand L4 serve-env GCE image
                   (preinstalled vLLM venv at VENV_ROOT/serve, default
                   /opt/sublemma-venvs/serve; no model weights baked in).
                   Set GCP_PROJECT and GCP_ZONE or comma-separated GCP_ZONES.
                   Optional PREBAKED_IMAGE_NAME, PREBAKED_IMAGE_FAMILY
                   (default sublemma-l4-serve), IMAGE_VERSION,
                   BASE_IMAGE_PROJECT, BASE_IMAGE_FAMILY, BUILDER_VM_NAME,
                   MACHINE_TYPE (default g2-standard-4), BOOT_DISK_SIZE,
                   BOOT_DISK_TYPE, VENV_ROOT.
                   A temporary builder VM is deleted on exit after creation.
  --no-ssh         For --prebake-image only (or PREBAKE_NO_SSH=1), install
                   via startup script. Set PREBAKE_RECEIPT_GCS_URI or
                   SUBLEMMA_MODELS_BUCKET. PREBAKE_POLL_INTERVAL (30) and
                   PREBAKE_TIMEOUT (900) are positive seconds.
  Optional BILLING_PROJECT adds --billing-project to local gcloud calls.
  --dry-run        Print shell-escaped commands without executing them.
  --help           Show this help.
HELP
}

die() { printf 'error: %s\n' "$*" >&2; exit 2; }
dry_run=false
no_ssh=false
mode=
for arg in "$@"; do
    case "$arg" in
        --help|-h) usage; exit 0 ;;
        --no-ssh) no_ssh=true ;;
        --dry-run) dry_run=true ;;
        --mirror-model|--prebake-image)
            [[ -z $mode ]] || die "choose one mode"
            mode=$arg ;;
        *) die "unsupported option $arg (Standard on-demand only)" ;;
    esac
done
[[ -n $mode ]] || die "expected --mirror-model or --prebake-image"

run() {
    if "$dry_run"; then
        printf '%q ' "$@"
        printf '\n'
    else
        "$@"
    fi
}

is_truthy() {
    case "${1,,}" in
        1|true|yes|on) return 0 ;;
        0|false|no|off|"") return 1 ;;
        *) die "invalid boolean value: $1" ;;
    esac
}

# Reject conflicting environment overrides even during a dry run.
while IFS= read -r key; do
    [[ $key =~ ^[a-zA-Z_][a-zA-Z0-9_]*$ ]] || continue
    case "${key^^}" in
        *PROVISIONING_MODEL|*PROVISIONING_TYPE)
            value=${!key}
            [[ ${value^^} == STANDARD ]] || die "$key must be STANDARD" ;;
        *SPOT*|*PREEMPTIBLE*)
            value=${!key}
            case "${value,,}" in
                0|false|no|off) ;;
                *) die "$key conflicts with Standard on-demand only" ;;
            esac ;;
    esac
done < <(compgen -e)

gce_name_pattern='^[a-z]([-a-z0-9]*[a-z0-9])?$'
billing_flags=()
if [[ -n ${BILLING_PROJECT:-} ]]; then
    [[ $BILLING_PROJECT =~ $gce_name_pattern ]] || die "invalid BILLING_PROJECT"
    billing_flags=(--billing-project="$BILLING_PROJECT")
fi

generate_and_verify_sha256sums() {
    local dir=$1
    local tmp_manifest="$dir/SHA256SUMS.tmp"
    local manifest="$dir/SHA256SUMS"
    local symlinks
    symlinks=$(cd -- "$dir" && LC_ALL=C find . -type l ! -path './.git/*' ! -path './.cache/*' -print -quit)
    [[ -z $symlinks ]] || die "refusing to hash symlink in staging directory: $symlinks"

    local -a files=()
    while IFS= read -r -d '' rel; do
        rel=${rel#./}
        [[ $rel != *$'\n'* && $rel != *$'\r'* && $rel != *\\* ]] || die "unsafe filename in staging directory: $rel"
        files+=("$rel")
    done < <(cd -- "$dir" && LC_ALL=C find . -type f ! -name SHA256SUMS ! -name SHA256SUMS.tmp ! -path './.git/*' ! -path './.cache/*' -print0 | LC_ALL=C sort -z)

    ((${#files[@]} > 0)) || die "no model files found in $dir"
    (cd -- "$dir" && sha256sum -- "${files[@]}") >"$tmp_manifest" || { rm -f -- "$tmp_manifest"; die "failed to hash model files in $dir"; }
    mv -f -- "$tmp_manifest" "$manifest"
    (cd -- "$dir" && sha256sum -c --strict SHA256SUMS) || die "generated SHA256SUMS failed verification in $dir"
}

read_bucket() {
    bucket=${SUBLEMMA_MODELS_BUCKET#gs://}
    while [[ $bucket == */ ]]; do bucket=${bucket%/}; done
    bucket_pattern='^[a-z0-9][a-z0-9._-]{1,220}[a-z0-9]$'
    [[ $bucket =~ $bucket_pattern ]] || die "invalid SUBLEMMA_MODELS_BUCKET"
}

validate_uri() {
    local gcs_uri_pattern
    gcs_uri_pattern='^gs://[a-z0-9][a-z0-9._-]{1,220}[a-z0-9](/[A-Za-z0-9._-]+)*$'
    [[ $1 =~ $gcs_uri_pattern && $1 != */./* && $1 != */. && $1 != */../* && $1 != */.. ]] || die "invalid $2"
}

write_startup_script() {
    printf '#!/bin/bash\n'
    printf 'venv_root=%q\nreceipt_uri=%q\nimage_name=%q\nimage_version=%q\nrun_id=%q\n' \
        "$venv_root" "$receipt_uri" "$image_name" "$image_version" "$run_id"
    cat <<'STARTUP'
set -euo pipefail
log_file=/var/log/sublemma-prebake.log
exec >>"$log_file" 2>&1
vllm_version=""
on_exit() {
    local rc=$?
    trap - EXIT
    local status=failed receipt=/tmp/sublemma-prebake-receipt.json
    if ((rc == 0)) && [[ $vllm_version =~ [^[:space:]] ]]; then
        status=ok
    fi
    local receipt_ready=false
    if python3 - "$status" "$rc" "$vllm_version" "$image_name" "$image_version" "$venv_root" "$run_id" >"$receipt" <<'PY'
import datetime
import json
import sys

_, status, rc, version, name, image_version, root, run_id = sys.argv
print(json.dumps(dict(status=status, exit_code=int(rc), vllm_version=version,
                      image_name=name, image_version=image_version, venv_root=root, run_id=run_id,
                      finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat())))
PY
    then
        receipt_ready=true
    else
        rm -f -- "$receipt" || true
    fi
    gcloud storage cp "$log_file" "$receipt_uri/prebake.log" || true
    if "$receipt_ready"; then
        gcloud storage cp "$receipt" "$receipt_uri/receipt.json" || true
    fi
    sync || true
    poweroff || shutdown -h now || true
}
trap on_exit EXIT

export DEBIAN_FRONTEND=noninteractive
# Prevent unattended NVIDIA userspace upgrades from breaking NVML mid-run.
if command -v systemctl >/dev/null 2>&1; then
    for unit in apt-daily.timer apt-daily-upgrade.timer apt-daily.service apt-daily-upgrade.service unattended-upgrades.service; do
        systemctl stop "$unit" >/dev/null 2>&1 || true
    done
    for unit in apt-daily.timer apt-daily-upgrade.timer unattended-upgrades.service; do
        systemctl disable "$unit" >/dev/null 2>&1 || true
    done
    for unit in apt-daily.timer apt-daily-upgrade.timer apt-daily.service apt-daily-upgrade.service unattended-upgrades.service; do
        systemctl mask "$unit" >/dev/null 2>&1 || true
    done
fi
if [ -d /etc/apt/apt.conf.d ] && [ -w /etc/apt/apt.conf.d ] &&
   [ ! -L /etc/apt/apt.conf.d/20auto-upgrades ] && [ ! -d /etc/apt/apt.conf.d/20auto-upgrades ]; then
    (
        set -e
        tmp=$(mktemp /etc/apt/apt.conf.d/.20auto-upgrades.XXXXXX)
        trap 'rm -f -- "$tmp"' EXIT
        cat > "$tmp" <<'APT_CONFIG'
APT::Periodic::Update-Package-Lists "0";
APT::Periodic::Unattended-Upgrade "0";
APT_CONFIG
        chmod 0644 "$tmp"
        mv -f -T "$tmp" /etc/apt/apt.conf.d/20auto-upgrades
        trap - EXIT
    )
fi
apt-get -o DPkg::Lock::Timeout=300 update
apt-get -o DPkg::Lock::Timeout=300 install -y python3.12-dev g++ python3.12-venv
mkdir -p "$venv_root"
python3.12 -m venv "$venv_root/serve"
"$venv_root/serve/bin/python" -m pip install --no-cache-dir vllm
chmod a+rX "$venv_root"
chmod -R a+rX "$venv_root/serve"
vllm_version=$("$venv_root/serve/bin/python" -c 'import vllm; print(vllm.__version__)')
[[ $vllm_version =~ [^[:space:]] ]]
STARTUP
}

wait_for_prebake() {
    local deadline=$((SECONDS + prebake_timeout)) status remaining
    local -a describe=(gcloud compute instances describe "${builder_args[@]}" --format='value(status)' "${billing_flags[@]}")
    if "$dry_run"; then
        printf '# Poll every %ss for TERMINATED (timeout %ss)\n' "$prebake_poll_interval" "$prebake_timeout"
        run "${describe[@]}"
        run gcloud storage cp "$receipt_uri/receipt.json" '<receipt.json>' "${billing_flags[@]}"
        printf '# Require status == "ok", exit_code == 0, non-blank vllm_version, and matching run_id, image_name, image_version, venv_root\n'
        return
    fi

    while true; do
        status=$("${describe[@]}")
        [[ $status == TERMINATED ]] && break
        remaining=$((deadline - SECONDS))
        ((remaining > 0)) || die "timed out waiting for $builder_vm to terminate"
        sleep "$((prebake_poll_interval < remaining ? prebake_poll_interval : remaining))"
    done

    receipt_file=$(mktemp)
    gcloud storage cp "$receipt_uri/receipt.json" "$receipt_file" "${billing_flags[@]}" ||
        die "could not fetch receipt; see $receipt_uri/prebake.log"
    if ! python3 - "$receipt_file" "$run_id" "$image_name" "$image_version" "$venv_root" <<'PY'
import json
import sys

_, path, expected_run_id, expected_image_name, expected_image_version, expected_venv_root = sys.argv
with open(path, encoding="utf-8") as receipt:
    data = json.load(receipt)
if not (isinstance(data, dict) and data.get("status") == "ok"
        and type(data.get("exit_code")) is int and data["exit_code"] == 0
        and isinstance(data.get("vllm_version"), str) and bool(data["vllm_version"].strip())
        and data.get("run_id") == expected_run_id
        and data.get("image_name") == expected_image_name
        and data.get("image_version") == expected_image_version
        and data.get("venv_root") == expected_venv_root):
    sys.exit(1)
PY
    then
        die "invalid or failed prebake receipt; see $receipt_uri/prebake.log"
    fi
}

if is_truthy "${PREBAKE_NO_SSH:-0}"; then no_ssh=true; fi
prebake_poll_interval=${PREBAKE_POLL_INTERVAL-30}
prebake_timeout=${PREBAKE_TIMEOUT-900}
[[ $prebake_poll_interval =~ ^[1-9][0-9]{0,8}$ ]] || die "invalid PREBAKE_POLL_INTERVAL"
[[ $prebake_timeout =~ ^[1-9][0-9]{0,8}$ ]] || die "invalid PREBAKE_TIMEOUT"

if [[ $mode == --mirror-model ]]; then
    if "$no_ssh"; then die "--no-ssh requires --prebake-image"; fi
    model_repo=${MODEL_REPO:-Goedel-LM/Goedel-Prover-V2-8B}
    [[ $model_repo =~ ^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$ ]] || die "invalid MODEL_REPO"
    repo_org=${model_repo%%/*}
    repo_name=${model_repo##*/}
    [[ $repo_org != . && $repo_org != .. && $repo_name != . && $repo_name != .. ]] || die "invalid MODEL_REPO"
    hf_revision=${HF_REVISION:-}
    if [[ -n $hf_revision && ! $hf_revision =~ ^[A-Za-z0-9._-]+$ ]]; then
        die "invalid HF_REVISION"
    fi
    hf_cli=${HF_CLI_BIN:-huggingface-cli}
    [[ $hf_cli != -* ]] || die "invalid HF_CLI_BIN"
    skip_download=false
    if is_truthy "${SKIP_DOWNLOAD:-0}"; then skip_download=true; fi

    staging_dir=${STAGING_DIR:-"$HOME/.cache/sublemma-models/${model_repo##*/}"}
    [[ $staging_dir != -* ]] || die "invalid STAGING_DIR"

    gcs_uri=${MODEL_GCS_URI:-}
    if [[ -n $gcs_uri ]]; then
        while [[ $gcs_uri == */ ]]; do gcs_uri=${gcs_uri%/}; done
    elif [[ -n ${SUBLEMMA_MODELS_BUCKET:-} ]]; then
        read_bucket
        gcs_uri="gs://$bucket/models/${model_repo##*/}"
    else
        die "set MODEL_GCS_URI or SUBLEMMA_MODELS_BUCKET"
    fi
    validate_uri "$gcs_uri" MODEL_GCS_URI

    hf_cmd=("$hf_cli" download "$model_repo" --local-dir "$staging_dir")
    if [[ -n $hf_revision ]]; then
        hf_cmd+=(--revision "$hf_revision")
    fi

    run mkdir -p -- "$staging_dir"
    if ! "$skip_download"; then
        run "${hf_cmd[@]}"
    fi
    if "$dry_run"; then
        printf '# generate and verify deterministic sorted %q/SHA256SUMS (excluding .git, .cache, SHA256SUMS)\n' "$staging_dir"
    else
        generate_and_verify_sha256sums "$staging_dir"
    fi
    run gcloud storage rsync -r --exclude='^(\.git|\.cache)/' "$staging_dir" "$gcs_uri" "${billing_flags[@]}"
    if ! "$dry_run"; then
        printf 'mirrored and verified: %s\n' "$gcs_uri"
    fi
else
    : "${GCP_PROJECT:?set GCP_PROJECT}"
    [[ $GCP_PROJECT =~ $gce_name_pattern ]] || die "invalid GCP_PROJECT"
    zone_pattern='^[a-z]+-[a-z]+[0-9]+-[a-z]$'
    if [[ -v GCP_ZONE ]]; then
        [[ $GCP_ZONE =~ $zone_pattern ]] || die "invalid GCP_ZONE"
    fi
    candidates=${GCP_ZONES:-${GCP_ZONE:-}}
    [[ -n $candidates && $candidates != *, && $candidates != *$'\n'* ]] || die "invalid or missing zones"
    IFS=, read -r -a zones <<<"$candidates"
    for zone in "${zones[@]}"; do
        [[ $zone =~ $zone_pattern ]] || die "invalid zone in GCP_ZONES"
    done

    machine=${MACHINE_TYPE:-g2-standard-4}
    [[ $machine =~ ^g2-standard-[0-9]+$ ]] || die "expected a G2 L4 machine type"
    image_family=${PREBAKED_IMAGE_FAMILY:-sublemma-l4-serve}
    [[ $image_family =~ $gce_name_pattern ]] || die "invalid PREBAKED_IMAGE_FAMILY"
    image_version=${IMAGE_VERSION:-$(date -u +%Y%m%d)}
    [[ $image_version =~ ^[a-z0-9]([a-z0-9-]*[a-z0-9])?$ ]] || die "invalid IMAGE_VERSION"
    image_name=${PREBAKED_IMAGE_NAME:-"${image_family}-v${image_version}"}
    [[ $image_name =~ $gce_name_pattern ]] || die "invalid PREBAKED_IMAGE_NAME"
    builder_vm=${BUILDER_VM_NAME:-"sublemma-prebake-${image_version}"}
    [[ $builder_vm =~ $gce_name_pattern ]] || die "invalid BUILDER_VM_NAME"
    base_project=${BASE_IMAGE_PROJECT:-deeplearning-platform-release}
    [[ $base_project =~ $gce_name_pattern ]] || die "invalid BASE_IMAGE_PROJECT"
    base_family=${BASE_IMAGE_FAMILY:-pytorch-2-9-cu129-ubuntu-2404-nvidia-580}
    [[ $base_family =~ $gce_name_pattern ]] || die "invalid BASE_IMAGE_FAMILY"
    venv_root=${VENV_ROOT:-/opt/sublemma-venvs}
    while [[ $venv_root == */ && $venv_root != / ]]; do venv_root=${venv_root%/}; done
    [[ $venv_root == /* && $venv_root != / && $venv_root != *//* && $venv_root != */./* && $venv_root != */. && $venv_root != */../* && $venv_root != */.. ]] || die "invalid VENV_ROOT"
    [[ $venv_root != *$'\''* && $venv_root != *\"* && $venv_root != *$'\r'* && $venv_root != *$'\n'* ]] || die "invalid VENV_ROOT"

    startup_flags=()
    startup_script=
    receipt_file=
    cleanup_files() {
        if [[ -n $startup_script ]]; then rm -f -- "$startup_script"; fi
        if [[ -n $receipt_file ]]; then rm -f -- "$receipt_file"; fi
    }
    if "$no_ssh"; then
        receipt_uri=${PREBAKE_RECEIPT_GCS_URI:-}
        if [[ -n $receipt_uri ]]; then
            while [[ $receipt_uri == */ ]]; do receipt_uri=${receipt_uri%/}; done
            validate_uri "$receipt_uri" PREBAKE_RECEIPT_GCS_URI
        elif [[ -n ${SUBLEMMA_MODELS_BUCKET:-} ]]; then
            read_bucket
            receipt_uri="gs://$bucket/runs/prebake-${image_version}"
        else
            die "set PREBAKE_RECEIPT_GCS_URI or SUBLEMMA_MODELS_BUCKET for --no-ssh prebake"
        fi
        if "$dry_run"; then
            run_id='<run-id>'
            startup_script='<startup-script>'
        else
            run_id=$(python3 -c 'import secrets; print(secrets.token_hex(16))')
            startup_script=$(mktemp)
            trap cleanup_files EXIT
            write_startup_script >"$startup_script"
        fi
        startup_flags=(--metadata-from-file=startup-script="$startup_script")
    fi

    chosen_zone=
    exec 3>&1
    status=0
    for zone in "${zones[@]}"; do
        cmd=(gcloud compute instances create "$builder_vm"
            --project="$GCP_PROJECT" --zone="$zone" --machine-type="$machine"
            --provisioning-model=STANDARD --maintenance-policy=TERMINATE
            --image-project="$base_project" --image-family="$base_family"
            --boot-disk-size="${BOOT_DISK_SIZE:-100GB}" --boot-disk-type="${BOOT_DISK_TYPE:-pd-balanced}"
            --scopes=https://www.googleapis.com/auth/devstorage.read_write
            --metadata=install-nvidia-driver=True "${startup_flags[@]}" "${billing_flags[@]}")
        if "$dry_run"; then
            run "${cmd[@]}"
            continue
        fi
        status=0
        error=$( "${cmd[@]}" 2>&1 >&3 || { rc=$?; printf .; exit "$rc"; } ) || status=$?
        if ((status == 0)); then
            printf '%s' "$error" >&2
            chosen_zone=$zone
            break
        fi
        error=${error%.}
        printf '%s' "$error" >&2
        case ${error,,} in
            *quota*|*permission*|*denied*|*auth*|*forbidden*|*already*exist*) exit "$status" ;;
        esac
        missing_machine_type="machine type with name ('${machine,,}'|\"${machine,,}\"|${machine,,}) does not exist in zone ('${zone,,}'|\"${zone,,}\"|${zone,,})([^a-z0-9_-]|$)"
        machine_type_invalid_prefix="^[[:space:]]*(-[[:space:]]+)?invalid value for field 'resource\.machinetype':"
        gce_bullet_line="^[[:space:]]*-[[:space:]]+"
        is_missing_machine_type=false
        has_other_error=false
        while IFS= read -r line || [[ -n $line ]]; do
            line_lc=${line,,}
            if [[ $line_lc =~ $missing_machine_type ]]; then
                is_missing_machine_type=true
                # Remove only an anchored GCE resource.machineType prefix; any other
                # "invalid" token on this line remains fatal.
                if [[ $line_lc =~ $machine_type_invalid_prefix ]]; then
                    rest=${line_lc#"${BASH_REMATCH[0]}"}
                else
                    rest=$line_lc
                fi
                [[ $rest != *invalid* ]] || has_other_error=true
            elif [[ $line_lc == *invalid* || $line_lc =~ $gce_bullet_line ]]; then
                has_other_error=true
            fi
        done <<< "$error"
        if "$is_missing_machine_type" && ! "$has_other_error"; then
            continue
        fi
        [[ ${error,,} != *invalid* ]] || exit "$status"
        capacity='(^|[^A-Z0-9_])(ZONE_)?RESOURCE_POOL_EXHAUSTED(_WITH_DETAILS)?([^A-Z0-9_]|$)'
        if [[ ! $error =~ $capacity && $error != *"does not have enough resources available to fulfill the request"* ]]; then
            exit "$status"
        fi
    done
    if "$dry_run"; then
        chosen_zone=${zones[0]}
    elif [[ -z $chosen_zone ]]; then
        printf 'error: capacity exhausted in all zones (or machine type unavailable) (%s)\n' "$candidates" >&2
        exit "$status"
    fi

    builder_args=("$builder_vm" --project="$GCP_PROJECT" --zone="$chosen_zone")
    delete_cmd=(gcloud compute instances delete "${builder_args[@]}" --quiet "${billing_flags[@]}")
    if ! "$dry_run"; then
        trap '"${delete_cmd[@]}" || true; cleanup_files' EXIT
    fi

    if "$no_ssh"; then
        wait_for_prebake
    else
        # Build the remote install command with safely escaped venv_root.
        printf -v remote_venv '%q' "$venv_root"
        # Prevent unattended NVIDIA userspace upgrades from breaking NVML mid-run.
        remote_setup=$(cat <<'REMOTE_SETUP'
set -euo pipefail; sudo sh -c 'set -e; if command -v systemctl >/dev/null 2>&1; then for unit in apt-daily.timer apt-daily-upgrade.timer apt-daily.service apt-daily-upgrade.service unattended-upgrades.service; do systemctl stop "$unit" >/dev/null 2>&1 || true; done; for unit in apt-daily.timer apt-daily-upgrade.timer unattended-upgrades.service; do systemctl disable "$unit" >/dev/null 2>&1 || true; done; for unit in apt-daily.timer apt-daily-upgrade.timer apt-daily.service apt-daily-upgrade.service unattended-upgrades.service; do systemctl mask "$unit" >/dev/null 2>&1 || true; done; fi; if [ -d /etc/apt/apt.conf.d ] && [ -w /etc/apt/apt.conf.d ] && [ ! -L /etc/apt/apt.conf.d/20auto-upgrades ] && [ ! -d /etc/apt/apt.conf.d/20auto-upgrades ]; then tmp=$(mktemp /etc/apt/apt.conf.d/.20auto-upgrades.XXXXXX); trap "rm -f -- \"$tmp\"" 0; printf "%s\n%s\n" "$1" "$2" > "$tmp"; chmod 0644 "$tmp"; mv -f -T "$tmp" /etc/apt/apt.conf.d/20auto-upgrades; trap - 0; fi' sh 'APT::Periodic::Update-Package-Lists "0";' 'APT::Periodic::Unattended-Upgrade "0";'
REMOTE_SETUP
        )
        remote_setup+="; sudo apt-get update && sudo apt-get install -y python3.12-dev g++ python3.12-venv && sudo mkdir -p ${remote_venv} && sudo chown \"\$(id -u):\$(id -g)\" ${remote_venv} && python3.12 -m venv ${remote_venv}/serve && ${remote_venv}/serve/bin/python -m pip install --no-cache-dir vllm"
        run gcloud compute ssh "${builder_args[@]}" --command="$remote_setup" "${billing_flags[@]}"
        run gcloud compute instances stop "${builder_args[@]}" "${billing_flags[@]}"
    fi
    run gcloud compute images create "$image_name" \
        --project="$GCP_PROJECT" --source-disk="$builder_vm" --source-disk-zone="$chosen_zone" \
        --family="$image_family" \
        --description="Sublemma L4 prebaked serve-env (vLLM venv at ${venv_root}/serve)" "${billing_flags[@]}"
    if ! "$dry_run"; then
        cleanup_files
        trap - EXIT
    fi
    run "${delete_cmd[@]}"
    if ! "$dry_run"; then
        printf 'prebaked image created: %s (family: %s)\n' "$image_name" "$image_family"
    fi
fi
