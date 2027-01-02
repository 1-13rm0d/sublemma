#!/usr/bin/env bash
set -euo pipefail

usage() {
    cat <<'HELP'
Usage: bootstrap_gpu_vm.sh (--provision | --bootstrap | --pull-model) [--dry-run]
  --provision  Create a Standard on-demand L4 VM only. Set GCP_PROJECT,
               VM_NAME and GCP_ZONE or comma-separated GCP_ZONES. A nonempty
               list takes priority, in order, on capacity errors or
               when the G2 machine type is unavailable in a zone.
               Optional MACHINE_TYPE, IMAGE_PROJECT, IMAGE_FAMILY,
               PREBAKED_IMAGE, PREBAKED_IMAGE_FAMILY, PREBAKED_IMAGE_PROJECT,
               BOOT_DISK_SIZE and BOOT_DISK_TYPE.
  --bootstrap  On the VM, install Triton headers and separate training and
               serving environments under VENV_ROOT (default $HOME/.venvs).
  --pull-model Pull model weights into MODEL_LOCAL_DIR from MODEL_GCS_URI (or
               SUBLEMMA_MODELS_BUCKET) with fail-closed SHA256SUMS
               verification (SHA256_JOBS=1..16, default 1).
               Set ALLOW_HF_FALLBACK=1 to fall back to
               HuggingFace (MODEL_REPO, optional HF_REVISION) if GCS pull
               fails or no GCS URI is configured. Never falls back on a
               SHA256SUMS mismatch or missing/malformed manifest.
  Optional BILLING_PROJECT adds --billing-project to local gcloud calls.
  --dry-run    Print shell-escaped commands without executing them.
  --help       Show this help.
HELP
}

die() { printf 'error: %s\n' "$*" >&2; exit 2; }
dry_run=false
mode=
for arg in "$@"; do
    case "$arg" in
        --help|-h) usage; exit 0 ;;
        --dry-run) dry_run=true ;;
        --provision|--bootstrap|--pull-model)
            [[ -z $mode ]] || die "choose one mode"
            mode=$arg ;;
        *) die "unsupported option $arg (Standard on-demand only)" ;;
    esac
done
[[ -n $mode ]] || die "expected --provision, --bootstrap, or --pull-model"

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

verify_sha256sums() {
    local dir=$1
    local manifest="$dir/SHA256SUMS"
    [[ -f $manifest && ! -L $manifest && -s $manifest ]] || die "missing, symlinked, or empty SHA256SUMS in $dir"
    local line path cur part
    local -a parts entries=()
    local -A seen=()
    while IFS= read -r line || [[ -n $line ]]; do
        [[ -n $line ]] || die "blank line in SHA256SUMS"
        [[ $line =~ ^[0-9a-f]{64}\ \ ([^[:space:]].*)$ ]] || die "malformed line in SHA256SUMS: $line"
        path=${BASH_REMATCH[1]}
        [[ $path != *$'\r'* && $path != /* && $path != . && $path != ./* && $path != */./* && $path != */. && $path != .. && $path != ../* && $path != */.. && $path != */../* && $path != *\\* && $path != SHA256SUMS ]] ||
            die "unsafe path in SHA256SUMS: $path"
        [[ -z ${seen[$path]+x} ]] || die "duplicate path in SHA256SUMS: $path"
        IFS=/ read -r -a parts <<<"$path"
        cur=$dir
        for ((i = 0; i < ${#parts[@]} - 1; i++)); do
            part=${parts[i]}
            cur="$cur/$part"
            [[ ! -L $cur && -d $cur ]] || die "missing or symlinked parent directory for: $path"
        done
        [[ -f "$dir/$path" && ! -L "$dir/$path" ]] || die "missing or symlinked model file: $path"
        seen[$path]=1
        entries+=("$line")
    done <"$manifest"
    ((${#entries[@]} > 0)) || die "no entries in SHA256SUMS"
    if ((sha256_jobs == 1)); then
        (cd -- "$dir" && sha256sum -c --strict SHA256SUMS) || die "SHA256SUMS verification failed in $dir"
    else
        printf '%s\0' "${entries[@]}" | (cd -- "$dir" &&
            xargs -0 -r -n 1 -P "$sha256_jobs" sh -c 'printf "%s\n" "$1" | sha256sum -c --strict -' _) ||
            die "SHA256SUMS verification failed in $dir"
    fi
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

if [[ $mode == --provision ]]; then
    : "${GCP_PROJECT:?set GCP_PROJECT}" "${VM_NAME:?set VM_NAME}"
    [[ $GCP_PROJECT =~ $gce_name_pattern ]] || die "invalid GCP_PROJECT"
    [[ $VM_NAME =~ $gce_name_pattern ]] || die "invalid VM_NAME"
    machine=${MACHINE_TYPE:-g2-standard-4}
    [[ $machine =~ ^g2-standard-[0-9]+$ ]] || die "expected a G2 L4 machine type"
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

    prebaked_image=${PREBAKED_IMAGE:-}
    prebaked_family=${PREBAKED_IMAGE_FAMILY:-}
    prebaked_project=${PREBAKED_IMAGE_PROJECT:-}
    if [[ -n $prebaked_image && -n $prebaked_family ]]; then
        die "set only one of PREBAKED_IMAGE or PREBAKED_IMAGE_FAMILY"
    fi
    if [[ -n $prebaked_project && ! $prebaked_project =~ $gce_name_pattern ]]; then
        die "invalid PREBAKED_IMAGE_PROJECT"
    fi
    image_flags=()
    if [[ -n $prebaked_image ]]; then
        if [[ $prebaked_image == projects/* ]]; then
            [[ -z $prebaked_project ]] || die "do not set PREBAKED_IMAGE_PROJECT with a full PREBAKED_IMAGE resource URI"
            full_img_pattern='^projects/[a-z]([-a-z0-9]*[a-z0-9])?/global/images/[a-z]([-a-z0-9]*[a-z0-9])?$'
            [[ $prebaked_image =~ $full_img_pattern ]] || die "invalid PREBAKED_IMAGE resource URI"
            image_flags=(--image="$prebaked_image")
        else
            [[ $prebaked_image =~ $gce_name_pattern ]] || die "invalid PREBAKED_IMAGE"
            image_flags=(--image-project="${prebaked_project:-$GCP_PROJECT}" --image="$prebaked_image")
        fi
    elif [[ -n $prebaked_family ]]; then
        [[ $prebaked_family =~ $gce_name_pattern ]] || die "invalid PREBAKED_IMAGE_FAMILY"
        image_flags=(--image-project="${prebaked_project:-$GCP_PROJECT}" --image-family="$prebaked_family")
    else
        [[ -z $prebaked_project ]] || die "PREBAKED_IMAGE_PROJECT requires PREBAKED_IMAGE or PREBAKED_IMAGE_FAMILY"
        image_flags=(
            --image-project="${IMAGE_PROJECT:-deeplearning-platform-release}"
            --image-family="${IMAGE_FAMILY:-pytorch-2-9-cu129-ubuntu-2404-nvidia-580}"
        )
    fi

    # Keep stdout live and preserve trailing newlines in captured stderr.
    exec 3>&1
    for zone in "${zones[@]}"; do
        cmd=(gcloud compute instances create "$VM_NAME"
            --project="$GCP_PROJECT" --zone="$zone" --machine-type="$machine"
            --provisioning-model=STANDARD --maintenance-policy=TERMINATE
            "${image_flags[@]}"
            --boot-disk-size="${BOOT_DISK_SIZE:-100GB}" --boot-disk-type="${BOOT_DISK_TYPE:-pd-balanced}"
            --scopes=https://www.googleapis.com/auth/devstorage.read_write
            --metadata=install-nvidia-driver=True "${billing_flags[@]}")
        if "$dry_run"; then
            run "${cmd[@]}"
            continue
        fi
        status=0
        error=$( "${cmd[@]}" 2>&1 >&3 || { rc=$?; printf .; exit "$rc"; } ) || status=$?
        if ((status == 0)); then
            printf '%s' "$error" >&2
            exit 0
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
    if ! "$dry_run"; then
        printf 'error: capacity exhausted in all zones (or machine type unavailable) (%s)\n' "$candidates" >&2
        exit "$status"
    fi
elif [[ $mode == --bootstrap ]]; then
    root=${VENV_ROOT:-"$HOME/.venvs"}
    [[ $root == /* ]] || die "VENV_ROOT must be absolute"
    # Prevent unattended NVIDIA userspace upgrades from breaking NVML mid-run.
    run sudo sh -c '
set -e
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
    tmp=$(mktemp /etc/apt/apt.conf.d/.20auto-upgrades.XXXXXX)
    if ! printf "%s
%s
" "$1" "$2" > "$tmp" ||
       ! chmod 0644 "$tmp" ||
       ! mv -f -T "$tmp" /etc/apt/apt.conf.d/20auto-upgrades; then
        rm -f -- "$tmp"
        exit 1
    fi
fi
' _ 'APT::Periodic::Update-Package-Lists "0";' 'APT::Periodic::Unattended-Upgrade "0";'
    run sudo apt-get update
    run sudo apt-get install -y python3.12-dev g++ python3.12-venv
    run python3.12 -m venv --system-site-packages "$root/train"
    run "$root/train/bin/python" -m pip install 'transformers>=4.51.3' peft==0.14.0 datasets==3.2.0 numpy scipy
    run "$root/train/bin/python" -c 'import torch; print(torch.__version__)'
    run python3.12 -m venv "$root/serve"
    run "$root/serve/bin/python" -m pip install vllm
else
    sha256_jobs=${SHA256_JOBS-1}
    [[ $sha256_jobs =~ ^([1-9]|1[0-6])$ ]] || die "invalid SHA256_JOBS (expected 1..16)"
    : "${MODEL_LOCAL_DIR:?set MODEL_LOCAL_DIR}"
    local_dir=$MODEL_LOCAL_DIR
    [[ $local_dir != -* ]] || die "invalid MODEL_LOCAL_DIR"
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
    allow_hf_fallback=false
    if is_truthy "${ALLOW_HF_FALLBACK:-0}"; then allow_hf_fallback=true; fi

    gcs_uri=${MODEL_GCS_URI:-}
    if [[ -n $gcs_uri ]]; then
        while [[ $gcs_uri == */ ]]; do gcs_uri=${gcs_uri%/}; done
    elif [[ -n ${SUBLEMMA_MODELS_BUCKET:-} ]]; then
        bucket=${SUBLEMMA_MODELS_BUCKET#gs://}
        while [[ $bucket == */ ]]; do bucket=${bucket%/}; done
        bucket_pattern='^[a-z0-9][a-z0-9._-]{1,220}[a-z0-9]$'
        [[ $bucket =~ $bucket_pattern ]] || die "invalid SUBLEMMA_MODELS_BUCKET"
        gcs_uri="gs://$bucket/models/${model_repo##*/}"
    fi
    if [[ -n $gcs_uri ]]; then
        gcs_uri_pattern='^gs://[a-z0-9][a-z0-9._-]{1,220}[a-z0-9](/[A-Za-z0-9._-]+)*$'
        [[ $gcs_uri =~ $gcs_uri_pattern && $gcs_uri != */./* && $gcs_uri != */. && $gcs_uri != */../* && $gcs_uri != */.. ]] || die "invalid MODEL_GCS_URI"
    elif ! "$allow_hf_fallback"; then
        die "set MODEL_GCS_URI or SUBLEMMA_MODELS_BUCKET (or ALLOW_HF_FALLBACK=1 for HuggingFace)"
    fi

    hf_cmd=("$hf_cli" download "$model_repo" --local-dir "$local_dir")
    if [[ -n $hf_revision ]]; then
        hf_cmd+=(--revision "$hf_revision")
    fi

    run mkdir -p -- "$local_dir"
    if [[ -n $gcs_uri ]]; then
        if "$dry_run"; then
            run gcloud storage rsync -r "$gcs_uri" "$local_dir" "${billing_flags[@]}"
            printf '# verify %q/SHA256SUMS with sha256sum -c --strict' "$local_dir"
            if ((sha256_jobs > 1)); then printf ' (jobs=%s)' "$sha256_jobs"; fi
            printf '\n'
            if "$allow_hf_fallback"; then
                printf '# fallback if GCS pull fails (never on SHA256SUMS error): '
                run "${hf_cmd[@]}"
            fi
            exit 0
        fi
        if gcloud storage rsync -r "$gcs_uri" "$local_dir" "${billing_flags[@]}"; then
            verify_sha256sums "$local_dir"
            exit 0
        fi
        if ! "$allow_hf_fallback"; then
            die "GCS pull failed from $gcs_uri and ALLOW_HF_FALLBACK is disabled"
        fi
        printf 'warning: GCS pull failed from %s; falling back to HuggingFace %s\n' "$gcs_uri" "$model_repo" >&2
    fi

    run "${hf_cmd[@]}"
fi
