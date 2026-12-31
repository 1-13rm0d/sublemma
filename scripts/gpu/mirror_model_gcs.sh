#!/usr/bin/env bash
set -euo pipefail

usage() {
    cat <<'HELP'
Usage: mirror_model_gcs.sh (--mirror-model | --prebake-image) [--dry-run]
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
  --dry-run        Print shell-escaped commands without executing them.
  --help           Show this help.
HELP
}

die() { printf 'error: %s\n' "$*" >&2; exit 2; }
dry_run=false
mode=
for arg in "$@"; do
    case "$arg" in
        --help|-h) usage; exit 0 ;;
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

if [[ $mode == --mirror-model ]]; then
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
        bucket=${SUBLEMMA_MODELS_BUCKET#gs://}
        while [[ $bucket == */ ]]; do bucket=${bucket%/}; done
        bucket_pattern='^[a-z0-9][a-z0-9._-]{1,220}[a-z0-9]$'
        [[ $bucket =~ $bucket_pattern ]] || die "invalid SUBLEMMA_MODELS_BUCKET"
        gcs_uri="gs://$bucket/models/${model_repo##*/}"
    else
        die "set MODEL_GCS_URI or SUBLEMMA_MODELS_BUCKET"
    fi
    gcs_uri_pattern='^gs://[a-z0-9][a-z0-9._-]{1,220}[a-z0-9](/[A-Za-z0-9._-]+)*$'
    [[ $gcs_uri =~ $gcs_uri_pattern && $gcs_uri != */./* && $gcs_uri != */. && $gcs_uri != */../* && $gcs_uri != */.. ]] || die "invalid MODEL_GCS_URI"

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
    run gcloud storage rsync -r --exclude='^(\.git|\.cache)/' "$staging_dir" "$gcs_uri"
    if ! "$dry_run"; then
        printf 'mirrored and verified: %s\n' "$gcs_uri"
    fi
else
    : "${GCP_PROJECT:?set GCP_PROJECT}"
    gce_name_pattern='^[a-z]([-a-z0-9]*[a-z0-9])?$'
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
    [[ $venv_root == /* ]] || die "VENV_ROOT must be absolute"
    [[ $venv_root != *$'\''* && $venv_root != *$'\n'* ]] || die "invalid VENV_ROOT"

    # Build the remote install command with safely escaped venv_root.
    printf -v remote_venv '%q' "$venv_root"
    remote_setup="set -euo pipefail; sudo apt-get update && sudo apt-get install -y python3.12-dev g++ python3.12-venv && sudo mkdir -p ${remote_venv} && sudo chown \"\$(id -u):\$(id -g)\" ${remote_venv} && python3.12 -m venv ${remote_venv}/serve && ${remote_venv}/serve/bin/python -m pip install --no-cache-dir vllm"

    if "$dry_run"; then
        chosen_zone=${zones[0]}
        for zone in "${zones[@]}"; do
            run gcloud compute instances create "$builder_vm" \
                --project="$GCP_PROJECT" --zone="$zone" --machine-type="$machine" \
                --provisioning-model=STANDARD --maintenance-policy=TERMINATE \
                --image-project="$base_project" --image-family="$base_family" \
                --boot-disk-size="${BOOT_DISK_SIZE:-100GB}" --boot-disk-type="${BOOT_DISK_TYPE:-pd-balanced}" \
                --scopes=https://www.googleapis.com/auth/devstorage.read_write \
                --metadata=install-nvidia-driver=True
        done
        run gcloud compute ssh "$builder_vm" --project="$GCP_PROJECT" --zone="$chosen_zone" \
            --command="$remote_setup"
        run gcloud compute instances stop "$builder_vm" --project="$GCP_PROJECT" --zone="$chosen_zone"
        run gcloud compute images create "$image_name" \
            --project="$GCP_PROJECT" --source-disk="$builder_vm" --source-disk-zone="$chosen_zone" \
            --family="$image_family" \
            --description="Sublemma L4 prebaked serve-env (vLLM venv at ${venv_root}/serve)"
        run gcloud compute instances delete "$builder_vm" --project="$GCP_PROJECT" --zone="$chosen_zone" --quiet
        exit 0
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
            --metadata=install-nvidia-driver=True)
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
            *quota*|*permission*|*denied*|*auth*|*forbidden*|*invalid*|*already*exist*) exit "$status" ;;
        esac
        capacity='(^|[^A-Z0-9_])(ZONE_)?RESOURCE_POOL_EXHAUSTED(_WITH_DETAILS)?([^A-Z0-9_]|$)'
        if [[ ! $error =~ $capacity && $error != *"does not have enough resources available to fulfill the request"* ]]; then
            exit "$status"
        fi
    done
    if [[ -z $chosen_zone ]]; then
        printf 'error: capacity exhausted in all zones (%s)\n' "$candidates" >&2
        exit "$status"
    fi

    cleanup_builder() {
        gcloud compute instances delete "$builder_vm" --project="$GCP_PROJECT" --zone="$chosen_zone" --quiet || true
    }
    trap cleanup_builder EXIT

    gcloud compute ssh "$builder_vm" --project="$GCP_PROJECT" --zone="$chosen_zone" \
        --command="$remote_setup"
    gcloud compute instances stop "$builder_vm" --project="$GCP_PROJECT" --zone="$chosen_zone"
    gcloud compute images create "$image_name" \
        --project="$GCP_PROJECT" --source-disk="$builder_vm" --source-disk-zone="$chosen_zone" \
        --family="$image_family" \
        --description="Sublemma L4 prebaked serve-env (vLLM venv at ${venv_root}/serve)"
    trap - EXIT
    gcloud compute instances delete "$builder_vm" --project="$GCP_PROJECT" --zone="$chosen_zone" --quiet
    printf 'prebaked image created: %s (family: %s)\n' "$image_name" "$image_family"
fi
