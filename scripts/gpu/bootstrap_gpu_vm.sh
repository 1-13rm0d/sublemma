#!/usr/bin/env bash
set -euo pipefail

usage() {
    cat <<'HELP'
Usage: bootstrap_gpu_vm.sh (--provision | --bootstrap) [--dry-run]
  --provision  Create a Standard on-demand L4 VM only. Set GCP_PROJECT,
               VM_NAME and GCP_ZONE or comma-separated GCP_ZONES. A nonempty
               list takes priority, in order, on capacity errors only.
               Optional MACHINE_TYPE, IMAGE_PROJECT,
               IMAGE_FAMILY, BOOT_DISK_SIZE and BOOT_DISK_TYPE.
  --bootstrap  On the VM, install Triton headers and separate training and
               serving environments under VENV_ROOT (default $HOME/.venvs).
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
        --provision|--bootstrap)
            [[ -z $mode ]] || die "choose one mode"
            mode=$arg ;;
        *) die "unsupported option $arg (Standard on-demand only)" ;;
    esac
done
[[ -n $mode ]] || die "expected --provision or --bootstrap"

run() {
    if "$dry_run"; then
        printf '%q ' "$@"
        printf '\n'
    else
        "$@"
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

if [[ $mode == --provision ]]; then
    : "${GCP_PROJECT:?set GCP_PROJECT}" "${VM_NAME:?set VM_NAME}"
    [[ $VM_NAME =~ ^[a-z]([-a-z0-9]*[a-z0-9])?$ ]] || die "invalid VM_NAME"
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

    # Keep stdout live and preserve trailing newlines in captured stderr.
    exec 3>&1
    for zone in "${zones[@]}"; do
        cmd=(gcloud compute instances create "$VM_NAME"
            --project="$GCP_PROJECT" --zone="$zone" --machine-type="$machine"
            --provisioning-model=STANDARD --maintenance-policy=TERMINATE
            --image-project="${IMAGE_PROJECT:-deeplearning-platform-release}"
            --image-family="${IMAGE_FAMILY:-pytorch-2-9-cu129-ubuntu-2404-nvidia-580}"
            --boot-disk-size="${BOOT_DISK_SIZE:-100GB}" --boot-disk-type="${BOOT_DISK_TYPE:-pd-balanced}"
            --scopes=https://www.googleapis.com/auth/devstorage.read_write
            --metadata=install-nvidia-driver=True)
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
            *quota*|*permission*|*denied*|*auth*|*forbidden*|*invalid*|*already*exist*) exit "$status" ;;
        esac
        capacity='(^|[^A-Z0-9_])(ZONE_)?RESOURCE_POOL_EXHAUSTED(_WITH_DETAILS)?([^A-Z0-9_]|$)'
        if [[ ! $error =~ $capacity && $error != *"does not have enough resources available to fulfill the request"* ]]; then
            exit "$status"
        fi
    done
    if ! "$dry_run"; then
        printf 'error: capacity exhausted in all zones (%s)\n' "$candidates" >&2
        exit "$status"
    fi
else
    root=${VENV_ROOT:-"$HOME/.venvs"}
    [[ $root == /* ]] || die "VENV_ROOT must be absolute"
    run sudo apt-get update
    run sudo apt-get install -y python3.12-dev g++ python3.12-venv
    run python3.12 -m venv --system-site-packages "$root/train"
    run "$root/train/bin/python" -m pip install 'transformers>=4.51.3' peft==0.14.0 datasets==3.2.0 numpy scipy
    run "$root/train/bin/python" -c 'import torch; print(torch.__version__)'
    run python3.12 -m venv "$root/serve"
    run "$root/serve/bin/python" -m pip install vllm
fi
