#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

PINNED_RUST_BIN="/nix/store/zs89x63sd9q0rvrlb9f4bwg4v0ka7jfw-rust-default-1.96.0-nightly-2026-03-21/bin"
CLOUD_HYPERVISOR_BIN="${NOBLE_CLOUD_HYPERVISOR_BIN:-/run/current-system/sw/bin/cloud-hypervisor}"
QEMU_BIN="${NOBLE_QEMU_BIN:-/run/current-system/sw/bin/qemu-system-x86_64}"

VMM="cloud-hypervisor"
OUT_ELF="/tmp/noble-pure-os.elf"
REBUILD=0

usage() {
    cat <<'EOF'
Usage: scripts/run-pure-noble-os-chv.sh [OPTIONS]

Build and boot the 100% Pure Noble SSA OS (NOS-3: 0 lines of C11, 0 Clang,
0 ld.lld, 41,219 B Lean-proved Ring-0 kernel composing all 8 verified Pure
Noble OS kernels + tiny pure-Rust 4 KiB hardware W^X PVH trampoline)
interactively in Cloud Hypervisor 54.0 (default) or QEMU 11.1.2 KVM.

Options:
  --vmm <cloud-hypervisor|qemu>  Target VMM (default: cloud-hypervisor)
  --out <ELF>                    Output PVH ELF path (default: /tmp/noble-pure-os.elf)
  --rebuild                      Force rebuilding release noble-lower binary
  -h, --help                     Show this help message and exit

Type 'help' at the 'noble> ' prompt, or 'shutdown' to cleanly power off the VM.
EOF
}

while [[ $# -gt 0 ]]; do
    case "$1" in
        -h|--help)
            usage
            exit 0
            ;;
        --rebuild)
            REBUILD=1
            shift
            ;;
        --vmm)
            if [[ $# -lt 2 ]]; then
                echo "ERROR: --vmm requires an argument (cloud-hypervisor|qemu)" >&2
                exit 2
            fi
            VMM="$2"
            shift 2
            ;;
        --vmm=*)
            VMM="${1#--vmm=}"
            shift
            ;;
        --out)
            if [[ $# -lt 2 ]]; then
                echo "ERROR: --out requires a file path" >&2
                exit 2
            fi
            OUT_ELF="$2"
            shift 2
            ;;
        --out=*)
            OUT_ELF="${1#--out=}"
            shift
            ;;
        *)
            echo "ERROR: unknown option: $1 (try --help)" >&2
            exit 2
            ;;
    esac
done

case "${VMM}" in
    cloud-hypervisor|chv)
        VMM="cloud-hypervisor"
        ;;
    qemu|qemu-kvm)
        VMM="qemu"
        ;;
    *)
        echo "ERROR: unsupported --vmm '${VMM}' (expected cloud-hypervisor|qemu)" >&2
        exit 2
        ;;
esac

if [[ -d "${PINNED_RUST_BIN}" ]]; then
    export PATH="${PINNED_RUST_BIN}:${PATH}"
fi

TARGET_DIR="${CARGO_TARGET_DIR:-${REPO_ROOT}/target}"
NOBLE_LOWER_BIN="${NOBLE_LOWER_BIN:-${TARGET_DIR}/release/noble-lower}"

if [[ ${REBUILD} -eq 1 || ! -x "${NOBLE_LOWER_BIN}" ]]; then
    echo "[pure-noble-os] Building release noble-lower -> ${NOBLE_LOWER_BIN} ..." >&2
    CARGO_TARGET_DIR="${TARGET_DIR}" cargo build \
        --manifest-path "${REPO_ROOT}/Cargo.toml" \
        --bin noble-lower \
        --locked \
        --release \
        --quiet
    NOBLE_LOWER_BIN="${TARGET_DIR}/release/noble-lower"
fi

if [[ ! -x "${NOBLE_LOWER_BIN}" ]]; then
    echo "ERROR: noble-lower binary not executable: ${NOBLE_LOWER_BIN}" >&2
    exit 1
fi

echo "[pure-noble-os] Emitting 0-C11, 0-Clang, 0-ld.lld Pure Noble OS PVH ELF -> ${OUT_ELF} ..." >&2
"${NOBLE_LOWER_BIN}" build-pure-noble-os --out "${OUT_ELF}" >/dev/null

if [[ "${VMM}" == "cloud-hypervisor" ]]; then
    if [[ ! -x "${CLOUD_HYPERVISOR_BIN}" ]]; then
        echo "ERROR: cloud-hypervisor not found at ${CLOUD_HYPERVISOR_BIN}" >&2
        exit 1
    fi
    echo "[pure-noble-os] Booting in Cloud Hypervisor 54.0 (serial tty)..." >&2
    exec "${CLOUD_HYPERVISOR_BIN}" \
        --kernel "${OUT_ELF}" \
        --cpus boot=1 \
        --memory size=128M \
        --console off \
        --serial tty
else
    if [[ ! -x "${QEMU_BIN}" ]]; then
        echo "ERROR: qemu-system-x86_64 not found at ${QEMU_BIN}" >&2
        exit 1
    fi
    echo "[pure-noble-os] Booting in QEMU 11.1.2 KVM (serial nographic)..." >&2
    exec "${QEMU_BIN}" \
        -accel kvm \
        -cpu host \
        -m 128M \
        -nographic \
        -no-reboot \
        -kernel "${OUT_ELF}"
fi
