#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

PINNED_RUST_BIN="/nix/store/zs89x63sd9q0rvrlb9f4bwg4v0ka7jfw-rust-default-1.96.0-nightly-2026-03-21/bin"
CLOUD_HYPERVISOR_BIN="${NOBLE_CLOUD_HYPERVISOR_BIN:-/run/current-system/sw/bin/cloud-hypervisor}"
QEMU_BIN="${NOBLE_QEMU_BIN:-/run/current-system/sw/bin/qemu-system-x86_64}"
CLANG_BIN="${NOBLE_CLANG_BIN:-/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang}"
LLD_BIN="${NOBLE_LLD_BIN:-/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/ld.lld}"

VMM="cloud-hypervisor"
OUT_ELF="/tmp/noble-os-chv.elf"
OUT_ELF_EXPLICIT=0
NO_NET=0
REBUILD=0
TAP_NAME="${NOBLE_OS_TAP:-tap0}"
GUEST_MAC="${NOBLE_OS_MAC:-52:54:00:12:34:56}"
QEMU_SHELL_PORT="${NOBLE_OS_QEMU_SHELL_PORT:-2323}"
QEMU_RESP_PORT="${NOBLE_OS_QEMU_RESP_PORT:-6379}"
DISK_PATH="${NOBLE_OS_DISK:-/tmp/noble-os-disk.img}"
DISK_SIZE_BYTES=$((4 * 1024 * 1024))
NO_DISK=0

usage() {
    cat <<'EOF'
Usage: scripts/run-noble-os-chv.sh [OPTIONS]

Build and boot bare-metal Noble OS (Ring-0 PVH microkernel, 9 PCC-verified
kernels, 256-entry IDT, 7 SIPs, Redox-style scheme bus incl. blk: + fs:,
persistent VirtIO-blk BLAKE3 content-addressed filesystem, interactive serial +
TCP 2323 shell + TCP 6379 RESP2 KV server) interactively in Cloud Hypervisor
54.0 (default) or QEMU KVM.

Options:
  --vmm <cloud-hypervisor|qemu>  Target VMM (default: cloud-hypervisor)
  --out <ELF>                    Output PVH ELF path (default: /tmp/noble-os-chv.elf,
                                 or /tmp/noble-os-qemu.elf when --vmm qemu)
  --no-net                       Disable VirtIO networking (serial-only console)
  --disk <PATH>                  Raw VirtIO-blk disk image for the persistent fs:
                                 (default: /tmp/noble-os-disk.img; a 4 MiB sparse
                                 raw image is created automatically if missing)
  --no-disk                      Do not attach a VirtIO-blk disk (fs: unmounted)
  --rebuild                      Force rebuilding release noble-lower binary
  -h, --help                     Show this help message and exit

Networking:
  - cloud-hypervisor: attaches tap0 (172.16.2.54:2323 shell, 172.16.2.54:6379 RESP2)
    automatically when tap0 is present; falls back to serial-only if absent.
  - qemu: attaches user-mode VirtIO 1.0 net with hostfwd on
    127.0.0.1:2323 (shell) and 127.0.0.1:6379 (RESP2) unless --no-net.

Storage:
  - cloud-hypervisor: --disk path=<PATH>,image_type=raw
  - qemu: -drive file=<PATH>,format=raw,if=none,id=d0
          -device virtio-blk-pci,drive=d0,disable-legacy=on
  A blank (all-zero) disk is auto-formatted as NOBLCAFS on first boot; files
  written with 'write <name> <text>' persist across reboots on the same image.

Type 'help' at the 'noble> ' prompt, or 'shutdown' to cleanly power off the VM.
EOF
}

while [[ $# -gt 0 ]]; do
    case "$1" in
        -h|--help)
            usage
            exit 0
            ;;
        --no-net)
            NO_NET=1
            shift
            ;;
        --rebuild)
            REBUILD=1
            shift
            ;;
        --no-disk)
            NO_DISK=1
            shift
            ;;
        --disk)
            if [[ $# -lt 2 ]]; then
                echo "ERROR: --disk requires a file path" >&2
                exit 2
            fi
            DISK_PATH="$2"
            shift 2
            ;;
        --disk=*)
            DISK_PATH="${1#--disk=}"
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
            OUT_ELF_EXPLICIT=1
            shift 2
            ;;
        --out=*)
            OUT_ELF="${1#--out=}"
            OUT_ELF_EXPLICIT=1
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
        if [[ ${OUT_ELF_EXPLICIT} -eq 0 ]]; then
            OUT_ELF="/tmp/noble-os-qemu.elf"
        fi
        ;;
    *)
        echo "ERROR: unsupported --vmm '${VMM}' (expected cloud-hypervisor|qemu)" >&2
        exit 2
        ;;
esac

if [[ ${NO_DISK} -eq 0 ]]; then
    if [[ -z "${DISK_PATH}" ]]; then
        echo "ERROR: --disk path must not be empty (use --no-disk to disable storage)" >&2
        exit 2
    fi
    if [[ ! -e "${DISK_PATH}" ]]; then
        mkdir -p "$(dirname "${DISK_PATH}")"
        truncate -s "${DISK_SIZE_BYTES}" "${DISK_PATH}"
        echo "[noble-os] Created 4 MiB sparse raw disk image: ${DISK_PATH}" >&2
    elif [[ ! -f "${DISK_PATH}" ]]; then
        echo "ERROR: --disk path is not a regular file: ${DISK_PATH}" >&2
        exit 2
    fi
fi

if [[ -d "${PINNED_RUST_BIN}" ]]; then
    export PATH="${PINNED_RUST_BIN}:${PATH}"
fi

TARGET_DIR="${CARGO_TARGET_DIR:-${REPO_ROOT}/target}"
NOBLE_LOWER_BIN="${NOBLE_LOWER_BIN:-${TARGET_DIR}/release/noble-lower}"

if [[ ${REBUILD} -eq 1 || ! -x "${NOBLE_LOWER_BIN}" ]]; then
    echo "[noble-os] Building release noble-lower -> ${NOBLE_LOWER_BIN} ..." >&2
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

BUILD_ARGS=(
    build-noble-os
    --out "${OUT_ELF}"
    --vmm "${VMM}"
)
if [[ -x "${CLANG_BIN}" ]]; then
    BUILD_ARGS+=(--clang "${CLANG_BIN}")
fi
if [[ -x "${LLD_BIN}" ]]; then
    BUILD_ARGS+=(--lld "${LLD_BIN}")
fi

echo "[noble-os] Building Noble OS PVH ELF (${VMM}) -> ${OUT_ELF} ..." >&2
"${NOBLE_LOWER_BIN}" "${BUILD_ARGS[@]}" >/dev/null

if [[ "${VMM}" == "cloud-hypervisor" ]]; then
    if [[ ! -x "${CLOUD_HYPERVISOR_BIN}" ]]; then
        echo "ERROR: cloud-hypervisor not found at ${CLOUD_HYPERVISOR_BIN}" >&2
        exit 1
    fi

    CH_ARGS=(
        --kernel "${OUT_ELF}"
        --cpus boot=1
        --memory size=128M
        --serial tty
        --console off
    )

    if [[ ${NO_NET} -eq 0 ]] && [[ -d "/sys/class/net/${TAP_NAME}" ]]; then
        CH_ARGS+=(--net "tap=${TAP_NAME},mac=${GUEST_MAC},offload_tso=off,offload_ufo=off,offload_csum=off")
        echo "[noble-os] Booting in Cloud Hypervisor with ${TAP_NAME} (TCP shell: 172.16.2.54:2323 | RESP2: 172.16.2.54:6379)" >&2
    else
        if [[ ${NO_NET} -eq 0 ]]; then
            echo "[noble-os] Note: network interface '${TAP_NAME}' not present; falling back to serial-only mode." >&2
        else
            echo "[noble-os] Booting in Cloud Hypervisor (serial-only mode, --no-net)." >&2
        fi
    fi

    if [[ ${NO_DISK} -eq 0 ]]; then
        CH_ARGS+=(--disk "path=${DISK_PATH},image_type=raw")
        echo "[noble-os] Attaching VirtIO-blk disk: ${DISK_PATH}" >&2
    else
        echo "[noble-os] No VirtIO-blk disk attached (--no-disk)." >&2
    fi

    exec "${CLOUD_HYPERVISOR_BIN}" "${CH_ARGS[@]}"
else
    if [[ ! -x "${QEMU_BIN}" ]]; then
        echo "ERROR: qemu-system-x86_64 not found at ${QEMU_BIN}" >&2
        exit 1
    fi

    QEMU_ARGS=(
        -enable-kvm
        -cpu host
        -m 128M
        -nographic
        -no-reboot
        -kernel "${OUT_ELF}"
    )

    if [[ ${NO_NET} -eq 0 ]]; then
        QEMU_ARGS+=(
            -netdev "user,id=n0,hostfwd=tcp:127.0.0.1:${QEMU_SHELL_PORT}-:2323,hostfwd=tcp:127.0.0.1:${QEMU_RESP_PORT}-:6379"
            -device virtio-net-pci,disable-legacy=on,netdev=n0
        )
        echo "[noble-os] Booting in QEMU KVM (TCP shell: 127.0.0.1:${QEMU_SHELL_PORT} | RESP2: 127.0.0.1:${QEMU_RESP_PORT})" >&2
    else
        echo "[noble-os] Booting in QEMU KVM (serial-only mode, --no-net)." >&2
    fi

    if [[ ${NO_DISK} -eq 0 ]]; then
        QEMU_ARGS+=(
            -drive "file=${DISK_PATH},format=raw,if=none,id=d0"
            -device virtio-blk-pci,drive=d0,disable-legacy=on
        )
        echo "[noble-os] Attaching VirtIO-blk disk: ${DISK_PATH}" >&2
    else
        echo "[noble-os] No VirtIO-blk disk attached (--no-disk)." >&2
    fi

    exec "${QEMU_BIN}" "${QEMU_ARGS[@]}"
fi
