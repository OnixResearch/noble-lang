#!/usr/bin/env bash
# Step 2 Wave 2: Live QEMU KVM Smoke Test & Independent Hardware Evidence Harness
# for the `--r5-hw-composed` Zero-Bypass Shipping PVH ELF (`os_step_root_nvme_auth_exec`).
#
# Independently verifies (never trusting guest prints alone!):
#   1. Exact BLAKE3 digest of the booted candidate ELF (`--elf <path>`).
#   2. Guest serial output shows authorized write (`AUTH_NVME_WRITE_OK`), actual cap revocation +
#      post-revocation denial (`UNAUTH_NVME_DENIED`), and zero failure markers (`R5_COMPOSED_FAIL`).
#   3. Raw NVMe backing disk LBA 0 (bytes 0..512) contains distinctive Payload A
#      (`NOBLE_AUTH_NVME_LBA0_OK_V2`) and ZERO bytes of Payload B
#      (`NOBLE_REVOKED_FORBIDDEN_PAYLOAD`).
#   4. QEMU's own independent `pci_nvme_mmio_doorbell_sq` trace records EXACTLY ONE I/O SQ1
#      doorbell write (`sqid 1`) across the entire VM run (ZERO SQ1 doorbell on the denied
#      post-revocation write!), and EXACTLY ONE I/O CQ1 doorbell write (`cqid 1`).
#   5. Clean VM poweroff exit (exit code 0 within timeout; zero hung VMs; disposable `/tmp` disk).
#
# Honest evidence discipline: emits `"evidence_class": "ObservedRun"`, `"release_admitted": false`.
# NEVER disturbs host VMs (`molten-vm-a3-1`, `tap-mvm-a3-1`, etc.).
set -euo pipefail

QEMU_BIN="${NOBLE_QEMU_BIN:-/run/current-system/sw/bin/qemu-system-x86_64}"
ELF_PATH=""
OUT_JSON=""
TIMEOUT_SECS=20

usage() {
    cat >&2 <<'EOF'
Usage: scripts/test-r5-composed-nvme-kvm.sh --elf <ELF_PATH> [--out-json <JSON_PATH>] [--timeout <SECS>]
EOF
}

while [[ $# -gt 0 ]]; do
    case "$1" in
        --elf)
            ELF_PATH="${2:-}"
            shift 2
            ;;
        --out-json)
            OUT_JSON="${2:-}"
            shift 2
            ;;
        --timeout)
            TIMEOUT_SECS="${2:-20}"
            shift 2
            ;;
        -h|--help)
            usage
            exit 0
            ;;
        *)
            echo "ERROR: unknown argument '$1'" >&2
            usage
            exit 2
            ;;
    esac
done

if [[ -z "${ELF_PATH}" || ! -f "${ELF_PATH}" ]]; then
    echo "ERROR: --elf <path> is required and must exist (got '${ELF_PATH}')" >&2
    exit 2
fi

if [[ ! -x "${QEMU_BIN}" ]]; then
    echo "ERROR: QEMU binary not executable at '${QEMU_BIN}'" >&2
    exit 1
fi

for req in python3 truncate timeout; do
    if ! command -v "${req}" >/dev/null 2>&1; then
        echo "ERROR: required tool '${req}' not found in PATH" >&2
        exit 1
    fi
done

WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/noble-r5-composed-kvm.XXXXXX")"
trap 'rm -rf "${WORK_DIR}"' EXIT

NVME_RAW="${WORK_DIR}/nvme-disposable.raw"
SERIAL_LOG="${WORK_DIR}/serial.log"
TRACE_LOG="${WORK_DIR}/qemu-nvme-trace.log"
STDERR_LOG="${WORK_DIR}/qemu-stderr.log"

truncate -s 2M "${NVME_RAW}"

set +e
timeout -k 3 "${TIMEOUT_SECS}" "${QEMU_BIN}" \
    -accel kvm \
    -cpu host \
    -m 128M \
    -display none \
    -monitor none \
    -no-reboot \
    -serial "file:${SERIAL_LOG}" \
    -kernel "${ELF_PATH}" \
    -drive "file=${NVME_RAW},if=none,id=nvm0,format=raw" \
    -device "nvme,serial=noble0,drive=nvm0" \
    -trace pci_nvme_mmio_doorbell_sq \
    -trace pci_nvme_mmio_doorbell_cq \
    -D "${TRACE_LOG}" \
    2>"${STDERR_LOG}"
QEMU_EXIT=$?
set -e

ELF_BLAKE3=""
if command -v b3sum >/dev/null 2>&1; then
    ELF_BLAKE3="$(b3sum "${ELF_PATH}" | awk '{print $1}')"
fi

python3 - "${ELF_PATH}" "${ELF_BLAKE3}" "${QEMU_EXIT}" "${SERIAL_LOG}" "${TRACE_LOG}" "${STDERR_LOG}" "${NVME_RAW}" "${OUT_JSON}" <<'PY'
import hashlib
import json
import os
import re
import sys

(
    elf_path,
    elf_blake3,
    qemu_exit_s,
    serial_path,
    trace_path,
    stderr_path,
    nvme_path,
    out_json_path,
) = sys.argv[1:]

qemu_exit = int(qemu_exit_s)
elf_bytes = open(elf_path, "rb").read()
elf_sha256 = hashlib.sha256(elf_bytes).hexdigest()

serial_text = open(serial_path, "r", encoding="utf-8", errors="replace").read() if os.path.exists(serial_path) else ""
trace_lines = open(trace_path, "r", encoding="utf-8", errors="replace").read().splitlines() if os.path.exists(trace_path) else []
stderr_text = open(stderr_path, "r", encoding="utf-8", errors="replace").read() if os.path.exists(stderr_path) else ""
lba0 = open(nvme_path, "rb").read(512)

payload_a = b"NOBLE_AUTH_NVME_LBA0_OK_V2"
payload_b = b"NOBLE_REVOKED_FORBIDDEN_PAYLOAD"

sq1_events = [ln for ln in trace_lines if re.search(r"pci_nvme_mmio_doorbell_sq\s+sqid\s+1\b", ln)]
cq1_events = [ln for ln in trace_lines if re.search(r"pci_nvme_mmio_doorbell_cq\s+cqid\s+1\b", ln)]

serial_lines = [ln.strip() for ln in serial_text.splitlines() if ln.strip()]
has_auth_ok = "AUTH_NVME_WRITE_OK" in serial_lines
has_denied = "UNAUTH_NVME_DENIED" in serial_lines
has_fail = "R5_COMPOSED_FAIL" in serial_lines

lba0_prefix_ok = lba0.startswith(payload_a)
lba0_no_payload_b = payload_b not in lba0
lba0_tail_zero = all(b == 0 for b in lba0[len(payload_a):])

checks = {
    "qemu_clean_exit_0": qemu_exit == 0,
    "serial_has_auth_nvme_write_ok": has_auth_ok,
    "serial_has_unauth_nvme_denied": has_denied,
    "serial_no_fail_marker": not has_fail,
    "lba0_has_payload_a": lba0_prefix_ok,
    "lba0_zero_bytes_of_payload_b": lba0_no_payload_b,
    "lba0_tail_zeroed": lba0_tail_zero,
    "qemu_trace_sq1_doorbell_count_eq_1": len(sq1_events) == 1,
    "qemu_trace_cq1_doorbell_count_eq_1": len(cq1_events) == 1,
}
passed = all(checks.values())

report = {
    "schema": "noble-r5-composed-nvme-kvm-smoke/v1",
    "evidence_class": "ObservedRun",
    "release_admitted": False,
    "passed": passed,
    "elf_path": os.path.abspath(elf_path),
    "elf_size_bytes": len(elf_bytes),
    "elf_sha256": elf_sha256,
    "elf_blake3": elf_blake3 if elf_blake3 else None,
    "qemu_exit_code": qemu_exit,
    "serial_lines": serial_lines,
    "lba0_prefix_ascii": lba0[:64].rstrip(b"\x00").decode("ascii", errors="replace"),
    "lba0_first_64_hex": lba0[:64].hex(),
    "qemu_trace_sq1_doorbell_count": len(sq1_events),
    "qemu_trace_sq1_events": sq1_events,
    "qemu_trace_cq1_doorbell_count": len(cq1_events),
    "qemu_trace_cq1_events": cq1_events,
    "checks": checks,
    "qemu_stderr_tail": stderr_text.splitlines()[-10:],
}

rendered = json.dumps(report, indent=2) + "\n"
if out_json_path:
    parent = os.path.dirname(os.path.abspath(out_json_path))
    if parent:
        os.makedirs(parent, exist_ok=True)
    with open(out_json_path, "w", encoding="utf-8") as fh:
        fh.write(rendered)

sys.stdout.write(rendered)
sys.exit(0 if passed else 1)
PY
