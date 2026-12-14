#!/usr/bin/env bash
# Step 2: Live QEMU KVM Smoke Test & Immutable Post-Admission ObservedRun Harness
# for the `--r5-hw-composed` Zero-Bypass Shipping PVH ELF (`os_step_root_nvme_auth_exec`).
#
# Independently verifies (never trusting guest prints alone!):
#   1. Copies `--elf` ONCE to a private read-only (`0400`) file, hashes `elf_blake3_pre` and
#      `elf_sha256_pre` BEFORE launching QEMU on that exact read-only copy, and re-hashes
#      `elf_blake3_post` and `elf_sha256_post` AFTER QEMU exits asserting `pre == post`.
#   2. When `--replay-admission` (requiring `--noble-pcc-bin <path>`, optional `--olean-dir <dir>`)
#      is provided, executes `noble-pcc verify-release-profile --profile r5-hw-composed-authorized-nvme
#      --elf <BOOT_ELF> --require-live-replay` DIRECTLY against the exact private `0400` boot copy
#      BEFORE launching QEMU, and verifies fail-closed that the live-replayed JSON has
#      `admitted == true`, `passed == true`, `live_replayed == true`, `image_blake3 == elf_blake3_pre`,
#      pinned Step 2 dossier + detached approval digests, closed 4-child theorem name, and a
#      digest-verified v2 triple-kernel `release_receipt`. ONLY a live replay on `<BOOT_ELF>` can
#      set `"release_admitted": true` and `"admission_replayed_on_boot_copy": true`!
#      When `--admitted-receipt <json>` is passed WITHOUT `--replay-admission`, this script checks
#      the external JSON digest (`external_receipt_digest_matched`) but NEVER sets
#      `"release_admitted": true` (closing caller-JSON spoofing).
#   3. Records `git_commit` (`git rev-parse HEAD`) and `noble_pcc_sha256` (when `--noble-pcc-bin`
#      is provided) in the emitted `ObservedRun` JSON.
#   4. When `--noble-pcc-bin <path>` (or `--verify-tamper-control`) is provided, flips 1 bit in
#      the linked root range (`offset 8192 + 17`) on a temporary copy and asserts `noble-pcc`
#      fails closed with `E_LOADER_RANGE_BLAKE3_MISMATCH`.
#   5. Guest serial output shows authorized write (`AUTH_NVME_WRITE_OK`), actual cap revocation +
#      post-revocation denial (`UNAUTH_NVME_DENIED`), and zero failure markers (`R5_COMPOSED_FAIL`).
#   6. Raw NVMe backing disk LBA 0 (bytes 0..512) contains distinctive Payload A
#      (`NOBLE_AUTH_NVME_LBA0_OK_V2`) and ZERO bytes of Payload B (`NOBLE_REVOKED_FORBIDDEN_PAYLOAD`).
#   7. QEMU's own independent `pci_nvme_mmio_doorbell_sq` / `cq` trace records EXACTLY ONE I/O SQ1
#      doorbell write (`sqid 1`) and EXACTLY ONE I/O CQ1 doorbell write (`cqid 1`).
#   8. Clean VM poweroff exit (exit code 0 within timeout; zero hung VMs; disposable `/tmp` disk).
#
# Honest evidence discipline: always emits `"evidence_class": "ObservedRun"`.
# NEVER disturbs host VMs (`molten-vm-a3-1`, `tap-mvm-a3-1`, etc.).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

QEMU_BIN="${NOBLE_QEMU_BIN:-/run/current-system/sw/bin/qemu-system-x86_64}"
PROFILE="r5-hw-composed-authorized-nvme"
CANDIDATE_NVME_SSA=""
ELF_PATH=""
OUT_JSON=""
ADMITTED_RECEIPT=""
NOBLE_PCC_BIN=""
REPLAY_ADMISSION=0
OLEAN_DIR=""
VERIFY_TAMPER_CONTROL=0
TIMEOUT_SECS=20

usage() {
    cat >&2 <<'EOF'
Usage: scripts/test-r5-composed-nvme-kvm.sh \
  --elf <ELF_PATH> \
  [--profile <r5-hw-composed-authorized-nvme|r5-hw-authorized-nvme-submit>] \
  [--candidate-nvme-ssa <CANDIDATE_NSSA_PATH>] \
  [--admitted-receipt <ADMISSION_JSON>] \
  [--noble-pcc-bin <NOBLE_PCC_BIN>] \
  [--replay-admission] \
  [--olean-dir <OLEAN_DIR>] \
  [--verify-tamper-control] \
  [--out-json <JSON_PATH>] \
  [--timeout <SECS>]
EOF
}

while [[ $# -gt 0 ]]; do
    case "$1" in
        --profile)
            PROFILE="${2:-}"
            shift 2
            ;;
        --candidate-nvme-ssa)
            CANDIDATE_NVME_SSA="${2:-}"
            shift 2
            ;;
        --elf)
            ELF_PATH="${2:-}"
            shift 2
            ;;
        --admitted-receipt)
            ADMITTED_RECEIPT="${2:-}"
            shift 2
            ;;
        --noble-pcc-bin)
            NOBLE_PCC_BIN="${2:-}"
            shift 2
            ;;
        --replay-admission)
            REPLAY_ADMISSION=1
            shift 1
            ;;
        --olean-dir)
            OLEAN_DIR="${2:-}"
            shift 2
            ;;
        --verify-tamper-control)
            VERIFY_TAMPER_CONTROL=1
            shift 1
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

case "${PROFILE}" in
    r5-hw-composed-authorized-nvme|r5-hw-authorized-nvme-submit)
        ;;
    *)
        echo "ERROR: unsupported --profile '${PROFILE}' (expected r5-hw-composed-authorized-nvme or r5-hw-authorized-nvme-submit)" >&2
        exit 2
        ;;
esac

if [[ -z "${ELF_PATH}" || ! -f "${ELF_PATH}" ]]; then
    echo "ERROR: --elf <path> is required and must exist (got '${ELF_PATH}')" >&2
    exit 2
fi

if [[ -n "${ADMITTED_RECEIPT}" && ! -f "${ADMITTED_RECEIPT}" ]]; then
    echo "ERROR: --admitted-receipt <path> does not exist (got '${ADMITTED_RECEIPT}')" >&2
    exit 2
fi

if [[ -n "${NOBLE_PCC_BIN}" ]]; then
    if [[ ! -x "${NOBLE_PCC_BIN}" ]]; then
        echo "ERROR: --noble-pcc-bin is not executable (got '${NOBLE_PCC_BIN}')" >&2
        exit 2
    fi
    VERIFY_TAMPER_CONTROL=1
elif [[ "${VERIFY_TAMPER_CONTROL}" -eq 1 || "${REPLAY_ADMISSION}" -eq 1 ]]; then
    echo "ERROR: --replay-admission and --verify-tamper-control require --noble-pcc-bin <path>" >&2
    exit 2
fi

if [[ "${PROFILE}" == "r5-hw-authorized-nvme-submit" && ( "${REPLAY_ADMISSION}" -eq 1 || "${VERIFY_TAMPER_CONTROL}" -eq 1 ) ]]; then
    if [[ -z "${CANDIDATE_NVME_SSA}" || ! -f "${CANDIDATE_NVME_SSA}" ]]; then
        echo "ERROR: --profile r5-hw-authorized-nvme-submit requires existing --candidate-nvme-ssa <path> (got '${CANDIDATE_NVME_SSA}')" >&2
        exit 2
    fi
elif [[ -n "${CANDIDATE_NVME_SSA}" && ! -f "${CANDIDATE_NVME_SSA}" ]]; then
    echo "ERROR: --candidate-nvme-ssa <path> does not exist (got '${CANDIDATE_NVME_SSA}')" >&2
    exit 2
fi

if [[ -n "${OLEAN_DIR}" ]]; then
    if [[ "${REPLAY_ADMISSION}" -ne 1 && "${VERIFY_TAMPER_CONTROL}" -ne 1 ]]; then
        echo "ERROR: --olean-dir requires --replay-admission or --verify-tamper-control" >&2
        exit 2
    fi
    if [[ ! -d "${OLEAN_DIR}" ]]; then
        echo "ERROR: --olean-dir does not exist or is not a directory (got '${OLEAN_DIR}')" >&2
        exit 2
    fi
fi

if [[ ! -x "${QEMU_BIN}" ]]; then
    echo "ERROR: QEMU binary not executable at '${QEMU_BIN}'" >&2
    exit 1
fi

for req in python3 truncate timeout git; do
    if ! command -v "${req}" >/dev/null 2>&1; then
        echo "ERROR: required tool '${req}' not found in PATH" >&2
        exit 1
    fi
done

resolve_noble_tools_bin() {
    if [[ -n "${NOBLE_TOOLS_BIN:-}" && -x "${NOBLE_TOOLS_BIN}" ]]; then
        printf '%s\n' "${NOBLE_TOOLS_BIN}"
        return 0
    fi
    local cand
    for cand in \
        "${REPO_ROOT}/target/release/noble-tools" \
        "${REPO_ROOT}/target/debug/noble-tools" \
        "${CARGO_TARGET_DIR:-}/release/noble-tools" \
        "${HOME}/.cargo-target/release/noble-tools"; do
        if [[ -n "${cand}" && -x "${cand}" ]]; then
            printf '%s\n' "${cand}"
            return 0
        fi
    done
    if command -v noble-tools >/dev/null 2>&1; then
        command -v noble-tools
        return 0
    fi
    return 1
}

hash_blake3_file() {
    local target="$1"
    local tools_bin=""
    if command -v b3sum >/dev/null 2>&1; then
        b3sum "${target}" | awk '{print $1}'
    elif tools_bin="$(resolve_noble_tools_bin)"; then
        "${tools_bin}" release-bundle --blake3-file "${target}" | awk '{print $1}'
    else
        echo "ERROR: neither b3sum nor noble-tools is available to compute BLAKE3" >&2
        return 1
    fi
}

hash_sha256_file() {
    python3 -c 'import hashlib, sys; print(hashlib.sha256(open(sys.argv[1], "rb").read()).hexdigest())' "$1"
}

GIT_COMMIT="$(git -C "${REPO_ROOT}" rev-parse HEAD)"
if [[ ! "${GIT_COMMIT}" =~ ^[0-9a-f]{40}$ ]]; then
    echo "ERROR: failed resolving 40-char git HEAD commit (got '${GIT_COMMIT}')" >&2
    exit 1
fi

NOBLE_PCC_SHA256=""
if [[ -n "${NOBLE_PCC_BIN}" ]]; then
    NOBLE_PCC_SHA256="$(hash_sha256_file "${NOBLE_PCC_BIN}")"
fi

WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/noble-r5-composed-kvm.XXXXXX")"
trap 'chmod -R u+w "${WORK_DIR}" 2>/dev/null || true; rm -rf "${WORK_DIR}"' EXIT

# Copy candidate ELF ONCE into a private read-only (0400) file BEFORE hashing or booting QEMU!
BOOT_ELF="${WORK_DIR}/boot-candidate.elf"
cp -- "${ELF_PATH}" "${BOOT_ELF}"
chmod 0400 "${BOOT_ELF}"

ELF_BLAKE3_PRE="$(cd "${REPO_ROOT}" && hash_blake3_file "${BOOT_ELF}")"
ELF_SHA256_PRE="$(hash_sha256_file "${BOOT_ELF}")"

if [[ ! "${ELF_BLAKE3_PRE}" =~ ^[0-9a-f]{64}$ || ! "${ELF_SHA256_PRE}" =~ ^[0-9a-f]{64}$ ]]; then
    echo "ERROR: failed pre-boot hashing of read-only candidate ELF" >&2
    exit 1
fi

NVME_RAW="${WORK_DIR}/nvme-disposable.raw"
SERIAL_LOG="${WORK_DIR}/serial.log"
TRACE_LOG="${WORK_DIR}/qemu-nvme-trace.log"
STDERR_LOG="${WORK_DIR}/qemu-stderr.log"
REPLAY_JSON="${WORK_DIR}/live-admission-replay.json"
REPLAY_STDERR="${WORK_DIR}/live-admission-replay.stderr"
REPLAY_EXIT=-1

if [[ "${REPLAY_ADMISSION}" -eq 1 ]]; then
    REPLAY_ARGS=(
        verify-release-profile
        --profile "${PROFILE}"
        --elf "${BOOT_ELF}"
        --require-live-replay
    )
    if [[ -n "${CANDIDATE_NVME_SSA}" ]]; then
        REPLAY_ARGS+=(--candidate-nvme-ssa "${CANDIDATE_NVME_SSA}")
    fi
    if [[ -n "${OLEAN_DIR}" ]]; then
        REPLAY_ARGS+=(--olean-dir "${OLEAN_DIR}")
    fi
    set +e
    (cd "${REPO_ROOT}" && "${NOBLE_PCC_BIN}" "${REPLAY_ARGS[@]}") >"${REPLAY_JSON}" 2>"${REPLAY_STDERR}"
    REPLAY_EXIT=$?
    set -e
fi

truncate -s 2M "${NVME_RAW}"

if [[ "${REPLAY_ADMISSION}" -eq 1 && "${REPLAY_EXIT}" -ne 0 ]]; then
    # Refuse to launch QEMU on an ELF that failed live admission replay on the exact boot copy!
    QEMU_EXIT=-1
else
    set +e
    timeout -k 3 "${TIMEOUT_SECS}" "${QEMU_BIN}" \
        -accel kvm \
        -cpu host \
        -m 128M \
        -display none \
        -monitor none \
        -no-reboot \
        -serial "file:${SERIAL_LOG}" \
        -kernel "${BOOT_ELF}" \
        -drive "file=${NVME_RAW},if=none,id=nvm0,format=raw" \
        -device "nvme,serial=noble0,drive=nvm0" \
        -trace pci_nvme_mmio_doorbell_sq \
        -trace pci_nvme_mmio_doorbell_cq \
        -D "${TRACE_LOG}" \
        2>"${STDERR_LOG}"
    QEMU_EXIT=$?
    set -e
fi

ELF_BLAKE3_POST="$(cd "${REPO_ROOT}" && hash_blake3_file "${BOOT_ELF}")"
ELF_SHA256_POST="$(hash_sha256_file "${BOOT_ELF}")"

python3 - \
    "${REPO_ROOT}" \
    "${PROFILE}" \
    "${CANDIDATE_NVME_SSA}" \
    "${OLEAN_DIR}" \
    "${ELF_PATH}" \
    "${BOOT_ELF}" \
    "${ELF_BLAKE3_PRE}" \
    "${ELF_BLAKE3_POST}" \
    "${ELF_SHA256_PRE}" \
    "${ELF_SHA256_POST}" \
    "${GIT_COMMIT}" \
    "${NOBLE_PCC_BIN}" \
    "${NOBLE_PCC_SHA256}" \
    "${ADMITTED_RECEIPT}" \
    "${REPLAY_ADMISSION}" \
    "${REPLAY_EXIT}" \
    "${REPLAY_JSON}" \
    "${REPLAY_STDERR}" \
    "${VERIFY_TAMPER_CONTROL}" \
    "${WORK_DIR}" \
    "${QEMU_EXIT}" \
    "${SERIAL_LOG}" \
    "${TRACE_LOG}" \
    "${STDERR_LOG}" \
    "${NVME_RAW}" \
    "${OUT_JSON}" <<'PY'
import json
import os
import re
import shutil
import struct
import subprocess
import sys

(
    repo_root,
    active_profile,
    candidate_nvme_ssa,
    olean_dir,
    orig_elf_path,
    boot_elf_path,
    elf_blake3_pre,
    elf_blake3_post,
    elf_sha256_pre,
    elf_sha256_post,
    git_commit,
    noble_pcc_bin,
    noble_pcc_sha256,
    admitted_receipt_path,
    replay_admission_s,
    replay_exit_s,
    replay_json_path,
    replay_stderr_path,
    verify_tamper_control_s,
    work_dir,
    qemu_exit_s,
    serial_path,
    trace_path,
    stderr_path,
    nvme_path,
    out_json_path,
) = sys.argv[1:]

PINNED_DOSSIER_BLAKE3 = "c2ab0f53228003896727109acf3d3c35808073ca55cf94da0b727a345d5d51e6"
PINNED_APPROVAL_BLAKE3 = "6a36014a76e731c328929cf02eecca562e2d2d06c05bff2f787404acb79009f7"
EXPECTED_THEOREM_BY_PROFILE = {
    "r5-hw-composed-authorized-nvme": "NobleComposedNvmeAuthE2E.composed_nvme_auth_e2e_closed_certified",
    "r5-hw-authorized-nvme-submit": "consumer_parametric_e2e_certified",
}
EXPECTED_SUBJECT_KIND_BY_PROFILE = {
    "r5-hw-composed-authorized-nvme": "composed_nvme_auth_e2e",
    "r5-hw-authorized-nvme-submit": "composed_nvme_auth_parametric",
}
CLOSED_THEOREM = EXPECTED_THEOREM_BY_PROFILE[active_profile]
EXPECTED_SUBJECT_KIND = EXPECTED_SUBJECT_KIND_BY_PROFILE[active_profile]
RELEASE_RECEIPT_SCHEMA = "noble-pcc-release-receipt/v2"
RELEASE_RECEIPT_DIGEST_DOMAIN = "noble-pcc-release-receipt-digest/v2"
RELEASE_TRUST_MODEL = "lean4.35+nanoda-8MB+con-ron-verified+leanchecker-paranoid"
PERMITTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

replay_admission = int(replay_admission_s) == 1
replay_exit = int(replay_exit_s)
qemu_exit = int(qemu_exit_s)
verify_tamper_control = int(verify_tamper_control_s) == 1
elf_size_bytes = os.path.getsize(boot_elf_path)


def resolve_noble_tools_bin() -> str | None:
    env_bin = os.environ.get("NOBLE_TOOLS_BIN", "")
    if env_bin and os.access(env_bin, os.X_OK):
        return env_bin
    candidates = [
        os.path.join(repo_root, "target", "release", "noble-tools"),
        os.path.join(repo_root, "target", "debug", "noble-tools"),
    ]
    cargo_td = os.environ.get("CARGO_TARGET_DIR", "")
    if cargo_td:
        candidates.append(os.path.join(cargo_td, "release", "noble-tools"))
    home = os.environ.get("HOME", "")
    if home:
        candidates.append(os.path.join(home, ".cargo-target", "release", "noble-tools"))
    for cand in candidates:
        if os.path.isfile(cand) and os.access(cand, os.X_OK):
            return cand
    return shutil.which("noble-tools")


def blake3_hex_bytes(data: bytes) -> str:
    if shutil.which("b3sum"):
        res = subprocess.run(["b3sum", "--no-names", "-"], input=data, capture_output=True, check=True)
        return res.stdout.decode("ascii").strip()
    tools_bin = resolve_noble_tools_bin()
    if tools_bin:
        tmp_f = os.path.join(work_dir, "hash-payload.bin")
        with open(tmp_f, "wb") as fh:
            fh.write(data)
        res = subprocess.run(
            [tools_bin, "release-bundle", "--blake3-file", tmp_f],
            cwd=repo_root,
            capture_output=True,
            check=True,
        )
        return res.stdout.decode("ascii").strip().split()[0]
    raise RuntimeError("neither b3sum nor noble-tools available for BLAKE3 computation")


def recompute_v2_release_receipt_blake3(rec: dict) -> str:
    buf = bytearray()
    buf.extend(RELEASE_RECEIPT_DIGEST_DOMAIN.encode("utf-8"))
    buf.append(0)
    str_fields = [
        "schema",
        "subject_kind",
        "trust_model",
        "artifact_blake3",
        "claim_id",
        "source_closure_blake3",
        "base_closure_blake3",
        "export_blake3",
        "lean_binary_sha256",
        "libleanshared_sha256",
        "leanexport_sha256",
        "nanoda_sha256",
        "con_ron_sha256",
        "leanchecker_paranoid_sha256",
    ]
    for k in str_fields:
        val = rec.get(k)
        if not isinstance(val, str):
            raise ValueError(f"v2 release_receipt field `{k}` must be string")
        b = val.encode("utf-8")
        buf.extend(struct.pack("<Q", len(b)))
        buf.extend(b)
        buf.append(0)
    stack_bytes = rec.get("nanoda_stack_size_bytes")
    con_ron_decls = rec.get("con_ron_declarations_checked")
    axioms = rec.get("axioms")
    if not isinstance(stack_bytes, int) or not isinstance(con_ron_decls, int) or not isinstance(axioms, list):
        raise ValueError("v2 release_receipt numeric/axioms field invalid")
    buf.extend(struct.pack("<Q", stack_bytes))
    buf.extend(struct.pack("<Q", con_ron_decls))
    buf.extend(struct.pack("<Q", len(axioms)))
    for ax in axioms:
        if not isinstance(ax, str):
            raise ValueError("v2 release_receipt axiom must be string")
        ab = ax.encode("utf-8")
        buf.extend(struct.pack("<Q", len(ab)))
        buf.extend(ab)
        buf.append(0)
    return blake3_hex_bytes(bytes(buf))


def validate_admission_json(adm: dict, expected_elf_blake3: str) -> str:
    entries = adm.get("entries")
    v2_rec = adm.get("release_receipt")
    if not isinstance(entries, list) or len(entries) != 1 or not isinstance(v2_rec, dict):
        raise ValueError("admission receipt missing entries[0] or v2 release_receipt")
    entry0 = entries[0]
    recomputed_v2 = recompute_v2_release_receipt_blake3(v2_rec)
    v2_axioms = v2_rec.get("axioms", [])
    admitted_digest = adm.get("admitted_os_image_digest")
    ok_adm = (
        adm.get("passed") is True
        and adm.get("admitted") is True
        and adm.get("live_replayed") is True
        and adm.get("authority_mode") == "live-replayed-admitted-os-image"
        and adm.get("profile") == active_profile
        and adm.get("image_blake3") == expected_elf_blake3
        and adm.get("dossier_blake3") == PINNED_DOSSIER_BLAKE3
        and adm.get("dossier_approval_blake3") == PINNED_APPROVAL_BLAKE3
        and isinstance(admitted_digest, str)
        and re.fullmatch(r"[0-9a-f]{64}", admitted_digest) is not None
        and entry0.get("composition_theorem") == CLOSED_THEOREM
        and entry0.get("live_replayed") is True
        and v2_rec.get("schema") == RELEASE_RECEIPT_SCHEMA
        and v2_rec.get("subject_kind") == EXPECTED_SUBJECT_KIND
        and v2_rec.get("trust_model") == RELEASE_TRUST_MODEL
        and v2_rec.get("nanoda_stack_size_bytes") == 8388608
        and isinstance(v2_rec.get("con_ron_declarations_checked"), int)
        and v2_rec["con_ron_declarations_checked"] > 0
        and set(v2_axioms).issubset(PERMITTED_AXIOMS)
        and v2_rec.get("artifact_blake3") == entry0.get("range_blake3")
        and v2_rec.get("receipt_blake3") == entry0.get("release_receipt_blake3")
        and v2_rec.get("receipt_blake3") == recomputed_v2
    )
    if not ok_adm:
        raise ValueError("admission receipt field/digest/v2-receipt verification failed")
    return admitted_digest


# ONLY live replay (`--replay-admission`) executed directly against the exact private 0400 boot
# copy (`boot_elf_path`) before QEMU launch may set `release_admitted = True`!
# Caller-supplied `--admitted-receipt` JSON WITHOUT `--replay-admission` NEVER sets
# `release_admitted = True` or `admission_replayed_on_boot_copy = True`.
release_admitted = False
admission_replayed_on_boot_copy = False
admitted_os_image_digest = None
admission_replay_error = None
external_receipt_digest_matched = None
admission_receipt_error = None

if replay_admission:
    try:
        if replay_exit != 0:
            err_tail = ""
            if os.path.exists(replay_stderr_path):
                err_tail = open(replay_stderr_path, "r", encoding="utf-8", errors="replace").read().strip()[-400:]
            out_tail = ""
            if os.path.exists(replay_json_path):
                out_tail = open(replay_json_path, "r", encoding="utf-8", errors="replace").read().strip()[-400:]
            raise ValueError(
                f"live replay exited with status {replay_exit}: stderr={err_tail!r} stdout={out_tail!r}"
            )
        replay_adm = json.load(open(replay_json_path, "r", encoding="utf-8"))
        replayed_digest = validate_admission_json(replay_adm, elf_blake3_pre)
        admission_replayed_on_boot_copy = True
        release_admitted = True
        admitted_os_image_digest = replayed_digest
    except Exception as exc:
        admission_replay_error = str(exc)

if admitted_receipt_path:
    external_receipt_digest_matched = False
    try:
        ext_adm = json.load(open(admitted_receipt_path, "r", encoding="utf-8"))
        ext_digest = validate_admission_json(ext_adm, elf_blake3_pre)
        if replay_admission and admitted_os_image_digest is not None and ext_digest != admitted_os_image_digest:
            raise ValueError(
                f"external receipt admitted_os_image_digest ({ext_digest}) != live-replayed boot copy digest ({admitted_os_image_digest})"
            )
        external_receipt_digest_matched = True
    except Exception as exc:
        admission_receipt_error = str(exc)

admission_receipt_verified = admission_replayed_on_boot_copy if replay_admission else False

# Optional/recommended 1-bit linked-root tamper control via --noble-pcc-bin!
# Always exercises the ACTIVE profile, --candidate-nvme-ssa (when set), AND --require-live-replay!
tamper_control_rejected_root_1bit = None
tamper_control_output = None
if verify_tamper_control:
    tamper_elf = os.path.join(work_dir, "tampered-root-1bit.elf")
    raw = bytearray(open(boot_elf_path, "rb").read())
    flip_off = 8192 + 17
    if flip_off >= len(raw):
        tamper_control_rejected_root_1bit = False
        tamper_control_output = f"ELF too short ({len(raw)} B) for linked root offset {flip_off}"
    else:
        raw[flip_off] ^= 0x01
        with open(tamper_elf, "wb") as fh:
            fh.write(raw)
        tamper_cmd = [
            noble_pcc_bin,
            "verify-release-profile",
            "--profile",
            active_profile,
            "--elf",
            tamper_elf,
            "--require-live-replay",
        ]
        if candidate_nvme_ssa:
            tamper_cmd.extend(["--candidate-nvme-ssa", candidate_nvme_ssa])
        if olean_dir:
            tamper_cmd.extend(["--olean-dir", olean_dir])
        res = subprocess.run(
            tamper_cmd,
            cwd=repo_root,
            capture_output=True,
            text=True,
        )
        combined = (res.stdout or "") + "\n" + (res.stderr or "")
        if active_profile == "r5-hw-authorized-nvme-submit":
            tamper_control_rejected_root_1bit = res.returncode != 0 and (
                "E_PCC_REGALLOC_BYTES_MISMATCH" in combined
                or "E_LOADER_RANGE_BLAKE3_MISMATCH" in combined
            )
        else:
            tamper_control_rejected_root_1bit = (
                res.returncode != 0 and "E_LOADER_RANGE_BLAKE3_MISMATCH" in combined
            )
        tamper_control_output = combined.strip()[-400:]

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
    "elf_immutable_blake3_pre_eq_post": (
        len(elf_blake3_pre) == 64 and elf_blake3_pre == elf_blake3_post
    ),
    "elf_immutable_sha256_pre_eq_post": (
        len(elf_sha256_pre) == 64 and elf_sha256_pre == elf_sha256_post
    ),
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
if replay_admission:
    checks["admission_replayed_on_boot_copy"] = admission_replayed_on_boot_copy is True
if admitted_receipt_path:
    checks["external_receipt_digest_matched"] = external_receipt_digest_matched is True
if verify_tamper_control:
    checks["tamper_control_rejected_root_1bit"] = tamper_control_rejected_root_1bit is True

passed = all(checks.values())

report = {
    "schema": "noble-r5-composed-nvme-kvm-smoke/v2",
    "profile": active_profile,
    "evidence_class": "ObservedRun",
    "release_admitted": release_admitted,
    "admission_replayed_on_boot_copy": admission_replayed_on_boot_copy,
    "passed": passed,
    "git_commit": git_commit,
    "noble_pcc_sha256": noble_pcc_sha256 if noble_pcc_sha256 else None,
    "admitted_os_image_digest": admitted_os_image_digest,
    "admission_receipt_verified": admission_receipt_verified,
    "admission_replay_error": admission_replay_error,
    "external_receipt_digest_matched": external_receipt_digest_matched,
    "admission_receipt_error": admission_receipt_error,
    "tamper_control_rejected_root_1bit": tamper_control_rejected_root_1bit,
    "elf_basename": os.path.basename(orig_elf_path),
    "elf_size_bytes": elf_size_bytes,
    "elf_sha256_pre": elf_sha256_pre,
    "elf_sha256_post": elf_sha256_post,
    "elf_sha256": elf_sha256_pre,
    "elf_blake3_pre": elf_blake3_pre,
    "elf_blake3_post": elf_blake3_post,
    "elf_blake3": elf_blake3_pre,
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
if tamper_control_output is not None and not tamper_control_rejected_root_1bit:
    report["tamper_control_output"] = tamper_control_output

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
