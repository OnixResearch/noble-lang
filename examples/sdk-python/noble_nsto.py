"""Zero-dependency, zero-`dlopen` / zero-`ld.so` Python SDK for Noble `NSTO` v1 store-linked artifacts.

Honest Trust Boundary (matching docs/SCOPE_CARD.md and Vault #02 §7):
- `trust_level = "authenticated_store_linked_code"` (`lean_proof_replayed = False`):
  Authenticates `NSTO` v1 structure, fixed-stride 8-byte W^X trampolines (zero indirect
  gadgets), strictly ascending disjoint function bodies, zero unverified gap/tail bytes,
  BLAKE3-256 content pins, and monotone hot-swap contract subsumption (`c_new <= c_old`).
  It does NOT replay a Lean 4.35 proof export.
- Strict fail-closed verification runs BEFORE any executable `mmap` (`PROT_READ|PROT_WRITE`
  copy -> `mprotect(PROT_READ|PROT_EXEC)`): ZERO temp `.so` files, ZERO `dlopen()`, ZERO `ld.so`.
"""

from __future__ import annotations

import ctypes
import ctypes.util
import hmac
import mmap
import os
import platform
import struct
from dataclasses import dataclass
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

from noble_npkg import blake3_256, discover_verified_abi_lib, load_verified_abi_bridge

# ---------------------------------------------------------------------------
# Canonical `NSTO` v1 Wire Constants (shared byte-for-byte across Wave 54)
# ---------------------------------------------------------------------------

NSTO_MAGIC = b"NSTO\x01\x00\x00\x00"
NSTO_VERSION = 1
NSTO_HEADER_SIZE = 48
NSTO_DEP_RECORD_SIZE = 64
NSTO_ENTRY_RECORD_SIZE = 64
NSTO_TRAMPOLINE_STRIDE = 8
NSTO_CODE_ALIGN = 16
NSTO_MAX_ENTRIES = 4096
NSTO_MAX_DEPS = 64
NSTO_MAX_BASE_SLOTS = 64
NSTO_MAX_GAP_BYTES = 15
NSTO_MAX_FILE_BYTES = 64 * 1024 * 1024
NSTO_PAGE_SIZE = 4096

NSTO_ISA_X86_64_BASELINE = 3
NSTO_ISA_AARCH64_NEON = 4

NSTO_ISA_WIRE_ID_TO_NAME: Dict[int, str] = {
    NSTO_ISA_X86_64_BASELINE: "x86_64-baseline",
    NSTO_ISA_AARCH64_NEON: "aarch64-neon",
}

NSTO_CODE_BLAKE3_DOMAIN = b"noble-nsto-code/v1\x00"
NSTO_TABLE_BLAKE3_DOMAIN = b"noble-nsto-base-table/v1\x00"

NSTO_A64_NOP_BYTES = b"\x1f\x20\x03\xd5"
NSTO_A64_BRK0_BYTES = b"\x00\x00\x20\xd4"

NSTO_HONEST_TRUST_LEVEL = "authenticated_store_linked_code"
NSTO_HONEST_SCOPE_NOTICE = (
    "authenticated_store_linked_code ONLY (lean_proof_replayed=False): verifies NSTO v1 "
    "structure, fixed-stride 8-byte trampolines (zero indirect gadgets), zero unverified "
    "gap bytes, BLAKE3-256 content pins, and monotone hot-swap subsumption; does NOT "
    "replay Lean 4.35 proof exports."
)


class NstoError(ValueError):
    """Fail-closed `NSTO` v1 verification, pinning, or hot-swap error."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


@dataclass(frozen=True)
class NstoDep:
    dep_artifact_blake3: bytes
    dep_abi_id: bytes


@dataclass(frozen=True)
class NstoEntry:
    contract_id: bytes
    slot_index: int
    body_offset: int
    body_len: int
    stack_bound_bytes: int
    cap_mask: int


@dataclass(frozen=True)
class VerifiedNstoArtifact:
    """Verified `NSTO` v1 artifact snapshot (never deserialized from untrusted JSON)."""

    version: int
    isa_wire_id: int
    isa_name: str
    code_offset: int
    code_len: int
    deps: Tuple[NstoDep, ...]
    entries: Tuple[NstoEntry, ...]
    rx_code: bytes
    code_blake3: bytes
    artifact_blake3: bytes
    trust_level: str = NSTO_HONEST_TRUST_LEVEL
    lean_proof_replayed: bool = False
    admitted: bool = False
    independent_kernel_verified: bool = False
    unverified_text_bytes: int = 0
    wx_clean: bool = True
    honest_scope_notice: str = NSTO_HONEST_SCOPE_NOTICE

    @property
    def entry_count(self) -> int:
        return len(self.entries)

    @property
    def dep_count(self) -> int:
        return len(self.deps)

    @property
    def code_blake3_hex(self) -> str:
        return self.code_blake3.hex()

    @property
    def artifact_blake3_hex(self) -> str:
        return self.artifact_blake3.hex()


# ---------------------------------------------------------------------------
# Pure-Python `NSTO` v1 Verification
# ---------------------------------------------------------------------------


def _align_up_16(n: int) -> int:
    return (n + 15) & ~15


def _validate_rx_gap(isa_wire_id: int, gap: bytes, label: str) -> None:
    if len(gap) > NSTO_MAX_GAP_BYTES:
        raise NstoError(
            "E_NSTO_GAP_TOO_LARGE",
            f"{label} length {len(gap)} exceeds maximum {NSTO_MAX_GAP_BYTES} bytes",
        )
    if not gap:
        return
    if isa_wire_id == NSTO_ISA_X86_64_BASELINE:
        for b in gap:
            if b not in (0xCC, 0x90):
                raise NstoError(
                    "E_NSTO_UNVERIFIED_GAP_BYTES",
                    f"x86_64 {label} contains non-padding byte 0x{b:02x}",
                )
    else:
        if (len(gap) % 4) != 0:
            raise NstoError(
                "E_NSTO_A64_UNALIGNED",
                f"aarch64 {label} length {len(gap)} is not 4-byte aligned",
            )
        for off in range(0, len(gap), 4):
            word = gap[off : off + 4]
            if word != NSTO_A64_NOP_BYTES and word != NSTO_A64_BRK0_BYTES:
                raise NstoError(
                    "E_NSTO_UNVERIFIED_GAP_BYTES",
                    f"aarch64 {label} contains non-NOP/BRK word {word.hex()}",
                )


def _validate_trampoline(isa_wire_id: int, idx: int, entry: NstoEntry, rx_code: bytes) -> None:
    slot_off = idx * NSTO_TRAMPOLINE_STRIDE
    tramp = rx_code[slot_off : slot_off + NSTO_TRAMPOLINE_STRIDE]
    if isa_wire_id == NSTO_ISA_X86_64_BASELINE:
        op = tramp[0]
        if op == 0xFF:
            raise NstoError(
                "E_NSTO_INDIRECT_GADGET_FORBIDDEN",
                f"x86_64 trampoline slot {idx} contains forbidden 0xFF indirect branch gadget",
            )
        if op != 0xE9:
            raise NstoError(
                "E_NSTO_BAD_TRAMPOLINE_OPCODE",
                f"x86_64 trampoline slot {idx} opcode 0x{op:02x} != 0xE9",
            )
        expected_rel = entry.body_offset - (slot_off + 5)
        if expected_rel <= 0 or expected_rel > 0x7FFFFFFF:
            raise NstoError(
                "E_NSTO_BAD_TRAMPOLINE_TARGET",
                f"x86_64 trampoline slot {idx} expected rel32 {expected_rel} out of range",
            )
        (actual_rel,) = struct.unpack_from("<i", tramp, 1)
        if actual_rel != expected_rel:
            raise NstoError(
                "E_NSTO_BAD_TRAMPOLINE_TARGET",
                f"x86_64 trampoline slot {idx} rel32 {actual_rel} != expected {expected_rel}",
            )
        if tramp[5:8] != b"\xcc\xcc\xcc":
            raise NstoError(
                "E_NSTO_BAD_TRAMPOLINE_PAD",
                f"x86_64 trampoline slot {idx} pad {tramp[5:8].hex()} != cccccc",
            )
    else:
        (insn,) = struct.unpack_from("<I", tramp, 0)
        # Reject AArch64 indirect branch gadgets BR xN / BLR xN.
        masked = insn & 0xFFFFFC1F
        if masked in (0xD61F0000, 0xD63F0000):
            raise NstoError(
                "E_NSTO_INDIRECT_GADGET_FORBIDDEN",
                f"aarch64 trampoline slot {idx} contains forbidden BR/BLR indirect gadget 0x{insn:08x}",
            )
        if (insn >> 26) != 0x05:
            raise NstoError(
                "E_NSTO_BAD_TRAMPOLINE_OPCODE",
                f"aarch64 trampoline slot {idx} opcode top6 0x{insn >> 26:02x} != 0x05 (B imm26)",
            )
        delta = entry.body_offset - slot_off
        if delta <= 0 or (delta % 4) != 0 or (delta >> 2) >= (1 << 25):
            raise NstoError(
                "E_NSTO_BAD_TRAMPOLINE_TARGET",
                f"aarch64 trampoline slot {idx} delta {delta} invalid for B imm26",
            )
        expected_insn = 0x14000000 | (delta >> 2)
        if insn != expected_insn:
            raise NstoError(
                "E_NSTO_BAD_TRAMPOLINE_TARGET",
                f"aarch64 trampoline slot {idx} insn 0x{insn:08x} != expected 0x{expected_insn:08x}",
            )
        if tramp[4:8] != NSTO_A64_BRK0_BYTES:
            raise NstoError(
                "E_NSTO_BAD_TRAMPOLINE_PAD",
                f"aarch64 trampoline slot {idx} pad {tramp[4:8].hex()} != 000020d4 (BRK #0)",
            )


def _normalize_pin32(pin: bytes | str, label: str) -> bytes:
    if isinstance(pin, str):
        if len(pin) != 64 or pin != pin.lower():
            raise NstoError(
                "E_NSTO_BAD_PIN_FORMAT",
                f"{label} must be 64 lowercase hex characters",
            )
        try:
            raw = bytes.fromhex(pin)
        except ValueError as exc:
            raise NstoError("E_NSTO_BAD_PIN_FORMAT", f"{label} invalid hex: {exc}") from exc
        if len(raw) != 32:
            raise NstoError("E_NSTO_BAD_PIN_FORMAT", f"{label} must decode to 32 bytes")
        return raw
    if isinstance(pin, (bytes, bytearray)) and len(pin) == 32:
        return bytes(pin)
    raise NstoError("E_NSTO_BAD_PIN_FORMAT", f"{label} must be 32 bytes or 64-char lower hex")


def parse_and_verify_nsto(data: bytes | bytearray | memoryview) -> VerifiedNstoArtifact:
    """Strictly parse and structurally verify an `NSTO` v1 binary snapshot."""
    raw = bytes(data)
    total_len = len(raw)
    if total_len < NSTO_HEADER_SIZE:
        raise NstoError(
            "E_NSTO_TRUNCATED",
            f"NSTO buffer length {total_len} < {NSTO_HEADER_SIZE}-byte header",
        )
    if total_len > NSTO_MAX_FILE_BYTES:
        raise NstoError(
            "E_NSTO_TOO_LARGE",
            f"NSTO buffer length {total_len} exceeds max {NSTO_MAX_FILE_BYTES}",
        )

    magic = raw[0:8]
    if magic != NSTO_MAGIC:
        raise NstoError("E_NSTO_BAD_MAGIC", f"invalid NSTO magic {magic!r}")

    (
        version,
        flags,
        isa_wire_id,
        entry_count,
        dep_count,
        trampoline_stride,
        code_offset,
        code_len,
    ) = struct.unpack_from("<IIIIIIQQ", raw, 8)

    if version != NSTO_VERSION:
        raise NstoError("E_NSTO_BAD_VERSION", f"unsupported NSTO version {version}")
    if flags != 0:
        raise NstoError("E_NSTO_BAD_FLAGS", f"non-zero NSTO flags 0x{flags:08x}")
    if isa_wire_id not in NSTO_ISA_WIRE_ID_TO_NAME:
        raise NstoError("E_NSTO_UNSUPPORTED_ISA", f"unsupported isa_wire_id {isa_wire_id}")
    if entry_count < 1 or entry_count > NSTO_MAX_ENTRIES:
        raise NstoError(
            "E_NSTO_BAD_ENTRY_COUNT",
            f"entry_count {entry_count} outside 1..={NSTO_MAX_ENTRIES}",
        )
    if dep_count > NSTO_MAX_DEPS:
        raise NstoError(
            "E_NSTO_BAD_DEP_COUNT",
            f"dep_count {dep_count} exceeds max {NSTO_MAX_DEPS}",
        )
    if trampoline_stride != NSTO_TRAMPOLINE_STRIDE:
        raise NstoError(
            "E_NSTO_BAD_TRAMPOLINE_STRIDE",
            f"trampoline_stride {trampoline_stride} != {NSTO_TRAMPOLINE_STRIDE}",
        )

    deps_offset = NSTO_HEADER_SIZE
    entries_offset = deps_offset + dep_count * NSTO_DEP_RECORD_SIZE
    table_end = entries_offset + entry_count * NSTO_ENTRY_RECORD_SIZE
    expected_code_offset = _align_up_16(table_end)

    if (
        code_offset > table_end
        and code_offset <= total_len
        and (code_offset % NSTO_CODE_ALIGN) == 0
        and code_offset + code_len == total_len
        and any(b != 0 for b in raw[table_end:code_offset])
    ):
        raise NstoError("E_NSTO_DIRTY_HEADER_GAP", "non-zero padding byte between tables and code")
    if code_offset != expected_code_offset:
        raise NstoError(
            "E_NSTO_BAD_CODE_OFFSET",
            f"code_offset {code_offset} != expected {expected_code_offset}",
        )
    if code_offset > total_len:
        raise NstoError(
            "E_NSTO_TRUNCATED",
            f"code_offset {code_offset} exceeds total_len {total_len}",
        )

    remaining = total_len - code_offset
    if code_len > remaining:
        raise NstoError(
            "E_NSTO_TRUNCATED",
            f"code_offset + code_len ({code_offset + code_len}) > total_len ({total_len})",
        )
    if code_len < remaining:
        raise NstoError(
            "E_NSTO_TRAILING_BYTES",
            f"trailing bytes after code image: {remaining - code_len} extra byte(s)",
        )

    tramp_len = entry_count * NSTO_TRAMPOLINE_STRIDE
    if code_len < tramp_len or code_len > 0x7FFFFFFF:
        raise NstoError(
            "E_NSTO_BAD_CODE_BOUNDS",
            f"code_len {code_len} invalid (tramp_len={tramp_len})",
        )
    if isa_wire_id == NSTO_ISA_AARCH64_NEON and (code_len % 4) != 0:
        raise NstoError(
            "E_NSTO_A64_UNALIGNED",
            f"aarch64 code_len {code_len} is not 4-byte aligned",
        )

    header_gap = raw[table_end:code_offset]
    if any(b != 0 for b in header_gap):
        raise NstoError("E_NSTO_DIRTY_HEADER_GAP", "non-zero padding byte between tables and code")

    deps: List[NstoDep] = []
    for d in range(dep_count):
        off = deps_offset + d * NSTO_DEP_RECORD_SIZE
        deps.append(
            NstoDep(
                dep_artifact_blake3=raw[off : off + 32],
                dep_abi_id=raw[off + 32 : off + 64],
            )
        )

    rx_code = raw[code_offset : code_offset + code_len]
    entries: List[NstoEntry] = []
    seen_contracts: set[bytes] = set()
    prev_end = tramp_len

    for idx in range(entry_count):
        off = entries_offset + idx * NSTO_ENTRY_RECORD_SIZE
        contract_id = raw[off : off + 32]
        slot_index, body_offset, body_len, stack_bound_bytes, cap_mask, reserved = (
            struct.unpack_from("<IIIIQQ", raw, off + 32)
        )
        if contract_id in seen_contracts:
            raise NstoError(
                "E_NSTO_DUPLICATE_CONTRACT_ID",
                f"duplicate contract_id at entry {idx}",
            )
        seen_contracts.add(contract_id)

        if slot_index != idx:
            raise NstoError(
                "E_NSTO_BAD_SLOT_INDEX",
                f"entry {idx} has slot_index {slot_index} != {idx}",
            )
        if body_len == 0:
            raise NstoError("E_NSTO_EMPTY_BODY", f"entry {idx} has zero body_len")
        if reserved != 0:
            raise NstoError(
                "E_NSTO_BAD_RESERVED",
                f"entry {idx} has non-zero reserved 0x{reserved:016x}",
            )
        if body_offset < tramp_len:
            raise NstoError(
                "E_NSTO_BODY_IN_TRAMPOLINES",
                f"entry {idx} body_offset {body_offset} < tramp_len {tramp_len}",
            )
        if body_offset < prev_end:
            raise NstoError(
                "E_NSTO_BODY_OVERLAP_OR_UNSORTED",
                f"entry {idx} body_offset {body_offset} < prev_end {prev_end}",
            )
        if body_offset > code_len or body_len > code_len - body_offset:
            raise NstoError(
                "E_NSTO_BODY_OOB",
                f"entry {idx} body [{body_offset}..{body_offset + body_len}) exceeds code_len {code_len}",
            )
        if isa_wire_id == NSTO_ISA_AARCH64_NEON and ((body_offset % 4) != 0 or (body_len % 4) != 0):
            raise NstoError(
                "E_NSTO_A64_UNALIGNED",
                f"aarch64 entry {idx} body_offset={body_offset} body_len={body_len} not 4-byte aligned",
            )

        _validate_rx_gap(isa_wire_id, rx_code[prev_end:body_offset], f"gap before entry {idx}")
        prev_end = body_offset + body_len

        entries.append(
            NstoEntry(
                contract_id=contract_id,
                slot_index=slot_index,
                body_offset=body_offset,
                body_len=body_len,
                stack_bound_bytes=stack_bound_bytes,
                cap_mask=cap_mask,
            )
        )

    _validate_rx_gap(isa_wire_id, rx_code[prev_end:code_len], "tail gap")

    for idx, entry in enumerate(entries):
        _validate_trampoline(isa_wire_id, idx, entry, rx_code)

    code_b3 = blake3_256(NSTO_CODE_BLAKE3_DOMAIN + rx_code)
    artifact_b3 = blake3_256(raw)

    return VerifiedNstoArtifact(
        version=version,
        isa_wire_id=isa_wire_id,
        isa_name=NSTO_ISA_WIRE_ID_TO_NAME[isa_wire_id],
        code_offset=code_offset,
        code_len=code_len,
        deps=tuple(deps),
        entries=tuple(entries),
        rx_code=rx_code,
        code_blake3=code_b3,
        artifact_blake3=artifact_b3,
    )


def _project_verified_nsto_from_abi(
    raw: bytes,
    summary: "VerifiedAbiNstoSummary",
) -> VerifiedNstoArtifact:
    """Project an already Verus-ABI-verified `NSTO` v1 buffer without re-verifying."""
    deps_start = NSTO_HEADER_SIZE
    deps: List[NstoDep] = []
    for idx in range(summary.dep_count):
        off = deps_start + idx * NSTO_DEP_RECORD_SIZE
        deps.append(
            NstoDep(
                dep_artifact_blake3=raw[off : off + 32],
                dep_abi_id=raw[off + 32 : off + 64],
            )
        )
    entries_start = deps_start + summary.dep_count * NSTO_DEP_RECORD_SIZE
    entries: List[NstoEntry] = []
    for idx in range(summary.entry_count):
        off = entries_start + idx * NSTO_ENTRY_RECORD_SIZE
        contract_id = raw[off : off + 32]
        slot_index, body_offset, body_len, stack_bound_bytes, cap_mask, _rsv = struct.unpack_from(
            "<IIIIQQ", raw, off + 32
        )
        entries.append(
            NstoEntry(
                contract_id=contract_id,
                slot_index=slot_index,
                body_offset=body_offset,
                body_len=body_len,
                stack_bound_bytes=stack_bound_bytes,
                cap_mask=cap_mask,
            )
        )
    rx_code = raw[summary.code_offset : summary.code_offset + summary.code_len]
    return VerifiedNstoArtifact(
        version=summary.version,
        isa_wire_id=summary.isa_wire_id,
        isa_name=summary.isa_name,
        code_offset=summary.code_offset,
        code_len=summary.code_len,
        deps=tuple(deps),
        entries=tuple(entries),
        rx_code=rx_code,
        code_blake3=summary.code_blake3,
        artifact_blake3=summary.artifact_blake3,
    )


def verify_nsto_pinned(
    data: bytes | bytearray | memoryview,
    *,
    expected_artifact_blake3: Optional[bytes | str] = None,
    expected_code_blake3: Optional[bytes | str] = None,
    expected_isa_wire_id: Optional[int] = None,
) -> VerifiedNstoArtifact:
    """Verify `NSTO` v1 structure and enforce optional content-addressed BLAKE3 & ISA pins.

    Delegates unconditionally to Verus-backed `libnoble_verify_abi` whenever available.
    """
    if os.environ.get("NOBLE_DISABLE_VERIFIED_ABI") != "1":
        abi_path = discover_verified_abi_lib()
        if abi_path is not None:
            raw = bytes(data)
            summary = verify_nsto_via_verified_abi(
                raw,
                expected_artifact_blake3=expected_artifact_blake3,
                expected_code_blake3=expected_code_blake3,
                expected_isa_wire_id=expected_isa_wire_id,
                lib_path=abi_path,
            )
            return _project_verified_nsto_from_abi(raw, summary)

    art = parse_and_verify_nsto(data)
    if expected_isa_wire_id is not None and art.isa_wire_id != expected_isa_wire_id:
        raise NstoError(
            "E_NSTO_ISA_MISMATCH",
            f"artifact isa_wire_id {art.isa_wire_id} != expected {expected_isa_wire_id}",
        )
    if expected_artifact_blake3 is not None:
        exp_art = _normalize_pin32(expected_artifact_blake3, "expected_artifact_blake3")
        if not hmac.compare_digest(art.artifact_blake3, exp_art):
            raise NstoError(
                "E_NSTO_ARTIFACT_PIN_MISMATCH",
                f"artifact_blake3 {art.artifact_blake3_hex} != pinned {exp_art.hex()}",
            )
    if expected_code_blake3 is not None:
        exp_code = _normalize_pin32(expected_code_blake3, "expected_code_blake3")
        if not hmac.compare_digest(art.code_blake3, exp_code):
            raise NstoError(
                "E_NSTO_CODE_PIN_MISMATCH",
                f"code_blake3 {art.code_blake3_hex} != pinned {exp_code.hex()}",
            )
    return art


def check_nsto_hotswap_subsumption(
    old_art: VerifiedNstoArtifact,
    new_art: VerifiedNstoArtifact,
) -> None:
    """Enforce monotone hot-swap contract subsumption `c_new <= c_old`."""
    if new_art.isa_wire_id != old_art.isa_wire_id:
        raise NstoError(
            "E_NSTO_HOTSWAP_ISA_MISMATCH",
            f"hot-swap isa_wire_id {new_art.isa_wire_id} != old {old_art.isa_wire_id}",
        )
    if new_art.entry_count < old_art.entry_count:
        raise NstoError(
            "E_NSTO_HOTSWAP_ENTRY_SHRINK",
            f"hot-swap entry_count {new_art.entry_count} < old {old_art.entry_count}",
        )
    for idx in range(old_art.entry_count):
        old_e = old_art.entries[idx]
        new_e = new_art.entries[idx]
        if not hmac.compare_digest(new_e.contract_id, old_e.contract_id):
            raise NstoError(
                "E_NSTO_HOTSWAP_CONTRACT_MISMATCH",
                f"hot-swap slot {idx} contract_id mismatch",
            )
        if (new_e.cap_mask & (~old_e.cap_mask & 0xFFFFFFFFFFFFFFFF)) != 0:
            raise NstoError(
                "E_NSTO_HOTSWAP_CAP_ESCALATION",
                f"hot-swap slot {idx} cap_mask 0x{new_e.cap_mask:x} escalates old 0x{old_e.cap_mask:x}",
            )
        if new_e.stack_bound_bytes > old_e.stack_bound_bytes:
            raise NstoError(
                "E_NSTO_HOTSWAP_STACK_WIDENED",
                f"hot-swap slot {idx} stack_bound {new_e.stack_bound_bytes} > old {old_e.stack_bound_bytes}",
            )


# ---------------------------------------------------------------------------
# Deterministic `NSTO` v1 Builder (for testing & fixture generation)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class NstoEntrySpec:
    contract_id: bytes
    body: bytes
    stack_bound_bytes: int
    cap_mask: int
    pre_gap: bytes = b""


def build_nsto_bytes(
    isa_wire_id: int,
    entries: Sequence[NstoEntrySpec],
    deps: Sequence[NstoDep] = (),
    tail_pad: bytes = b"",
) -> bytes:
    """Build a canonical `NSTO` v1 binary matching the shared Wave 54 wire spec."""
    if isa_wire_id not in NSTO_ISA_WIRE_ID_TO_NAME:
        raise NstoError("E_NSTO_UNSUPPORTED_ISA", f"unsupported isa_wire_id {isa_wire_id}")
    if not (1 <= len(entries) <= NSTO_MAX_ENTRIES):
        raise NstoError("E_NSTO_BAD_ENTRY_COUNT", f"invalid entry_count {len(entries)}")
    if len(deps) > NSTO_MAX_DEPS:
        raise NstoError("E_NSTO_BAD_DEP_COUNT", f"invalid dep_count {len(deps)}")

    tramp_len = len(entries) * NSTO_TRAMPOLINE_STRIDE
    body_buf = bytearray()
    body_offsets: List[int] = []

    for e in entries:
        body_buf.extend(e.pre_gap)
        body_offsets.append(tramp_len + len(body_buf))
        body_buf.extend(e.body)
    body_buf.extend(tail_pad)

    tramp_buf = bytearray()
    for idx, body_off in enumerate(body_offsets):
        slot_off = idx * NSTO_TRAMPOLINE_STRIDE
        if isa_wire_id == NSTO_ISA_X86_64_BASELINE:
            rel32 = body_off - (slot_off + 5)
            tramp_buf.append(0xE9)
            tramp_buf.extend(struct.pack("<i", rel32))
            tramp_buf.extend(b"\xcc\xcc\xcc")
        else:
            delta = body_off - slot_off
            if delta <= 0 or (delta % 4) != 0:
                raise NstoError("E_NSTO_A64_UNALIGNED", f"aarch64 trampoline delta {delta} unaligned")
            insn = 0x14000000 | (delta >> 2)
            tramp_buf.extend(struct.pack("<I", insn))
            tramp_buf.extend(NSTO_A64_BRK0_BYTES)

    rx_code = bytes(tramp_buf) + bytes(body_buf)
    table_end = (
        NSTO_HEADER_SIZE
        + len(deps) * NSTO_DEP_RECORD_SIZE
        + len(entries) * NSTO_ENTRY_RECORD_SIZE
    )
    code_offset = _align_up_16(table_end)

    out = bytearray()
    out.extend(NSTO_MAGIC)
    out.extend(
        struct.pack(
            "<IIIIIIQQ",
            NSTO_VERSION,
            0,
            isa_wire_id,
            len(entries),
            len(deps),
            NSTO_TRAMPOLINE_STRIDE,
            code_offset,
            len(rx_code),
        )
    )
    for dep in deps:
        if len(dep.dep_artifact_blake3) != 32 or len(dep.dep_abi_id) != 32:
            raise ValueError("dep digests must be 32 bytes")
        out.extend(dep.dep_artifact_blake3)
        out.extend(dep.dep_abi_id)
    for idx, (e, body_off) in enumerate(zip(entries, body_offsets)):
        if len(e.contract_id) != 32:
            raise ValueError("contract_id must be 32 bytes")
        out.extend(e.contract_id)
        out.extend(
            struct.pack(
                "<IIIIQQ",
                idx,
                body_off,
                len(e.body),
                e.stack_bound_bytes,
                e.cap_mask,
                0,
            )
        )
    out.extend(b"\x00" * (code_offset - len(out)))
    out.extend(rx_code)
    return bytes(out)


# ---------------------------------------------------------------------------
# Strict W^X Zero-`dlopen` / Zero-`ld.so` Direct `mmap` Execution & Base Table
# ---------------------------------------------------------------------------

_PROT_READ = 1
_PROT_WRITE = 2
_PROT_EXEC = 4

_CACHED_MPROTECT: Optional[Callable[[int, int, int], int]] = None
_CACHED_CLEAR_CACHE: Optional[Callable[[int, int], None]] = None
_CLEAR_CACHE_PROBED: bool = False


def _get_mprotect() -> Callable[[int, int, int], int]:
    """Resolve `mprotect` from the already-linked process symbol table (ZERO `dlopen` of user `.so`)."""
    global _CACHED_MPROTECT
    if _CACHED_MPROTECT is None:
        try:
            libc = ctypes.CDLL(None, use_errno=True)
            fn = libc.mprotect
        except (OSError, AttributeError):
            libc_name = ctypes.util.find_library("c") or "libc.so.6"
            libc = ctypes.CDLL(libc_name, use_errno=True)
            fn = libc.mprotect
        fn.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int]
        fn.restype = ctypes.c_int
        _CACHED_MPROTECT = fn
    return _CACHED_MPROTECT


def _clear_icache_if_needed(addr: int, size: int) -> None:
    """Flush instruction cache on non-x86 architectures (e.g. AArch64) before `mprotect(RX)`."""
    machine = platform.machine().lower()
    if machine in ("x86_64", "amd64", "i386", "i686", "x86"):
        return
    global _CACHED_CLEAR_CACHE, _CLEAR_CACHE_PROBED
    if not _CLEAR_CACHE_PROBED:
        _CLEAR_CACHE_PROBED = True
        for lib_candidate in (None, "libgcc_s.so.1", ctypes.util.find_library("c") or "libc.so.6"):
            try:
                lib = ctypes.CDLL(lib_candidate)
                fn = getattr(lib, "__clear_cache", None)
                if fn is not None:
                    fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
                    fn.restype = None
                    _CACHED_CLEAR_CACHE = fn
                    break
            except OSError:
                continue
    if _CACHED_CLEAR_CACHE is None:
        raise NstoError(
            "E_NSTO_ICACHE_FLUSH_UNAVAILABLE",
            f"non-x86 architecture `{machine}` requires __clear_cache before mprotect(RX), but symbol was not found",
        )
    _CACHED_CLEAR_CACHE(addr, addr + size)


class MappedNstoImage:
    """W^X anonymous `mmap` (`RW -> RX`) of a verified `NSTO` v1 RX image — ZERO `dlopen`/`ld.so`."""

    def __init__(self, artifact: VerifiedNstoArtifact) -> None:
        if not isinstance(artifact, VerifiedNstoArtifact):
            raise TypeError("MappedNstoImage requires a VerifiedNstoArtifact")
        self.artifact = artifact
        rx = artifact.rx_code
        map_size = ((len(rx) + NSTO_PAGE_SIZE - 1) // NSTO_PAGE_SIZE) * NSTO_PAGE_SIZE
        # Step 1: Anonymous RW allocation (NEVER RWX, ZERO temp files).
        buf = mmap.mmap(-1, map_size, prot=mmap.PROT_READ | mmap.PROT_WRITE)
        buf.write(rx)
        addr = ctypes.addressof(ctypes.c_char.from_buffer(buf))
        # Step 1.5: Flush I-cache on non-x86 architectures before sealing RX.
        try:
            _clear_icache_if_needed(addr, map_size)
        except Exception:
            buf.close()
            raise
        # Step 2: Seal strictly to RX (`PROT_READ | PROT_EXEC`).
        rc = _get_mprotect()(addr, map_size, _PROT_READ | _PROT_EXEC)
        if rc != 0:
            errno = ctypes.get_errno()
            buf.close()
            raise NstoError(
                "E_NSTO_MPROTECT_FAILED",
                f"mprotect(PROT_READ|PROT_EXEC) failed with errno={errno}",
            )
        self._mmap: Optional[mmap.mmap] = buf
        self.base_addr = addr
        self.map_size = map_size

    def close(self) -> None:
        if self._mmap is not None:
            self._mmap.close()
            self._mmap = None

    def __enter__(self) -> "MappedNstoImage":
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()


@dataclass
class _BaseTableSlot:
    artifact: VerifiedNstoArtifact
    base_addr: int
    generation: int
    mapped: Optional[MappedNstoImage]


class ArtifactBaseTable:
    """`O(artifacts)` W^X store-linked base table with atomic zero-rebuild hot-swap."""

    def __init__(self, *, live_mmap: bool = True) -> None:
        self._live_mmap = live_mmap
        self._slots: List[_BaseTableSlot] = []
        self._retired_slabs: List[MappedNstoImage] = []
        self._closed = False
        self.mmap_alloc_count = 0
        self.hotswap_count = 0

    @property
    def artifact_count(self) -> int:
        return len(self._slots)

    @property
    def retired_slab_count(self) -> int:
        return len(self._retired_slabs)

    def retire_old_slabs(self) -> int:
        """Unmap all slabs retired by prior hot-swaps once callers have drained live handles."""
        self._assert_open()
        count = len(self._retired_slabs)
        for slab in self._retired_slabs:
            slab.close()
        self._retired_slabs.clear()
        return count

    def _assert_open(self) -> None:
        if self._closed:
            raise NstoError("E_NSTO_CLOSED", "ArtifactBaseTable has been closed")

    def _check_disjoint(
        self,
        base_addr: int,
        code_len: int,
    ) -> None:
        if not isinstance(base_addr, int) or isinstance(base_addr, bool) or base_addr <= 0:
            raise NstoError(
                "E_NSTO_INVALID_BASE_ADDR",
                f"invalid base_addr {base_addr!r} (must be > 0)",
            )
        if (base_addr % NSTO_PAGE_SIZE) != 0:
            raise NstoError(
                "E_NSTO_UNALIGNED_BASE",
                f"base_addr 0x{base_addr:x} is not {NSTO_PAGE_SIZE}-byte page aligned",
            )
        if code_len <= 0 or base_addr > 0xFFFFFFFFFFFFFFFF - code_len:
            raise NstoError(
                "E_NSTO_INVALID_BASE_ADDR",
                f"invalid base range [0x{base_addr:x}, +0x{code_len:x})",
            )
        new_end = base_addr + code_len
        for idx, slot in enumerate(self._slots):
            s_start = slot.base_addr
            s_end = s_start + slot.artifact.code_len
            if base_addr < s_end and s_start < new_end:
                raise NstoError(
                    "E_NSTO_OVERLAPPING_BASE_RANGE",
                    f"base range [0x{base_addr:x}, 0x{new_end:x}) overlaps slot {idx}",
                )

    def register_artifact(
        self,
        nsto_bytes: bytes | bytearray | memoryview,
        *,
        expected_artifact_blake3: Optional[bytes | str] = None,
        expected_code_blake3: Optional[bytes | str] = None,
        expected_isa_wire_id: Optional[int] = None,
        synthetic_base_addr: Optional[int] = None,
    ) -> int:
        """Verify and register an immutable `NSTO` v1 artifact (`O(1)` base slot, BEFORE any `mmap`)."""
        self._assert_open()
        if len(self._slots) >= NSTO_MAX_BASE_SLOTS:
            raise NstoError(
                "E_NSTO_TABLE_FULL",
                f"ArtifactBaseTable full (max {NSTO_MAX_BASE_SLOTS} artifacts)",
            )
        # Fail-closed verification BEFORE any executable allocation!
        art = verify_nsto_pinned(
            nsto_bytes,
            expected_artifact_blake3=expected_artifact_blake3,
            expected_code_blake3=expected_code_blake3,
            expected_isa_wire_id=expected_isa_wire_id,
        )
        if self._live_mmap:
            mapped = MappedNstoImage(art)
            self.mmap_alloc_count += 1
            base_addr = mapped.base_addr
            try:
                self._check_disjoint(base_addr, art.code_len)
            except NstoError:
                mapped.close()
                raise
            self._slots.append(
                _BaseTableSlot(artifact=art, base_addr=base_addr, generation=1, mapped=mapped)
            )
        else:
            if synthetic_base_addr is None:
                synthetic_base_addr = 0x1000_0000 + len(self._slots) * 0x0100_0000
            self._check_disjoint(synthetic_base_addr, art.code_len)
            self._slots.append(
                _BaseTableSlot(
                    artifact=art,
                    base_addr=synthetic_base_addr,
                    generation=1,
                    mapped=None,
                )
            )
        return len(self._slots) - 1

    def get_artifact(self, dep_idx: int) -> VerifiedNstoArtifact:
        self._assert_open()
        if dep_idx < 0 or dep_idx >= len(self._slots):
            raise NstoError("E_NSTO_BAD_DEP_INDEX", f"dep_idx {dep_idx} out of bounds")
        return self._slots[dep_idx].artifact

    def get_base_addr(self, dep_idx: int) -> int:
        self._assert_open()
        if dep_idx < 0 or dep_idx >= len(self._slots):
            raise NstoError("E_NSTO_BAD_DEP_INDEX", f"dep_idx {dep_idx} out of bounds")
        return self._slots[dep_idx].base_addr

    def get_generation(self, dep_idx: int) -> int:
        self._assert_open()
        if dep_idx < 0 or dep_idx >= len(self._slots):
            raise NstoError("E_NSTO_BAD_DEP_INDEX", f"dep_idx {dep_idx} out of bounds")
        return self._slots[dep_idx].generation

    def resolve_slot_offset(self, dep_idx: int, slot_idx: int) -> int:
        art = self.get_artifact(dep_idx)
        if slot_idx < 0 or slot_idx >= art.entry_count:
            raise NstoError(
                "E_NSTO_BAD_SLOT_LOOKUP",
                f"slot_idx {slot_idx} >= entry_count {art.entry_count} for dep {dep_idx}",
            )
        return slot_idx * NSTO_TRAMPOLINE_STRIDE

    def resolve_slot_address(self, dep_idx: int, slot_idx: int) -> int:
        offset = self.resolve_slot_offset(dep_idx, slot_idx)
        return self._slots[dep_idx].base_addr + offset

    def get_cfunc(
        self,
        dep_idx: int,
        slot_idx: int,
        restype: Any,
        argtypes: Sequence[Any],
    ) -> Any:
        """Bind a `ctypes.CFUNCTYPE` directly to `base_table[dep_idx] + slot_idx * 8` (ZERO `dlopen`)."""
        self._assert_open()
        if not self._live_mmap:
            raise NstoError("E_NSTO_NOT_LIVE_MAPPED", "ArtifactBaseTable was created with live_mmap=False")
        addr = self.resolve_slot_address(dep_idx, slot_idx)
        fn_type = ctypes.CFUNCTYPE(restype, *argtypes)
        return fn_type(addr)

    def hot_swap_artifact(
        self,
        dep_idx: int,
        new_nsto_bytes: bytes | bytearray | memoryview,
        *,
        expected_artifact_blake3: Optional[bytes | str] = None,
        expected_code_blake3: Optional[bytes | str] = None,
        expected_isa_wire_id: Optional[int] = None,
        synthetic_base_addr: Optional[int] = None,
    ) -> VerifiedNstoArtifact:
        """Atomically hot-swap `base[dep_idx]` after proving `c_new <= c_old` BEFORE any `mmap`."""
        self._assert_open()
        if dep_idx < 0 or dep_idx >= len(self._slots):
            raise NstoError("E_NSTO_BAD_DEP_INDEX", f"dep_idx {dep_idx} out of bounds")
        old_slot = self._slots[dep_idx]

        # 1. Verify structure + content pins BEFORE any `mmap` or mutation!
        new_art = verify_nsto_pinned(
            new_nsto_bytes,
            expected_artifact_blake3=expected_artifact_blake3,
            expected_code_blake3=expected_code_blake3,
            expected_isa_wire_id=expected_isa_wire_id,
        )
        # 2. Enforce monotone hot-swap contract subsumption `c_new <= c_old` BEFORE `mmap`!
        check_nsto_hotswap_subsumption(old_slot.artifact, new_art)

        next_gen = old_slot.generation + 1
        if next_gen > 0xFFFFFFFFFFFFFFFF:
            raise NstoError("E_NSTO_GENERATION_OVERFLOW", "slot generation overflows u64")

        # 3. Map new RX image and enforce 4 KiB alignment + pairwise disjointness against ALL
        #    active slots INCLUDING the retiring slot before swapping the base pointer.
        if self._live_mmap:
            new_mapped = MappedNstoImage(new_art)
            self.mmap_alloc_count += 1
            try:
                self._check_disjoint(new_mapped.base_addr, new_art.code_len)
            except NstoError:
                new_mapped.close()
                raise
            old_mapped = old_slot.mapped
            self._slots[dep_idx] = _BaseTableSlot(
                artifact=new_art,
                base_addr=new_mapped.base_addr,
                generation=next_gen,
                mapped=new_mapped,
            )
            if old_mapped is not None:
                # Retain retired slab until explicit `retire_old_slabs()` / `close()` so live
                # `ctypes.CFUNCTYPE` handles cannot UAF/SIGSEGV mid-flight.
                self._retired_slabs.append(old_mapped)
        else:
            new_base = (
                synthetic_base_addr
                if synthetic_base_addr is not None
                else old_slot.base_addr + 0x0010_0000
            )
            self._check_disjoint(new_base, new_art.code_len)
            self._slots[dep_idx] = _BaseTableSlot(
                artifact=new_art,
                base_addr=new_base,
                generation=next_gen,
                mapped=None,
            )

        self.hotswap_count += 1
        return new_art

    def table_blake3(self) -> bytes:
        """Canonical BLAKE3-256 digest matching `noble-verify-core::ArtifactBaseTableCore::table_blake3`."""
        self._assert_open()
        if os.environ.get("NOBLE_DISABLE_VERIFIED_ABI") != "1":
            abi_path = discover_verified_abi_lib()
            if abi_path is not None:
                return compute_base_table_blake3_via_verified_abi(self, lib_path=abi_path)
        buf = bytearray(NSTO_TABLE_BLAKE3_DOMAIN)
        buf.extend(struct.pack("<I", len(self._slots)))
        for dep_idx, slot in enumerate(self._slots):
            art = slot.artifact
            buf.extend(
                struct.pack(
                    "<IQQIIQ",
                    dep_idx,
                    slot.base_addr,
                    art.code_len,
                    art.entry_count,
                    art.isa_wire_id,
                    slot.generation,
                )
            )
            buf.extend(art.artifact_blake3)
            buf.extend(art.code_blake3)
        return blake3_256(bytes(buf))

    def close(self) -> None:
        if not self._closed:
            for slot in self._slots:
                if slot.mapped is not None:
                    slot.mapped.close()
                    slot.mapped = None
            for slab in self._retired_slabs:
                slab.close()
            self._retired_slabs.clear()
            self._slots.clear()
            self._closed = True

    def __enter__(self) -> "ArtifactBaseTable":
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()


# ---------------------------------------------------------------------------
# Single Verus-Verified C-ABI Bridge Delegation (`libnoble_verify_abi.so`)
# ---------------------------------------------------------------------------


class _CNstoVerifyOut(ctypes.Structure):
    _fields_ = [
        ("version", ctypes.c_uint32),
        ("isa_wire_id", ctypes.c_uint32),
        ("entry_count", ctypes.c_uint32),
        ("dep_count", ctypes.c_uint32),
        ("trampoline_stride", ctypes.c_uint32),
        ("reserved", ctypes.c_uint32),
        ("code_offset", ctypes.c_uint64),
        ("code_len", ctypes.c_uint64),
        ("trampoline_end", ctypes.c_uint64),
        ("artifact_blake3", ctypes.c_uint8 * 32),
        ("code_blake3", ctypes.c_uint8 * 32),
    ]


class _CBaseTableSlotDesc(ctypes.Structure):
    _fields_ = [
        ("dep_idx", ctypes.c_uint32),
        ("entry_count", ctypes.c_uint32),
        ("isa_wire_id", ctypes.c_uint32),
        ("reserved", ctypes.c_uint32),
        ("base_addr", ctypes.c_uint64),
        ("code_len", ctypes.c_uint64),
        ("generation", ctypes.c_uint64),
        ("artifact_blake3", ctypes.c_uint8 * 32),
        ("code_blake3", ctypes.c_uint8 * 32),
    ]


@dataclass(frozen=True)
class VerifiedAbiNstoSummary:
    version: int
    isa_wire_id: int
    isa_name: str
    entry_count: int
    dep_count: int
    trampoline_stride: int
    code_offset: int
    code_len: int
    trampoline_end: int
    artifact_blake3: bytes
    code_blake3: bytes
    trust_level: str = NSTO_HONEST_TRUST_LEVEL
    lean_proof_replayed: bool = False


def _configure_nsto_abi_fns(lib: ctypes.CDLL) -> None:
    if getattr(lib, "_noble_nsto_abi_configured", False):
        return
    lib.noble_verify_nsto_v1_abi.argtypes = [
        ctypes.c_void_p,
        ctypes.c_size_t,
        ctypes.c_void_p,
        ctypes.c_void_p,
        ctypes.c_uint32,
        ctypes.POINTER(_CNstoVerifyOut),
    ]
    lib.noble_verify_nsto_v1_abi.restype = ctypes.c_int32
    lib.noble_verify_hotswap_subsumption_abi.argtypes = [
        ctypes.c_void_p,
        ctypes.c_size_t,
        ctypes.c_void_p,
        ctypes.c_size_t,
        ctypes.POINTER(_CNstoVerifyOut),
    ]
    lib.noble_verify_hotswap_subsumption_abi.restype = ctypes.c_int32
    lib.noble_compute_base_table_blake3_abi.argtypes = [
        ctypes.POINTER(_CBaseTableSlotDesc),
        ctypes.c_size_t,
        ctypes.c_void_p,
    ]
    lib.noble_compute_base_table_blake3_abi.restype = ctypes.c_int32
    setattr(lib, "_noble_nsto_abi_configured", True)


def _summary_from_c_nsto(out: _CNstoVerifyOut) -> VerifiedAbiNstoSummary:
    return VerifiedAbiNstoSummary(
        version=out.version,
        isa_wire_id=out.isa_wire_id,
        isa_name=NSTO_ISA_WIRE_ID_TO_NAME.get(out.isa_wire_id, "unknown"),
        entry_count=out.entry_count,
        dep_count=out.dep_count,
        trampoline_stride=out.trampoline_stride,
        code_offset=out.code_offset,
        code_len=out.code_len,
        trampoline_end=out.trampoline_end,
        artifact_blake3=bytes(out.artifact_blake3),
        code_blake3=bytes(out.code_blake3),
    )


def verify_nsto_via_verified_abi(
    data: bytes | bytearray | memoryview,
    *,
    expected_artifact_blake3: Optional[bytes | str] = None,
    expected_code_blake3: Optional[bytes | str] = None,
    expected_isa_wire_id: Optional[int] = None,
    lib_path: Optional[str] = None,
) -> VerifiedAbiNstoSummary:
    """Delegate `NSTO` v1 verification to Verus-backed `libnoble_verify_abi`."""
    bridge = load_verified_abi_bridge(lib_path)
    _configure_nsto_abi_fns(bridge.lib)
    raw = bytes(data)
    raw_buf = ctypes.create_string_buffer(raw, len(raw)) if raw else ctypes.create_string_buffer(1)
    art_pin = (
        _normalize_pin32(expected_artifact_blake3, "expected_artifact_blake3")
        if expected_artifact_blake3 is not None
        else None
    )
    code_pin = (
        _normalize_pin32(expected_code_blake3, "expected_code_blake3")
        if expected_code_blake3 is not None
        else None
    )
    art_buf = ctypes.create_string_buffer(art_pin, 32) if art_pin is not None else None
    code_buf = ctypes.create_string_buffer(code_pin, 32) if code_pin is not None else None
    out = _CNstoVerifyOut()
    rc = bridge.lib.noble_verify_nsto_v1_abi(
        ctypes.addressof(raw_buf),
        len(raw),
        ctypes.addressof(art_buf) if art_buf is not None else None,
        ctypes.addressof(code_buf) if code_buf is not None else None,
        expected_isa_wire_id or 0,
        ctypes.byref(out),
    )
    if rc != 0:
        raise NstoError(bridge.status_code(rc), f"libnoble_verify_abi rejected NSTO (status={rc})")
    return _summary_from_c_nsto(out)


def verify_hotswap_subsumption_via_verified_abi(
    old_nsto_bytes: bytes | bytearray | memoryview,
    new_nsto_bytes: bytes | bytearray | memoryview,
    *,
    lib_path: Optional[str] = None,
) -> VerifiedAbiNstoSummary:
    """Delegate `NSTO` v1 monotone hot-swap subsumption (`c_new <= c_old`) to `libnoble_verify_abi`."""
    bridge = load_verified_abi_bridge(lib_path)
    _configure_nsto_abi_fns(bridge.lib)
    old_raw = bytes(old_nsto_bytes)
    new_raw = bytes(new_nsto_bytes)
    old_buf = ctypes.create_string_buffer(old_raw, len(old_raw)) if old_raw else ctypes.create_string_buffer(1)
    new_buf = ctypes.create_string_buffer(new_raw, len(new_raw)) if new_raw else ctypes.create_string_buffer(1)
    out = _CNstoVerifyOut()
    rc = bridge.lib.noble_verify_hotswap_subsumption_abi(
        ctypes.addressof(old_buf),
        len(old_raw),
        ctypes.addressof(new_buf),
        len(new_raw),
        ctypes.byref(out),
    )
    if rc != 0:
        raise NstoError(bridge.status_code(rc), f"libnoble_verify_abi rejected hotswap (status={rc})")
    return _summary_from_c_nsto(out)


def compute_base_table_blake3_via_verified_abi(
    table: ArtifactBaseTable,
    *,
    lib_path: Optional[str] = None,
) -> bytes:
    """Delegate W^X disjointness + canonical base-table BLAKE3 digest to `libnoble_verify_abi`."""
    bridge = load_verified_abi_bridge(lib_path)
    _configure_nsto_abi_fns(bridge.lib)
    slots = table._slots
    arr_ty = _CBaseTableSlotDesc * len(slots)
    c_slots = arr_ty()
    for idx, slot in enumerate(slots):
        art = slot.artifact
        c_slots[idx].dep_idx = idx
        c_slots[idx].entry_count = art.entry_count
        c_slots[idx].isa_wire_id = art.isa_wire_id
        c_slots[idx].reserved = 0
        c_slots[idx].base_addr = slot.base_addr
        c_slots[idx].code_len = art.code_len
        c_slots[idx].generation = slot.generation
        ctypes.memmove(c_slots[idx].artifact_blake3, art.artifact_blake3, 32)
        ctypes.memmove(c_slots[idx].code_blake3, art.code_blake3, 32)
    digest_out = (ctypes.c_uint8 * 32)()
    rc = bridge.lib.noble_compute_base_table_blake3_abi(
        c_slots if len(slots) > 0 else None,
        len(slots),
        ctypes.addressof(digest_out),
    )
    if rc != 0:
        raise NstoError(
            bridge.status_code(rc),
            f"libnoble_verify_abi rejected base table digest (status={rc})",
        )
    return bytes(digest_out)
