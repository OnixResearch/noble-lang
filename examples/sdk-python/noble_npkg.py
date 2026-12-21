"""Zero-dependency Python stdlib consumer SDK for Noble `.npkg` v1/v2 containers.

Security & Honest Trust Boundary (matching docs/SCOPE_CARD.md and Vault #37):
- `trust_level = "authenticated_pinned_code"` (`lean_proof_replayed = False`):
  Authenticating an `.npkg` against a `noble-pinned-spec-manifest/v2` proves that the
  container structure, zero-padding gaps, section BLAKE3-256 digests, `NFAT` multi-ISA
  slices, and exact executable symbol bytes/offsets match the consumer's out-of-band pin.
  It does NOT replay a Lean 4.35 theorem proof.
- Strict fail-closed verification runs BEFORE any executable memory mapping (`W^X`:
  allocated `PROT_READ | PROT_WRITE`, populated with verified `exec_text`, then sealed
  to `PROT_READ | PROT_EXEC` via `mprotect`; never `RWX`).
- Zero external dependencies: pure-Python BLAKE3-256 + Python stdlib only.
"""

from __future__ import annotations

import ctypes
import ctypes.util
import hmac
import json
import mmap
import os
import platform
import struct
from dataclasses import dataclass
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

# ---------------------------------------------------------------------------
# Wire constants matching `crates/noble-verify-core/src/npkg_core.rs`
# ---------------------------------------------------------------------------

NPKG_MAGIC_V1 = b"NPKG\x01\x00\x00\x00"
NPKG_MAGIC_V2 = b"NPKG\x02\x00\x00\x00"
NPKG_VERSION_V1 = 1
NPKG_VERSION_V2 = 2
NPKG_HEADER_SIZE = 512
NPKG_HEADER_HASH_COVERED = 480
NPKG_PAGE_SIZE = 4096
NPKG_SYMTAB_ENTRY_SIZE = 128
NPKG_SYM_NAME_MAX = 64
NPKG_SYM_ISA_MAX = 48
NPKG_MAX_SYMBOLS = 4096
NPKG_MAX_METADATA_BYTES = 16 * 1024 * 1024
NPKG_MAX_FILE_BYTES = 256 * 1024 * 1024
NPKG_MAX_ISA_SLICES = 16

NPKG_FLAG_HAS_EXEC_TEXT = 1 << 0
NPKG_FLAG_HAS_WITNESS = 1 << 1
NPKG_FLAG_HAS_APPROVAL = 1 << 2
NPKG_FLAG_ELF_EXEC = 1 << 3
NPKG_FLAG_ELF_DYN = 1 << 4
NPKG_FLAG_FAT_MULTI_ISA = 1 << 5
NPKG_KNOWN_FLAGS_MASK = (
    NPKG_FLAG_HAS_EXEC_TEXT
    | NPKG_FLAG_HAS_WITNESS
    | NPKG_FLAG_HAS_APPROVAL
    | NPKG_FLAG_ELF_EXEC
    | NPKG_FLAG_ELF_DYN
    | NPKG_FLAG_FAT_MULTI_ISA
)

NFAT_PAYLOAD_MAGIC = b"NFAT\x01\x00\x00\x00"
NFAT_PAYLOAD_HEADER_SIZE = 16
NFAT_SLICE_RECORD_SIZE = 64

ISA_WIRE_ID_TO_NAME: Dict[int, str] = {
    1: "x86_64-avx512vl",
    2: "x86_64-avx2",
    3: "x86_64-baseline",
    4: "aarch64-neon",
    5: "wasm32",
    6: "riscv64",
}
ISA_NAME_TO_WIRE_ID: Dict[str, int] = {v: k for k, v in ISA_WIRE_ID_TO_NAME.items()}

SCHEMA_PINNED_SPEC_MANIFEST_V1 = "noble-pinned-spec-manifest/v1"
SCHEMA_PINNED_SPEC_MANIFEST_V2 = "noble-pinned-spec-manifest/v2"
SYMBOL_RECEIPT_BUNDLE_SCHEMA = "noble-symbol-receipt-bundle/v1"
SYMBOL_RECEIPT_BUNDLE_DIGEST_DOMAIN = "noble-symbol-receipt-bundle-digest/v1"

DEV_CI_LMS_PUBKEY_BLAKE3_HEX = "68b037bd70adb2f75b65676800f5b6b3623852fc8398415276368cce70f54ad8"
LMS_PUBKEY_BYTES = 56
HSS_PUBKEY_BYTES = 60

HONEST_TRUST_LEVEL = "authenticated_pinned_code"
HONEST_SCOPE_NOTICE = (
    "authenticated_pinned_code ONLY (lean_proof_replayed=False): verifies .npkg container "
    "integrity and noble-pinned-spec-manifest/v2 exact symbol code/offset pins; does NOT "
    "replay Lean 4.35 proof exports."
)


class NpkgError(ValueError):
    """Fail-closed `.npkg` verification or manifest authentication error."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


# ---------------------------------------------------------------------------
# Pure-Python BLAKE3-256 (zero external dependencies)
# ---------------------------------------------------------------------------

_B3_IV: Tuple[int, ...] = (
    0x6A09E667,
    0xBB67AE85,
    0x3C6EF372,
    0xA54FF53A,
    0x510E527F,
    0x9B05688C,
    0x1F83D9AB,
    0x5BE0CD19,
)
_B3_MSG_PERM: Tuple[int, ...] = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
_B3_CHUNK_LEN = 1024
_B3_BLOCK_LEN = 64
_B3_FLAG_CHUNK_START = 1 << 0
_B3_FLAG_CHUNK_END = 1 << 1
_B3_FLAG_PARENT = 1 << 2
_B3_FLAG_ROOT = 1 << 3
_MASK32 = 0xFFFFFFFF


def _rotr32(x: int, n: int) -> int:
    return ((x >> n) | ((x << (32 - n)) & _MASK32)) & _MASK32


def _b3_g(s: List[int], a: int, b: int, c: int, d: int, mx: int, my: int) -> None:
    s[a] = (s[a] + s[b] + mx) & _MASK32
    s[d] = _rotr32(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & _MASK32
    s[b] = _rotr32(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b] + my) & _MASK32
    s[d] = _rotr32(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & _MASK32
    s[b] = _rotr32(s[b] ^ s[c], 7)


def _b3_compress(
    cv: Sequence[int],
    block_words: Sequence[int],
    counter: int,
    block_len: int,
    flags: int,
) -> List[int]:
    s = [
        cv[0],
        cv[1],
        cv[2],
        cv[3],
        cv[4],
        cv[5],
        cv[6],
        cv[7],
        _B3_IV[0],
        _B3_IV[1],
        _B3_IV[2],
        _B3_IV[3],
        counter & _MASK32,
        (counter >> 32) & _MASK32,
        block_len & _MASK32,
        flags & _MASK32,
    ]
    m = list(block_words)
    for r in range(7):
        _b3_g(s, 0, 4, 8, 12, m[0], m[1])
        _b3_g(s, 1, 5, 9, 13, m[2], m[3])
        _b3_g(s, 2, 6, 10, 14, m[4], m[5])
        _b3_g(s, 3, 7, 11, 15, m[6], m[7])
        _b3_g(s, 0, 5, 10, 15, m[8], m[9])
        _b3_g(s, 1, 6, 11, 12, m[10], m[11])
        _b3_g(s, 2, 7, 8, 13, m[12], m[13])
        _b3_g(s, 3, 4, 9, 14, m[14], m[15])
        if r < 6:
            m = [m[i] for i in _B3_MSG_PERM]
    for i in range(8):
        s[i] ^= s[i + 8]
        s[i + 8] ^= cv[i]
    return s


def _block_to_words(block: bytes) -> Tuple[int, ...]:
    if len(block) < _B3_BLOCK_LEN:
        block = block + b"\x00" * (_B3_BLOCK_LEN - len(block))
    return struct.unpack("<16I", block)


def _chunk_cv(chunk: bytes, counter: int, is_root: bool) -> List[int]:
    cv = list(_B3_IV)
    if not chunk:
        flags = _B3_FLAG_CHUNK_START | _B3_FLAG_CHUNK_END | (_B3_FLAG_ROOT if is_root else 0)
        return _b3_compress(cv, (0,) * 16, counter, 0, flags)[:8]
    offset = 0
    total = len(chunk)
    block_idx = 0
    while offset < total:
        end = min(offset + _B3_BLOCK_LEN, total)
        block = chunk[offset:end]
        flags = 0
        if block_idx == 0:
            flags |= _B3_FLAG_CHUNK_START
        if end == total:
            flags |= _B3_FLAG_CHUNK_END
            if is_root:
                flags |= _B3_FLAG_ROOT
        cv = _b3_compress(cv, _block_to_words(block), counter, len(block), flags)[:8]
        offset = end
        block_idx += 1
    return cv


def blake3_256(data: bytes | bytearray | memoryview) -> bytes:
    """Compute canonical 32-byte BLAKE3-256 digest in pure Python."""
    view = memoryview(data)
    total = len(view)
    if total <= _B3_CHUNK_LEN:
        words = _chunk_cv(bytes(view), 0, is_root=True)
        return struct.pack("<8I", *words)

    cv_stack: List[List[int]] = []
    chunk_counter = 0
    pos = 0
    while pos + _B3_CHUNK_LEN < total:
        cv = _chunk_cv(bytes(view[pos : pos + _B3_CHUNK_LEN]), chunk_counter, is_root=False)
        chunk_counter += 1
        pos += _B3_CHUNK_LEN
        total_chunks = chunk_counter
        while (total_chunks & 1) == 0:
            left = cv_stack.pop()
            cv = _b3_compress(_B3_IV, left + cv, 0, _B3_BLOCK_LEN, _B3_FLAG_PARENT)[:8]
            total_chunks >>= 1
        cv_stack.append(cv)

    right = _chunk_cv(bytes(view[pos:total]), chunk_counter, is_root=False)
    while len(cv_stack) > 1:
        left = cv_stack.pop()
        right = _b3_compress(_B3_IV, left + right, 0, _B3_BLOCK_LEN, _B3_FLAG_PARENT)[:8]
    left = cv_stack.pop()
    root_words = _b3_compress(
        _B3_IV, left + right, 0, _B3_BLOCK_LEN, _B3_FLAG_PARENT | _B3_FLAG_ROOT
    )[:8]
    return struct.pack("<8I", *root_words)


def blake3_256_hex(data: bytes | bytearray | memoryview) -> str:
    return blake3_256(data).hex()


# ---------------------------------------------------------------------------
# `.npkg` v1/v2 + `NFAT` Data Structures & Structural Verifier
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class NpkgSymbol:
    name: str
    exec_offset: int
    size_bytes: int
    stack_bound_bytes: int
    isa: str


@dataclass(frozen=True)
class NpkgFatSlice:
    isa_profile: str
    wire_id: int
    payload_offset: int
    payload_size_bytes: int
    artifact_blake3: bytes
    payload_bytes: bytes


@dataclass(frozen=True)
class NpkgStructuralPackage:
    format_name: str
    version: int
    flags: int
    elf_kind: str
    is_fat_multi_isa: bool
    spec_id: bytes
    contract_id: bytes
    abi_id: bytes
    artifact_blake3: bytes
    header_blake3: bytes
    exec_text_blake3: bytes
    witness_blake3: bytes
    exec_text: bytes
    payload: bytes
    metadata_bytes: bytes
    metadata_text_vaddr: Optional[int]
    witness_bytes: bytes
    symbols: Tuple[NpkgSymbol, ...]
    fat_slices: Tuple[NpkgFatSlice, ...]

    def select_isa_slice(self, preferred_profiles: Sequence[str]) -> Optional[NpkgFatSlice]:
        if not self.fat_slices:
            return None
        by_isa = {sl.isa_profile: sl for sl in self.fat_slices}
        for prof in preferred_profiles:
            if prof in by_isa:
                return by_isa[prof]
        return None


@dataclass(frozen=True)
class AuthenticatedNpkgPackage:
    package: NpkgStructuralPackage
    manifest_schema: str
    manifest_blake3_hex: str
    target_isa: Optional[str]
    pinned_symbols: Tuple[str, ...]
    authenticated_symbols: Tuple[NpkgSymbol, ...]
    trust_level: str = HONEST_TRUST_LEVEL
    lean_proof_replayed: bool = False
    honest_scope_notice: str = HONEST_SCOPE_NOTICE


def _checked_slice(buf: bytes, off: int, length: int, label: str) -> bytes:
    if length == 0:
        if off != 0:
            raise NpkgError("E_NPKG_SECTION_OOB", f"empty section `{label}` has non-zero offset {off}")
        return b""
    if off < NPKG_HEADER_SIZE or off + length > len(buf):
        raise NpkgError("E_NPKG_SECTION_OOB", f"section `{label}` [{off}..+{length}) out of bounds")
    return buf[off : off + length]


def _verify_zero_gaps(buf: bytes, regions: List[Tuple[int, int, str]]) -> None:
    regions.sort(key=lambda r: (r[0], r[1]))
    cursor = 0
    prev_name = "start"
    for start, end, name in regions:
        if start < cursor:
            raise NpkgError("E_NPKG_OVERLAP", f"regions `{prev_name}` and `{name}` overlap")
        gap = buf[cursor:start]
        if any(b != 0 for b in gap):
            raise NpkgError(
                "E_NPKG_PADDING_TAMPER",
                f"non-zero padding byte in gap [{cursor}..{start}) before `{name}`",
            )
        cursor = end
        prev_name = name
    tail = buf[cursor:]
    if any(b != 0 for b in tail):
        raise NpkgError(
            "E_NPKG_PADDING_TAMPER",
            f"non-zero trailing padding byte after offset {cursor}",
        )


def _decode_nul_padded_str(raw: bytes, field: str) -> str:
    nul = raw.find(0)
    if nul == -1:
        raise NpkgError("E_NPKG_BAD_SYMBOL", f"{field} missing NUL terminator")
    if nul == 0:
        raise NpkgError("E_NPKG_BAD_SYMBOL", f"{field} is empty")
    if any(b != 0 for b in raw[nul:]):
        raise NpkgError("E_NPKG_BAD_SYMBOL", f"{field} has non-zero bytes after NUL")
    try:
        return raw[:nul].decode("utf-8")
    except UnicodeDecodeError as exc:
        raise NpkgError("E_NPKG_BAD_SYMBOL", f"{field} invalid UTF-8: {exc}") from exc


def _decode_nfat_directory(payload: bytes) -> Tuple[NpkgFatSlice, ...]:
    if len(payload) < NFAT_PAYLOAD_HEADER_SIZE or payload[:8] != NFAT_PAYLOAD_MAGIC:
        raise NpkgError("E_NPKG_INVALID_FAT", "fat payload missing NFAT\\x01\\x00\\x00\\x00 magic")
    count, reserved = struct.unpack_from("<II", payload, 8)
    if reserved != 0 or count == 0 or count > NPKG_MAX_ISA_SLICES:
        raise NpkgError(
            "E_NPKG_INVALID_FAT",
            f"invalid NFAT header (count={count}, reserved=0x{reserved:08x})",
        )
    dir_end = NFAT_PAYLOAD_HEADER_SIZE + count * NFAT_SLICE_RECORD_SIZE
    if dir_end > len(payload):
        raise NpkgError("E_NPKG_INVALID_FAT", "NFAT payload truncated inside directory")

    seen_profiles = set()
    regions: List[Tuple[int, int, str]] = [(0, dir_end, "fat_dir")]
    slices: List[NpkgFatSlice] = []
    prev_end = dir_end

    for idx in range(count):
        rec_off = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE
        wire_id, rsv0, sl_off, sl_len, rsv1 = struct.unpack_from("<IIQQQ", payload, rec_off)
        sl_b3 = payload[rec_off + 32 : rec_off + 64]
        if rsv0 != 0 or rsv1 != 0:
            raise NpkgError("E_NPKG_INVALID_FAT", f"NFAT record[{idx}] reserved fields non-zero")
        isa_name = ISA_WIRE_ID_TO_NAME.get(wire_id)
        if isa_name is None:
            raise NpkgError("E_NPKG_UNKNOWN_ISA", f"NFAT record[{idx}] unknown ISA wire_id={wire_id}")
        if isa_name in seen_profiles:
            raise NpkgError("E_NPKG_DUPLICATE_ISA", f"duplicate NFAT ISA profile `{isa_name}`")
        seen_profiles.add(isa_name)
        if sl_len == 0 or sl_off < dir_end or sl_off + sl_len > len(payload):
            raise NpkgError("E_NPKG_SECTION_OOB", f"NFAT slice `{isa_name}` out of bounds")
        if (sl_off & 7) != 0:
            raise NpkgError(
                "E_NPKG_UNALIGNED_SECTION",
                f"NFAT slice `{isa_name}` offset {sl_off} is not 8-byte aligned",
            )
        if sl_off < prev_end:
            raise NpkgError(
                "E_NPKG_OVERLAP",
                f"NFAT slice `{isa_name}` offset {sl_off} precedes previous end {prev_end}",
            )
        prev_end = sl_off + sl_len
        sl_bytes = payload[sl_off : sl_off + sl_len]
        if not hmac.compare_digest(blake3_256(sl_bytes), sl_b3):
            raise NpkgError("E_NPKG_SLICE_HASH_MISMATCH", f"NFAT slice `{isa_name}` BLAKE3 mismatch")
        regions.append((sl_off, sl_off + sl_len, isa_name))
        slices.append(
            NpkgFatSlice(
                isa_profile=isa_name,
                wire_id=wire_id,
                payload_offset=sl_off,
                payload_size_bytes=sl_len,
                artifact_blake3=sl_b3,
                payload_bytes=sl_bytes,
            )
        )
    _verify_zero_gaps(payload, regions)
    return tuple(slices)


def verify_npkg_structural(npkg_bytes: bytes) -> NpkgStructuralPackage:
    """Strictly validate `.npkg` v1/v2 header, sections, zero-gaps, BLAKE3 digests, symtab, and NFAT."""
    if len(npkg_bytes) < NPKG_HEADER_SIZE:
        raise NpkgError("E_NPKG_TOO_SHORT", f"input {len(npkg_bytes)} B < {NPKG_HEADER_SIZE} B header")
    if len(npkg_bytes) > NPKG_MAX_FILE_BYTES:
        raise NpkgError("E_NPKG_TOO_LARGE", f"input {len(npkg_bytes)} B > max {NPKG_MAX_FILE_BYTES} B")

    magic = npkg_bytes[0:8]
    version, flags = struct.unpack_from("<II", npkg_bytes, 8)
    spec_id = npkg_bytes[16:48]
    contract_id = npkg_bytes[48:80]
    abi_id = npkg_bytes[80:112]
    artifact_b3 = npkg_bytes[112:144]

    (
        symtab_off,
        symtab_count,
        symtab_entry_size,
        metadata_off,
        metadata_len,
        payload_off,
        payload_len,
        exec_text_off,
        exec_text_len,
        witness_off,
        witness_len,
        approval_off,
        approval_len,
        total_file_len,
        reserved_zero,
    ) = struct.unpack_from("<QIIQQQQQQQQQQQQ", npkg_bytes, 144)

    symtab_b3 = npkg_bytes[256:288]
    metadata_b3 = npkg_bytes[288:320]
    payload_b3 = npkg_bytes[320:352]
    exec_text_b3 = npkg_bytes[352:384]
    witness_b3 = npkg_bytes[384:416]
    approval_b3 = npkg_bytes[416:448]
    padding_zero = npkg_bytes[448:480]
    header_b3 = npkg_bytes[480:512]

    is_fat = (flags & NPKG_FLAG_FAT_MULTI_ISA) != 0
    if magic == NPKG_MAGIC_V1 and version == NPKG_VERSION_V1:
        format_name = "fat_multi_isa_v1" if is_fat else "single_isa_v1"
    elif magic == NPKG_MAGIC_V2 and version == NPKG_VERSION_V2:
        if not is_fat:
            raise NpkgError("E_NPKG_FLAG_MISMATCH", ".npkg v2 requires NPKG_FLAG_FAT_MULTI_ISA")
        format_name = "fat_multi_isa_v2"
    elif magic in (NPKG_MAGIC_V1, NPKG_MAGIC_V2):
        raise NpkgError("E_NPKG_BAD_VERSION", f"mismatched magic/version ({version})")
    else:
        raise NpkgError("E_NPKG_BAD_MAGIC", "invalid .npkg magic bytes")

    if (flags & ~NPKG_KNOWN_FLAGS_MASK) != 0:
        raise NpkgError("E_NPKG_UNKNOWN_FLAGS", f"unknown .npkg flags 0x{flags:08x}")
    if reserved_zero != 0 or any(b != 0 for b in padding_zero):
        raise NpkgError("E_NPKG_NONZERO_RESERVED", "header reserved/padding bytes must be zero")

    has_exec = (flags & NPKG_FLAG_ELF_EXEC) != 0
    has_dyn = (flags & NPKG_FLAG_ELF_DYN) != 0
    if has_exec == has_dyn:
        raise NpkgError("E_NPKG_FLAG_MISMATCH", "exactly one of ELF_EXEC or ELF_DYN must be set")
    elf_kind = "ET_EXEC" if has_exec else "ET_DYN"

    if total_file_len != len(npkg_bytes):
        raise NpkgError(
            "E_NPKG_LENGTH_MISMATCH",
            f"header total_file_len {total_file_len} != actual {len(npkg_bytes)}",
        )
    if not hmac.compare_digest(blake3_256(npkg_bytes[:NPKG_HEADER_HASH_COVERED]), header_b3):
        raise NpkgError("E_NPKG_HEADER_HASH_MISMATCH", "header BLAKE3-256 mismatch")

    if symtab_entry_size != NPKG_SYMTAB_ENTRY_SIZE or symtab_count > NPKG_MAX_SYMBOLS:
        raise NpkgError("E_NPKG_BAD_SYMTAB", "invalid symtab entry size or symbol count")
    if metadata_len == 0 or metadata_len > NPKG_MAX_METADATA_BYTES:
        raise NpkgError("E_NPKG_SECTION_OOB", "invalid metadata length")
    if payload_len == 0 or (payload_off % NPKG_PAGE_SIZE) != 0:
        raise NpkgError("E_NPKG_UNALIGNED", "payload empty or not 4096-byte aligned")
    if (
        ((flags & NPKG_FLAG_HAS_EXEC_TEXT) != 0) != (exec_text_len > 0)
        or ((flags & NPKG_FLAG_HAS_WITNESS) != 0) != (witness_len > 0)
        or ((flags & NPKG_FLAG_HAS_APPROVAL) != 0) != (approval_len > 0)
    ):
        raise NpkgError("E_NPKG_FLAG_MISMATCH", "header section flags disagree with section lengths")
    if exec_text_len == 0 or (exec_text_off % NPKG_PAGE_SIZE) != 0:
        raise NpkgError("E_NPKG_UNALIGNED", "exec_text empty or not 4096-byte aligned")
    if symtab_count > 0 and symtab_off != NPKG_HEADER_SIZE:
        raise NpkgError(
            "E_NPKG_UNALIGNED",
            f"non-empty symtab must start at {NPKG_HEADER_SIZE}, got {symtab_off}",
        )
    if (metadata_off % 8) != 0:
        raise NpkgError("E_NPKG_UNALIGNED", f"metadata_off 0x{metadata_off:x} not 8-byte aligned")
    if witness_len > 0 and (witness_off % 8) != 0:
        raise NpkgError("E_NPKG_UNALIGNED", f"witness_off 0x{witness_off:x} not 8-byte aligned")
    if approval_len > 0 and (approval_off % 8) != 0:
        raise NpkgError("E_NPKG_UNALIGNED", f"approval_off 0x{approval_off:x} not 8-byte aligned")

    symtab_len = symtab_count * symtab_entry_size
    symtab_slice = _checked_slice(npkg_bytes, symtab_off, symtab_len, "symtab")
    metadata_slice = _checked_slice(npkg_bytes, metadata_off, metadata_len, "metadata")
    exec_text_slice = _checked_slice(npkg_bytes, exec_text_off, exec_text_len, "exec_text")
    payload_slice = _checked_slice(npkg_bytes, payload_off, payload_len, "payload")
    witness_slice = _checked_slice(npkg_bytes, witness_off, witness_len, "witness")
    approval_slice = _checked_slice(npkg_bytes, approval_off, approval_len, "approval")

    regions: List[Tuple[int, int, str]] = [(0, NPKG_HEADER_SIZE, "header")]
    for off, length, name in (
        (symtab_off, symtab_len, "symtab"),
        (metadata_off, metadata_len, "metadata"),
        (exec_text_off, exec_text_len, "exec_text"),
        (payload_off, payload_len, "payload"),
        (witness_off, witness_len, "witness"),
        (approval_off, approval_len, "approval"),
    ):
        if length > 0:
            regions.append((off, off + length, name))
    _verify_zero_gaps(npkg_bytes, regions)

    for label, section_bytes, expected_b3 in (
        ("symtab", symtab_slice, symtab_b3),
        ("metadata", metadata_slice, metadata_b3),
        ("exec_text", exec_text_slice, exec_text_b3),
        ("payload", payload_slice, payload_b3),
        ("witness", witness_slice, witness_b3),
        ("approval", approval_slice, approval_b3),
    ):
        if not hmac.compare_digest(blake3_256(section_bytes), expected_b3):
            raise NpkgError("E_NPKG_SECTION_HASH_MISMATCH", f"{label} BLAKE3-256 mismatch")

    if not hmac.compare_digest(artifact_b3, payload_b3):
        raise NpkgError("E_NPKG_ARTIFACT_HASH_MISMATCH", "header artifact_blake3 != payload_blake3")

    meta_obj = _validate_npkg_metadata_json(metadata_slice, spec_id, contract_id, abi_id)
    metadata_text_vaddr = meta_obj.get("text_vaddr")

    symbols: List[NpkgSymbol] = []
    seen_single = set()
    seen_fat = set()
    for idx in range(symtab_count):
        base = idx * NPKG_SYMTAB_ENTRY_SIZE
        entry = symtab_slice[base : base + NPKG_SYMTAB_ENTRY_SIZE]
        name = _decode_nul_padded_str(entry[0:NPKG_SYM_NAME_MAX], "sym.name")
        exec_off, size_bytes, stack_bound, rsv = struct.unpack_from("<IIII", entry, 64)
        if rsv != 0:
            raise NpkgError("E_NPKG_BAD_SYMBOL", f"symtab[{idx}] reserved field non-zero")
        if size_bytes == 0 or exec_off + size_bytes > exec_text_len:
            raise NpkgError("E_NPKG_SYMBOL_FORGED", f"symbol `{name}` span exceeds exec_text")
        isa = _decode_nul_padded_str(entry[80:128], "sym.isa")
        if is_fat:
            if isa not in ISA_NAME_TO_WIRE_ID:
                raise NpkgError("E_NPKG_UNKNOWN_ISA", f"fat symtab[{idx}] unsupported ISA `{isa}`")
            if (name, isa) in seen_fat:
                raise NpkgError("E_NPKG_DUPLICATE_SYMBOL", f"duplicate fat symbol `{name}@{isa}`")
            seen_fat.add((name, isa))
        else:
            if name in seen_single:
                raise NpkgError("E_NPKG_DUPLICATE_SYMBOL", f"duplicate symbol `{name}`")
            seen_single.add(name)
        symbols.append(
            NpkgSymbol(
                name=name,
                exec_offset=exec_off,
                size_bytes=size_bytes,
                stack_bound_bytes=stack_bound,
                isa=isa,
            )
        )

    fat_slices = _decode_nfat_directory(payload_slice) if is_fat else ()
    return NpkgStructuralPackage(
        format_name=format_name,
        version=version,
        flags=flags,
        elf_kind=elf_kind,
        is_fat_multi_isa=is_fat,
        spec_id=spec_id,
        contract_id=contract_id,
        abi_id=abi_id,
        artifact_blake3=artifact_b3,
        header_blake3=header_b3,
        exec_text_blake3=exec_text_b3,
        witness_blake3=witness_b3,
        exec_text=exec_text_slice,
        payload=payload_slice,
        metadata_bytes=metadata_slice,
        metadata_text_vaddr=metadata_text_vaddr,
        witness_bytes=witness_slice,
        symbols=tuple(symbols),
        fat_slices=fat_slices,
    )


# ---------------------------------------------------------------------------
# ELF64 ET_DYN Loader-View Auditor & NFAT / Single-ISA exec_text Binding
# ---------------------------------------------------------------------------

_ELF_MAGIC = b"\x7fELF"
_ELFCLASS64 = 2
_ELFDATA2LSB = 1
_EV_CURRENT = 1
_ET_DYN = 3
_EM_X86_64 = 62
_ELF64_EHDR_SIZE = 64
_ELF64_PHENTSIZE = 56
_ELF64_SYM_SIZE = 24
_PT_LOAD = 1
_PT_DYNAMIC = 2
_PT_INTERP = 3
_PT_TLS = 7
_PT_GNU_STACK = 0x6474E551
_PF_X = 1
_PF_W = 2
_PF_R = 4
_DT_NULL = 0
_DT_HASH = 4
_DT_STRTAB = 5
_DT_SYMTAB = 6
_DT_STRSZ = 10
_DT_SYMENT = 11
_DT_SONAME = 14
_DT_FLAGS = 30
_DF_TEXTREL = 0x4
_STB_GLOBAL = 1
_STT_FUNC = 2
_STT_GNU_IFUNC = 10
_SHN_LORESERVE = 0xFF00
_MAX_NPKG_TEXT_BYTES = 262_144
_MAX_NPKG_EXEC_PADDING_BYTES = 63
_MAX_NPKG_DYNSYM_ENTRIES = 65_536


def _elf_sysv_hash(name: bytes) -> int:
    h = 0
    for b in name:
        h = ((h << 4) + b) & 0xFFFFFFFF
        g = h & 0xF0000000
        if g != 0:
            h ^= g >> 24
        h &= (~g) & 0xFFFFFFFF
    return h


def _elf_read_cstr(dynstr: bytes, off: int) -> str:
    if off < 0 or off >= len(dynstr):
        raise NpkgError("E_NPKG_ELF_INVALID", f"st_name 0x{off:x} OOB in DT_STRTAB")
    nul = dynstr.find(0, off)
    if nul == -1:
        raise NpkgError("E_NPKG_ELF_INVALID", "unterminated string in DT_STRTAB")
    try:
        return dynstr[off:nul].decode("utf-8")
    except UnicodeDecodeError as exc:
        raise NpkgError("E_NPKG_ELF_INVALID", f"non-UTF8 symbol in DT_STRTAB: {exc}") from exc


def _elf_map_vaddr(
    so_bytes: bytes,
    pt_loads: List[Tuple[int, int, int, int, int]],
    vaddr: int,
    size: int,
    label: str,
) -> bytes:
    vaddr_end = vaddr + size
    for p_flags, p_offset, p_vaddr, p_filesz, _p_memsz in pt_loads:
        if vaddr >= p_vaddr and vaddr_end <= p_vaddr + p_filesz:
            if (p_flags & _PF_R) == 0 or (p_flags & _PF_X) != 0:
                raise NpkgError(
                    "E_NPKG_ELF_INVALID",
                    f"covering PT_LOAD for {label} has invalid flags 0x{p_flags:x}",
                )
            mapped_off = p_offset + (vaddr - p_vaddr)
            if mapped_off + size > len(so_bytes):
                raise NpkgError("E_NPKG_ELF_INVALID", f"{label} mapped slice OOB")
            return so_bytes[mapped_off : mapped_off + size]
    raise NpkgError(
        "E_NPKG_ELF_INVALID",
        f"{label} range [0x{vaddr:x}, 0x{vaddr_end:x}) not file-backed by any PT_LOAD",
    )


def _elf_lookup_sysv_hash(
    hash_tbl: bytes,
    nbucket: int,
    nchain: int,
    dynsym: bytes,
    dynstr: bytes,
    target: str,
) -> Optional[int]:
    bucket_idx = _elf_sysv_hash(target.encode("utf-8")) % nbucket
    chains_base = 8 + nbucket * 4
    cur = struct.unpack_from("<I", hash_tbl, 8 + bucket_idx * 4)[0]
    steps = 0
    while cur != 0:
        if steps >= nchain or cur >= nchain:
            raise NpkgError("E_NPKG_ELF_INVALID", f"DT_HASH chain cycle or OOB index {cur}")
        st_name = struct.unpack_from("<I", dynsym, cur * 24)[0]
        if _elf_read_cstr(dynstr, st_name) == target:
            return cur
        cur = struct.unpack_from("<I", hash_tbl, chains_base + cur * 4)[0]
        steps += 1
    return None


def _audit_elf64_et_dyn(
    so_bytes: bytes,
) -> Tuple[bytes, int, Dict[str, Tuple[bytes, int, int]]]:
    """Strict ELF64 ET_DYN loader-view + PT_DYNAMIC + .dynsym + PF_X zero-unverified audit."""
    if len(so_bytes) < _ELF64_EHDR_SIZE or so_bytes[:4] != _ELF_MAGIC:
        raise NpkgError("E_NPKG_ELF_HEADER", "ELF64 header missing magic or truncated")
    if so_bytes[4] != _ELFCLASS64 or so_bytes[5] != _ELFDATA2LSB or so_bytes[6] != _EV_CURRENT:
        raise NpkgError("E_NPKG_ELF_HEADER", "ELF64 header invalid class/endian/version")
    e_type, e_machine, e_version = struct.unpack_from("<HHI", so_bytes, 16)
    if e_type != _ET_DYN:
        raise NpkgError("E_NPKG_ELF_HEADER", f"ELF64 e_type ({e_type}) != ET_DYN ({_ET_DYN})")
    if e_machine != _EM_X86_64:
        raise NpkgError(
            "E_NPKG_ELF_HEADER",
            f"unsupported ELF64 e_machine ({e_machine}); expected EM_X86_64 ({_EM_X86_64})",
        )
    if e_version != _EV_CURRENT:
        raise NpkgError("E_NPKG_ELF_HEADER", f"ELF64 e_version ({e_version}) != 1")
    e_phoff = struct.unpack_from("<Q", so_bytes, 32)[0]
    e_ehsize, e_phentsize, e_phnum = struct.unpack_from("<HHH", so_bytes, 52)
    if (
        e_ehsize != _ELF64_EHDR_SIZE
        or e_phentsize != _ELF64_PHENTSIZE
        or e_phnum == 0
        or e_phoff < _ELF64_EHDR_SIZE
        or e_phoff + e_phnum * _ELF64_PHENTSIZE > len(so_bytes)
    ):
        raise NpkgError("E_NPKG_ELF_HEADER", "ELF64 program header table geometry invalid")

    pt_loads: List[Tuple[int, int, int, int, int]] = []
    page_ranges: List[Tuple[int, int]] = []
    pt_dynamic_hdr: Optional[Tuple[int, int, int, int]] = None
    gnu_stack_count = 0

    for idx in range(e_phnum):
        base = e_phoff + idx * _ELF64_PHENTSIZE
        p_type, p_flags, p_offset, p_vaddr, _p_paddr, p_filesz, p_memsz, p_align = (
            struct.unpack_from("<IIQQQQQQ", so_bytes, base)
        )
        if p_type == _PT_INTERP:
            raise NpkgError("E_NPKG_ELF_INVALID", "forbidden PT_INTERP")
        if p_type == _PT_TLS:
            raise NpkgError("E_NPKG_ELF_INVALID", "forbidden PT_TLS")
        if p_type == _PT_GNU_STACK:
            if (p_flags & _PF_X) != 0:
                raise NpkgError("E_NPKG_ELF_INVALID", "forbidden executable PT_GNU_STACK")
            gnu_stack_count += 1
            continue
        if p_type == _PT_LOAD:
            if (p_flags & (_PF_W | _PF_X)) == (_PF_W | _PF_X):
                raise NpkgError("E_NPKG_ELF_INVALID", "PT_LOAD violates W^X")
            if p_filesz > p_memsz or p_offset + p_filesz > len(so_bytes):
                raise NpkgError("E_NPKG_ELF_INVALID", "PT_LOAD file/mem bounds invalid")
            if p_align < NPKG_PAGE_SIZE or (p_align & (p_align - 1)) != 0:
                raise NpkgError("E_NPKG_ELF_INVALID", "PT_LOAD p_align invalid")
            if (p_offset % NPKG_PAGE_SIZE) != (p_vaddr % NPKG_PAGE_SIZE):
                raise NpkgError("E_NPKG_ELF_INVALID", "PT_LOAD offset/vaddr not 4KiB congruent")
            if p_memsz > 0:
                p_start = p_vaddr & ~(NPKG_PAGE_SIZE - 1)
                p_end = ((p_vaddr + p_memsz + NPKG_PAGE_SIZE - 1) // NPKG_PAGE_SIZE) * NPKG_PAGE_SIZE
                page_ranges.append((p_start, p_end))
            pt_loads.append((p_flags, p_offset, p_vaddr, p_filesz, p_memsz))
        elif p_type == _PT_DYNAMIC:
            if pt_dynamic_hdr is not None:
                raise NpkgError("E_NPKG_ELF_INVALID", "multiple PT_DYNAMIC headers")
            pt_dynamic_hdr = (p_offset, p_vaddr, p_filesz, p_memsz)

    page_ranges.sort()
    for i in range(1, len(page_ranges)):
        if page_ranges[i][0] < page_ranges[i - 1][1]:
            raise NpkgError("E_NPKG_ELF_INVALID", "overlapping PT_LOAD virtual pages")

    if pt_dynamic_hdr is None:
        raise NpkgError("E_NPKG_ELF_INVALID", "expected exactly 1 PT_DYNAMIC")
    if gnu_stack_count != 1:
        raise NpkgError("E_NPKG_ELF_INVALID", "expected exactly 1 non-exec PT_GNU_STACK")

    exec_segs = [s for s in pt_loads if (s[0] & _PF_X) != 0]
    if len(exec_segs) != 1:
        raise NpkgError("E_NPKG_ELF_INVALID", f"expected exactly 1 PF_X PT_LOAD, got {len(exec_segs)}")
    ex_flags, ex_off, ex_vaddr, ex_filesz, ex_memsz = exec_segs[0]
    if (ex_flags & _PF_W) != 0 or ex_memsz != ex_filesz or ex_filesz == 0:
        raise NpkgError("E_NPKG_ELF_INVALID", "invalid PF_X PT_LOAD flags or memsz")
    exec_slice = so_bytes[ex_off : ex_off + ex_filesz]
    exec_end_vaddr = ex_vaddr + ex_filesz

    dyn_off, dyn_vaddr, dyn_filesz, dyn_memsz = pt_dynamic_hdr
    if (
        dyn_memsz != dyn_filesz
        or dyn_filesz < 16
        or (dyn_filesz % 16) != 0
        or dyn_off + dyn_filesz > len(so_bytes)
    ):
        raise NpkgError("E_NPKG_ELF_INVALID", "PT_DYNAMIC size/memsz invalid")
    raw_dyn = so_bytes[dyn_off : dyn_off + dyn_filesz]
    if _elf_map_vaddr(so_bytes, pt_loads, dyn_vaddr, dyn_filesz, "PT_DYNAMIC") != raw_dyn:
        raise NpkgError("E_NPKG_ELF_INVALID", "PT_DYNAMIC file slice disagrees with PT_LOAD view")

    dt_vals: Dict[int, int] = {}
    saw_dt_null = False
    for cur in range(0, len(raw_dyn), 16):
        tag, d_val = struct.unpack_from("<qQ", raw_dyn, cur)
        if tag == _DT_NULL:
            saw_dt_null = True
            break
        if tag in (_DT_HASH, _DT_STRTAB, _DT_SYMTAB, _DT_STRSZ, _DT_SYMENT, _DT_SONAME):
            if tag in dt_vals:
                raise NpkgError("E_NPKG_ELF_INVALID", f"duplicate PT_DYNAMIC tag {tag}")
            dt_vals[tag] = d_val
        elif tag == _DT_FLAGS and (d_val & _DF_TEXTREL) == 0:
            if tag in dt_vals:
                raise NpkgError("E_NPKG_ELF_INVALID", "duplicate DT_FLAGS")
            dt_vals[tag] = d_val
        else:
            raise NpkgError("E_NPKG_ELF_INVALID", f"forbidden PT_DYNAMIC tag {tag}")
    if not saw_dt_null:
        raise NpkgError("E_NPKG_ELF_INVALID", "PT_DYNAMIC missing DT_NULL")
    if dt_vals.get(_DT_SYMENT) != _ELF64_SYM_SIZE:
        raise NpkgError("E_NPKG_ELF_INVALID", "DT_SYMENT != 24")
    for req_tag in (_DT_HASH, _DT_STRTAB, _DT_SYMTAB, _DT_STRSZ):
        if req_tag not in dt_vals:
            raise NpkgError("E_NPKG_ELF_INVALID", "PT_DYNAMIC missing required DT_* entry")
    if dt_vals[_DT_STRSZ] == 0:
        raise NpkgError("E_NPKG_ELF_INVALID", "DT_STRSZ must be > 0")

    dynstr = _elf_map_vaddr(so_bytes, pt_loads, dt_vals[_DT_STRTAB], dt_vals[_DT_STRSZ], "DT_STRTAB")
    if dynstr[0] != 0:
        raise NpkgError("E_NPKG_ELF_INVALID", "DT_STRTAB must begin with NUL")
    hash_hdr = _elf_map_vaddr(so_bytes, pt_loads, dt_vals[_DT_HASH], 8, "DT_HASH")
    nbucket, nchain = struct.unpack_from("<II", hash_hdr, 0)
    if nbucket == 0 or not (2 <= nchain <= _MAX_NPKG_DYNSYM_ENTRIES):
        raise NpkgError("E_NPKG_ELF_INVALID", f"invalid DT_HASH nbucket={nbucket} nchain={nchain}")
    hash_tbl = _elf_map_vaddr(
        so_bytes, pt_loads, dt_vals[_DT_HASH], (nbucket + nchain + 2) * 4, "DT_HASH"
    )
    for i in range(nbucket + nchain):
        val = struct.unpack_from("<I", hash_tbl, 8 + i * 4)[0]
        if val >= nchain:
            raise NpkgError("E_NPKG_ELF_INVALID", f"DT_HASH entry {i} index {val} >= {nchain}")
    dynsym = _elf_map_vaddr(
        so_bytes, pt_loads, dt_vals[_DT_SYMTAB], nchain * _ELF64_SYM_SIZE, "DT_SYMTAB"
    )
    if any(b != 0 for b in dynsym[:24]):
        raise NpkgError("E_NPKG_ELF_INVALID", "STN_UNDEF dynsym[0] must be zero")

    func_ranges: List[Tuple[int, int]] = []
    exported: Dict[str, Tuple[bytes, int, int]] = {}
    for idx in range(1, nchain):
        st_name, st_info, _st_other, st_shndx, st_value, st_size = struct.unpack_from(
            "<IBBHQQ", dynsym, idx * 24
        )
        st_bind = st_info >> 4
        st_type = st_info & 0xF
        if st_type == _STT_GNU_IFUNC:
            raise NpkgError("E_NPKG_ELF_INVALID", "forbidden STT_GNU_IFUNC")
        sym_str = _elf_read_cstr(dynstr, st_name)
        if st_shndx == 0 or st_shndx >= _SHN_LORESERVE:
            raise NpkgError("E_NPKG_ELF_INVALID", f"forbidden st_shndx 0x{st_shndx:x}")
        if st_type == _STT_FUNC:
            if st_bind != _STB_GLOBAL or not sym_str:
                raise NpkgError("E_NPKG_ELF_INVALID", "STT_FUNC must be named STB_GLOBAL")
            if st_size == 0 or st_size > _MAX_NPKG_TEXT_BYTES:
                raise NpkgError("E_NPKG_ELF_INVALID", "invalid STT_FUNC st_size")
            sym_end = st_value + st_size
            if st_value < ex_vaddr or sym_end > exec_end_vaddr:
                raise NpkgError("E_NPKG_ELF_INVALID", "STT_FUNC outside PF_X")
            if sym_str in exported:
                raise NpkgError("E_NPKG_ELF_INVALID", f"duplicate STT_FUNC `{sym_str}`")
            if _elf_lookup_sysv_hash(hash_tbl, nbucket, nchain, dynsym, dynstr, sym_str) != idx:
                raise NpkgError("E_NPKG_ELF_INVALID", f"DT_HASH mismatch for `{sym_str}`")
            rel_s = st_value - ex_vaddr
            rel_e = sym_end - ex_vaddr
            func_ranges.append((rel_s, rel_e))
            exported[sym_str] = (blake3_256(exec_slice[rel_s:rel_e]), rel_e - rel_s, st_value)
        elif ex_vaddr <= st_value < exec_end_vaddr:
            raise NpkgError("E_NPKG_ELF_INVALID", "non-STT_FUNC symbol inside PF_X")

    if not func_ranges:
        raise NpkgError("E_NPKG_ELF_INVALID", "no exported STT_FUNC symbols")
    func_ranges.sort()
    merged: List[Tuple[int, int]] = []
    for s, e in func_ranges:
        if merged and s <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(merged[-1][1], e))
        else:
            merged.append((s, e))
    cursor = 0
    for s, e in merged:
        gap = s - cursor
        if gap > _MAX_NPKG_EXEC_PADDING_BYTES or any(b not in (0xCC, 0x90) for b in exec_slice[cursor:s]):
            raise NpkgError("E_NPKG_ELF_INVALID", f"PF_X unverified gap ({gap} B)")
        cursor = e
    trailing = len(exec_slice) - cursor
    if trailing > _MAX_NPKG_EXEC_PADDING_BYTES or any(b not in (0xCC, 0x90) for b in exec_slice[cursor:]):
        raise NpkgError("E_NPKG_ELF_INVALID", f"PF_X trailing unverified bytes ({trailing} B)")
    return exec_slice, ex_vaddr, exported


def _verify_fat_slice_exec_binding(
    pkg: NpkgStructuralPackage,
    selected_slice: NpkgFatSlice,
    selected_symbols: Sequence[NpkgSymbol],
    target_isa: str,
) -> None:
    if not selected_symbols:
        raise NpkgError(
            "E_NPKG_ISA_SLICE_NOT_FOUND",
            f"fat multi-ISA .npkg has 0 symbols for target_isa `{target_isa}`",
        )
    slice_payload = selected_slice.payload_bytes
    if slice_payload.startswith(_ELF_MAGIC):
        _pf_x, _vaddr, elf_exported = _audit_elf64_et_dyn(slice_payload)
        seen_names = set()
        for sym in selected_symbols:
            if sym.name not in elf_exported:
                raise NpkgError(
                    "E_NPKG_SYMTAB_MISMATCH",
                    f"fat symtab `{sym.name}` missing from slice ELF .dynsym",
                )
            elf_b3, elf_sz, _elf_va = elf_exported[sym.name]
            code_slice = pkg.exec_text[sym.exec_offset : sym.exec_offset + sym.size_bytes]
            if sym.size_bytes != elf_sz or not hmac.compare_digest(blake3_256(code_slice), elf_b3):
                raise NpkgError(
                    "E_NPKG_EXEC_TEXT_MISMATCH",
                    f"fat exec_text `{sym.name}` disagrees with slice ELF PF_X",
                )
            seen_names.add(sym.name)
        if len(seen_names) != len(elf_exported):
            raise NpkgError(
                "E_NPKG_SYMTAB_MISMATCH",
                "fat slice ELF .dynsym count disagrees with target_isa symtab",
            )
    else:
        raw_spans = sorted((s.exec_offset, s.exec_offset + s.size_bytes) for s in selected_symbols)
        base_off = raw_spans[0][0]
        max_end = max(e for _, e in raw_spans)
        if pkg.exec_text[base_off:max_end] != slice_payload:
            raise NpkgError(
                "E_NPKG_EXEC_TEXT_MISMATCH",
                "fat raw ISA exec_text disagrees with NFAT slice payload",
            )
        cursor = base_off
        for s, e in raw_spans:
            if s > cursor:
                raise NpkgError(
                    "E_NPKG_EXEC_TEXT_MISMATCH",
                    "uncovered gap inside fat raw ISA slice",
                )
            cursor = max(cursor, e)
        if cursor != max_end:
            raise NpkgError("E_NPKG_EXEC_TEXT_MISMATCH", "uncovered tail inside fat raw ISA slice")


def _verify_single_isa_elf_binding(pkg: NpkgStructuralPackage) -> None:
    if (pkg.flags & NPKG_FLAG_ELF_DYN) == 0:
        raise NpkgError(
            "E_NPKG_UNSUPPORTED_ELF_KIND",
            "single-ISA .npkg verification requires FLAG_ELF_DYN shared library payload",
        )
    pf_x_bytes, pf_x_vaddr, elf_exported = _audit_elf64_et_dyn(pkg.payload)
    if pkg.exec_text != pf_x_bytes:
        raise NpkgError(
            "E_NPKG_EXEC_TEXT_MISMATCH",
            ".npkg exec_text disagrees with ELF64 loader-view PF_X",
        )
    if pkg.metadata_text_vaddr is not None and pkg.metadata_text_vaddr != pf_x_vaddr:
        raise NpkgError(
            "E_NPKG_METADATA_ID_MISMATCH",
            f"metadata text_vaddr (0x{pkg.metadata_text_vaddr:x}) != ELF64 PF_X p_vaddr (0x{pf_x_vaddr:x})",
        )
    if not pkg.symbols or len(pkg.symbols) != len(elf_exported):
        raise NpkgError(
            "E_NPKG_SYMTAB_MISMATCH",
            f".npkg symtab count ({len(pkg.symbols)}) != ELF64 .dynsym count ({len(elf_exported)})",
        )
    for sym in pkg.symbols:
        if sym.name not in elf_exported:
            raise NpkgError(
                "E_NPKG_SYMTAB_MISMATCH",
                f".npkg symtab `{sym.name}` not exported in ELF64 .dynsym",
            )
        elf_b3, elf_sz, elf_va = elf_exported[sym.name]
        if sym.exec_offset != (elf_va - pf_x_vaddr) or sym.size_bytes != elf_sz:
            raise NpkgError(
                "E_NPKG_SYMTAB_MISMATCH",
                f".npkg symtab `{sym.name}` offset/size disagrees with ELF64 .dynsym",
            )
        code_slice = pkg.exec_text[sym.exec_offset : sym.exec_offset + sym.size_bytes]
        if not hmac.compare_digest(blake3_256(code_slice), elf_b3):
            raise NpkgError(
                "E_NPKG_EXEC_TEXT_MISMATCH",
                f".npkg exec_text slice for `{sym.name}` disagrees with ELF64 PF_X",
            )


# ---------------------------------------------------------------------------
# Strict JSON, Metadata, and `noble-symbol-receipt-bundle/v1` Digest Helpers
# ---------------------------------------------------------------------------


def _reject_json_constant(token: str) -> Any:
    raise ValueError(f"non-standard JSON constant `{token}`")


def _parse_strict_json_object(
    raw_json: str, dup_code: str, invalid_code: str, label: str
) -> Dict[str, Any]:
    def _pairs_hook(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise NpkgError(dup_code, f"{label} contains duplicate JSON key `{k}`")
            out[k] = v
        return out

    try:
        doc = json.loads(
            raw_json,
            object_pairs_hook=_pairs_hook,
            parse_constant=_reject_json_constant,
        )
    except NpkgError:
        raise
    except Exception as exc:
        raise NpkgError(invalid_code, f"{label} JSON syntax error: {exc}") from exc
    if not isinstance(doc, dict):
        raise NpkgError(invalid_code, f"{label} JSON root must be an object")
    return doc


def _decode_lower_hex32(val: Any, label: str, err_code: str = "E_NPKG_PINNED_SPEC_INVALID") -> bytes:
    if not isinstance(val, str) or len(val) != 64:
        raise NpkgError(err_code, f"{label} must be 64 lowercase hex chars")
    if any(ch not in "0123456789abcdef" for ch in val):
        raise NpkgError(err_code, f"{label} contains non-lowercase-hex char")
    return bytes.fromhex(val)


def _validate_npkg_metadata_json(
    metadata_slice: bytes,
    header_spec_id: bytes,
    header_contract_id: bytes,
    header_abi_id: bytes,
) -> Dict[str, Any]:
    try:
        meta_str = metadata_slice.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise NpkgError("E_NPKG_INVALID_METADATA", f"metadata section is not valid UTF-8: {exc}") from exc
    meta_obj = _parse_strict_json_object(
        meta_str,
        "E_NPKG_METADATA_DUPLICATE_KEY",
        "E_NPKG_INVALID_METADATA",
        "npkg metadata",
    )
    for field, expected in (
        ("spec_id", header_spec_id),
        ("contract_id", header_contract_id),
        ("abi_id", header_abi_id),
    ):
        if field not in meta_obj:
            raise NpkgError(
                "E_NPKG_INVALID_METADATA",
                f"metadata missing required `{field}` field",
            )
        parsed_id = _decode_lower_hex32(
            meta_obj[field], f"metadata.{field}", err_code="E_NPKG_METADATA_ID_MISMATCH"
        )
        if not hmac.compare_digest(parsed_id, expected):
            raise NpkgError(
                "E_NPKG_METADATA_ID_MISMATCH",
                f"metadata `{field}` disagrees with .npkg header",
            )
    if "text_vaddr" in meta_obj and meta_obj["text_vaddr"] is not None:
        tv = meta_obj["text_vaddr"]
        if not isinstance(tv, int) or isinstance(tv, bool) or tv < 0:
            raise NpkgError(
                "E_NPKG_INVALID_METADATA",
                "metadata `text_vaddr` must be an unsigned integer",
            )
    return meta_obj


def compute_symbol_receipt_bundle_blake3(
    schema: str,
    spec_id: str,
    contract_id: str,
    abi_id: str,
    so_blake3: str,
    entries: Sequence[Dict[str, Any]],
) -> bytes:
    """Compute canonical `noble-symbol-receipt-bundle-digest/v1` 32-byte BLAKE3 digest."""
    sorted_entries = sorted(entries, key=lambda e: e["symbol_name"].encode("utf-8"))
    buf = bytearray()
    buf.extend(SYMBOL_RECEIPT_BUNDLE_DIGEST_DOMAIN.encode("utf-8"))
    buf.append(0)
    for field in (schema, spec_id, contract_id, abi_id, so_blake3):
        fb = field.encode("utf-8")
        buf.extend(struct.pack("<Q", len(fb)))
        buf.extend(fb)
        buf.append(0)
    buf.extend(struct.pack("<Q", len(sorted_entries)))
    for item in sorted_entries:
        sig_hex = item.get("lms_receipt_signature_hex")
        for field in (
            item["symbol_name"],
            item["spec_id"],
            item["abi_id"],
            item["artifact_blake3"],
            item["stmt_blake3"],
            item["claim_id"],
            item["release_receipt_blake3"],
            "" if sig_hex is None else sig_hex,
        ):
            fb = field.encode("utf-8")
            buf.extend(struct.pack("<Q", len(fb)))
            buf.extend(fb)
            buf.append(0)
        buf.append(1 if item["independent_kernel_verified"] else 0)
    return blake3_256(bytes(buf))


def compute_symbol_receipt_bundle_blake3_hex(
    schema: str,
    spec_id: str,
    contract_id: str,
    abi_id: str,
    so_blake3: str,
    entries: Sequence[Dict[str, Any]],
) -> str:
    return compute_symbol_receipt_bundle_blake3(
        schema, spec_id, contract_id, abi_id, so_blake3, entries
    ).hex()


_ALLOWED_BUNDLE_FIELDS = {
    "schema",
    "spec_id",
    "contract_id",
    "abi_id",
    "so_blake3",
    "bundle_blake3",
    "signature_kind",
    "lms_signature_hex",
    "symbols",
}
_ALLOWED_BUNDLE_ENTRY_FIELDS = {
    "symbol_name",
    "spec_id",
    "abi_id",
    "artifact_blake3",
    "stmt_blake3",
    "claim_id",
    "independent_kernel_verified",
    "release_receipt_blake3",
    "release_receipt",
    "lms_receipt_signature_hex",
    "option_b_export_path",
    "option_b_export",
}


def _verify_symbol_receipt_bundle_witness(
    pkg: NpkgStructuralPackage,
    expected_so_b3: bytes,
    expected_bundle_b3: Optional[bytes],
    selected_by_name: Dict[str, NpkgSymbol],
    pinned_spec_ids: Dict[str, bytes],
) -> None:
    try:
        witness_str = pkg.witness_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise NpkgError("E_NPKG_WITNESS_INVALID", f"witness section is not valid UTF-8: {exc}") from exc
    bundle = _parse_strict_json_object(
        witness_str,
        "E_NPKG_WITNESS_DUPLICATE_KEY",
        "E_NPKG_WITNESS_INVALID",
        "witness symbol receipts",
    )
    unknown_bundle = set(bundle.keys()) - _ALLOWED_BUNDLE_FIELDS
    if unknown_bundle:
        raise NpkgError(
            "E_NPKG_WITNESS_INVALID",
            f"unknown witness bundle field(s): {sorted(unknown_bundle)}",
        )
    if bundle.get("schema") != SYMBOL_RECEIPT_BUNDLE_SCHEMA:
        raise NpkgError(
            "E_NPKG_WITNESS_INVALID",
            f"unexpected witness bundle schema `{bundle.get('schema')}`",
        )
    if not isinstance(bundle.get("signature_kind"), str) or not isinstance(
        bundle.get("lms_signature_hex"), str
    ):
        raise NpkgError(
            "E_NPKG_WITNESS_INVALID",
            "witness bundle missing string signature_kind/lms_signature_hex",
        )

    b_spec = _decode_lower_hex32(bundle.get("spec_id"), "witness.spec_id", "E_NPKG_WITNESS_INVALID")
    b_contract = _decode_lower_hex32(
        bundle.get("contract_id"), "witness.contract_id", "E_NPKG_WITNESS_INVALID"
    )
    b_abi = _decode_lower_hex32(bundle.get("abi_id"), "witness.abi_id", "E_NPKG_WITNESS_INVALID")
    b_so = _decode_lower_hex32(bundle.get("so_blake3"), "witness.so_blake3", "E_NPKG_WITNESS_INVALID")
    declared_bundle_b3 = _decode_lower_hex32(
        bundle.get("bundle_blake3"), "witness.bundle_blake3", "E_NPKG_WITNESS_INVALID"
    )
    if (
        not hmac.compare_digest(b_spec, pkg.spec_id)
        or not hmac.compare_digest(b_contract, pkg.contract_id)
        or not hmac.compare_digest(b_abi, pkg.abi_id)
        or not hmac.compare_digest(b_so, expected_so_b3)
    ):
        raise NpkgError(
            "E_NPKG_WITNESS_INVALID",
            "witness bundle identity (spec_id/contract_id/abi_id/so_blake3) disagrees with container",
        )

    raw_symbols = bundle.get("symbols")
    if not isinstance(raw_symbols, list) or not raw_symbols or len(raw_symbols) > NPKG_MAX_SYMBOLS:
        raise NpkgError(
            "E_NPKG_WITNESS_INVALID",
            "witness bundle `symbols` must be a non-empty list within NPKG_MAX_SYMBOLS",
        )

    entries_by_name: Dict[str, Tuple[bytes, bytes]] = {}
    validated_entries: List[Dict[str, Any]] = []
    for idx, item in enumerate(raw_symbols):
        if not isinstance(item, dict):
            raise NpkgError("E_NPKG_WITNESS_INVALID", f"witness.symbols[{idx}] must be an object")
        unknown_item = set(item.keys()) - _ALLOWED_BUNDLE_ENTRY_FIELDS
        if unknown_item:
            raise NpkgError(
                "E_NPKG_WITNESS_INVALID",
                f"unknown field(s) in witness.symbols[{idx}]: {sorted(unknown_item)}",
            )
        sym_name = item.get("symbol_name")
        if not isinstance(sym_name, str) or not sym_name.strip() or sym_name != sym_name.strip():
            raise NpkgError("E_NPKG_WITNESS_INVALID", f"witness.symbols[{idx}] invalid symbol_name")
        if sym_name in entries_by_name:
            raise NpkgError(
                "E_NPKG_WITNESS_INVALID",
                f"duplicate symbol receipt for `{sym_name}` in witness bundle",
            )
        entry_spec = _decode_lower_hex32(
            item.get("spec_id"), f"witness.symbols[{idx}].spec_id", "E_NPKG_WITNESS_INVALID"
        )
        entry_abi = _decode_lower_hex32(
            item.get("abi_id"), f"witness.symbols[{idx}].abi_id", "E_NPKG_WITNESS_INVALID"
        )
        entry_art = _decode_lower_hex32(
            item.get("artifact_blake3"),
            f"witness.symbols[{idx}].artifact_blake3",
            "E_NPKG_WITNESS_INVALID",
        )
        _decode_lower_hex32(
            item.get("stmt_blake3"), f"witness.symbols[{idx}].stmt_blake3", "E_NPKG_WITNESS_INVALID"
        )
        _decode_lower_hex32(
            item.get("claim_id"), f"witness.symbols[{idx}].claim_id", "E_NPKG_WITNESS_INVALID"
        )
        _decode_lower_hex32(
            item.get("release_receipt_blake3"),
            f"witness.symbols[{idx}].release_receipt_blake3",
            "E_NPKG_WITNESS_INVALID",
        )
        ikv = item.get("independent_kernel_verified")
        if not isinstance(ikv, bool):
            raise NpkgError(
                "E_NPKG_WITNESS_INVALID",
                f"witness.symbols[{idx}].independent_kernel_verified must be boolean",
            )
        sig_hex = item.get("lms_receipt_signature_hex")
        if sig_hex is not None and not isinstance(sig_hex, str):
            raise NpkgError(
                "E_NPKG_WITNESS_INVALID",
                f"witness.symbols[{idx}].lms_receipt_signature_hex must be string or null",
            )
        if not hmac.compare_digest(entry_abi, pkg.abi_id):
            raise NpkgError(
                "E_NPKG_WITNESS_INVALID",
                f"witness symbol `{sym_name}` abi_id disagrees with container",
            )
        if not ikv:
            raise NpkgError(
                "E_NPKG_WITNESS_INVALID",
                f"witness symbol `{sym_name}` declares independent_kernel_verified=false",
            )
        entries_by_name[sym_name] = (entry_spec, entry_art)
        validated_entries.append(item)

    recomputed_b3 = compute_symbol_receipt_bundle_blake3(
        bundle["schema"],
        bundle["spec_id"],
        bundle["contract_id"],
        bundle["abi_id"],
        bundle["so_blake3"],
        validated_entries,
    )
    if not hmac.compare_digest(recomputed_b3, declared_bundle_b3):
        raise NpkgError(
            "E_NPKG_WITNESS_HASH_MISMATCH",
            "witness bundle_blake3 does not match recomputed noble-symbol-receipt-bundle-digest/v1",
        )
    if expected_bundle_b3 is not None and not hmac.compare_digest(recomputed_b3, expected_bundle_b3):
        raise NpkgError(
            "E_NPKG_WITNESS_HASH_MISMATCH",
            "witness bundle_blake3 does not match manifest.symbol_receipts_blake3",
        )

    if set(entries_by_name.keys()) != set(selected_by_name.keys()):
        raise NpkgError(
            "E_NPKG_WITNESS_INVALID",
            "witness bundle symbol set disagrees with exported container symbols",
        )
    for sym_name, sym in selected_by_name.items():
        entry_spec, entry_art = entries_by_name[sym_name]
        code_slice = pkg.exec_text[sym.exec_offset : sym.exec_offset + sym.size_bytes]
        if not hmac.compare_digest(entry_art, blake3_256(code_slice)):
            raise NpkgError(
                "E_NPKG_PIN_MISMATCH",
                f"witness symbol `{sym_name}` artifact_blake3 disagrees with exec_text slice",
            )
        if not hmac.compare_digest(entry_spec, pinned_spec_ids[sym_name]):
            raise NpkgError(
                "E_NPKG_PIN_MISMATCH",
                f"symbols.{sym_name}.spec_id disagrees with witness receipt",
            )


# ---------------------------------------------------------------------------
# Strict `noble-pinned-spec-manifest/v2` Keyless Pin Verification
# ---------------------------------------------------------------------------


def _build_authenticated_from_verified_abi(
    npkg_bytes: bytes,
    manifest_json: str,
    target_isa: Optional[str],
    out: "_CNpkgVerifyOut",
) -> AuthenticatedNpkgPackage:
    """Project an already Verus-ABI-verified `.npkg` into an `AuthenticatedNpkgPackage` without re-verifying."""
    is_fat = bool(out.is_fat_multi_isa)
    if out.version == NPKG_VERSION_V2:
        format_name = "fat_multi_isa_v2"
    else:
        format_name = "fat_multi_isa_v1" if is_fat else "single_isa_v1"
    elf_kind = "ET_EXEC" if out.elf_kind == 0 else "ET_DYN"

    symtab_bytes = npkg_bytes[out.symtab_off : out.symtab_off + out.sym_count * NPKG_SYMTAB_ENTRY_SIZE]
    symbols: List[NpkgSymbol] = []
    for idx in range(out.sym_count):
        base = idx * NPKG_SYMTAB_ENTRY_SIZE
        entry = symtab_bytes[base : base + NPKG_SYMTAB_ENTRY_SIZE]
        name = entry[0:NPKG_SYM_NAME_MAX].split(b"\x00", 1)[0].decode("utf-8")
        exec_off, size_bytes, stack_bound, _rsv = struct.unpack_from("<IIII", entry, 64)
        isa = entry[80:128].split(b"\x00", 1)[0].decode("utf-8")
        symbols.append(
            NpkgSymbol(
                name=name,
                exec_offset=exec_off,
                size_bytes=size_bytes,
                stack_bound_bytes=stack_bound,
                isa=isa,
            )
        )

    payload_slice = npkg_bytes[out.payload_off : out.payload_off + out.payload_len]
    fat_slices: List[NpkgFatSlice] = []
    if is_fat and out.fat_slice_count > 0:
        for idx in range(out.fat_slice_count):
            rec_off = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE
            wire_id, _rsv0, sl_off, sl_len, _rsv1 = struct.unpack_from("<IIQQQ", payload_slice, rec_off)
            sl_b3 = payload_slice[rec_off + 32 : rec_off + 64]
            fat_slices.append(
                NpkgFatSlice(
                    isa_profile=ISA_WIRE_ID_TO_NAME[wire_id],
                    wire_id=wire_id,
                    payload_offset=sl_off,
                    payload_size_bytes=sl_len,
                    artifact_blake3=sl_b3,
                    payload_bytes=payload_slice[sl_off : sl_off + sl_len],
                )
            )

    metadata_slice = npkg_bytes[out.metadata_off : out.metadata_off + out.metadata_len]
    exec_text_slice = npkg_bytes[out.exec_text_off : out.exec_text_off + out.exec_text_len]
    witness_slice = npkg_bytes[out.witness_off : out.witness_off + out.witness_len]

    pkg = NpkgStructuralPackage(
        format_name=format_name,
        version=out.version,
        flags=out.flags,
        elf_kind=elf_kind,
        is_fat_multi_isa=is_fat,
        spec_id=bytes(out.spec_id),
        contract_id=bytes(out.contract_id),
        abi_id=bytes(out.abi_id),
        artifact_blake3=bytes(out.artifact_blake3),
        header_blake3=npkg_bytes[480:512],
        exec_text_blake3=bytes(out.exec_text_blake3),
        witness_blake3=npkg_bytes[384:416],
        exec_text=exec_text_slice,
        payload=payload_slice,
        metadata_bytes=metadata_slice,
        metadata_text_vaddr=None,
        witness_bytes=witness_slice,
        symbols=tuple(symbols),
        fat_slices=tuple(fat_slices),
    )
    selected_syms = tuple(s for s in symbols if (target_isa is None or s.isa == target_isa))
    return AuthenticatedNpkgPackage(
        package=pkg,
        manifest_schema=SCHEMA_PINNED_SPEC_MANIFEST_V2,
        manifest_blake3_hex=blake3_256_hex(manifest_json.encode("utf-8")),
        target_isa=target_isa,
        pinned_symbols=tuple(sorted(s.name for s in selected_syms)),
        authenticated_symbols=selected_syms,
    )


def verify_npkg_with_pinned_manifest(
    npkg_bytes: bytes,
    manifest_json: str,
    target_isa: Optional[str] = None,
) -> AuthenticatedNpkgPackage:
    """Verify `.npkg` structural integrity + `noble-pinned-spec-manifest/v2` exact symbol pins.

    Delegates unconditionally to Verus-backed `libnoble_verify_abi` whenever available.
    """
    if os.environ.get("NOBLE_DISABLE_VERIFIED_ABI") != "1":
        abi_path = discover_verified_abi_lib()
        if abi_path is not None:
            bridge = load_verified_abi_bridge(abi_path)
            raw_out = bridge.verify_npkg_v2_raw(
                npkg_bytes, manifest_json=manifest_json, target_isa=target_isa
            )
            return _build_authenticated_from_verified_abi(npkg_bytes, manifest_json, target_isa, raw_out)

    pkg = verify_npkg_structural(npkg_bytes)
    doc = _parse_strict_json_object(
        manifest_json,
        "E_NPKG_MANIFEST_DUPLICATE_KEY",
        "E_NPKG_PINNED_SPEC_INVALID",
        "pinned spec manifest",
    )

    schema = doc.get("schema")
    if schema == SCHEMA_PINNED_SPEC_MANIFEST_V1:
        raise NpkgError(
            "E_NPKG_PINNED_SPEC_V1_REJECTED",
            "noble-pinned-spec-manifest/v1 pins only spec_id and is rejected fail-closed; use v2",
        )
    if schema != SCHEMA_PINNED_SPEC_MANIFEST_V2:
        raise NpkgError(
            "E_NPKG_PINNED_SPEC_INVALID",
            f"unexpected manifest schema `{schema}` (expected `{SCHEMA_PINNED_SPEC_MANIFEST_V2}`)",
        )

    allowed_top = {"schema", "witness", "symbol_receipts_blake3", "abi_id", "contract_id", "symbols"}
    unknown_top = set(doc.keys()) - allowed_top
    if unknown_top:
        raise NpkgError("E_NPKG_PINNED_SPEC_INVALID", f"unknown manifest field(s): {sorted(unknown_top)}")

    if "abi_id" in doc and doc["abi_id"] is not None:
        expected_abi = _decode_lower_hex32(doc["abi_id"], "manifest.abi_id")
        if not hmac.compare_digest(expected_abi, pkg.abi_id):
            raise NpkgError("E_NPKG_PIN_MISMATCH", "manifest abi_id does not match container header")
    if "contract_id" in doc and doc["contract_id"] is not None:
        expected_contract = _decode_lower_hex32(doc["contract_id"], "manifest.contract_id")
        if not hmac.compare_digest(expected_contract, pkg.contract_id):
            raise NpkgError("E_NPKG_PIN_MISMATCH", "manifest contract_id does not match container header")

    witness_mode = doc.get("witness")
    requires_spec_id = witness_mode != "none"
    expected_bundle_b3: Optional[bytes] = None
    if witness_mode not in (None, "none", "symbol_receipts"):
        raise NpkgError("E_NPKG_PINNED_SPEC_INVALID", f"invalid witness policy `{witness_mode}`")
    if witness_mode == "symbol_receipts":
        expected_bundle_b3 = _decode_lower_hex32(
            doc.get("symbol_receipts_blake3"), "manifest.symbol_receipts_blake3"
        )
        if len(pkg.witness_bytes) == 0:
            raise NpkgError(
                "E_NPKG_WITNESS_MISSING",
                "manifest requires witness=symbol_receipts but container witness section is empty",
            )
    elif witness_mode is None:
        if "symbol_receipts_blake3" in doc and doc["symbol_receipts_blake3"] is not None:
            raise NpkgError(
                "E_NPKG_PINNED_SPEC_INVALID",
                "symbol_receipts_blake3 forbidden unless witness=symbol_receipts",
            )
        if len(pkg.witness_bytes) == 0:
            raise NpkgError(
                "E_NPKG_WITNESS_MISSING",
                "default witness policy requires a non-empty container witness section",
            )
    else:
        if "symbol_receipts_blake3" in doc and doc["symbol_receipts_blake3"] is not None:
            raise NpkgError(
                "E_NPKG_PINNED_SPEC_INVALID",
                "symbol_receipts_blake3 forbidden unless witness=symbol_receipts",
            )
        if len(pkg.witness_bytes) > 0:
            raise NpkgError(
                "E_NPKG_UNEXPECTED_WITNESS",
                "container carries non-empty witness section when manifest witness=none",
            )

    symbols_obj = doc.get("symbols")
    if not isinstance(symbols_obj, dict) or not symbols_obj:
        raise NpkgError("E_NPKG_PINNED_SPEC_MISSING", "manifest `symbols` map must be non-empty")

    expected_so_b3 = pkg.artifact_blake3
    selected_symbols = [
        s for s in pkg.symbols if (target_isa is None or s.isa == target_isa)
    ]
    if pkg.is_fat_multi_isa:
        if target_isa is None:
            raise NpkgError(
                "E_NPKG_TARGET_ISA_REQUIRED",
                "fat multi-ISA .npkg requires an explicit target_isa for pinned-manifest verification",
            )
        selected_slice = pkg.select_isa_slice([target_isa])
        if selected_slice is None:
            raise NpkgError(
                "E_NPKG_ISA_SLICE_NOT_FOUND",
                f"fat multi-ISA .npkg does not contain NFAT slice for target_isa `{target_isa}`",
            )
        _verify_fat_slice_exec_binding(pkg, selected_slice, selected_symbols, target_isa)
        expected_so_b3 = selected_slice.artifact_blake3
    else:
        if target_isa is not None:
            if not pkg.symbols or not all(s.isa == target_isa for s in pkg.symbols):
                raise NpkgError(
                    "E_NPKG_ISA_SLICE_NOT_FOUND",
                    f"single-ISA .npkg does not match requested target_isa `{target_isa}`",
                )
        _verify_single_isa_elf_binding(pkg)

    if len(selected_symbols) != len(symbols_obj):
        raise NpkgError(
            "E_NPKG_PINNED_SPEC_MISSING",
            f".npkg exports {len(selected_symbols)} symbol(s) for isa={target_isa or 'single'} "
            f"but manifest pins {len(symbols_obj)} (exact symbol-set bijection required)",
        )

    selected_by_name: Dict[str, NpkgSymbol] = {}
    for s in selected_symbols:
        if s.name not in symbols_obj:
            raise NpkgError(
                "E_NPKG_PINNED_SPEC_MISSING",
                f"exported .npkg symbol `{s.name}` is missing from pinned spec manifest",
            )
        selected_by_name[s.name] = s

    pinned_names: List[str] = []
    authenticated_syms: List[NpkgSymbol] = []
    pinned_spec_ids: Dict[str, bytes] = {}
    for sym_name, pin in symbols_obj.items():
        if not isinstance(pin, dict):
            raise NpkgError("E_NPKG_PINNED_SPEC_INVALID", f"symbols.{sym_name} must be an object")
        unknown_sym_fields = set(pin.keys()) - {"spec_id", "artifact_blake3", "exec_offset"}
        if unknown_sym_fields:
            raise NpkgError(
                "E_NPKG_PINNED_SPEC_INVALID",
                f"unknown field(s) in symbols.{sym_name}: {sorted(unknown_sym_fields)}",
            )
        has_spec = "spec_id" in pin and pin["spec_id"] is not None
        if has_spec != requires_spec_id:
            raise NpkgError(
                "E_NPKG_PINNED_SPEC_INVALID",
                f"symbols.{sym_name}.spec_id presence disagrees with witness policy",
            )
        if has_spec:
            pinned_spec_ids[sym_name] = _decode_lower_hex32(
                pin["spec_id"], f"symbols.{sym_name}.spec_id"
            )

        expected_art = _decode_lower_hex32(
            pin.get("artifact_blake3"), f"symbols.{sym_name}.artifact_blake3"
        )
        exec_offset = pin.get("exec_offset")
        if (
            not isinstance(exec_offset, int)
            or isinstance(exec_offset, bool)
            or exec_offset < 0
            or exec_offset > 0xFFFFFFFF
        ):
            raise NpkgError("E_NPKG_PINNED_SPEC_INVALID", f"symbols.{sym_name}.exec_offset must be u32")

        sym = selected_by_name.get(sym_name)
        if sym is None:
            raise NpkgError(
                "E_NPKG_PIN_SYMBOL_MISSING",
                f"pinned symbol `{sym_name}` (isa={target_isa or 'any'}) not present in container",
            )
        if sym.exec_offset != exec_offset:
            raise NpkgError(
                "E_NPKG_PIN_OFFSET_MISMATCH",
                f"symbol `{sym_name}` exec_offset {sym.exec_offset} != pinned {exec_offset}",
            )
        code_slice = pkg.exec_text[sym.exec_offset : sym.exec_offset + sym.size_bytes]
        actual_art = blake3_256(code_slice)
        if not hmac.compare_digest(actual_art, expected_art):
            raise NpkgError(
                "E_NPKG_PIN_MISMATCH",
                f"symbol `{sym_name}` artifact_blake3 mismatch (code tampered)",
            )
        pinned_names.append(sym_name)
        authenticated_syms.append(sym)

    if requires_spec_id:
        _verify_symbol_receipt_bundle_witness(
            pkg,
            expected_so_b3,
            expected_bundle_b3,
            selected_by_name,
            pinned_spec_ids,
        )

    return AuthenticatedNpkgPackage(
        package=pkg,
        manifest_schema=SCHEMA_PINNED_SPEC_MANIFEST_V2,
        manifest_blake3_hex=blake3_256_hex(manifest_json.encode("utf-8")),
        target_isa=target_isa,
        pinned_symbols=tuple(sorted(pinned_names)),
        authenticated_symbols=tuple(authenticated_syms),
    )


# ---------------------------------------------------------------------------
# Strict W^X Executable Loader (ONLY from an `AuthenticatedNpkgPackage`)
# ---------------------------------------------------------------------------

_PROT_READ = 1
_PROT_WRITE = 2
_PROT_EXEC = 4


def _load_libc_mprotect() -> Callable[[int, int, int], int]:
    libc_name = ctypes.util.find_library("c") or "libc.so.6"
    libc = ctypes.CDLL(libc_name, use_errno=True)
    mprotect = libc.mprotect
    mprotect.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int]
    mprotect.restype = ctypes.c_int
    return mprotect


class LoadedNpkgModule:
    """W^X-sealed executable mapping minted SOLELY after full `.npkg` + v2 manifest verification."""

    def __init__(self, authenticated: AuthenticatedNpkgPackage) -> None:
        if not isinstance(authenticated, AuthenticatedNpkgPackage):
            raise TypeError("LoadedNpkgModule requires an AuthenticatedNpkgPackage")
        self.authenticated = authenticated
        self.trust_level = authenticated.trust_level
        self.lean_proof_replayed = authenticated.lean_proof_replayed

        exec_bytes = authenticated.package.exec_text
        map_size = ((len(exec_bytes) + NPKG_PAGE_SIZE - 1) // NPKG_PAGE_SIZE) * NPKG_PAGE_SIZE
        # Step 1: Allocate RW (never RWX).
        buf = mmap.mmap(-1, map_size, prot=mmap.PROT_READ | mmap.PROT_WRITE)
        buf.write(exec_bytes)
        addr = ctypes.addressof(ctypes.c_char.from_buffer(buf))

        # Step 2: Seal strictly to RX (`PROT_READ | PROT_EXEC`).
        mprotect = _load_libc_mprotect()
        rc = mprotect(addr, map_size, _PROT_READ | _PROT_EXEC)
        if rc != 0:
            errno = ctypes.get_errno()
            buf.close()
            raise OSError(errno, f"mprotect(PROT_READ|PROT_EXEC) failed with errno={errno}")

        self._mmap: Optional[mmap.mmap] = buf
        self._base_addr = addr
        self._map_size = map_size
        self._target_isa = authenticated.target_isa
        self._pinned_symbols_by_name: Dict[str, NpkgSymbol] = {
            s.name: s for s in authenticated.authenticated_symbols
        }

    def get_cfunc(
        self,
        symbol_name: str,
        restype: Any,
        argtypes: Sequence[Any],
        isa: Optional[str] = None,
    ) -> Any:
        if self._mmap is None:
            raise RuntimeError("LoadedNpkgModule has been closed")
        if isa is not None and self._target_isa is not None and isa != self._target_isa:
            raise NpkgError(
                "E_NPKG_UNPINNED_SYMBOL",
                f"symbol `{symbol_name}` requested for isa `{isa}` != authenticated target_isa `{self._target_isa}`",
            )
        sym = self._pinned_symbols_by_name.get(symbol_name)
        if sym is None or (isa is not None and sym.isa != isa):
            raise NpkgError(
                "E_NPKG_UNPINNED_SYMBOL",
                f"symbol `{symbol_name}` is not in the authenticated pinned symbol set",
            )
        fn_type = ctypes.CFUNCTYPE(restype, *argtypes)
        return fn_type(self._base_addr + sym.exec_offset)

    def close(self) -> None:
        if self._mmap is not None:
            self._mmap.close()
            self._mmap = None

    def __enter__(self) -> "LoadedNpkgModule":
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()


def load_unadmitted_npkg(
    npkg_bytes: bytes,
    manifest_json: str,
    target_isa: Optional[str] = None,
) -> LoadedNpkgModule:
    """UNADMITTED: authenticates an `.npkg` against a v2 pinned manifest, then maps its code
    read+execute. No proof is replayed or bound to these bytes, so the mapped code is not
    admitted (audit F2; this was `load_verified_npkg`)."""
    authenticated = verify_npkg_with_pinned_manifest(
        npkg_bytes, manifest_json, target_isa=target_isa
    )
    return LoadedNpkgModule(authenticated)


def is_dev_ci_lms_pubkey(pubkey_bytes: bytes | bytearray | memoryview) -> bool:
    """Return True if `pubkey_bytes` (56B 1-level LMS or 60B 2-level HSS) matches DEV_CI_LMS_PUBKEY_BLAKE3."""
    raw = bytes(pubkey_bytes)
    if len(raw) == LMS_PUBKEY_BYTES:
        return hmac.compare_digest(blake3_256_hex(raw), DEV_CI_LMS_PUBKEY_BLAKE3_HEX)
    if len(raw) == HSS_PUBKEY_BYTES:
        return hmac.compare_digest(blake3_256_hex(raw[4:60]), DEV_CI_LMS_PUBKEY_BLAKE3_HEX)
    return False


def detect_host_preferred_isas() -> Tuple[str, ...]:
    mach = platform.machine().lower()
    if mach in ("x86_64", "amd64"):
        return ("x86_64-avx512vl", "x86_64-avx2", "x86_64-baseline")
    if mach in ("aarch64", "arm64"):
        return ("aarch64-neon",)
    if mach in ("riscv64", "riscv64gc"):
        return ("riscv64",)
    return ("wasm32",)


# ---------------------------------------------------------------------------
# Single Verus-Verified C-ABI Bridge Delegation (`libnoble_verify_abi.so`)
# ---------------------------------------------------------------------------


class _CNpkgVerifyOut(ctypes.Structure):
    _fields_ = [
        ("version", ctypes.c_uint32),
        ("flags", ctypes.c_uint32),
        ("elf_kind", ctypes.c_uint32),
        ("is_fat_multi_isa", ctypes.c_uint32),
        ("sym_count", ctypes.c_uint32),
        ("fat_slice_count", ctypes.c_uint32),
        ("selected_isa_wire_id", ctypes.c_uint32),
        ("reserved", ctypes.c_uint32),
        ("symtab_off", ctypes.c_uint64),
        ("metadata_off", ctypes.c_uint64),
        ("metadata_len", ctypes.c_uint64),
        ("payload_off", ctypes.c_uint64),
        ("payload_len", ctypes.c_uint64),
        ("exec_text_off", ctypes.c_uint64),
        ("exec_text_len", ctypes.c_uint64),
        ("witness_off", ctypes.c_uint64),
        ("witness_len", ctypes.c_uint64),
        ("approval_off", ctypes.c_uint64),
        ("approval_len", ctypes.c_uint64),
        ("total_file_len", ctypes.c_uint64),
        ("spec_id", ctypes.c_uint8 * 32),
        ("contract_id", ctypes.c_uint8 * 32),
        ("abi_id", ctypes.c_uint8 * 32),
        ("artifact_blake3", ctypes.c_uint8 * 32),
        ("exec_text_blake3", ctypes.c_uint8 * 32),
        ("npkg_blake3", ctypes.c_uint8 * 32),
    ]


@dataclass(frozen=True)
class VerifiedAbiNpkgSummary:
    version: int
    flags: int
    elf_kind: int
    is_fat_multi_isa: bool
    sym_count: int
    fat_slice_count: int
    selected_isa_wire_id: int
    exec_text_off: int
    exec_text_len: int
    spec_id: bytes
    contract_id: bytes
    abi_id: bytes
    artifact_blake3: bytes
    exec_text_blake3: bytes
    npkg_blake3: bytes
    trust_level: str = HONEST_TRUST_LEVEL
    lean_proof_replayed: bool = False


CODE_LAYOUT_FLAT_U8 = 0
CODE_LAYOUT_CHUNKED_LIST_U8 = 1


class _CExpectedStmtDesc(ctypes.Structure):
    """Exact 80-byte C ABI mirror of `NobleStdlibExpectedStmtDesc`."""

    _fields_ = [
        ("isa_ptr", ctypes.c_void_p),
        ("isa_len", ctypes.c_size_t),
        ("symbol_ptr", ctypes.c_void_p),
        ("symbol_len", ctypes.c_size_t),
        ("stmt_json_ptr", ctypes.c_void_p),
        ("stmt_json_len", ctypes.c_size_t),
        ("code_def_ptr", ctypes.c_void_p),
        ("code_def_len", ctypes.c_size_t),
        ("code_layout", ctypes.c_uint32),
        ("reserved0", ctypes.c_uint32),
        ("meaning_closure_blake3_32", ctypes.c_void_p),
    ]


@dataclass(frozen=True)
class ExpectedStatementBinding:
    """Consumer-owned `(isa, symbol)` expected theorem statement + exact code binding."""

    isa: str
    symbol: str
    stmt_json: str
    code_def: str
    meaning_closure_blake3: bytes
    code_layout: int = CODE_LAYOUT_FLAT_U8


class _CNpkgNld1VerifyOut(ctypes.Structure):
    _fields_ = [
        ("admitted", ctypes.c_uint32),
        ("npkg_version", ctypes.c_uint32),
        ("npkg_flags", ctypes.c_uint32),
        ("sym_count", ctypes.c_uint32),
        ("base_decl_count", ctypes.c_uint32),
        ("delta_checked_decls", ctypes.c_uint32),
        ("delta_checked_theorems", ctypes.c_uint32),
        ("delta_checked_defs", ctypes.c_uint32),
        ("exec_text_off", ctypes.c_uint64),
        ("exec_text_len", ctypes.c_uint64),
        ("steps_used", ctypes.c_uint64),
        ("delta_wire_bytes", ctypes.c_uint64),
        ("spec_id", ctypes.c_uint8 * 32),
        ("contract_id", ctypes.c_uint8 * 32),
        ("abi_id", ctypes.c_uint8 * 32),
        ("exec_text_blake3", ctypes.c_uint8 * 32),
        ("npkg_blake3", ctypes.c_uint8 * 32),
        ("base_closure_blake3", ctypes.c_uint8 * 32),
        ("delta_payload_blake3", ctypes.c_uint8 * 32),
    ]


@dataclass(frozen=True)
class VerifiedAbiNpkgNld1Summary:
    admitted: bool
    npkg_version: int
    npkg_flags: int
    sym_count: int
    base_decl_count: int
    delta_checked_decls: int
    delta_checked_theorems: int
    delta_checked_defs: int
    exec_text_off: int
    exec_text_len: int
    steps_used: int
    delta_wire_bytes: int
    spec_id: bytes
    contract_id: bytes
    abi_id: bytes
    exec_text_blake3: bytes
    npkg_blake3: bytes
    base_closure_blake3: bytes
    delta_payload_blake3: bytes
    # The sidecar NLD1 theorem is checked against no consumer statement and bound to no code
    # bytes, so this is never admission (audit F2).
    trust_level: str = "replayed_unbound_unadmitted"
    lean_proof_replayed: bool = True


_CACHED_ABI_LIBS: Dict[str, "VerifiedAbiBridge"] = {}


def discover_verified_abi_lib(lib_path: Optional[str] = None) -> Optional[str]:
    """Locate `libnoble_verify_abi.{so,dylib}` automatically without requiring opt-in flags."""
    if lib_path:
        return lib_path if os.path.isfile(lib_path) else None
    env_lib = os.environ.get("NOBLE_VERIFY_ABI_LIB")
    if env_lib:
        return env_lib if os.path.isfile(env_lib) else None
    ext = "dylib" if platform.system() == "Darwin" else "so"
    lib_name = f"libnoble_verify_abi.{ext}"
    candidates: List[str] = []
    cargo_target = os.environ.get("CARGO_TARGET_DIR")
    if cargo_target:
        candidates.append(os.path.join(cargo_target, "release", lib_name))
        candidates.append(os.path.join(cargo_target, "debug", lib_name))
    repo_root = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
    for base in (
        os.path.join(repo_root, "tools", "noble-verify-abi", "target"),
        os.path.join(repo_root, "target"),
    ):
        candidates.append(os.path.join(base, "release", lib_name))
        candidates.append(os.path.join(base, "debug", lib_name))
    for cand in candidates:
        if os.path.isfile(cand):
            return cand
    return None


class VerifiedAbiBridge:
    """Thin `ctypes` FFI delegate over Verus-verified `libnoble_verify_abi.so`."""

    def __init__(self, lib_path: str) -> None:
        lib = ctypes.CDLL(lib_path)
        lib.noble_verify_abi_version.argtypes = []
        lib.noble_verify_abi_version.restype = ctypes.c_uint32
        lib.noble_verify_abi_status_code.argtypes = [ctypes.c_int32]
        lib.noble_verify_abi_status_code.restype = ctypes.c_char_p
        lib.noble_verify_npkg_v2_abi.argtypes = [
            ctypes.c_void_p,
            ctypes.c_size_t,
            ctypes.c_void_p,
            ctypes.c_size_t,
            ctypes.c_uint32,
            ctypes.c_void_p,
            ctypes.c_void_p,
            ctypes.c_void_p,
            ctypes.c_void_p,
            ctypes.c_size_t,
            ctypes.POINTER(_CNpkgVerifyOut),
        ]
        lib.noble_verify_npkg_v2_abi.restype = ctypes.c_int32
        lib.noble_abi_verify_npkg_nld1.argtypes = [
            ctypes.c_void_p,
            ctypes.c_size_t,
            ctypes.c_void_p,
            ctypes.c_size_t,
            ctypes.c_void_p,
            ctypes.c_size_t,
            ctypes.c_void_p,
            ctypes.c_size_t,
            ctypes.c_void_p,
            ctypes.c_void_p,
            ctypes.c_void_p,
            ctypes.c_void_p,
            ctypes.POINTER(_CNpkgNld1VerifyOut),
        ]
        lib.noble_abi_verify_npkg_nld1.restype = ctypes.c_int32
        lib.noble_abi_verify_npkg_v3.argtypes = [
            ctypes.c_void_p,
            ctypes.c_size_t,
            ctypes.c_void_p,
            ctypes.c_size_t,
            ctypes.c_void_p,
            ctypes.c_void_p,
            ctypes.c_void_p,
            ctypes.c_size_t,
            ctypes.c_void_p,
            ctypes.c_size_t,
            ctypes.c_uint32,
            ctypes.POINTER(_CNpkgNld1VerifyOut),
        ]
        lib.noble_abi_verify_npkg_v3.restype = ctypes.c_int32
        lib.noble_stdlib_admit_npkg_v3.argtypes = [
            ctypes.c_void_p,
            ctypes.c_size_t,
            ctypes.c_void_p,
            ctypes.c_size_t,
            ctypes.POINTER(_CExpectedStmtDesc),
            ctypes.c_size_t,
            ctypes.c_void_p,
            ctypes.c_size_t,
            ctypes.c_void_p,
            ctypes.c_size_t,
            ctypes.POINTER(_CNpkgNld1VerifyOut),
        ]
        lib.noble_stdlib_admit_npkg_v3.restype = ctypes.c_int32
        ver = lib.noble_verify_abi_version()
        if ver != 1:
            raise NpkgError("E_ABI_VERSION_MISMATCH", f"unsupported noble_verify_abi version {ver}")
        self.lib_path = lib_path
        self.lib = lib

    def status_code(self, status: int) -> str:
        raw = self.lib.noble_verify_abi_status_code(status)
        return raw.decode("ascii") if raw else "E_ABI_UNKNOWN_STATUS"

    def verify_npkg_v2_raw(
        self,
        npkg_bytes: bytes,
        manifest_json: Optional[str] = None,
        target_isa: Optional[str] = None,
        lookup_symbol: Optional[str] = None,
    ) -> _CNpkgVerifyOut:
        npkg_buf = ctypes.create_string_buffer(npkg_bytes, len(npkg_bytes)) if npkg_bytes else ctypes.create_string_buffer(1)
        manifest_bytes = manifest_json.encode("utf-8") if manifest_json is not None else b""
        manifest_buf = ctypes.create_string_buffer(manifest_bytes, len(manifest_bytes)) if manifest_bytes else None
        lookup_bytes = lookup_symbol.encode("utf-8") if lookup_symbol is not None else b""
        lookup_buf = ctypes.create_string_buffer(lookup_bytes, len(lookup_bytes)) if lookup_bytes else None

        isa_wire = 0
        if target_isa is not None:
            if target_isa not in ISA_NAME_TO_WIRE_ID:
                raise NpkgError("E_NPKG_UNKNOWN_ISA", f"unknown target_isa `{target_isa}`")
            isa_wire = ISA_NAME_TO_WIRE_ID[target_isa]

        out = _CNpkgVerifyOut()
        rc = self.lib.noble_verify_npkg_v2_abi(
            ctypes.addressof(npkg_buf),
            len(npkg_bytes),
            ctypes.addressof(manifest_buf) if manifest_buf is not None else None,
            len(manifest_bytes),
            isa_wire,
            None,
            None,
            None,
            ctypes.addressof(lookup_buf) if lookup_buf is not None else None,
            len(lookup_bytes),
            ctypes.byref(out),
        )
        if rc != 0:
            code = self.status_code(rc)
            raise NpkgError(code, f"libnoble_verify_abi rejected .npkg (status={rc})")
        return out

    def verify_npkg_v2(
        self,
        npkg_bytes: bytes,
        manifest_json: Optional[str] = None,
        target_isa: Optional[str] = None,
        lookup_symbol: Optional[str] = None,
    ) -> VerifiedAbiNpkgSummary:
        out = self.verify_npkg_v2_raw(
            npkg_bytes,
            manifest_json=manifest_json,
            target_isa=target_isa,
            lookup_symbol=lookup_symbol,
        )
        return VerifiedAbiNpkgSummary(
            version=out.version,
            flags=out.flags,
            elf_kind=out.elf_kind,
            is_fat_multi_isa=bool(out.is_fat_multi_isa),
            sym_count=out.sym_count,
            fat_slice_count=out.fat_slice_count,
            selected_isa_wire_id=out.selected_isa_wire_id,
            exec_text_off=out.exec_text_off,
            exec_text_len=out.exec_text_len,
            spec_id=bytes(out.spec_id),
            contract_id=bytes(out.contract_id),
            abi_id=bytes(out.abi_id),
            artifact_blake3=bytes(out.artifact_blake3),
            exec_text_blake3=bytes(out.exec_text_blake3),
            npkg_blake3=bytes(out.npkg_blake3),
        )

    def verify_npkg_nld1(
        self,
        npkg_bytes: bytes,
        base_ndjson: bytes,
        nld1_bytes: bytes,
        target_root: str,
        *,
        expected_spec_id: Optional[bytes] = None,
        expected_exec_text_blake3: Optional[bytes] = None,
        expected_base_closure_blake3: Optional[bytes] = None,
        expected_delta_payload_blake3: Optional[bytes] = None,
    ) -> VerifiedAbiNpkgNld1Summary:
        npkg_buf = ctypes.create_string_buffer(npkg_bytes, len(npkg_bytes)) if npkg_bytes else ctypes.create_string_buffer(1)
        base_buf = ctypes.create_string_buffer(base_ndjson, len(base_ndjson)) if base_ndjson else ctypes.create_string_buffer(1)
        nld1_buf = ctypes.create_string_buffer(nld1_bytes, len(nld1_bytes)) if nld1_bytes else ctypes.create_string_buffer(1)
        root_bytes = target_root.encode("utf-8")
        root_buf = ctypes.create_string_buffer(root_bytes, len(root_bytes)) if root_bytes else ctypes.create_string_buffer(1)

        def _pin_buf(val: Optional[bytes]) -> Optional[ctypes.Array[ctypes.c_char]]:
            if val is None:
                return None
            if len(val) != 32:
                raise NpkgError("E_ABI_INVALID_ARG", "32-byte pin required")
            return ctypes.create_string_buffer(val, 32)

        spec_buf = _pin_buf(expected_spec_id)
        exec_buf = _pin_buf(expected_exec_text_blake3)
        base_pin_buf = _pin_buf(expected_base_closure_blake3)
        delta_pin_buf = _pin_buf(expected_delta_payload_blake3)

        out = _CNpkgNld1VerifyOut()
        rc = self.lib.noble_abi_verify_npkg_nld1(
            ctypes.addressof(npkg_buf),
            len(npkg_bytes),
            ctypes.addressof(base_buf),
            len(base_ndjson),
            ctypes.addressof(nld1_buf),
            len(nld1_bytes),
            ctypes.addressof(root_buf),
            len(root_bytes),
            ctypes.addressof(spec_buf) if spec_buf is not None else None,
            ctypes.addressof(exec_buf) if exec_buf is not None else None,
            ctypes.addressof(base_pin_buf) if base_pin_buf is not None else None,
            ctypes.addressof(delta_pin_buf) if delta_pin_buf is not None else None,
            ctypes.byref(out),
        )
        if rc != 0:
            code = self.status_code(rc)
            raise NpkgError(code, f"libnoble_verify_abi rejected .npkg+NLD1 (status={rc})")
        return VerifiedAbiNpkgNld1Summary(
            admitted=bool(out.admitted),
            npkg_version=out.npkg_version,
            npkg_flags=out.npkg_flags,
            sym_count=out.sym_count,
            base_decl_count=out.base_decl_count,
            delta_checked_decls=out.delta_checked_decls,
            delta_checked_theorems=out.delta_checked_theorems,
            delta_checked_defs=out.delta_checked_defs,
            exec_text_off=out.exec_text_off,
            exec_text_len=out.exec_text_len,
            steps_used=out.steps_used,
            delta_wire_bytes=out.delta_wire_bytes,
            spec_id=bytes(out.spec_id),
            contract_id=bytes(out.contract_id),
            abi_id=bytes(out.abi_id),
            exec_text_blake3=bytes(out.exec_text_blake3),
            npkg_blake3=bytes(out.npkg_blake3),
            base_closure_blake3=bytes(out.base_closure_blake3),
            delta_payload_blake3=bytes(out.delta_payload_blake3),
        )

    def verify_npkg_v3(
        self,
        npkg_bytes: bytes,
        base_ndjson: bytes,
        *,
        expected_spec_id: Optional[bytes] = None,
        expected_exec_text_blake3: Optional[bytes] = None,
        lms_pubkey: Optional[bytes] = None,
        lms_signature: Optional[bytes] = None,
        require_prod_key_custody: bool = True,
    ) -> VerifiedAbiNpkgNld1Summary:
        """Unconditional `#![no_std]` NoStdLeanKernel CIC replay of ALL embedded NLD1 deltas in `.npkg` v3."""
        if require_prod_key_custody and lms_pubkey is not None and is_dev_ci_lms_pubkey(lms_pubkey):
            raise NpkgError(
                "E_RELEASE_DEV_KEY_FORBIDDEN",
                f"CI dev LMS public key (blake3={DEV_CI_LMS_PUBKEY_BLAKE3_HEX}) is forbidden in production custody",
            )
        npkg_buf = ctypes.create_string_buffer(npkg_bytes, len(npkg_bytes)) if npkg_bytes else ctypes.create_string_buffer(1)
        base_buf = ctypes.create_string_buffer(base_ndjson, len(base_ndjson)) if base_ndjson else ctypes.create_string_buffer(1)

        def _pin_buf(val: Optional[bytes]) -> Optional[ctypes.Array[ctypes.c_char]]:
            if val is None:
                return None
            if len(val) != 32:
                raise NpkgError("E_ABI_INVALID_ARG", "32-byte pin required")
            return ctypes.create_string_buffer(val, 32)

        spec_buf = _pin_buf(expected_spec_id)
        exec_buf = _pin_buf(expected_exec_text_blake3)
        pk_buf = ctypes.create_string_buffer(lms_pubkey, len(lms_pubkey)) if lms_pubkey else None
        sig_buf = ctypes.create_string_buffer(lms_signature, len(lms_signature)) if lms_signature else None

        out = _CNpkgNld1VerifyOut()
        rc = self.lib.noble_abi_verify_npkg_v3(
            ctypes.addressof(npkg_buf),
            len(npkg_bytes),
            ctypes.addressof(base_buf),
            len(base_ndjson),
            ctypes.addressof(spec_buf) if spec_buf is not None else None,
            ctypes.addressof(exec_buf) if exec_buf is not None else None,
            ctypes.addressof(pk_buf) if pk_buf is not None else None,
            len(lms_pubkey) if lms_pubkey is not None else 0,
            ctypes.addressof(sig_buf) if sig_buf is not None else None,
            len(lms_signature) if lms_signature is not None else 0,
            1 if require_prod_key_custody else 0,
            ctypes.byref(out),
        )
        if rc != 0 or out.npkg_version != 3:
            code = self.status_code(rc)
            raise NpkgError(code, f"libnoble_verify_abi rejected .npkg v3 (status={rc})")
        return VerifiedAbiNpkgNld1Summary(
            admitted=bool(out.admitted),
            npkg_version=out.npkg_version,
            npkg_flags=out.npkg_flags,
            sym_count=out.sym_count,
            base_decl_count=out.base_decl_count,
            delta_checked_decls=out.delta_checked_decls,
            delta_checked_theorems=out.delta_checked_theorems,
            delta_checked_defs=out.delta_checked_defs,
            exec_text_off=out.exec_text_off,
            exec_text_len=out.exec_text_len,
            steps_used=out.steps_used,
            delta_wire_bytes=out.delta_wire_bytes,
            spec_id=bytes(out.spec_id),
            contract_id=bytes(out.contract_id),
            abi_id=bytes(out.abi_id),
            exec_text_blake3=bytes(out.exec_text_blake3),
            npkg_blake3=bytes(out.npkg_blake3),
            base_closure_blake3=bytes(out.base_closure_blake3),
            delta_payload_blake3=bytes(out.delta_payload_blake3),
            trust_level="spec_verified_nld1" if out.admitted == 1 else "replayed_unbound_unadmitted",
        )

    def admit_npkg_v3(
        self,
        npkg_bytes: bytes,
        base_ndjson: bytes,
        expected_statements: Sequence[ExpectedStatementBinding],
        *,
        lms_pubkey: bytes,
        lms_signature: bytes,
    ) -> VerifiedAbiNpkgNld1Summary:
        """Admitted-by-default `.npkg` v3 verification via `noble_stdlib_admit_npkg_v3`.

        Requires consumer-owned expected theorem statements + exact code bindings + production
        LMS/HSS signature; zero keyless bypass and rejects CI dev keys fail-closed.
        """
        descs, pinned_bufs = _pack_expected_stmt_descs(expected_statements)
        _validate_admit_auth_inputs(lms_pubkey, lms_signature)

        npkg_buf = ctypes.create_string_buffer(npkg_bytes, len(npkg_bytes)) if npkg_bytes else ctypes.create_string_buffer(1)
        base_buf = ctypes.create_string_buffer(base_ndjson, len(base_ndjson)) if base_ndjson else ctypes.create_string_buffer(1)
        pk_buf = ctypes.create_string_buffer(lms_pubkey, len(lms_pubkey))
        sig_buf = ctypes.create_string_buffer(lms_signature, len(lms_signature))
        pinned_bufs.extend([npkg_buf, base_buf, pk_buf, sig_buf])

        out = _CNpkgNld1VerifyOut()
        rc = self.lib.noble_stdlib_admit_npkg_v3(
            ctypes.addressof(npkg_buf),
            len(npkg_bytes),
            ctypes.addressof(base_buf),
            len(base_ndjson),
            descs,
            len(expected_statements),
            ctypes.addressof(pk_buf),
            len(lms_pubkey),
            ctypes.addressof(sig_buf),
            len(lms_signature),
            ctypes.byref(out),
        )
        # Keep backing buffers pinned until after the FFI call completes.
        _ = pinned_bufs
        if rc != 0 or out.admitted != 1 or out.npkg_version != 3:
            code = self.status_code(rc) if rc != 0 else "E_NPKG_V3_UNBOUND_STATEMENT"
            raise NpkgError(code, f"noble_stdlib_admit_npkg_v3 rejected .npkg v3 (status={rc})")
        return VerifiedAbiNpkgNld1Summary(
            admitted=True,
            npkg_version=out.npkg_version,
            npkg_flags=out.npkg_flags,
            sym_count=out.sym_count,
            base_decl_count=out.base_decl_count,
            delta_checked_decls=out.delta_checked_decls,
            delta_checked_theorems=out.delta_checked_theorems,
            delta_checked_defs=out.delta_checked_defs,
            exec_text_off=out.exec_text_off,
            exec_text_len=out.exec_text_len,
            steps_used=out.steps_used,
            delta_wire_bytes=out.delta_wire_bytes,
            spec_id=bytes(out.spec_id),
            contract_id=bytes(out.contract_id),
            abi_id=bytes(out.abi_id),
            exec_text_blake3=bytes(out.exec_text_blake3),
            npkg_blake3=bytes(out.npkg_blake3),
            base_closure_blake3=bytes(out.base_closure_blake3),
            delta_payload_blake3=bytes(out.delta_payload_blake3),
            trust_level="spec_verified_nld1",
            lean_proof_replayed=True,
        )


def _validate_admit_auth_inputs(lms_pubkey: bytes, lms_signature: bytes) -> None:
    if not lms_pubkey or not lms_signature:
        raise NpkgError(
            "E_NPKG_V3_UNAUTHENTICATED",
            "admit_npkg_v3 requires non-empty production LMS/HSS public key and signature",
        )
    if is_dev_ci_lms_pubkey(lms_pubkey):
        raise NpkgError(
            "E_RELEASE_DEV_KEY_FORBIDDEN",
            f"CI dev LMS public key (blake3={DEV_CI_LMS_PUBKEY_BLAKE3_HEX}) is forbidden in production custody",
        )


def _pack_expected_stmt_descs(
    expected_statements: Sequence[ExpectedStatementBinding],
) -> Tuple[Any, List[Any]]:
    if not expected_statements:
        raise NpkgError(
            "E_NPKG_V3_UNBOUND_STATEMENT",
            "admit_npkg_v3 requires at least one consumer-owned ExpectedStatementBinding",
        )
    array_ty = _CExpectedStmtDesc * len(expected_statements)
    descs = array_ty()
    pinned: List[Any] = []
    for idx, item in enumerate(expected_statements):
        if not item.isa or not item.symbol or not item.stmt_json or not item.code_def:
            raise NpkgError(
                "E_NPKG_V3_BINDING_REQUIRED",
                f"expected_statements[{idx}] requires non-empty isa, symbol, stmt_json, and code_def",
            )
        if item.code_layout not in (CODE_LAYOUT_FLAT_U8, CODE_LAYOUT_CHUNKED_LIST_U8):
            raise NpkgError(
                "E_ABI_INVALID_ARG",
                f"expected_statements[{idx}] invalid code_layout={item.code_layout}",
            )
        if len(item.meaning_closure_blake3) != 32:
            raise NpkgError(
                "E_ABI_INVALID_ARG",
                f"expected_statements[{idx}] meaning_closure_blake3 must be 32 bytes",
            )
        isa_b = item.isa.encode("utf-8")
        sym_b = item.symbol.encode("utf-8")
        stmt_b = item.stmt_json.encode("utf-8")
        cdef_b = item.code_def.encode("utf-8")
        isa_buf = ctypes.create_string_buffer(isa_b, len(isa_b))
        sym_buf = ctypes.create_string_buffer(sym_b, len(sym_b))
        stmt_buf = ctypes.create_string_buffer(stmt_b, len(stmt_b))
        cdef_buf = ctypes.create_string_buffer(cdef_b, len(cdef_b))
        pin_buf = ctypes.create_string_buffer(item.meaning_closure_blake3, 32)
        pinned.extend([isa_buf, sym_buf, stmt_buf, cdef_buf, pin_buf])
        descs[idx] = _CExpectedStmtDesc(
            isa_ptr=ctypes.addressof(isa_buf),
            isa_len=len(isa_b),
            symbol_ptr=ctypes.addressof(sym_buf),
            symbol_len=len(sym_b),
            stmt_json_ptr=ctypes.addressof(stmt_buf),
            stmt_json_len=len(stmt_b),
            code_def_ptr=ctypes.addressof(cdef_buf),
            code_def_len=len(cdef_b),
            code_layout=item.code_layout,
            reserved0=0,
            meaning_closure_blake3_32=ctypes.addressof(pin_buf),
        )
    return descs, pinned


def admit_npkg_v3(
    npkg_bytes: bytes,
    base_ndjson: bytes,
    expected_statements: Sequence[ExpectedStatementBinding],
    *,
    lms_pubkey: bytes,
    lms_signature: bytes,
    lib_path: Optional[str] = None,
) -> VerifiedAbiNpkgNld1Summary:
    """First-class admitted-by-default `.npkg` v3 verification wrapper (`noble_stdlib_admit_npkg_v3`)."""
    # Validate inputs fail-closed even before loading the shared library.
    _pack_expected_stmt_descs(expected_statements)
    _validate_admit_auth_inputs(lms_pubkey, lms_signature)
    return load_verified_abi_bridge(lib_path).admit_npkg_v3(
        npkg_bytes,
        base_ndjson,
        expected_statements,
        lms_pubkey=lms_pubkey,
        lms_signature=lms_signature,
    )


def verify_npkg_v3(
    npkg_bytes: bytes,
    base_ndjson: bytes,
    *,
    expected_spec_id: Optional[bytes] = None,
    expected_exec_text_blake3: Optional[bytes] = None,
    lms_pubkey: Optional[bytes] = None,
    lms_signature: Optional[bytes] = None,
    require_prod_key_custody: bool = True,
    lib_path: Optional[str] = None,
) -> VerifiedAbiNpkgNld1Summary:
    return load_verified_abi_bridge(lib_path).verify_npkg_v3(
        npkg_bytes,
        base_ndjson,
        expected_spec_id=expected_spec_id,
        expected_exec_text_blake3=expected_exec_text_blake3,
        lms_pubkey=lms_pubkey,
        lms_signature=lms_signature,
        require_prod_key_custody=require_prod_key_custody,
    )


def load_verified_abi_bridge(lib_path: Optional[str] = None) -> VerifiedAbiBridge:
    resolved = discover_verified_abi_lib(lib_path) or ""
    if not resolved:
        raise NpkgError("E_ABI_NOT_CONFIGURED", "set NOBLE_VERIFY_ABI_LIB or build tools/noble-verify-abi")
    cached = _CACHED_ABI_LIBS.get(resolved)
    if cached is None:
        cached = VerifiedAbiBridge(resolved)
        _CACHED_ABI_LIBS[resolved] = cached
    return cached


def verify_npkg_via_verified_abi(
    npkg_bytes: bytes,
    manifest_json: Optional[str] = None,
    target_isa: Optional[str] = None,
    lookup_symbol: Optional[str] = None,
    lib_path: Optional[str] = None,
) -> VerifiedAbiNpkgSummary:
    """Delegate `.npkg` v1/v2 verification to Verus-backed `libnoble_verify_abi`."""
    return load_verified_abi_bridge(lib_path).verify_npkg_v2(
        npkg_bytes,
        manifest_json=manifest_json,
        target_isa=target_isa,
        lookup_symbol=lookup_symbol,
    )


def verify_npkg_nld1_via_verified_abi(
    npkg_bytes: bytes,
    base_ndjson: bytes,
    nld1_bytes: bytes,
    target_root: str,
    *,
    expected_spec_id: Optional[bytes] = None,
    expected_exec_text_blake3: Optional[bytes] = None,
    expected_base_closure_blake3: Optional[bytes] = None,
    expected_delta_payload_blake3: Optional[bytes] = None,
    lib_path: Optional[str] = None,
) -> VerifiedAbiNpkgNld1Summary:
    """Delegate `.npkg` + `NLD1` `#![no_std]` CIC proof replay to `libnoble_verify_abi`."""
    return load_verified_abi_bridge(lib_path).verify_npkg_nld1(
        npkg_bytes,
        base_ndjson,
        nld1_bytes,
        target_root,
        expected_spec_id=expected_spec_id,
        expected_exec_text_blake3=expected_exec_text_blake3,
        expected_base_closure_blake3=expected_base_closure_blake3,
        expected_delta_payload_blake3=expected_delta_payload_blake3,
    )


def load_unadmitted_npkg_nld1(
    npkg_bytes: bytes,
    manifest_json: str,
    base_ndjson: bytes,
    nld1_bytes: bytes,
    target_root: str,
    *,
    target_isa: Optional[str] = None,
    lib_path: Optional[str] = None,
    expected_spec_id: Optional[bytes] = None,
    expected_exec_text_blake3: Optional[bytes] = None,
    expected_base_closure_blake3: Optional[bytes] = None,
    expected_delta_payload_blake3: Optional[bytes] = None,
) -> Tuple[LoadedNpkgModule, VerifiedAbiNpkgNld1Summary]:
    """UNADMITTED: replays a sidecar `NLD1` proof via `libnoble_verify_abi` and checks the
    pinned manifest BEFORE any `mprotect(RX)`, then maps the code. The proof is checked
    against no consumer statement and bound to no code bytes, so the mapped code is not
    admitted (audit F2; this was `load_verified_npkg_nld1`). The ABI pairs the delta with
    the package only through the package's witness commitment or the caller's pins (a spec
    id or exec-text BLAKE3 pin plus the delta payload pin)."""
    nld1_summary = verify_npkg_nld1_via_verified_abi(
        npkg_bytes,
        base_ndjson,
        nld1_bytes,
        target_root,
        expected_spec_id=expected_spec_id,
        expected_exec_text_blake3=expected_exec_text_blake3,
        expected_base_closure_blake3=expected_base_closure_blake3,
        expected_delta_payload_blake3=expected_delta_payload_blake3,
        lib_path=lib_path,
    )
    authenticated = verify_npkg_with_pinned_manifest(
        npkg_bytes, manifest_json, target_isa=target_isa
    )
    return LoadedNpkgModule(authenticated), nld1_summary
