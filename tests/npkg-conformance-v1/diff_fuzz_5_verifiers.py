#!/usr/bin/env python3
"""Deterministic Cross-Language 5-Verifier `.npkg` Differential Fuzzer (Wave 53 Track D2).

Generates seeded (`--seed 53 --cases 250`) valid and adversarially mutated `.npkg` v1/v2
containers + `noble-pinned-spec-manifest/v2` manifests and executes ALL 5 verifiers:
  1. `sdk-python` (`examples/sdk-python/noble_npkg.py`)
  2. `sdk-bun` (`examples/sdk-bun/noble_npkg.ts` via Bun batch runner)
  3. `sdk-go` (`examples/sdk-go/npkg.go` via `go test -run ^TestDiffFuzzBatch$`)
  4. `noble-witness-check` (compiled release binary `verify-npkg`)
  5. `noble-verify-core` (`#![no_std]` Rust core structural parity & panic-freedom batch)

Enforces:
  - 100% accept/reject agreement across all 4 hosted verifiers (`0` divergences)
  - 100% structural parity with `#![no_std]` `noble-verify-core` on positive + structural cases
  - `0` panics, crashes, or unhandled tracebacks across ALL 5 verifiers
  - `0` false accepts on mutated inputs; `0` false rejects on valid positive controls
  - Zero external Python dependencies (Python stdlib + pure-Python `noble_npkg.py` only)
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import random
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

SUITE_DIR = Path(__file__).resolve().parent
REPO_ROOT = SUITE_DIR.parent.parent
SDK_PYTHON_DIR = REPO_ROOT / "examples" / "sdk-python"
SDK_BUN_DIR = REPO_ROOT / "examples" / "sdk-bun"
SDK_GO_DIR = REPO_ROOT / "examples" / "sdk-go"

sys.path.insert(0, str(SDK_PYTHON_DIR))
import noble_npkg as sdk  # noqa: E402

COMPACT_TEXT_FOFF = 0x240


@dataclass(frozen=True)
class BaseFixture:
    name: str
    npkg_bytes: bytes
    manifest_json: str
    target_isa: Optional[str]
    is_fat: bool
    has_witness: bool


@dataclass(frozen=True)
class FuzzCase:
    case_id: str
    strategy: str
    base_name: str
    npkg_bytes: bytes
    manifest_json: str
    target_isa: Optional[str]
    expect_accept: bool
    verify_core_expect_accept: Optional[bool]


def _flip_hex_char(hex_str: str, rng: random.Random) -> str:
    idx = rng.randrange(len(hex_str))
    orig = hex_str[idx]
    repl = "1" if orig == "0" else "0"
    return hex_str[:idx] + repl + hex_str[idx + 1 :]


def _rehash_header(buf: bytearray) -> None:
    buf[480:512] = sdk.blake3_256(buf[: sdk.NPKG_HEADER_HASH_COVERED])


def _rehash_payload_and_header(buf: bytearray) -> None:
    pay_off, pay_len = struct.unpack_from("<QQ", buf, 176)
    pay_b3 = sdk.blake3_256(buf[pay_off : pay_off + pay_len])
    buf[112:144] = pay_b3
    buf[320:352] = pay_b3
    _rehash_header(buf)


def _rehash_section_and_header(buf: bytearray, off_field: int, hash_field: int, is_symtab: bool = False) -> None:
    if is_symtab:
        sec_off = struct.unpack_from("<Q", buf, 144)[0]
        sym_cnt, sym_esz = struct.unpack_from("<II", buf, 152)
        sec_len = sym_cnt * sym_esz
    else:
        sec_off, sec_len = struct.unpack_from("<QQ", buf, off_field)
    sec_b3 = sdk.blake3_256(buf[sec_off : sec_off + sec_len])
    buf[hash_field : hash_field + 32] = sec_b3
    _rehash_header(buf)


def _rehash_nfat_slice_and_outer(buf: bytearray, slice_idx: int) -> None:
    pay_off, pay_len = struct.unpack_from("<QQ", buf, 176)
    rec = pay_off + 16 + slice_idx * 64
    s_off, s_len = struct.unpack_from("<QQ", buf, rec + 8)
    buf[rec + 32 : rec + 64] = sdk.blake3_256(buf[pay_off + s_off : pay_off + s_off + s_len])
    _rehash_payload_and_header(buf)


def _section_spans(buf: bytes) -> List[Tuple[int, int, str]]:
    sym_off = struct.unpack_from("<Q", buf, 144)[0]
    sym_cnt, sym_esz = struct.unpack_from("<II", buf, 152)
    meta_off, meta_len = struct.unpack_from("<QQ", buf, 160)
    pay_off, pay_len = struct.unpack_from("<QQ", buf, 176)
    exec_off, exec_len = struct.unpack_from("<QQ", buf, 192)
    wit_off, wit_len = struct.unpack_from("<QQ", buf, 208)
    app_off, app_len = struct.unpack_from("<QQ", buf, 224)
    spans = [(0, 512, "header")]
    for off, length, name in (
        (sym_off, sym_cnt * sym_esz, "symtab"),
        (meta_off, meta_len, "metadata"),
        (exec_off, exec_len, "exec_text"),
        (pay_off, pay_len, "payload"),
        (wit_off, wit_len, "witness"),
        (app_off, app_len, "approval"),
    ):
        if length > 0:
            spans.append((off, off + length, name))
    spans.sort()
    return spans


def _zero_gap_offsets(buf: bytes) -> List[int]:
    gaps: List[int] = []
    spans = _section_spans(buf)
    cursor = 0
    for start, end, _ in spans:
        if start > cursor:
            gaps.extend([cursor, (cursor + start) // 2, start - 1])
        cursor = end
    return sorted(set(gaps))


def _load_base_fixtures() -> List[BaseFixture]:
    v1 = (SUITE_DIR / "fixtures/v1_single_isa.npkg").read_bytes()
    v2 = (SUITE_DIR / "fixtures/v2_fat_multi_isa.npkg").read_bytes()
    vw = (SUITE_DIR / "fixtures/v1_with_witness.npkg").read_bytes()
    return [
        BaseFixture(
            name="v1_single_isa",
            npkg_bytes=v1,
            manifest_json=(SUITE_DIR / "manifests/v1_single_isa_valid.json").read_text("utf-8"),
            target_isa=None,
            is_fat=False,
            has_witness=False,
        ),
        BaseFixture(
            name="v2_fat_x86_64",
            npkg_bytes=v2,
            manifest_json=(SUITE_DIR / "manifests/v2_fat_x86_64_valid.json").read_text("utf-8"),
            target_isa="x86_64-baseline",
            is_fat=True,
            has_witness=False,
        ),
        BaseFixture(
            name="v2_fat_aarch64",
            npkg_bytes=v2,
            manifest_json=(SUITE_DIR / "manifests/v2_fat_aarch64_valid.json").read_text("utf-8"),
            target_isa="aarch64-neon",
            is_fat=True,
            has_witness=False,
        ),
        BaseFixture(
            name="v1_witness_default",
            npkg_bytes=vw,
            manifest_json=(SUITE_DIR / "manifests/v1_witness_default_valid.json").read_text("utf-8"),
            target_isa=None,
            is_fat=False,
            has_witness=True,
        ),
        BaseFixture(
            name="v1_witness_bundle_pin",
            npkg_bytes=vw,
            manifest_json=(SUITE_DIR / "manifests/v1_symbol_receipts_bundle_digest.json").read_text("utf-8"),
            target_isa=None,
            is_fat=False,
            has_witness=True,
        ),
    ]


def _generate_case(
    idx: int,
    rng: random.Random,
    bases: List[BaseFixture],
) -> FuzzCase:
    cid = f"fuzz_{idx:04d}"
    # ~10% unmutated valid positive controls (first 5 cover every valid base fixture deterministically)
    if idx < len(bases) or rng.random() < 0.08:
        base = bases[idx % len(bases)] if idx < len(bases) else rng.choice(bases)
        return FuzzCase(
            case_id=cid,
            strategy="valid_positive",
            base_name=base.name,
            npkg_bytes=base.npkg_bytes,
            manifest_json=base.manifest_json,
            target_isa=base.target_isa,
            expect_accept=True,
            verify_core_expect_accept=True,
        )

    fat_bases = [b for b in bases if b.is_fat]
    fat_x86 = [b for b in bases if b.name == "v2_fat_x86_64"][0]
    fat_arm = [b for b in bases if b.name == "v2_fat_aarch64"][0]
    single_bases = [b for b in bases if not b.is_fat]
    witness_bases = [b for b in bases if b.has_witness]

    strategies = [
        # Structural container / header / padding / symtab / NFAT mutations (ALL 5 verifiers reject)
        "flip_header_byte",
        "flip_header_hash_byte",
        "flip_header_reserved_rehash",
        "flip_header_flags_rehash",
        "flip_section_byte",
        "flip_zero_padding_gap",
        "truncate_random",
        "append_random_bytes",
        "corrupt_magic_bytes",
        "corrupt_version_rehash",
        "nfat_corrupt_magic_rehash",
        "nfat_bad_slice_count_rehash",
        "nfat_duplicate_wire_id_rehash",
        "nfat_unknown_wire_id_rehash",
        "nfat_nonzero_reserved_rehash",
        "nfat_inter_slice_padding_rehash",
        "nfat_slice_hash_mismatch_rehash",
        "nfat_overlapping_slices_rehash",
        "nfat_out_of_order_slices_rehash",
        "nfat_unaligned_slice_offset_rehash",
        "nfat_slice_oob_rehash",
        "symtab_bad_reserved_rehash",
        "symtab_oob_span_rehash",
        "random_garbage_npkg",
        # ELF64 & split-brain mutations (all 4 hosted verifiers reject; verify-core panic-free)
        "fat_corrupt_elf_header_rehash",
        "fat_split_brain_elf_pfx_rehash",
        "fat_split_brain_raw_isa_rehash",
        "single_isa_split_brain_elf_pfx_rehash",
        "single_isa_corrupt_elf_machine_rehash",
        "single_isa_elf_wx_violation_rehash",
        "single_isa_elf_exec_stack_rehash",
        # Metadata, manifest & witness mutations (all 4 hosted verifiers reject; verify-core panic-free)
        "metadata_corrupt_id_rehash",
        "metadata_duplicate_key_rehash",
        "metadata_wrong_text_vaddr_rehash",
        "manifest_flip_artifact_b3",
        "manifest_wrong_exec_offset",
        "manifest_flip_abi_or_contract",
        "manifest_v1_downgrade",
        "manifest_duplicate_key",
        "manifest_unknown_field",
        "manifest_corrupt_json_syntax",
        "manifest_extra_or_missing_symbol",
        "manifest_wrong_target_isa",
        "manifest_bad_witness_policy",
        "witness_bundle_tamper_rehash",
    ]
    # Cycle through all strategies first so every strategy is guaranteed covered, then random mix
    strat = strategies[(idx - len(bases)) % len(strategies)] if idx < len(bases) + len(strategies) else rng.choice(strategies)

    # --- Structural container mutations (all 5 verifiers MUST reject) ---
    if strat == "flip_header_byte":
        base = rng.choice(bases)
        buf = bytearray(base.npkg_bytes)
        off = rng.randrange(0, 480)
        buf[off] ^= 1 << rng.randrange(8)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, False)

    if strat == "flip_header_hash_byte":
        base = rng.choice(bases)
        buf = bytearray(base.npkg_bytes)
        off = rng.randrange(480, 512)
        buf[off] ^= 1 << rng.randrange(8)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, False)

    if strat == "flip_header_reserved_rehash":
        base = rng.choice(bases)
        buf = bytearray(base.npkg_bytes)
        off = rng.choice(list(range(248, 256)) + list(range(448, 480)))
        buf[off] ^= 1 << rng.randrange(8)
        _rehash_header(buf)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, False)

    if strat == "flip_header_flags_rehash":
        base = rng.choice(bases)
        buf = bytearray(base.npkg_bytes)
        flags = struct.unpack_from("<I", buf, 12)[0]
        choice = rng.choice(["unknown_bit", "both_elf", "toggle_fat"])
        if choice == "unknown_bit":
            flags |= 1 << rng.randrange(6, 32)
        elif choice == "both_elf":
            flags |= sdk.NPKG_FLAG_ELF_EXEC
        else:
            flags ^= sdk.NPKG_FLAG_FAT_MULTI_ISA
        struct.pack_into("<I", buf, 12, flags)
        _rehash_header(buf)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, False)

    if strat == "flip_section_byte":
        base = rng.choice(bases)
        buf = bytearray(base.npkg_bytes)
        spans = [s for s in _section_spans(base.npkg_bytes) if s[2] != "header"]
        start, end, _ = rng.choice(spans)
        off = rng.randrange(start, end)
        buf[off] ^= 1 << rng.randrange(8)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, False)

    if strat == "flip_zero_padding_gap":
        base = rng.choice(bases)
        buf = bytearray(base.npkg_bytes)
        gaps = _zero_gap_offsets(base.npkg_bytes)
        off = rng.choice(gaps)
        buf[off] ^= 1 << rng.randrange(8)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, False)

    if strat == "truncate_random":
        base = rng.choice(bases)
        new_len = rng.choice([0, 1, 64, 511, 512, rng.randrange(513, len(base.npkg_bytes))])
        return FuzzCase(cid, strat, base.name, base.npkg_bytes[:new_len], base.manifest_json, base.target_isa, False, False)

    if strat == "append_random_bytes":
        base = rng.choice(bases)
        extra = bytes(rng.randrange(256) for _ in range(rng.randint(1, 32)))
        return FuzzCase(cid, strat, base.name, base.npkg_bytes + extra, base.manifest_json, base.target_isa, False, False)

    if strat == "corrupt_magic_bytes":
        base = rng.choice(bases)
        buf = bytearray(base.npkg_bytes)
        buf[0:4] = b"NOPE"
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, False)

    if strat == "corrupt_version_rehash":
        base = rng.choice(bases)
        buf = bytearray(base.npkg_bytes)
        bad_ver = rng.choice([0, 3, 99, 0xFFFF])
        struct.pack_into("<I", buf, 8, bad_ver)
        _rehash_header(buf)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, False)

    if strat == "nfat_corrupt_magic_rehash":
        base = rng.choice(fat_bases)
        buf = bytearray(base.npkg_bytes)
        pay_off = struct.unpack_from("<Q", buf, 176)[0]
        buf[pay_off : pay_off + 4] = b"BAD!"
        _rehash_payload_and_header(buf)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, False)

    if strat == "nfat_bad_slice_count_rehash":
        base = rng.choice(fat_bases)
        buf = bytearray(base.npkg_bytes)
        pay_off = struct.unpack_from("<Q", buf, 176)[0]
        struct.pack_into("<I", buf, pay_off + 8, rng.choice([0, 17, 100]))
        _rehash_payload_and_header(buf)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, False)

    if strat == "nfat_duplicate_wire_id_rehash":
        base = rng.choice(fat_bases)
        buf = bytearray(base.npkg_bytes)
        pay_off = struct.unpack_from("<Q", buf, 176)[0]
        struct.pack_into("<I", buf, pay_off + 16 + 64, 3)
        _rehash_payload_and_header(buf)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, False)

    if strat == "nfat_unknown_wire_id_rehash":
        base = rng.choice(fat_bases)
        buf = bytearray(base.npkg_bytes)
        pay_off = struct.unpack_from("<Q", buf, 176)[0]
        rec = pay_off + 16 + rng.choice([0, 1]) * 64
        struct.pack_into("<I", buf, rec, rng.choice([0, 6, 42, 999]))
        _rehash_payload_and_header(buf)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, False)

    if strat == "nfat_nonzero_reserved_rehash":
        base = rng.choice(fat_bases)
        buf = bytearray(base.npkg_bytes)
        pay_off = struct.unpack_from("<Q", buf, 176)[0]
        off = rng.choice([pay_off + 12, pay_off + 16 + 4, pay_off + 16 + 24, pay_off + 16 + 64 + 4])
        buf[off] ^= 1 << rng.randrange(8)
        _rehash_payload_and_header(buf)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, False)

    if strat == "nfat_inter_slice_padding_rehash":
        base = rng.choice(fat_bases)
        buf = bytearray(base.npkg_bytes)
        pay_off = struct.unpack_from("<Q", buf, 176)[0]
        s0_off, s0_len = struct.unpack_from("<QQ", buf, pay_off + 16 + 8)
        s1_off = struct.unpack_from("<Q", buf, pay_off + 16 + 64 + 8)[0]
        pad_off = pay_off + rng.randrange(s0_off + s0_len, s1_off)
        buf[pad_off] ^= 1 << rng.randrange(8)
        _rehash_payload_and_header(buf)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, False)

    if strat == "nfat_slice_hash_mismatch_rehash":
        base = rng.choice(fat_bases)
        buf = bytearray(base.npkg_bytes)
        pay_off = struct.unpack_from("<Q", buf, 176)[0]
        s_idx = rng.choice([0, 1])
        rec = pay_off + 16 + s_idx * 64
        s_off, s_len = struct.unpack_from("<QQ", buf, rec + 8)
        buf[pay_off + s_off + rng.randrange(s_len)] ^= 1 << rng.randrange(8)
        _rehash_payload_and_header(buf)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, False)

    if strat == "nfat_overlapping_slices_rehash":
        base = rng.choice(fat_bases)
        buf = bytearray(base.npkg_bytes)
        pay_off = struct.unpack_from("<Q", buf, 176)[0]
        s0_off = struct.unpack_from("<Q", buf, pay_off + 16 + 8)[0]
        ov_off = s0_off + rng.randrange(0, 16)
        ov_len = 8
        ov_b3 = sdk.blake3_256(buf[pay_off + ov_off : pay_off + ov_off + ov_len])
        rec1 = pay_off + 16 + 64
        struct.pack_into("<QQQ", buf, rec1 + 8, ov_off, ov_len, 0)
        buf[rec1 + 32 : rec1 + 64] = ov_b3
        _rehash_payload_and_header(buf)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, False)

    if strat == "nfat_out_of_order_slices_rehash":
        base = rng.choice(fat_bases)
        buf = bytearray(base.npkg_bytes)
        pay_off = struct.unpack_from("<Q", buf, 176)[0]
        rec0_off = pay_off + 16
        rec1_off = rec0_off + 64
        rec0 = bytes(buf[rec0_off : rec0_off + 64])
        rec1 = bytes(buf[rec1_off : rec1_off + 64])
        buf[rec0_off : rec0_off + 64] = rec1
        buf[rec1_off : rec1_off + 64] = rec0
        _rehash_payload_and_header(buf)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, False)

    if strat == "nfat_unaligned_slice_offset_rehash":
        base = rng.choice(fat_bases)
        buf = bytearray(base.npkg_bytes)
        pay_off = struct.unpack_from("<Q", buf, 176)[0]
        rec1_off = pay_off + 16 + 64
        s1_off, s1_len = struct.unpack_from("<QQ", buf, rec1_off + 8)
        mis_shift = rng.choice([1, 2, 4])
        new_off = s1_off + mis_shift
        new_len = max(1, s1_len - mis_shift)
        buf[pay_off + s1_off : pay_off + new_off] = b"\x00" * mis_shift
        new_b3 = sdk.blake3_256(buf[pay_off + new_off : pay_off + new_off + new_len])
        struct.pack_into("<QQQ", buf, rec1_off + 8, new_off, new_len, 0)
        buf[rec1_off + 32 : rec1_off + 64] = new_b3
        _rehash_payload_and_header(buf)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, False)

    if strat == "nfat_slice_oob_rehash":
        base = rng.choice(fat_bases)
        buf = bytearray(base.npkg_bytes)
        pay_off, pay_len = struct.unpack_from("<QQ", buf, 176)
        rec1 = pay_off + 16 + 64
        struct.pack_into("<QQ", buf, rec1 + 8, pay_len - 4, 64)
        _rehash_payload_and_header(buf)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, False)

    if strat == "random_garbage_npkg":
        base = rng.choice(bases)
        garb_len = rng.choice([0, 7, 128, 512, 700, 1024])
        garbage = bytes(rng.randrange(256) for _ in range(garb_len))
        return FuzzCase(cid, strat, base.name, garbage, base.manifest_json, base.target_isa, False, False)

    if strat == "symtab_bad_reserved_rehash":
        base = rng.choice(bases)
        buf = bytearray(base.npkg_bytes)
        sym_off = struct.unpack_from("<Q", buf, 144)[0]
        buf[sym_off + 76] ^= 1 << rng.randrange(8)
        _rehash_section_and_header(buf, 144, 256, is_symtab=True)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, False)

    if strat == "symtab_oob_span_rehash":
        base = rng.choice(bases)
        buf = bytearray(base.npkg_bytes)
        sym_off = struct.unpack_from("<Q", buf, 144)[0]
        exec_len = struct.unpack_from("<Q", buf, 200)[0]
        struct.pack_into("<I", buf, sym_off + 68, exec_len + 1)
        _rehash_section_and_header(buf, 144, 256, is_symtab=True)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, False)

    # --- ELF64 & Split-Brain mutations (all 4 hosted verifiers MUST reject) ---
    if strat == "fat_corrupt_elf_header_rehash":
        base = fat_x86
        buf = bytearray(base.npkg_bytes)
        pay_off = struct.unpack_from("<Q", buf, 176)[0]
        s0_off = struct.unpack_from("<Q", buf, pay_off + 16 + 8)[0]
        elf_abs = pay_off + s0_off
        which = rng.choice(["ei_class", "ei_data", "e_type", "e_machine_arm", "e_machine_riscv", "e_phnum_zero"])
        if which == "ei_class":
            buf[elf_abs + 4] = 0xFF
        elif which == "ei_data":
            buf[elf_abs + 5] = 2
        elif which == "e_type":
            struct.pack_into("<H", buf, elf_abs + 16, 2)  # ET_EXEC instead of ET_DYN
        elif which == "e_machine_arm":
            struct.pack_into("<H", buf, elf_abs + 18, 183)  # EM_AARCH64
        elif which == "e_machine_riscv":
            struct.pack_into("<H", buf, elf_abs + 18, 243)  # EM_RISCV
        else:
            struct.pack_into("<H", buf, elf_abs + 56, 0)
        _rehash_nfat_slice_and_outer(buf, 0)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, None)

    if strat == "fat_split_brain_elf_pfx_rehash":
        base = fat_x86
        buf = bytearray(base.npkg_bytes)
        pay_off = struct.unpack_from("<Q", buf, 176)[0]
        s0_off = struct.unpack_from("<Q", buf, pay_off + 16 + 8)[0]
        buf[pay_off + s0_off + COMPACT_TEXT_FOFF + rng.randrange(5)] ^= 1 << rng.randrange(8)
        _rehash_nfat_slice_and_outer(buf, 0)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, None)

    if strat == "fat_split_brain_raw_isa_rehash":
        base = fat_arm
        buf = bytearray(base.npkg_bytes)
        pay_off = struct.unpack_from("<Q", buf, 176)[0]
        s1_off, s1_len = struct.unpack_from("<QQ", buf, pay_off + 16 + 64 + 8)
        buf[pay_off + s1_off + rng.randrange(s1_len)] ^= 1 << rng.randrange(8)
        _rehash_nfat_slice_and_outer(buf, 1)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, None)

    if strat == "single_isa_split_brain_elf_pfx_rehash":
        base = rng.choice(single_bases)
        buf = bytearray(base.npkg_bytes)
        pay_off = struct.unpack_from("<Q", buf, 176)[0]
        buf[pay_off + COMPACT_TEXT_FOFF + rng.randrange(5)] ^= 1 << rng.randrange(8)
        _rehash_payload_and_header(buf)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, None)

    if strat == "single_isa_corrupt_elf_machine_rehash":
        base = rng.choice(single_bases)
        buf = bytearray(base.npkg_bytes)
        pay_off = struct.unpack_from("<Q", buf, 176)[0]
        struct.pack_into("<H", buf, pay_off + 18, rng.choice([3, 40, 183, 243]))
        _rehash_payload_and_header(buf)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, None)

    if strat == "single_isa_elf_wx_violation_rehash":
        base = rng.choice(single_bases)
        buf = bytearray(base.npkg_bytes)
        pay_off = struct.unpack_from("<Q", buf, 176)[0]
        # PHDR[1] is the PF_X PT_LOAD; p_flags is at phoff + 56 + 4
        buf[pay_off + 64 + 56 + 4] |= 0x2  # add PF_W -> RWX
        _rehash_payload_and_header(buf)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, None)

    if strat == "single_isa_elf_exec_stack_rehash":
        base = rng.choice(single_bases)
        buf = bytearray(base.npkg_bytes)
        pay_off = struct.unpack_from("<Q", buf, 176)[0]
        # PHDR[3] is PT_GNU_STACK; p_flags is at phoff + 3*56 + 4
        buf[pay_off + 64 + 3 * 56 + 4] |= 0x1  # add PF_X -> executable stack
        _rehash_payload_and_header(buf)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, None)

    # --- Metadata, Manifest & Witness mutations (all 4 hosted verifiers MUST reject) ---
    if strat == "metadata_corrupt_id_rehash":
        base = rng.choice(bases)
        buf = bytearray(base.npkg_bytes)
        meta_off, meta_len = struct.unpack_from("<QQ", buf, 160)
        meta = json.loads(buf[meta_off : meta_off + meta_len].decode("utf-8"))
        field = rng.choice(["spec_id", "contract_id", "abi_id"])
        meta[field] = _flip_hex_char(meta[field], rng)
        raw = json.dumps(meta, separators=(",", ":")).encode("utf-8")
        padded = raw + b" " * (meta_len - len(raw))
        buf[meta_off : meta_off + meta_len] = padded
        _rehash_section_and_header(buf, 160, 288)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, None)

    if strat == "metadata_duplicate_key_rehash":
        base = rng.choice(bases)
        buf = bytearray(base.npkg_bytes)
        meta_off, meta_len = struct.unpack_from("<QQ", buf, 160)
        meta = json.loads(buf[meta_off : meta_off + meta_len].decode("utf-8"))
        dup_str = (
            '{"schema":"a","schema":"b",'
            f'"spec_id":"{meta["spec_id"]}","contract_id":"{meta["contract_id"]}","abi_id":"{meta["abi_id"]}"'
            "}"
        ).encode("utf-8")
        padded = dup_str + b" " * (meta_len - len(dup_str))
        buf[meta_off : meta_off + meta_len] = padded
        _rehash_section_and_header(buf, 160, 288)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, None)

    if strat == "metadata_wrong_text_vaddr_rehash":
        base = rng.choice(single_bases)
        buf = bytearray(base.npkg_bytes)
        meta_off, meta_len = struct.unpack_from("<QQ", buf, 160)
        meta = json.loads(buf[meta_off : meta_off + meta_len].decode("utf-8"))
        meta["text_vaddr"] = int(meta["text_vaddr"]) + 0x1000
        raw = json.dumps(meta, separators=(",", ":")).encode("utf-8")
        if len(raw) <= meta_len:
            padded = raw + b" " * (meta_len - len(raw))
        else:
            del meta["package_name"]
            raw = json.dumps(meta, separators=(",", ":")).encode("utf-8")
            padded = raw + b" " * (meta_len - len(raw))
        buf[meta_off : meta_off + meta_len] = padded
        _rehash_section_and_header(buf, 160, 288)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, None)

    if strat == "manifest_flip_artifact_b3":
        base = rng.choice(bases)
        m = json.loads(base.manifest_json)
        sym = rng.choice(list(m["symbols"].keys()))
        m["symbols"][sym]["artifact_blake3"] = _flip_hex_char(m["symbols"][sym]["artifact_blake3"], rng)
        return FuzzCase(cid, strat, base.name, base.npkg_bytes, json.dumps(m), base.target_isa, False, None)

    if strat == "manifest_wrong_exec_offset":
        base = rng.choice(bases)
        m = json.loads(base.manifest_json)
        sym = rng.choice(list(m["symbols"].keys()))
        m["symbols"][sym]["exec_offset"] = int(m["symbols"][sym]["exec_offset"]) + rng.randint(1, 64)
        return FuzzCase(cid, strat, base.name, base.npkg_bytes, json.dumps(m), base.target_isa, False, None)

    if strat == "manifest_flip_abi_or_contract":
        base = rng.choice(bases)
        m = json.loads(base.manifest_json)
        field = rng.choice(["abi_id", "contract_id"])
        m[field] = _flip_hex_char(m[field], rng)
        return FuzzCase(cid, strat, base.name, base.npkg_bytes, json.dumps(m), base.target_isa, False, None)

    if strat == "manifest_v1_downgrade":
        base = rng.choice(bases)
        spec_hex = base.npkg_bytes[16:48].hex()
        m = {"schema": "noble-pinned-spec-manifest/v1", "symbols": {"noble_add_u32": spec_hex}}
        return FuzzCase(cid, strat, base.name, base.npkg_bytes, json.dumps(m), base.target_isa, False, None)

    if strat == "manifest_duplicate_key":
        base = rng.choice(bases)
        dup_m = base.manifest_json.replace('"schema":', '"schema":"noble-pinned-spec-manifest/v2","schema":', 1)
        return FuzzCase(cid, strat, base.name, base.npkg_bytes, dup_m, base.target_isa, False, None)

    if strat == "manifest_unknown_field":
        base = rng.choice(bases)
        m = json.loads(base.manifest_json)
        m["untrusted_extra_key"] = rng.randint(1, 999)
        return FuzzCase(cid, strat, base.name, base.npkg_bytes, json.dumps(m), base.target_isa, False, None)

    if strat == "manifest_corrupt_json_syntax":
        base = rng.choice(bases)
        bad_json = rng.choice(["{", "[]", '{"schema":', "not-json", '{"schema":"noble-pinned-spec-manifest/v2",}'])
        return FuzzCase(cid, strat, base.name, base.npkg_bytes, bad_json, base.target_isa, False, None)

    if strat == "manifest_extra_or_missing_symbol":
        base = rng.choice(bases)
        m = json.loads(base.manifest_json)
        if len(m["symbols"]) > 1 and rng.random() < 0.5:
            drop_sym = rng.choice(list(m["symbols"].keys()))
            del m["symbols"][drop_sym]
        else:
            first = next(iter(m["symbols"].values()))
            m["symbols"][f"extra_sym_{rng.randint(1,99)}"] = dict(first)
        return FuzzCase(cid, strat, base.name, base.npkg_bytes, json.dumps(m), base.target_isa, False, None)

    if strat == "manifest_wrong_target_isa":
        if rng.random() < 0.7:
            base = rng.choice(fat_bases)
            bad_isa = rng.choice([None, "wasm32", "x86_64-avx512vl", "invalid-isa"])
        else:
            base = rng.choice(single_bases)
            bad_isa = rng.choice(["aarch64-neon", "wasm32"])
        return FuzzCase(cid, strat, base.name, base.npkg_bytes, base.manifest_json, bad_isa, False, None)

    if strat == "manifest_bad_witness_policy":
        mode = rng.choice(["none_on_witness", "receipts_on_empty", "bad_receipt_digest"])
        if mode == "none_on_witness":
            base = rng.choice(witness_bases)
            m = json.loads(base.manifest_json)
            m["witness"] = "none"
            m.pop("symbol_receipts_blake3", None)
            for pin in m["symbols"].values():
                pin.pop("spec_id", None)
        elif mode == "receipts_on_empty":
            base = bases[0]  # v1_single_isa (no witness)
            m = json.loads(base.manifest_json)
            m["witness"] = "symbol_receipts"
            m["symbol_receipts_blake3"] = "aa" * 32
            for pin in m["symbols"].values():
                pin["spec_id"] = base.npkg_bytes[16:48].hex()
        else:
            base = [b for b in witness_bases if "symbol_receipts_blake3" in b.manifest_json][0]
            m = json.loads(base.manifest_json)
            m["symbol_receipts_blake3"] = _flip_hex_char(m["symbol_receipts_blake3"], rng)
        return FuzzCase(cid, strat, base.name, base.npkg_bytes, json.dumps(m), base.target_isa, False, None)

    if strat == "witness_bundle_tamper_rehash":
        base = rng.choice(witness_bases)
        buf = bytearray(base.npkg_bytes)
        wit_off, wit_len = struct.unpack_from("<QQ", buf, 208)
        bundle = json.loads(buf[wit_off : wit_off + wit_len].decode("utf-8"))
        sub = rng.choice(["bundle_b3", "spec_id", "ikv_false"])
        if sub == "bundle_b3":
            bundle["bundle_blake3"] = _flip_hex_char(bundle["bundle_blake3"], rng)
        elif sub == "spec_id":
            bundle["symbols"][0]["spec_id"] = _flip_hex_char(bundle["symbols"][0]["spec_id"], rng)
        else:
            bundle["symbols"][0]["independent_kernel_verified"] = False
        raw = json.dumps(bundle, separators=(",", ":")).encode("utf-8")
        if len(raw) > wit_len:
            # Resize container cleanly when JSON grew by 1 byte ("true" -> "false")
            delta = len(raw) - wit_len
            buf = bytearray(buf[:wit_off]) + bytearray(raw)
            struct.pack_into("<Q", buf, 216, len(raw))
            struct.pack_into("<Q", buf, 240, len(buf))
            _ = delta
        else:
            padded = raw + b" " * (wit_len - len(raw))
            buf[wit_off : wit_off + wit_len] = padded
        _rehash_section_and_header(buf, 208, 384)
        return FuzzCase(cid, strat, base.name, bytes(buf), base.manifest_json, base.target_isa, False, None)

    raise AssertionError(f"unhandled strategy {strat}")


def _resolve_cargo_target_dir() -> Path:
    env_dir = os.environ.get("CARGO_TARGET_DIR")
    if env_dir:
        return Path(env_dir)
    proc = subprocess.run(
        ["cargo", "metadata", "--offline", "--no-deps", "--format-version", "1"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    return Path(json.loads(proc.stdout)["target_directory"])


def _ensure_witness_check_binary() -> Path:
    target_dir = _resolve_cargo_target_dir()
    bin_path = target_dir / "release" / "noble-witness-check"
    if not bin_path.is_file():
        subprocess.run(
            [
                "cargo",
                "build",
                "--offline",
                "--frozen",
                "--release",
                "-p",
                "noble-witness-check",
                "--bin",
                "noble-witness-check",
            ],
            cwd=REPO_ROOT,
            check=True,
        )
    assert bin_path.is_file(), f"missing compiled binary at {bin_path}"
    return bin_path


def _run_python_verifier(cases: List[FuzzCase]) -> Tuple[Dict[str, Dict[str, Any]], float]:
    t0 = time.monotonic()
    out: Dict[str, Dict[str, Any]] = {}
    for c in cases:
        try:
            sdk.verify_npkg_with_pinned_manifest(c.npkg_bytes, c.manifest_json, target_isa=c.target_isa)
            out[c.case_id] = {"accepted": True, "panicked": False, "code": ""}
        except sdk.NpkgError as exc:
            out[c.case_id] = {"accepted": False, "panicked": False, "code": exc.code}
        except Exception as exc:  # noqa: BLE001
            out[c.case_id] = {"accepted": False, "panicked": True, "code": type(exc).__name__, "message": str(exc)}
    return out, time.monotonic() - t0


def _run_bun_verifier(cases_json_path: Path) -> Tuple[Dict[str, Dict[str, Any]], float]:
    t0 = time.monotonic()
    bun_script = """
import { readFileSync } from "node:fs";
import { verifyNpkgWithPinnedManifest, NpkgError } from "./noble_npkg.ts";
const cases = JSON.parse(readFileSync(process.argv[1], "utf8"));
const verdicts = [];
for (const c of cases) {
  const npkgBytes = new Uint8Array(readFileSync(c.npkg_path));
  const manifestJson = readFileSync(c.manifest_path, "utf8");
  const targetIsa = c.target_isa === null ? undefined : c.target_isa;
  try {
    verifyNpkgWithPinnedManifest(npkgBytes, manifestJson, targetIsa);
    verdicts.push({ id: c.id, accepted: true, panicked: false, code: "" });
  } catch (err) {
    if (err instanceof NpkgError) {
      verdicts.push({ id: c.id, accepted: false, panicked: false, code: err.code });
    } else {
      verdicts.push({ id: c.id, accepted: false, panicked: true, code: "CRASH", message: String(err) });
    }
  }
}
process.stdout.write(JSON.stringify(verdicts));
"""
    proc = subprocess.run(
        ["bun", "-e", bun_script, str(cases_json_path)],
        cwd=SDK_BUN_DIR,
        capture_output=True,
        text=True,
        check=True,
    )
    verdicts = json.loads(proc.stdout)
    return {v["id"]: v for v in verdicts}, time.monotonic() - t0


def _run_go_verifier(cases_json_path: Path, out_json_path: Path) -> Tuple[Dict[str, Dict[str, Any]], float]:
    t0 = time.monotonic()
    env = dict(os.environ)
    env["NOBLE_DIFF_FUZZ_CASES_JSON"] = str(cases_json_path)
    env["NOBLE_DIFF_FUZZ_OUT_JSON"] = str(out_json_path)
    proc = subprocess.run(
        ["go", "test", "-count=1", "-run", "^TestDiffFuzzBatch$", "."],
        cwd=SDK_GO_DIR,
        env=env,
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"sdk-go batch failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}")
    verdicts = json.loads(out_json_path.read_text("utf-8"))
    return {v["id"]: v for v in verdicts}, time.monotonic() - t0


def _run_witness_check_verifier(
    bin_path: Path,
    case_records: List[Dict[str, Any]],
) -> Tuple[Dict[str, Dict[str, Any]], float]:
    t0 = time.monotonic()

    def _one(rec: Dict[str, Any]) -> Tuple[str, Dict[str, Any]]:
        cmd = [
            str(bin_path),
            "verify-npkg",
            "--npkg",
            rec["npkg_path"],
            "--pinned-spec-manifest",
            rec["manifest_path"],
        ]
        if rec["target_isa"] is not None:
            cmd.extend(["--target-isa", rec["target_isa"]])
        proc = subprocess.run(cmd, capture_output=True, text=True)
        panicked = proc.returncode < 0 or "panicked at" in proc.stderr
        if proc.returncode == 0 and not panicked:
            return rec["id"], {"accepted": True, "panicked": False, "code": ""}
        code = ""
        for stream in (proc.stderr, proc.stdout):
            s = stream.strip()
            if s.startswith("{"):
                try:
                    code = str(json.loads(s).get("code", ""))
                    if code:
                        break
                except Exception:  # noqa: BLE001
                    pass
            elif ":" in s and s.split(":", 1)[0].startswith("E_"):
                code = s.split(":", 1)[0].strip()
                break
        return rec["id"], {
            "accepted": False,
            "panicked": panicked,
            "code": code or f"EXIT_{proc.returncode}",
            "message": proc.stderr.strip()[:200],
        }

    workers = min(8, max(2, os.cpu_count() or 4))
    out: Dict[str, Dict[str, Any]] = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        for cid, verdict in pool.map(_one, case_records):
            out[cid] = verdict
    return out, time.monotonic() - t0


def _run_verify_core_verifier(cases_json_path: Path, out_json_path: Path) -> Tuple[Dict[str, Dict[str, Any]], float]:
    t0 = time.monotonic()
    env = dict(os.environ)
    env["NOBLE_DIFF_FUZZ_CASES_JSON"] = str(cases_json_path)
    env["NOBLE_DIFF_FUZZ_OUT_JSON"] = str(out_json_path)
    proc = subprocess.run(
        [
            "cargo",
            "test",
            "--offline",
            "--frozen",
            "--release",
            "-p",
            "noble-verify-core",
            "--test",
            "npkg_conformance_v1",
            "diff_fuzz_batch_nostd_core",
            "--",
            "--exact",
            "--nocapture",
        ],
        cwd=REPO_ROOT,
        env=env,
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"noble-verify-core batch failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}")
    verdicts = json.loads(out_json_path.read_text("utf-8"))
    return {v["id"]: v for v in verdicts}, time.monotonic() - t0


def main() -> int:
    parser = argparse.ArgumentParser(description="5-Verifier Cross-Language .npkg Differential Fuzzer")
    parser.add_argument("--seed", type=int, default=53, help="Deterministic PRNG seed (default: 53)")
    parser.add_argument("--cases", type=int, default=250, help="Number of cases to generate (default: 250)")
    parser.add_argument("--verbose", action="store_true", help="Print per-strategy summary")
    args = parser.parse_args()

    if args.cases < 50:
        raise SystemExit("--cases must be >= 50")

    for tool in ("bun", "go", "cargo"):
        if shutil.which(tool) is None:
            raise SystemExit(f"Required toolchain binary `{tool}` not found in PATH")

    wall_start = time.monotonic()
    witness_bin = _ensure_witness_check_binary()

    rng = random.Random(args.seed)
    bases = _load_base_fixtures()
    cases = [_generate_case(i, rng, bases) for i in range(args.cases)]

    with tempfile.TemporaryDirectory(prefix="noble-diff-fuzz-") as tmpdir:
        tmp = Path(tmpdir)
        case_records: List[Dict[str, Any]] = []
        for c in cases:
            npkg_p = tmp / f"{c.case_id}.npkg"
            man_p = tmp / f"{c.case_id}.manifest.json"
            npkg_p.write_bytes(c.npkg_bytes)
            man_p.write_text(c.manifest_json, encoding="utf-8")
            case_records.append(
                {
                    "id": c.case_id,
                    "npkg_path": str(npkg_p),
                    "manifest_path": str(man_p),
                    "target_isa": c.target_isa,
                }
            )
        cases_json_path = tmp / "cases.json"
        cases_json_path.write_text(json.dumps(case_records), encoding="utf-8")
        go_out_path = tmp / "go_verdicts.json"
        core_out_path = tmp / "core_verdicts.json"

        py_res, py_sec = _run_python_verifier(cases)
        bun_res, bun_sec = _run_bun_verifier(cases_json_path)
        go_res, go_sec = _run_go_verifier(cases_json_path, go_out_path)
        wc_res, wc_sec = _run_witness_check_verifier(witness_bin, case_records)
        core_res, core_sec = _run_verify_core_verifier(cases_json_path, core_out_path)

    divergences: List[str] = []
    panics: List[str] = []
    false_accepts: List[str] = []
    false_rejects: List[str] = []
    positive_count = 0
    mutated_count = 0
    core_structural_checked = 0
    strat_counts: Dict[str, int] = {}

    for c in cases:
        strat_counts[c.strategy] = strat_counts.get(c.strategy, 0) + 1
        if c.expect_accept:
            positive_count += 1
        else:
            mutated_count += 1

        hosted = {
            "sdk-python": py_res[c.case_id],
            "sdk-bun": bun_res[c.case_id],
            "sdk-go": go_res[c.case_id],
            "noble-witness-check": wc_res[c.case_id],
        }
        core_v = core_res[c.case_id]

        for name, v in list(hosted.items()) + [("noble-verify-core", core_v)]:
            if v.get("panicked"):
                panics.append(f"{c.case_id} ({c.strategy}) [{name}]: {v}")

        accepts = {name: bool(v["accepted"]) for name, v in hosted.items()}
        if len(set(accepts.values())) != 1:
            divergences.append(
                f"{c.case_id} ({c.strategy}, base={c.base_name}): hosted divergence {accepts} codes="
                + str({k: v.get("code") for k, v in hosted.items()})
            )

        if c.verify_core_expect_accept is not None:
            core_structural_checked += 1
            if bool(core_v["accepted"]) != c.verify_core_expect_accept:
                divergences.append(
                    f"{c.case_id} ({c.strategy}, base={c.base_name}): noble-verify-core={core_v['accepted']} "
                    f"expected={c.verify_core_expect_accept} code={core_v.get('code')}"
                )

        for name, acc in accepts.items():
            if not c.expect_accept and acc:
                false_accepts.append(f"{c.case_id} ({c.strategy}) [{name}] FALSE ACCEPT")
            if c.expect_accept and not acc:
                false_rejects.append(f"{c.case_id} ({c.strategy}) [{name}] FALSE REJECT code={hosted[name].get('code')}")

    total_sec = time.monotonic() - wall_start
    print(
        f"diff_fuzz_5_verifiers: seed={args.seed} cases={len(cases)} "
        f"(positive={positive_count}, mutated={mutated_count}, core_structural_checked={core_structural_checked}) "
        f"divergences={len(divergences)} panics={len(panics)} "
        f"false_accepts={len(false_accepts)} false_rejects={len(false_rejects)} "
        f"elapsed={total_sec:.2f}s "
        f"[py={py_sec:.2f}s bun={bun_sec:.2f}s go={go_sec:.2f}s witness_check={wc_sec:.2f}s verify_core={core_sec:.2f}s]"
    )
    if args.verbose:
        for s in sorted(strat_counts):
            print(f"  strategy {s}: {strat_counts[s]}")

    if divergences or panics or false_accepts or false_rejects:
        for item in (divergences + panics + false_accepts + false_rejects)[:25]:
            print(f"FAIL: {item}", file=sys.stderr)
        return 1

    print(f"PASS: {len(cases)}/{len(cases)} 5-verifier differential fuzz parity (0 divergences, 0 panics, 0 false accepts)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
