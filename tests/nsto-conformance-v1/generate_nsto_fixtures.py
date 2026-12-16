#!/usr/bin/env python3
"""Deterministic generator for the Canonical Cross-Language `NSTO` v1 Conformance Suite.

Generates compact binary fixtures under `tests/nsto-conformance-v1/fixtures/` (< 2 KB total)
and `tests/nsto-conformance-v1/conformance_vectors.json` covering 40 positive and fail-closed
adversarial vectors verified identically by `sdk-python`, `sdk-bun`, and `sdk-go`.

Zero external dependencies (Python stdlib + `examples/sdk-python/noble_nsto.py`).
"""

from __future__ import annotations

import json
import struct
import sys
from pathlib import Path
from typing import Any, Dict, List

SUITE_ROOT = Path(__file__).resolve().parent
REPO_ROOT = SUITE_ROOT.parent.parent
sys.path.insert(0, str(REPO_ROOT / "examples" / "sdk-python"))

from noble_npkg import blake3_256  # noqa: E402
from noble_nsto import (  # noqa: E402
    NSTO_A64_BRK0_BYTES,
    NSTO_A64_NOP_BYTES,
    NSTO_ISA_AARCH64_NEON,
    NSTO_ISA_X86_64_BASELINE,
    NstoDep,
    NstoEntrySpec,
    build_nsto_bytes,
    check_nsto_hotswap_subsumption,
    parse_and_verify_nsto,
)

# Real executable System V AMD64 machine code (u32(u32, u32) -> u32):
#   add_u32_v1: mov eax, edi; add eax, esi; ret
X86_ADD_U32_V1 = bytes.fromhex("89f801f0c3")
#   add_u32_v2: lea eax, [rdi + rsi]; ret  (distinct encoding, same contract)
X86_ADD_U32_V2 = bytes.fromhex("8d0437c3")
#   xor_tag_v1: mov eax, edi; xor eax, esi; add eax, 1; ret  -> (a ^ b) + 1
X86_XOR_TAG_V1 = bytes.fromhex("89f831f083c001c3")
#   xor_tag_v2: mov eax, edi; xor eax, esi; add eax, 2; ret  -> (a ^ b) + 2
X86_XOR_TAG_V2 = bytes.fromhex("89f831f083c002c3")
#   mul_u32:    mov eax, edi; imul eax, esi; ret
X86_MUL_U32 = bytes.fromhex("89f80fafc6c3")

# Real AAPCS64 AArch64 machine code (u32(u32, u32) -> u32):
#   add w0, w0, w1; ret
A64_ADD_U32 = bytes.fromhex("0000010bc0035fd6")
#   eor w0, w0, w1; ret
A64_XOR_U32 = bytes.fromhex("0000014ac0035fd6")


def _tag_hash(label: str) -> bytes:
    return blake3_256(f"noble-nsto-conformance-v1/{label}".encode("utf-8"))


def main() -> None:
    fixtures_dir = SUITE_ROOT / "fixtures"
    fixtures_dir.mkdir(parents=True, exist_ok=True)

    c_add = _tag_hash("contract/add_u32")
    c_xor_tag = _tag_hash("contract/xor_tag_u32")
    c_mul = _tag_hash("contract/mul_u32")
    c_a64_add = _tag_hash("contract/a64_add_u32")
    c_a64_xor = _tag_hash("contract/a64_xor_u32")

    # Fixture 1: x86_64_v1.nsto
    #   code_offset = 48 + 0*64 + 2*64 = 176
    #   trampolines: [0..16] (slot 0 -> 16, slot 1 -> 24)
    #   body 0 (add_u32_v1, 5B): [16..21], gap [21..24] = 3x 0xCC
    #   body 1 (xor_tag_v1, 8B): [24..32], tail = 0B
    x86_v1 = build_nsto_bytes(
        NSTO_ISA_X86_64_BASELINE,
        [
            NstoEntrySpec(
                contract_id=c_add,
                body=X86_ADD_U32_V1,
                stack_bound_bytes=64,
                cap_mask=0x07,
                pre_gap=b"",
            ),
            NstoEntrySpec(
                contract_id=c_xor_tag,
                body=X86_XOR_TAG_V1,
                stack_bound_bytes=128,
                cap_mask=0x0F,
                pre_gap=b"\xcc\xcc\xcc",
            ),
        ],
        deps=[],
        tail_pad=b"",
    )
    art_x86_v1 = parse_and_verify_nsto(x86_v1)

    # Fixture 2: x86_64_v2_hotswap.nsto (monotone subsumption v2 <= v1!)
    #   entry_count = 3 (>= 2), shifted body_offsets (16->32, 24->48), tighter caps & stack!
    #   code_offset = 48 + 0*64 + 3*64 = 240
    #   trampolines: [0..24]
    #   gap [24..32] = 8x 0xCC; body 0 (add_u32_v2, 4B) at [32..36]
    #   gap [36..48] = 12x 0x90; body 1 (xor_tag_v2, 8B) at [48..56]
    #   gap [56..64] = 8x 0xCC; body 2 (mul_u32, 6B) at [64..70]
    #   tail [70..72] = 2x 0xCC
    x86_v2 = build_nsto_bytes(
        NSTO_ISA_X86_64_BASELINE,
        [
            NstoEntrySpec(
                contract_id=c_add,
                body=X86_ADD_U32_V2,
                stack_bound_bytes=32,
                cap_mask=0x03,
                pre_gap=b"\xcc" * 8,
            ),
            NstoEntrySpec(
                contract_id=c_xor_tag,
                body=X86_XOR_TAG_V2,
                stack_bound_bytes=64,
                cap_mask=0x05,
                pre_gap=b"\x90" * 12,
            ),
            NstoEntrySpec(
                contract_id=c_mul,
                body=X86_MUL_U32,
                stack_bound_bytes=16,
                cap_mask=0x01,
                pre_gap=b"\xcc" * 8,
            ),
        ],
        deps=[],
        tail_pad=b"\xcc\xcc",
    )
    art_x86_v2 = parse_and_verify_nsto(x86_v2)
    check_nsto_hotswap_subsumption(art_x86_v1, art_x86_v2)

    # Fixture 3: aarch64_v1.nsto
    #   code_offset = 48 + 0*64 + 2*64 = 176
    #   trampolines: [0..16] (slot 0 -> 16, slot 1 -> 28)
    #   body 0 (A64_ADD_U32, 8B): [16..24], gap [24..28] = NOP (4B)
    #   body 1 (A64_XOR_U32, 8B): [28..36], tail [36..40] = BRK #0 (4B)
    a64_v1 = build_nsto_bytes(
        NSTO_ISA_AARCH64_NEON,
        [
            NstoEntrySpec(
                contract_id=c_a64_add,
                body=A64_ADD_U32,
                stack_bound_bytes=32,
                cap_mask=0x03,
                pre_gap=b"",
            ),
            NstoEntrySpec(
                contract_id=c_a64_xor,
                body=A64_XOR_U32,
                stack_bound_bytes=64,
                cap_mask=0x07,
                pre_gap=NSTO_A64_NOP_BYTES,
            ),
        ],
        deps=[],
        tail_pad=NSTO_A64_BRK0_BYTES,
    )
    art_a64_v1 = parse_and_verify_nsto(a64_v1)

    # Fixture 4: x86_64_multi_dep.nsto (dep_count = 2, entry_count = 2)
    #   code_offset = 48 + 2*64 + 2*64 = 304
    x86_multi_dep = build_nsto_bytes(
        NSTO_ISA_X86_64_BASELINE,
        [
            NstoEntrySpec(
                contract_id=c_add,
                body=X86_ADD_U32_V1,
                stack_bound_bytes=48,
                cap_mask=0x01,
                pre_gap=b"",
            ),
            NstoEntrySpec(
                contract_id=c_mul,
                body=X86_MUL_U32,
                stack_bound_bytes=48,
                cap_mask=0x03,
                pre_gap=b"\x90\x90\x90",
            ),
        ],
        deps=[
            NstoDep(
                dep_artifact_blake3=art_x86_v1.artifact_blake3,
                dep_abi_id=_tag_hash("abi/dep0_x86_v1"),
            ),
            NstoDep(
                dep_artifact_blake3=_tag_hash("dep1/synthetic_artifact"),
                dep_abi_id=_tag_hash("abi/dep1_helper"),
            ),
        ],
        tail_pad=b"\xcc\xcc",
    )
    art_x86_multi_dep = parse_and_verify_nsto(x86_multi_dep)

    # Boundary negative fixtures (compact, < 1 KB combined):
    # Fixture 5: neg_dirty_header_pad.nsto (224 B)
    #   table_end = 176, code_offset = 192, non-zero 0xFF byte in [176..192), valid rx_code [192..224]
    neg_dirty_header_pad_buf = bytearray(x86_v1[:176])
    neg_dirty_header_pad_buf[32:40] = struct.pack("<Q", 192)
    neg_dirty_header_pad_buf.extend(b"\xff" + b"\x00" * 15)
    neg_dirty_header_pad_buf.extend(x86_v1[176:])
    neg_dirty_header_pad = bytes(neg_dirty_header_pad_buf)

    # Fixture 6: neg_gap_16_nops.nsto (221 B)
    #   Valid x86_64 header & trampolines, 16-byte 0x90 NOP inter-body gap (> max 15 B)
    neg_gap_16_nops = build_nsto_bytes(
        NSTO_ISA_X86_64_BASELINE,
        [
            NstoEntrySpec(
                contract_id=c_add,
                body=X86_ADD_U32_V1,
                stack_bound_bytes=64,
                cap_mask=0x07,
                pre_gap=b"",
            ),
            NstoEntrySpec(
                contract_id=c_xor_tag,
                body=X86_XOR_TAG_V1,
                stack_bound_bytes=128,
                cap_mask=0x0F,
                pre_gap=b"\x90" * 16,
            ),
        ],
        deps=[],
        tail_pad=b"",
    )

    # Fixture 7: neg_a64_unaligned_body_len.nsto (133 B) — exact P1-2 repro:
    #   aarch64-neon, 1 entry, body_offset = 16, body_len = 5, code_len = 21 (0 tail gap)
    neg_a64_unaligned_body_len = build_nsto_bytes(
        NSTO_ISA_AARCH64_NEON,
        [
            NstoEntrySpec(
                contract_id=c_a64_add,
                body=A64_ADD_U32[:5],
                stack_bound_bytes=32,
                cap_mask=0x03,
                pre_gap=NSTO_A64_NOP_BYTES * 2,
            ),
        ],
        deps=[],
        tail_pad=b"",
    )

    # Fixture 8: neg_a64_unaligned_code_len.nsto (134 B):
    #   aarch64-neon, 1 entry, body_offset = 16, body_len = 4, code_len = 22 (2-byte tail)
    neg_a64_unaligned_code_len = build_nsto_bytes(
        NSTO_ISA_AARCH64_NEON,
        [
            NstoEntrySpec(
                contract_id=c_a64_add,
                body=A64_ADD_U32[4:8],
                stack_bound_bytes=32,
                cap_mask=0x03,
                pre_gap=NSTO_A64_NOP_BYTES * 2,
            ),
        ],
        deps=[],
        tail_pad=b"\x1f\x20",
    )

    wrong_x86_v1_code_b3 = bytearray(art_x86_v1.code_blake3)
    wrong_x86_v1_code_b3[0] ^= 0x01
    wrong_x86_v1_code_b3_hex = bytes(wrong_x86_v1_code_b3).hex()

    fixture_map = {
        "x86_64_v1.nsto": x86_v1,
        "x86_64_v2_hotswap.nsto": x86_v2,
        "aarch64_v1.nsto": a64_v1,
        "x86_64_multi_dep.nsto": x86_multi_dep,
        "neg_dirty_header_pad.nsto": neg_dirty_header_pad,
        "neg_gap_16_nops.nsto": neg_gap_16_nops,
        "neg_a64_unaligned_body_len.nsto": neg_a64_unaligned_body_len,
        "neg_a64_unaligned_code_len.nsto": neg_a64_unaligned_code_len,
    }
    total_fixture_bytes = 0
    for fname, blob in fixture_map.items():
        (fixtures_dir / fname).write_bytes(blob)
        total_fixture_bytes += len(blob)

    assert total_fixture_bytes < 16 * 1024, f"fixtures {total_fixture_bytes} B >= 16 KB"

    # Key offsets in x86_64_v1.nsto (dep_count=0, entry_count=2, code_offset=176):
    #   header:       [0..48]
    #   entry 0:      [48..112]  (contract_id [48..80], slot_index [80..84], body_offset [84..88],
    #                             body_len [88..92], stack_bound [92..96], cap_mask [96..104], reserved [104..112])
    #   entry 1:      [112..176] (contract_id [112..144], slot_index [144..148], body_offset [148..152],
    #                             body_len [152..156], stack_bound [156..160], cap_mask [160..168], reserved [168..176])
    #   rx_code:      [176..208]
    #     tramp 0:    [176..184] (E9 0B 00 00 00 CC CC CC)
    #     tramp 1:    [184..192]
    #     body 0:     [192..197]
    #     gap 0->1:   [197..200] (CC CC CC)
    #     body 1:     [200..208]
    #
    # Key offsets in x86_64_v2_hotswap.nsto (dep_count=0, entry_count=3, code_offset=240):
    #   entry 0:      [48..112]  (contract_id [48..80], stack_bound [92..96]=32, cap_mask [96..104]=0x03)
    #   rx_code:      [240..312]
    #
    # Key offsets in aarch64_v1.nsto (dep_count=0, entry_count=2, code_offset=176):
    #   rx_code:      [176..216]
    #     tramp 0:    [176..184] (04 00 00 14 00 00 20 D4)
    #     body 0:     [192..200]
    #     gap 0->1:   [200..204] (1F 20 03 D5 = NOP)
    #     body 1:     [204..212]
    #     tail:       [212..216] (00 00 20 D4 = BRK #0)

    all_verifiers = ["sdk-python", "sdk-bun", "sdk-go"]

    vectors: List[Dict[str, Any]] = [
        # ---- Positive vectors (4) ----
        {
            "id": "pos_01_x86_64_v1_valid",
            "category": "positive",
            "operation": "verify",
            "description": "Valid x86_64-baseline NSTO v1 artifact (2 entries, 0 deps, 3B 0xCC gap) with exact artifact & code BLAKE3 pins",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": None,
            "expected_artifact_blake3": art_x86_v1.artifact_blake3_hex,
            "expected_code_blake3": art_x86_v1.code_blake3_hex,
            "expected_isa_wire_id": NSTO_ISA_X86_64_BASELINE,
            "expected_entry_count": 2,
            "expected_dep_count": 0,
            "expected_accept": True,
            "expected_error_code": None,
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "pos_02_aarch64_v1_valid",
            "category": "positive",
            "operation": "verify",
            "description": "Valid aarch64-neon NSTO v1 artifact (2 entries, B imm26 + BRK #0 trampolines, NOP gap + BRK tail) with exact BLAKE3 pins",
            "nsto_file": "fixtures/aarch64_v1.nsto",
            "base_nsto_file": None,
            "mutation": None,
            "expected_artifact_blake3": art_a64_v1.artifact_blake3_hex,
            "expected_code_blake3": art_a64_v1.code_blake3_hex,
            "expected_isa_wire_id": NSTO_ISA_AARCH64_NEON,
            "expected_entry_count": 2,
            "expected_dep_count": 0,
            "expected_accept": True,
            "expected_error_code": None,
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "pos_03_x86_64_multi_dep_valid",
            "category": "positive",
            "operation": "verify",
            "description": "Valid x86_64-baseline NSTO v1 artifact with 2 O(artifacts) dependencies and 2 exported slots",
            "nsto_file": "fixtures/x86_64_multi_dep.nsto",
            "base_nsto_file": None,
            "mutation": None,
            "expected_artifact_blake3": art_x86_multi_dep.artifact_blake3_hex,
            "expected_code_blake3": art_x86_multi_dep.code_blake3_hex,
            "expected_isa_wire_id": NSTO_ISA_X86_64_BASELINE,
            "expected_entry_count": 2,
            "expected_dep_count": 2,
            "expected_accept": True,
            "expected_error_code": None,
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "pos_04_x86_64_hotswap_subsumption_valid",
            "category": "positive",
            "operation": "hotswap",
            "description": "Valid zero-rebuild monotone hot-swap v1 -> v2 (entries 2->3, shifted body_offset 16->32 & 24->48, tighter cap_mask & stack_bound)",
            "nsto_file": "fixtures/x86_64_v2_hotswap.nsto",
            "base_nsto_file": "fixtures/x86_64_v1.nsto",
            "mutation": None,
            "expected_artifact_blake3": art_x86_v2.artifact_blake3_hex,
            "expected_code_blake3": art_x86_v2.code_blake3_hex,
            "expected_isa_wire_id": NSTO_ISA_X86_64_BASELINE,
            "expected_entry_count": 3,
            "expected_dep_count": 0,
            "expected_accept": True,
            "expected_error_code": None,
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        # ---- Negative vectors (26 fail-closed adversarial controls) ----
        {
            "id": "neg_01_truncated_header",
            "category": "negative",
            "operation": "verify",
            "description": "Truncated 32-byte header rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "truncate", "len": 32},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_TRUNCATED",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_02_bad_magic",
            "category": "negative",
            "operation": "verify",
            "description": "Corrupted magic byte [0] rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "xor_byte", "offset": 0, "mask": 0x01},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_BAD_MAGIC",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_03_bad_version",
            "category": "negative",
            "operation": "verify",
            "description": "Unsupported NSTO version=2 rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "overwrite_hex", "offset": 8, "bytes_hex": struct.pack("<I", 2).hex()},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_BAD_VERSION",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_04_nonzero_flags",
            "category": "negative",
            "operation": "verify",
            "description": "Non-zero header flags=1 rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "overwrite_hex", "offset": 12, "bytes_hex": struct.pack("<I", 1).hex()},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_BAD_FLAGS",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_05_unsupported_isa",
            "category": "negative",
            "operation": "verify",
            "description": "Unsupported isa_wire_id=5 (wasm32) rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "overwrite_hex", "offset": 16, "bytes_hex": struct.pack("<I", 5).hex()},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_UNSUPPORTED_ISA",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_06_zero_entry_count",
            "category": "negative",
            "operation": "verify",
            "description": "Zero entry_count rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "overwrite_hex", "offset": 20, "bytes_hex": struct.pack("<I", 0).hex()},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_BAD_ENTRY_COUNT",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_07_dep_count_exceeds_max",
            "category": "negative",
            "operation": "verify",
            "description": "dep_count=65 (> max 64) rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "overwrite_hex", "offset": 24, "bytes_hex": struct.pack("<I", 65).hex()},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_BAD_DEP_COUNT",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_08_bad_trampoline_stride",
            "category": "negative",
            "operation": "verify",
            "description": "trampoline_stride=16 (!= 8) rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "overwrite_hex", "offset": 28, "bytes_hex": struct.pack("<I", 16).hex()},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_BAD_TRAMPOLINE_STRIDE",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_09_bad_code_offset",
            "category": "negative",
            "operation": "verify",
            "description": "Misaligned/shifted code_offset (192 != expected 176) rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "overwrite_hex", "offset": 32, "bytes_hex": struct.pack("<Q", 192).hex()},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_BAD_CODE_OFFSET",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_10_trailing_bytes",
            "category": "negative",
            "operation": "verify",
            "description": "Appended trailing byte after code_offset + code_len rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "append_hex", "bytes_hex": "00"},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_TRAILING_BYTES",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_11_duplicate_contract_id",
            "category": "negative",
            "operation": "verify",
            "description": "Duplicate contract_id across entry 0 and entry 1 rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "overwrite_hex", "offset": 112, "bytes_hex": c_add.hex()},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_DUPLICATE_CONTRACT_ID",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_12_bad_slot_index",
            "category": "negative",
            "operation": "verify",
            "description": "Entry 1 slot_index=2 (!= 1) rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "overwrite_hex", "offset": 144, "bytes_hex": struct.pack("<I", 2).hex()},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_BAD_SLOT_INDEX",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_13_nonzero_entry_reserved",
            "category": "negative",
            "operation": "verify",
            "description": "Non-zero entry 0 reserved u64 field rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "overwrite_hex", "offset": 104, "bytes_hex": struct.pack("<Q", 1).hex()},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_BAD_RESERVED",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_14_body_overlap_unsorted",
            "category": "negative",
            "operation": "verify",
            "description": "Entry 1 body_offset=18 overlapping entry 0 [16..21) rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "overwrite_hex", "offset": 148, "bytes_hex": struct.pack("<I", 18).hex()},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_BODY_OVERLAP_OR_UNSORTED",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_15_body_oob",
            "category": "negative",
            "operation": "verify",
            "description": "Entry 1 body_len=16 extending past code_len=32 rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "overwrite_hex", "offset": 152, "bytes_hex": struct.pack("<I", 16).hex()},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_BODY_OOB",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_16_x86_indirect_0xff_gadget_in_trampoline",
            "category": "negative",
            "operation": "verify",
            "description": "Indirect 0xFF (jmp rax) gadget injected in x86_64 trampoline slot 0 rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "overwrite_hex", "offset": 176, "bytes_hex": "ffe0cccccccccccc"},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_INDIRECT_GADGET_FORBIDDEN",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_17_x86_forged_trampoline_target",
            "category": "negative",
            "operation": "verify",
            "description": "Forged x86_64 trampoline slot 0 rel32 shifted by +1 byte rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "overwrite_hex", "offset": 177, "bytes_hex": struct.pack("<i", 12).hex()},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_BAD_TRAMPOLINE_TARGET",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_18_x86_dirty_trampoline_pad",
            "category": "negative",
            "operation": "verify",
            "description": "x86_64 trampoline slot 0 trailing pad byte replaced with 0x90 (!= 0xCC) rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "overwrite_hex", "offset": 183, "bytes_hex": "90"},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_BAD_TRAMPOLINE_PAD",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_19_x86_unverified_gap_bytes",
            "category": "negative",
            "operation": "verify",
            "description": "Unverified 0xC3 (ret gadget) injected in x86_64 inter-body gap rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "overwrite_hex", "offset": 197, "bytes_hex": "c3"},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_UNVERIFIED_GAP_BYTES",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_20_a64_indirect_br_gadget_in_trampoline",
            "category": "negative",
            "operation": "verify",
            "description": "Indirect BR x0 gadget injected in AArch64 trampoline slot 0 rejected fail-closed",
            "nsto_file": "fixtures/aarch64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "overwrite_hex", "offset": 176, "bytes_hex": "00001fd6000020d4"},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_INDIRECT_GADGET_FORBIDDEN",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_21_a64_unverified_gap_bytes",
            "category": "negative",
            "operation": "verify",
            "description": "Unverified RET instruction injected in AArch64 inter-body gap rejected fail-closed",
            "nsto_file": "fixtures/aarch64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "overwrite_hex", "offset": 200, "bytes_hex": "c0035fd6"},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_UNVERIFIED_GAP_BYTES",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_22_one_bit_body_tamper_pin_mismatch",
            "category": "negative",
            "operation": "verify",
            "description": "1-bit tamper in verified x86_64 function body rejected by pinned artifact_blake3 BEFORE any mmap",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "xor_byte", "offset": 192, "mask": 0x01},
            "expected_artifact_blake3": art_x86_v1.artifact_blake3_hex,
            "expected_code_blake3": None,
            "expected_isa_wire_id": NSTO_ISA_X86_64_BASELINE,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_ARTIFACT_PIN_MISMATCH",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_23_hotswap_cap_escalation",
            "category": "negative",
            "operation": "hotswap",
            "description": "Hot-swap v1 -> v2 with escalated cap_mask (0x0F vs old 0x07) rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v2_hotswap.nsto",
            "base_nsto_file": "fixtures/x86_64_v1.nsto",
            "mutation": {"kind": "overwrite_hex", "offset": 96, "bytes_hex": struct.pack("<Q", 0x0F).hex()},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_HOTSWAP_CAP_ESCALATION",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_24_hotswap_stack_widened",
            "category": "negative",
            "operation": "hotswap",
            "description": "Hot-swap v1 -> v2 with widened stack_bound_bytes (68 > old 64) rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v2_hotswap.nsto",
            "base_nsto_file": "fixtures/x86_64_v1.nsto",
            "mutation": {"kind": "overwrite_hex", "offset": 92, "bytes_hex": struct.pack("<I", 68).hex()},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_HOTSWAP_STACK_WIDENED",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_25_hotswap_contract_mismatch",
            "category": "negative",
            "operation": "hotswap",
            "description": "Hot-swap v1 -> v2 with mutated slot 0 contract_id rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v2_hotswap.nsto",
            "base_nsto_file": "fixtures/x86_64_v1.nsto",
            "mutation": {"kind": "xor_byte", "offset": 48, "mask": 0x80},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_HOTSWAP_CONTRACT_MISMATCH",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_26_hotswap_isa_mismatch",
            "category": "negative",
            "operation": "hotswap",
            "description": "Hot-swap x86_64-baseline -> aarch64-neon rejected fail-closed",
            "nsto_file": "fixtures/aarch64_v1.nsto",
            "base_nsto_file": "fixtures/x86_64_v1.nsto",
            "mutation": None,
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_HOTSWAP_ISA_MISMATCH",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        # ---- Boundary negative vectors (10 additional fail-closed controls: 40 total) ----
        {
            "id": "neg_31_dirty_header_to_code_padding",
            "category": "negative",
            "operation": "verify",
            "description": "Non-zero 0xFF byte inside [table_end=176, code_offset=192) header-to-code padding rejected fail-closed",
            "nsto_file": "fixtures/neg_dirty_header_pad.nsto",
            "base_nsto_file": None,
            "mutation": None,
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_DIRTY_HEADER_GAP",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_32_code_gap_exceeds_15_bytes",
            "category": "negative",
            "operation": "verify",
            "description": "16-byte 0x90 NOP inter-body gap (> max 15 B) rejected fail-closed",
            "nsto_file": "fixtures/neg_gap_16_nops.nsto",
            "base_nsto_file": None,
            "mutation": None,
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_GAP_TOO_LARGE",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_33_body_offset_inside_trampoline_table",
            "category": "negative",
            "operation": "verify",
            "description": "Entry 0 body_offset=8 inside trampoline table (< tramp_end=16) rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "overwrite_hex", "offset": 84, "bytes_hex": struct.pack("<I", 8).hex()},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_BODY_IN_TRAMPOLINES",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_34_body_len_zero",
            "category": "negative",
            "operation": "verify",
            "description": "Entry 0 body_len=0 rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "overwrite_hex", "offset": 88, "bytes_hex": struct.pack("<I", 0).hex()},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_EMPTY_BODY",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_35_aarch64_unaligned_body_offset",
            "category": "negative",
            "operation": "verify",
            "description": "AArch64 entry 0 body_offset=18 (not 4-byte aligned) rejected fail-closed",
            "nsto_file": "fixtures/aarch64_v1.nsto",
            "base_nsto_file": None,
            "mutation": {"kind": "overwrite_hex", "offset": 84, "bytes_hex": struct.pack("<I", 18).hex()},
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_A64_UNALIGNED",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_36_aarch64_unaligned_body_len",
            "category": "negative",
            "operation": "verify",
            "description": "AArch64 body_offset=16, body_len=5, code_len=21 (exact P1-2 truncated ARM64 body repro) rejected fail-closed",
            "nsto_file": "fixtures/neg_a64_unaligned_body_len.nsto",
            "base_nsto_file": None,
            "mutation": None,
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_A64_UNALIGNED",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_37_aarch64_unaligned_code_len",
            "category": "negative",
            "operation": "verify",
            "description": "AArch64 body_offset=16, body_len=4, code_len=22 (unaligned code_len) rejected fail-closed",
            "nsto_file": "fixtures/neg_a64_unaligned_code_len.nsto",
            "base_nsto_file": None,
            "mutation": None,
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_A64_UNALIGNED",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_38_hotswap_entry_count_shrink",
            "category": "negative",
            "operation": "hotswap",
            "description": "Hot-swap v2 (3 entries) -> v1 (2 entries) rejected fail-closed on entry_count shrink",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": "fixtures/x86_64_v2_hotswap.nsto",
            "mutation": None,
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": None,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_HOTSWAP_ENTRY_SHRINK",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_39_expected_code_blake3_pin_mismatch",
            "category": "negative",
            "operation": "verify",
            "description": "1-bit mismatch in expected_code_blake3 pin rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": None,
            "expected_artifact_blake3": None,
            "expected_code_blake3": wrong_x86_v1_code_b3_hex,
            "expected_isa_wire_id": NSTO_ISA_X86_64_BASELINE,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_CODE_PIN_MISMATCH",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
        {
            "id": "neg_40_expected_isa_wire_id_pin_mismatch",
            "category": "negative",
            "operation": "verify",
            "description": "x86_64-baseline artifact pinned to expected_isa_wire_id=4 (aarch64-neon) rejected fail-closed",
            "nsto_file": "fixtures/x86_64_v1.nsto",
            "base_nsto_file": None,
            "mutation": None,
            "expected_artifact_blake3": None,
            "expected_code_blake3": None,
            "expected_isa_wire_id": NSTO_ISA_AARCH64_NEON,
            "expected_entry_count": None,
            "expected_dep_count": None,
            "expected_accept": False,
            "expected_error_code": "E_NSTO_ISA_MISMATCH",
            "applicable_verifiers": all_verifiers,
            "verifier_divergences": {},
        },
    ]

    suite = {
        "schema": "noble-nsto-conformance-vectors/v1",
        "scope_card_boundary": (
            "Per docs/SCOPE_CARD.md and Wave 54: NSTO v1 store-linked verification yields "
            "trust_level=authenticated_store_linked_code (lean_proof_replayed=false). It enforces "
            "48-byte NSTO header invariants, O(artifacts) dependency/entry tables, fixed-stride "
            "8-byte W^X trampolines (zero indirect 0xFF/BR/BLR gadgets), strictly ascending disjoint "
            "function bodies, zero unverified gap/tail bytes (<= 15 B), BLAKE3-256 content pins, "
            "and monotone hot-swap contract subsumption (c_new <= c_old) BEFORE any mmap."
        ),
        "verifiers": all_verifiers,
        "fixtures_total_bytes": total_fixture_bytes,
        "known_divergences": [],
        "vectors": vectors,
    }

    out_path = SUITE_ROOT / "conformance_vectors.json"
    out_path.write_text(json.dumps(suite, indent=2) + "\n", encoding="utf-8")
    print(
        f"Generated {len(fixture_map)} fixtures ({total_fixture_bytes} B < 16384 B) and "
        f"{len(vectors)} conformance vectors ({sum(1 for v in vectors if v['expected_accept'])} pos, "
        f"{sum(1 for v in vectors if not v['expected_accept'])} neg)."
    )


if __name__ == "__main__":
    main()
