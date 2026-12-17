"""Tests & Canonical Conformance Runner for Zero-`dlopen` Python `NSTO` v1 SDK.

Covers:
1. All 40 canonical vectors in `tests/nsto-conformance-v1/conformance_vectors.json` (`0` divergences).
2. Live zero-`dlopen` / zero-`ld.so` anonymous W^X `mmap(RW -> RX)` execution on Linux x86-64 via
   `ctypes.CFUNCTYPE(ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32)(base_addr + slot_idx * 8)`.
3. Live zero-rebuild atomic hot-swap (`v1 -> v2` with shifted `body_offset`, tighter caps/stack,
   and appended slot 2), proving fail-closed rejection BEFORE any `mmap` on cap escalation,
   stack widening, contract mismatch, entry shrink, indirect gadgets, and 1-bit body tamper.
4. 4 KiB page alignment, pairwise VA disjointness (including retiring slot on hot-swap),
   and canonical `table_blake3` golden digest parity across Python, Bun, Go, and Rust.
"""

from __future__ import annotations

import ctypes
import json
import os
import platform
import struct
import sys
import unittest
from pathlib import Path
from typing import Any, Dict, Optional

SDK_DIR = Path(__file__).resolve().parent
SUITE_ROOT = SDK_DIR.parent.parent / "tests" / "nsto-conformance-v1"
sys.path.insert(0, str(SDK_DIR))

import noble_nsto as nsto  # noqa: E402

VERIFIER_ID = "sdk-python"
EXPECTED_SCHEMA = "noble-nsto-conformance-vectors/v1"


def apply_mutation(base: bytes, mutation: Optional[Dict[str, Any]]) -> bytes:
    if mutation is None:
        return base
    kind = mutation["kind"]
    if kind == "truncate":
        return base[: mutation["len"]]
    data = bytearray(base)
    if kind == "append_hex":
        data.extend(bytes.fromhex(mutation["bytes_hex"]))
        return bytes(data)
    if kind == "overwrite_hex":
        patch = bytes.fromhex(mutation["bytes_hex"])
        off = mutation["offset"]
        data[off : off + len(patch)] = patch
        return bytes(data)
    if kind == "xor_byte":
        data[mutation["offset"]] ^= mutation["mask"]
        return bytes(data)
    raise AssertionError(f"unsupported mutation kind: {kind}")


class TestNstoConformanceAndLiveNoDlopen(unittest.TestCase):
    def test_canonical_conformance_v1_vectors(self) -> None:
        suite = json.loads((SUITE_ROOT / "conformance_vectors.json").read_text(encoding="utf-8"))
        self.assertEqual(suite["schema"], EXPECTED_SCHEMA)
        self.assertEqual(suite["known_divergences"], [])
        self.assertLess(suite["fixtures_total_bytes"], 16 * 1024)
        self.assertEqual(len(suite["vectors"]), 40)

        executed = 0
        for vec in suite["vectors"]:
            if VERIFIER_ID not in vec["applicable_verifiers"]:
                continue
            self.assertEqual(vec["verifier_divergences"], {}, msg=f"{vec['id']}: unexpected divergence")
            raw = (SUITE_ROOT / vec["nsto_file"]).read_bytes()
            mutated = apply_mutation(raw, vec["mutation"])
            op = vec["operation"]

            if vec["expected_accept"]:
                if op == "verify":
                    art = nsto.verify_nsto_pinned(
                        mutated,
                        expected_artifact_blake3=vec["expected_artifact_blake3"],
                        expected_code_blake3=vec["expected_code_blake3"],
                        expected_isa_wire_id=vec["expected_isa_wire_id"],
                    )
                elif op == "hotswap":
                    base_raw = (SUITE_ROOT / vec["base_nsto_file"]).read_bytes()
                    with nsto.ArtifactBaseTable(live_mmap=False) as tbl:
                        dep_idx = tbl.register_artifact(base_raw)
                        art = tbl.hot_swap_artifact(
                            dep_idx,
                            mutated,
                            expected_artifact_blake3=vec["expected_artifact_blake3"],
                            expected_code_blake3=vec["expected_code_blake3"],
                        )
                else:
                    self.fail(f"{vec['id']}: unknown operation {op}")

                self.assertEqual(art.trust_level, nsto.NSTO_HONEST_TRUST_LEVEL)
                self.assertFalse(art.lean_proof_replayed)
                self.assertFalse(art.admitted)
                self.assertFalse(art.independent_kernel_verified)
                self.assertEqual(art.unverified_text_bytes, 0)
                self.assertTrue(art.wx_clean)
                self.assertEqual(art.isa_wire_id, vec["expected_isa_wire_id"])
                self.assertEqual(art.entry_count, vec["expected_entry_count"])
                self.assertEqual(art.dep_count, vec["expected_dep_count"])
                self.assertEqual(art.artifact_blake3_hex, vec["expected_artifact_blake3"])
                self.assertEqual(art.code_blake3_hex, vec["expected_code_blake3"])
            else:
                with self.assertRaises(nsto.NstoError, msg=f"{vec['id']} must reject") as ctx:
                    if op == "verify":
                        nsto.verify_nsto_pinned(
                            mutated,
                            expected_artifact_blake3=vec["expected_artifact_blake3"],
                            expected_code_blake3=vec["expected_code_blake3"],
                            expected_isa_wire_id=vec["expected_isa_wire_id"],
                        )
                    elif op == "hotswap":
                        base_raw = (SUITE_ROOT / vec["base_nsto_file"]).read_bytes()
                        with nsto.ArtifactBaseTable(live_mmap=False) as tbl:
                            dep_idx = tbl.register_artifact(base_raw)
                            tbl.hot_swap_artifact(
                                dep_idx,
                                mutated,
                                expected_artifact_blake3=vec["expected_artifact_blake3"],
                                expected_code_blake3=vec["expected_code_blake3"],
                            )
                    else:
                        self.fail(f"{vec['id']}: unknown operation {op}")
                self.assertEqual(
                    ctx.exception.code,
                    vec["expected_error_code"],
                    msg=f"{vec['id']}: expected {vec['expected_error_code']}, got {ctx.exception}",
                )
            executed += 1

        self.assertEqual(executed, len(suite["vectors"]))
        self.assertEqual(executed, 40)

    @unittest.skipUnless(
        platform.system() == "Linux" and platform.machine().lower() in ("x86_64", "amd64"),
        "live x86_64 W^X mmap execution requires Linux x86_64",
    )
    def test_live_zero_dlopen_execution_and_atomic_hotswap(self) -> None:
        v1_bytes = (SUITE_ROOT / "fixtures" / "x86_64_v1.nsto").read_bytes()
        v2_bytes = (SUITE_ROOT / "fixtures" / "x86_64_v2_hotswap.nsto").read_bytes()
        v1_art = nsto.parse_and_verify_nsto(v1_bytes)
        v2_art = nsto.parse_and_verify_nsto(v2_bytes)

        # Prove body offsets actually shifted between v1 and v2!
        self.assertNotEqual(v1_art.entries[0].body_offset, v2_art.entries[0].body_offset)
        self.assertNotEqual(v1_art.entries[1].body_offset, v2_art.entries[1].body_offset)

        with nsto.ArtifactBaseTable(live_mmap=True) as tbl:
            # 1. Fail-closed 1-bit tamper BEFORE any mmap!
            tampered_v1 = bytearray(v1_bytes)
            tampered_v1[192] ^= 0x01
            with self.assertRaises(nsto.NstoError) as ctx:
                tbl.register_artifact(
                    bytes(tampered_v1),
                    expected_artifact_blake3=v1_art.artifact_blake3_hex,
                )
            self.assertEqual(ctx.exception.code, "E_NSTO_ARTIFACT_PIN_MISMATCH")
            self.assertEqual(tbl.mmap_alloc_count, 0)
            self.assertEqual(tbl.artifact_count, 0)

            # 2. Register v1 via anonymous RW -> RX mmap (ZERO dlopen, ZERO temp .so, ZERO ld.so).
            dep_idx = tbl.register_artifact(
                v1_bytes,
                expected_artifact_blake3=v1_art.artifact_blake3_hex,
                expected_code_blake3=v1_art.code_blake3_hex,
                expected_isa_wire_id=nsto.NSTO_ISA_X86_64_BASELINE,
            )
            self.assertEqual(dep_idx, 0)
            self.assertEqual(tbl.mmap_alloc_count, 1)
            base_v1 = tbl.get_base_addr(dep_idx)
            self.assertEqual(tbl.resolve_slot_offset(dep_idx, 0), 0)
            self.assertEqual(tbl.resolve_slot_offset(dep_idx, 1), 8)
            self.assertEqual(tbl.resolve_slot_address(dep_idx, 1), base_v1 + 8)

            # Direct ctypes.CFUNCTYPE call through base_addr + slot_idx * 8 trampoline!
            fn_add_v1 = ctypes.CFUNCTYPE(ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32)(
                base_v1 + 0 * 8
            )
            fn_xor_v1 = tbl.get_cfunc(
                dep_idx, 1, ctypes.c_uint32, (ctypes.c_uint32, ctypes.c_uint32)
            )
            for i in range(256):
                a = (i * 2654435761) & 0xFFFFFFFF
                b = ((i ^ 0x5A) * 40503) & 0xFFFFFFFF
                self.assertEqual(fn_add_v1(a, b), (a + b) & 0xFFFFFFFF)
                self.assertEqual(fn_xor_v1(a, b), ((a ^ b) + 1) & 0xFFFFFFFF)

            digest_before = tbl.table_blake3()

            # 3. Fail-closed hot-swap rejections BEFORE any mmap (active v1 remains untouched)!
            cap_escalated = bytearray(v2_bytes)
            cap_escalated[96:104] = struct.pack("<Q", 0x0F)
            with self.assertRaises(nsto.NstoError) as ctx:
                tbl.hot_swap_artifact(dep_idx, bytes(cap_escalated))
            self.assertEqual(ctx.exception.code, "E_NSTO_HOTSWAP_CAP_ESCALATION")
            self.assertEqual(tbl.mmap_alloc_count, 1)

            stack_widened = bytearray(v2_bytes)
            stack_widened[92:96] = struct.pack("<I", 68)
            with self.assertRaises(nsto.NstoError) as ctx:
                tbl.hot_swap_artifact(dep_idx, bytes(stack_widened))
            self.assertEqual(ctx.exception.code, "E_NSTO_HOTSWAP_STACK_WIDENED")
            self.assertEqual(tbl.mmap_alloc_count, 1)

            gadget_v2 = bytearray(v2_bytes)
            gadget_v2[240:242] = b"\xff\xe0"
            with self.assertRaises(nsto.NstoError) as ctx:
                tbl.hot_swap_artifact(dep_idx, bytes(gadget_v2))
            self.assertEqual(ctx.exception.code, "E_NSTO_INDIRECT_GADGET_FORBIDDEN")
            self.assertEqual(tbl.mmap_alloc_count, 1)

            # v1 still runs untouched after failed hot-swap attempts!
            self.assertEqual(tbl.get_base_addr(dep_idx), base_v1)
            self.assertEqual(fn_xor_v1(10, 3), (10 ^ 3) + 1)

            # 4. Atomic live zero-rebuild hot-swap v1 -> v2 (shifted body_offsets, tighter caps/stack)!
            swapped = tbl.hot_swap_artifact(
                dep_idx,
                v2_bytes,
                expected_artifact_blake3=v2_art.artifact_blake3_hex,
                expected_code_blake3=v2_art.code_blake3_hex,
            )
            self.assertEqual(swapped.entry_count, 3)
            self.assertEqual(tbl.mmap_alloc_count, 2)
            self.assertEqual(tbl.hotswap_count, 1)
            self.assertEqual(tbl.retired_slab_count, 1)
            self.assertNotEqual(tbl.table_blake3(), digest_before)

            # Previously bound v1 handle MUST remain valid (no immediate munmap UAF!) until drained.
            self.assertEqual(fn_xor_v1(10, 3), (10 ^ 3) + 1)
            self.assertEqual(tbl.retire_old_slabs(), 1)
            self.assertEqual(tbl.retired_slab_count, 0)

            base_v2 = tbl.get_base_addr(dep_idx)
            self.assertEqual(tbl.resolve_slot_offset(dep_idx, 0), 0)
            self.assertEqual(tbl.resolve_slot_offset(dep_idx, 1), 8)
            self.assertEqual(tbl.resolve_slot_offset(dep_idx, 2), 16)

            fn_add_v2 = ctypes.CFUNCTYPE(ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32)(
                base_v2 + 0 * 8
            )
            fn_xor_v2 = tbl.get_cfunc(
                dep_idx, 1, ctypes.c_uint32, (ctypes.c_uint32, ctypes.c_uint32)
            )
            fn_mul_v2 = tbl.get_cfunc(
                dep_idx, 2, ctypes.c_uint32, (ctypes.c_uint32, ctypes.c_uint32)
            )
            for i in range(256):
                a = (i * 2654435761) & 0xFFFFFFFF
                b = ((i ^ 0xA5) * 65521) & 0xFFFFFFFF
                self.assertEqual(fn_add_v2(a, b), (a + b) & 0xFFFFFFFF)
                self.assertEqual(fn_xor_v2(a, b), ((a ^ b) + 2) & 0xFFFFFFFF)
                self.assertEqual(fn_mul_v2(a, b), (a * b) & 0xFFFFFFFF)

            # 5. Reverse swap (v2 -> v1) rejected because entry_count shrinks 3 -> 2!
            with self.assertRaises(nsto.NstoError) as ctx:
                tbl.hot_swap_artifact(dep_idx, v1_bytes)
            self.assertEqual(ctx.exception.code, "E_NSTO_HOTSWAP_ENTRY_SHRINK")
            self.assertEqual(tbl.mmap_alloc_count, 2)

    def test_base_table_bounds_alignment_and_disjointness(self) -> None:
        v1_bytes = (SUITE_ROOT / "fixtures" / "x86_64_v1.nsto").read_bytes()
        v2_bytes = (SUITE_ROOT / "fixtures" / "x86_64_v2_hotswap.nsto").read_bytes()
        with nsto.ArtifactBaseTable(live_mmap=False) as tbl:
            # Non-4KiB-aligned base address rejected fail-closed.
            with self.assertRaises(nsto.NstoError) as ctx:
                tbl.register_artifact(v1_bytes, synthetic_base_addr=0x1000_0080)
            self.assertEqual(ctx.exception.code, "E_NSTO_UNALIGNED_BASE")
            self.assertEqual(tbl.artifact_count, 0)

            d0 = tbl.register_artifact(v1_bytes, synthetic_base_addr=0x2000_0000)
            self.assertEqual(d0, 0)
            self.assertEqual(tbl.get_generation(d0), 1)

            # Non-4KiB-aligned overlapping address rejected for alignment first.
            with self.assertRaises(nsto.NstoError) as ctx:
                tbl.register_artifact(v1_bytes, synthetic_base_addr=0x2000_0010)
            self.assertEqual(ctx.exception.code, "E_NSTO_UNALIGNED_BASE")

            # 4KiB-aligned overlapping VA range rejected fail-closed.
            with self.assertRaises(nsto.NstoError) as ctx:
                tbl.register_artifact(v1_bytes, synthetic_base_addr=0x2000_0000)
            self.assertEqual(ctx.exception.code, "E_NSTO_OVERLAPPING_BASE_RANGE")

            # Hot-swap to non-4KiB-aligned base rejected fail-closed.
            with self.assertRaises(nsto.NstoError) as ctx:
                tbl.hot_swap_artifact(d0, v2_bytes, synthetic_base_addr=0x2100_0080)
            self.assertEqual(ctx.exception.code, "E_NSTO_UNALIGNED_BASE")

            # Hot-swap aliasing the retiring slot's own VA range rejected fail-closed!
            with self.assertRaises(nsto.NstoError) as ctx:
                tbl.hot_swap_artifact(d0, v2_bytes, synthetic_base_addr=0x2000_0000)
            self.assertEqual(ctx.exception.code, "E_NSTO_OVERLAPPING_BASE_RANGE")
            self.assertEqual(tbl.get_generation(d0), 1)

            # OOB slot lookup rejected.
            with self.assertRaises(nsto.NstoError) as ctx:
                tbl.resolve_slot_offset(d0, 2)
            self.assertEqual(ctx.exception.code, "E_NSTO_BAD_SLOT_LOOKUP")

            # Fill up to NSTO_MAX_BASE_SLOTS (64) and reject 65th.
            for idx in range(1, nsto.NSTO_MAX_BASE_SLOTS):
                tbl.register_artifact(v1_bytes, synthetic_base_addr=0x2000_0000 + idx * 0x1000)
            with self.assertRaises(nsto.NstoError) as ctx:
                tbl.register_artifact(v1_bytes, synthetic_base_addr=0x3000_0000)
            self.assertEqual(ctx.exception.code, "E_NSTO_TABLE_FULL")

    def test_canonical_table_blake3_golden(self) -> None:
        """Golden `table_blake3` matching `noble-verify-core::ArtifactBaseTableCore::table_blake3`, Bun, and Go."""
        x86_v1 = (SUITE_ROOT / "fixtures" / "x86_64_v1.nsto").read_bytes()
        x86_v2 = (SUITE_ROOT / "fixtures" / "x86_64_v2_hotswap.nsto").read_bytes()
        a64_v1 = (SUITE_ROOT / "fixtures" / "aarch64_v1.nsto").read_bytes()

        expected_golden_v1 = "50350b720682e632f276ecee9b34d2e1593a0af6d07f85044a1d043484c0e947"
        expected_golden_v2 = "8b457ec4334a3f6139ddc970c9968d1d5fe25f12817386b24d4e815f5540c720"

        with nsto.ArtifactBaseTable(live_mmap=False) as tbl:
            d0 = tbl.register_artifact(x86_v1, synthetic_base_addr=0x1000_0000)
            d1 = tbl.register_artifact(a64_v1, synthetic_base_addr=0x1100_0000)
            self.assertEqual((d0, d1), (0, 1))
            self.assertEqual(tbl.get_generation(0), 1)
            self.assertEqual(tbl.get_generation(1), 1)
            self.assertEqual(tbl.table_blake3().hex(), expected_golden_v1)

            tbl.hot_swap_artifact(0, x86_v2, synthetic_base_addr=0x1200_0000)
            self.assertEqual(tbl.get_generation(0), 2)
            self.assertEqual(tbl.get_generation(1), 1)
            self.assertEqual(tbl.table_blake3().hex(), expected_golden_v2)

    def test_verified_abi_bridge_parity_all_40_vectors_and_golden_table(self) -> None:
        lib_path = os.environ.get("NOBLE_VERIFY_ABI_LIB")
        if not lib_path or not Path(lib_path).is_file():
            self.skipTest("NOBLE_VERIFY_ABI_LIB not set")
        doc = json.loads((SUITE_ROOT / "conformance_vectors.json").read_text(encoding="utf-8"))
        vectors = doc["vectors"]
        self.assertEqual(len(vectors), 40)
        for vec in vectors:
            vec_id = vec["id"]
            base_bytes = (SUITE_ROOT / vec["nsto_file"]).read_bytes()
            nsto_bytes = apply_mutation(base_bytes, vec["mutation"])
            op = vec["operation"]
            if vec["expected_accept"]:
                if op == "verify":
                    res = nsto.verify_nsto_via_verified_abi(
                        nsto_bytes,
                        expected_artifact_blake3=vec["expected_artifact_blake3"],
                        expected_code_blake3=vec["expected_code_blake3"],
                        expected_isa_wire_id=vec["expected_isa_wire_id"],
                        lib_path=lib_path,
                    )
                else:
                    old_bytes = (SUITE_ROOT / vec["base_nsto_file"]).read_bytes()
                    res = nsto.verify_hotswap_subsumption_via_verified_abi(
                        old_bytes, nsto_bytes, lib_path=lib_path
                    )
                self.assertEqual(res.artifact_blake3.hex(), vec["expected_artifact_blake3"], vec_id)
                self.assertEqual(res.code_blake3.hex(), vec["expected_code_blake3"], vec_id)
                self.assertEqual(res.entry_count, vec["expected_entry_count"], vec_id)
            else:
                with self.assertRaises(nsto.NstoError, msg=f"{vec_id} ABI must reject") as ctx:
                    if op == "verify":
                        nsto.verify_nsto_via_verified_abi(
                            nsto_bytes,
                            expected_artifact_blake3=vec["expected_artifact_blake3"],
                            expected_code_blake3=vec["expected_code_blake3"],
                            expected_isa_wire_id=vec["expected_isa_wire_id"],
                            lib_path=lib_path,
                        )
                    else:
                        old_bytes = (SUITE_ROOT / vec["base_nsto_file"]).read_bytes()
                        nsto.verify_hotswap_subsumption_via_verified_abi(
                            old_bytes, nsto_bytes, lib_path=lib_path
                        )
                self.assertEqual(ctx.exception.code, vec["expected_error_code"], vec_id)

        x86_v1 = (SUITE_ROOT / "fixtures" / "x86_64_v1.nsto").read_bytes()
        x86_v2 = (SUITE_ROOT / "fixtures" / "x86_64_v2_hotswap.nsto").read_bytes()
        a64_v1 = (SUITE_ROOT / "fixtures" / "aarch64_v1.nsto").read_bytes()
        with nsto.ArtifactBaseTable(live_mmap=False) as tbl:
            tbl.register_artifact(x86_v1, synthetic_base_addr=0x1000_0000)
            tbl.register_artifact(a64_v1, synthetic_base_addr=0x1100_0000)
            self.assertEqual(
                nsto.compute_base_table_blake3_via_verified_abi(tbl, lib_path=lib_path),
                tbl.table_blake3(),
            )
            tbl.hot_swap_artifact(0, x86_v2, synthetic_base_addr=0x1200_0000)
            self.assertEqual(
                nsto.compute_base_table_blake3_via_verified_abi(tbl, lib_path=lib_path),
                tbl.table_blake3(),
            )


if __name__ == "__main__":
    unittest.main(verbosity=2)
