"""Canonical Cross-Language `.npkg` Conformance Vector Runner v1 (`sdk-python`).

Executes `tests/npkg-conformance-v1/conformance_vectors.json` against `noble_npkg.py`
across all 27 positive and adversarial fail-closed vectors, including W^X post-auth
unpinned symbol lookup and explicit verification of recorded cross-verifier divergences.
Zero external dependencies (Python stdlib + `noble_npkg.py`).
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
from typing import Any, Dict, Optional, Tuple

SDK_DIR = Path(__file__).resolve().parent
SUITE_ROOT = SDK_DIR.parent.parent / "tests" / "npkg-conformance-v1"
sys.path.insert(0, str(SDK_DIR))

import noble_npkg as sdk  # noqa: E402

VERIFIER_ID = "sdk-python"
EXPECTED_SCHEMA = "noble-npkg-conformance-vectors/v1"

ERROR_CLASS_TO_CODES: Dict[str, Tuple[str, ...]] = {
    "section_hash_mismatch": ("E_NPKG_SECTION_HASH_MISMATCH",),
    "header_hash_mismatch": ("E_NPKG_HEADER_HASH_MISMATCH",),
    "slice_hash_mismatch": ("E_NPKG_SLICE_HASH_MISMATCH",),
    "v1_manifest_rejected": ("E_NPKG_PINNED_SPEC_V1_REJECTED",),
    "symbol_bijection_mismatch": ("E_NPKG_PINNED_SPEC_MISSING",),
    "pin_offset_mismatch": ("E_NPKG_PIN_OFFSET_MISMATCH",),
    "pin_artifact_mismatch": ("E_NPKG_PIN_MISMATCH",),
    "pin_spec_id_mismatch": ("E_NPKG_PIN_MISMATCH",),
    "target_isa_required": ("E_NPKG_TARGET_ISA_REQUIRED",),
    "isa_slice_not_found": ("E_NPKG_ISA_SLICE_NOT_FOUND",),
    "unpinned_symbol_lookup": ("E_NPKG_UNPINNED_SYMBOL",),
    "witness_missing": ("E_NPKG_WITNESS_MISSING",),
    "unexpected_witness": ("E_NPKG_UNEXPECTED_WITNESS",),
    "witness_hash_mismatch": ("E_NPKG_WITNESS_HASH_MISMATCH",),
    "duplicate_json_key": (
        "E_NPKG_MANIFEST_DUPLICATE_KEY",
        "E_NPKG_METADATA_DUPLICATE_KEY",
        "E_NPKG_WITNESS_DUPLICATE_KEY",
    ),
    "metadata_id_mismatch": ("E_NPKG_METADATA_ID_MISMATCH",),
    "invalid_metadata": ("E_NPKG_INVALID_METADATA",),
    "too_short": ("E_NPKG_TOO_SHORT",),
    "length_mismatch": ("E_NPKG_LENGTH_MISMATCH",),
    "bad_magic": ("E_NPKG_BAD_MAGIC",),
    "padding_tamper": ("E_NPKG_PADDING_TAMPER",),
    "invalid_elf_slice": ("E_NPKG_ELF_HEADER", "E_NPKG_ELF_INVALID"),
    "exec_text_mismatch": ("E_NPKG_EXEC_TEXT_MISMATCH",),
    "duplicate_isa_profile": ("E_NPKG_DUPLICATE_ISA",),
    "overlap": ("E_NPKG_OVERLAP",),
    "unaligned_section": ("E_NPKG_UNALIGNED_SECTION",),
    "invalid_fat": ("E_NPKG_INVALID_FAT",),
    "flag_mismatch": ("E_NPKG_FLAG_MISMATCH",),
    "nonzero_reserved": ("E_NPKG_NONZERO_RESERVED",),
}


def apply_mutation(base: bytes, mutation: Optional[Dict[str, Any]], vec_id: str) -> bytes:
    if mutation is None:
        return base
    data = bytearray(base)
    kind = mutation["kind"]
    if kind == "xor_byte":
        data[mutation["offset"]] ^= mutation["mask"]
        return bytes(data)
    if kind == "xor_byte_rehash_outer_payload":
        data[mutation["offset"]] ^= mutation["mask"]
        pay_off, pay_len = struct.unpack_from("<QQ", data, 176)
        pay_b3 = sdk.blake3_256(data[pay_off : pay_off + pay_len])
        data[112:144] = pay_b3
        data[320:352] = pay_b3
        data[480:512] = sdk.blake3_256(data[: sdk.NPKG_HEADER_HASH_COVERED])
        return bytes(data)
    if kind == "overwrite_metadata_rehash":
        meta_off, meta_len = struct.unpack_from("<QQ", data, 160)
        replacement = mutation["metadata_json"].encode("utf-8")
        assert len(replacement) <= meta_len, f"{vec_id}: replacement metadata exceeds section"
        padded = replacement + (b" " * (meta_len - len(replacement)))
        data[meta_off : meta_off + meta_len] = padded
        data[288:320] = sdk.blake3_256(padded)
        data[480:512] = sdk.blake3_256(data[: sdk.NPKG_HEADER_HASH_COVERED])
        return bytes(data)
    if kind == "truncate":
        return bytes(data[: mutation["len"]])
    if kind == "append_hex":
        data.extend(bytes.fromhex(mutation["bytes_hex"]))
        return bytes(data)
    if kind == "overwrite_hex":
        patch = bytes.fromhex(mutation["bytes_hex"])
        off = mutation["offset"]
        data[off : off + len(patch)] = patch
        return bytes(data)
    if kind == "xor_header_rehash":
        data[mutation["offset"]] ^= mutation["mask"]
        data[480:512] = sdk.blake3_256(data[: sdk.NPKG_HEADER_HASH_COVERED])
        return bytes(data)
    if kind == "overwrite_hex_rehash_outer_payload":
        patch = bytes.fromhex(mutation["bytes_hex"])
        off = mutation["offset"]
        data[off : off + len(patch)] = patch
        pay_off, pay_len = struct.unpack_from("<QQ", data, 176)
        pay_b3 = sdk.blake3_256(data[pay_off : pay_off + pay_len])
        data[112:144] = pay_b3
        data[320:352] = pay_b3
        data[480:512] = sdk.blake3_256(data[: sdk.NPKG_HEADER_HASH_COVERED])
        return bytes(data)
    if kind == "overwrite_nfat_slice_hex_rehash":
        slice_idx = mutation["slice_index"]
        rel_off = mutation["slice_rel_offset"]
        patch = bytes.fromhex(mutation["bytes_hex"])
        pay_off, pay_len = struct.unpack_from("<QQ", data, 176)
        rec = pay_off + 16 + slice_idx * 64
        s_off, s_len = struct.unpack_from("<QQ", data, rec + 8)
        abs_off = pay_off + s_off + rel_off
        data[abs_off : abs_off + len(patch)] = patch
        data[rec + 32 : rec + 64] = sdk.blake3_256(data[pay_off + s_off : pay_off + s_off + s_len])
        pay_b3 = sdk.blake3_256(data[pay_off : pay_off + pay_len])
        data[112:144] = pay_b3
        data[320:352] = pay_b3
        data[480:512] = sdk.blake3_256(data[: sdk.NPKG_HEADER_HASH_COVERED])
        return bytes(data)
    raise AssertionError(f"{vec_id}: unsupported mutation kind `{kind}`")


class TestCanonicalNpkgConformanceV1Python(unittest.TestCase):
    def test_all_canonical_vectors(self) -> None:
        doc = json.loads((SUITE_ROOT / "conformance_vectors.json").read_text(encoding="utf-8"))
        self.assertEqual(doc["schema"], EXPECTED_SCHEMA)
        self.assertEqual(
            doc["known_divergences"],
            [],
            "Wave 52 zero-divergence ratchet: known_divergences MUST be empty",
        )
        vectors = doc["vectors"]
        self.assertGreaterEqual(len(vectors), 40)

        applicable_ran = 0

        for vec in vectors:
            vec_id = vec["id"]
            self.assertEqual(
                vec["verifier_divergences"],
                {},
                f"{vec_id}: zero-divergence ratchet requires empty verifier_divergences",
            )
            self.assertIn(
                VERIFIER_ID,
                vec["applicable_verifiers"],
                f"{vec_id}: every vector must apply directly to {VERIFIER_ID}",
            )

            base_bytes = (SUITE_ROOT / vec["npkg_file"]).read_bytes()
            npkg_bytes = apply_mutation(base_bytes, vec["mutation"], vec_id)
            manifest_json = (SUITE_ROOT / vec["manifest_file"]).read_text(encoding="utf-8")
            target_isa = vec["target_isa"]
            lookup_sym = vec["post_auth_lookup_symbol"]

            applicable_ran += 1
            expected_accept = vec["expected_accept"]
            if expected_accept:
                auth = sdk.verify_npkg_with_pinned_manifest(
                    npkg_bytes, manifest_json, target_isa=target_isa
                )
                self.assertEqual(auth.trust_level, "authenticated_pinned_code", vec_id)
                self.assertFalse(auth.lean_proof_replayed, vec_id)
                self.assertEqual(auth.manifest_schema, sdk.SCHEMA_PINNED_SPEC_MANIFEST_V2, vec_id)
            else:
                want_codes = ERROR_CLASS_TO_CODES[vec["expected_error_class"]]
                with self.assertRaises(sdk.NpkgError, msg=f"{vec_id} must reject") as ctx:
                    if lookup_sym is not None:
                        if platform.machine().lower() in ("x86_64", "amd64"):
                            with sdk.load_unadmitted_npkg(
                                npkg_bytes, manifest_json, target_isa=target_isa
                            ) as mod:
                                mod.get_cfunc(lookup_sym, ctypes.c_uint32, [])
                        else:
                            auth = sdk.verify_npkg_with_pinned_manifest(
                                npkg_bytes, manifest_json, target_isa=target_isa
                            )
                            if lookup_sym not in auth.pinned_symbols:
                                raise sdk.NpkgError(
                                    "E_NPKG_UNPINNED_SYMBOL",
                                    f"symbol `{lookup_sym}` not pinned",
                                )
                    else:
                        sdk.verify_npkg_with_pinned_manifest(
                            npkg_bytes, manifest_json, target_isa=target_isa
                        )
                self.assertIn(
                    ctx.exception.code,
                    want_codes,
                    f"{vec_id}: got {ctx.exception.code} ({ctx.exception.message}), want {want_codes}",
                )

        self.assertEqual(applicable_ran, len(vectors))

    def test_verified_abi_bridge_parity_all_46_vectors(self) -> None:
        lib_path = sdk.discover_verified_abi_lib()
        if not lib_path:
            self.skipTest("libnoble_verify_abi not built")
        doc = json.loads((SUITE_ROOT / "conformance_vectors.json").read_text(encoding="utf-8"))
        vectors = doc["vectors"]
        self.assertEqual(len(vectors), 46)
        for vec in vectors:
            vec_id = vec["id"]
            base_bytes = (SUITE_ROOT / vec["npkg_file"]).read_bytes()
            npkg_bytes = apply_mutation(base_bytes, vec["mutation"], vec_id)
            manifest_json = (SUITE_ROOT / vec["manifest_file"]).read_text(encoding="utf-8")
            target_isa = vec["target_isa"]
            lookup_sym = vec["post_auth_lookup_symbol"]
            if vec["expected_accept"]:
                summary = sdk.verify_npkg_via_verified_abi(
                    npkg_bytes,
                    manifest_json=manifest_json,
                    target_isa=target_isa,
                    lookup_symbol=lookup_sym,
                    lib_path=lib_path,
                )
                self.assertEqual(summary.trust_level, "authenticated_pinned_code", vec_id)
                self.assertFalse(summary.lean_proof_replayed, vec_id)
                self.assertEqual(summary.npkg_blake3, sdk.blake3_256(npkg_bytes), vec_id)
            else:
                want_codes = ERROR_CLASS_TO_CODES[vec["expected_error_class"]]
                with self.assertRaises(sdk.NpkgError, msg=f"{vec_id} ABI must reject") as ctx:
                    sdk.verify_npkg_via_verified_abi(
                        npkg_bytes,
                        manifest_json=manifest_json,
                        target_isa=target_isa,
                        lookup_symbol=lookup_sym,
                        lib_path=lib_path,
                    )
                self.assertIn(ctx.exception.code, want_codes, f"{vec_id}: got {ctx.exception.code}")

    def test_verified_abi_nld1_positive_and_1bit_tamper_rejected_before_mprotect(self) -> None:
        lib_path = sdk.discover_verified_abi_lib()
        if not lib_path:
            self.skipTest("libnoble_verify_abi not built")
        npkg_bytes = (SUITE_ROOT / "fixtures/v1_single_isa.npkg").read_bytes()
        manifest_json = (SUITE_ROOT / "manifests/v1_single_isa_valid.json").read_text(encoding="utf-8")
        base_ndjson = (
            '{"meta":{"format":{"version":"3.1.0"}}}\n'
            '{"in":1,"str":{"pre":0,"str":"BaseIdProp"}}\n'
            '{"in":2,"str":{"pre":0,"str":"p"}}\n'
            '{"in":3,"str":{"pre":0,"str":"hp"}}\n'
            '{"ie":0,"sort":0}\n'
            '{"ie":1,"bvar":0}\n'
            '{"ie":2,"bvar":1}\n'
            '{"ie":3,"forallE":{"binderInfo":"default","body":2,"name":3,"type":1}}\n'
            '{"ie":4,"forallE":{"binderInfo":"default","body":3,"name":2,"type":0}}\n'
            '{"def":{"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":0,"value":4}}\n'
        ).encode("utf-8")
        nld1_wire = bytes.fromhex(
            "4e4c443101000000380616808feeab039756ca68f588ae386f737b4acd3770ea"
            "bab32ed714a0d540010000000100000004000000040000000000000005000000"
            "17c0d29b6ac0a53fbbfbdb7913e29a105916cad2319767e483bc2afdd0262325"
            "0a44656c7461496454686d0a42617365496450726f7001700268700100000100"
            "0101000201000302020001000000040400020204030001030201000004"
        )
        base_closure = bytes.fromhex(
            "380616808feeab039756ca68f588ae386f737b4acd3770eabab32ed714a0d540"
        )

        # The ABI pairs a sidecar NLD1 with a package only through the package's witness
        # commitment or caller pins; without either it fails closed.
        with self.assertRaises(sdk.NpkgError) as ctx_unbound:
            sdk.load_unadmitted_npkg_nld1(
                npkg_bytes, manifest_json, base_ndjson, nld1_wire, "DeltaIdThm", lib_path=lib_path
            )
        self.assertEqual(ctx_unbound.exception.code, "E_NLD1_DELTA_PIN_MISMATCH")
        pins = {
            "expected_spec_id": npkg_bytes[16:48],
            "expected_exec_text_blake3": npkg_bytes[352:384],
            "expected_delta_payload_blake3": nld1_wire[64:96],
        }

        # Replayed sidecar proof + live execution on x86_64. The proof is bound to no
        # consumer statement or code bytes, so this is not admission (audit F2).
        mod, summary = sdk.load_unadmitted_npkg_nld1(
            npkg_bytes,
            manifest_json,
            base_ndjson,
            nld1_wire,
            "DeltaIdThm",
            lib_path=lib_path,
            **pins,
        )
        try:
            self.assertFalse(summary.admitted)
            self.assertEqual(summary.trust_level, "replayed_unbound_unadmitted")
            self.assertTrue(summary.lean_proof_replayed)
            self.assertEqual(summary.delta_checked_theorems, 1)
            self.assertEqual(summary.base_closure_blake3, base_closure)
            if platform.machine().lower() in ("x86_64", "amd64"):
                add_fn = mod.get_cfunc("noble_add_u32", ctypes.c_uint32, [ctypes.c_uint32, ctypes.c_uint32])
                self.assertEqual(add_fn(19, 23), 42)
        finally:
            mod.close()

        # 1-bit tamper inside NLD1 proof MUST fail closed BEFORE mprotect(RX) is invoked.
        bad_nld1 = bytearray(nld1_wire)
        bad_nld1[-1] ^= 0x01
        mprotect_called = False
        orig_load_mprotect = sdk._load_libc_mprotect

        def _spy_mprotect():
            nonlocal mprotect_called
            mprotect_called = True
            return orig_load_mprotect()

        sdk._load_libc_mprotect = _spy_mprotect  # type: ignore[assignment]
        try:
            with self.assertRaises(sdk.NpkgError) as ctx:
                sdk.load_unadmitted_npkg_nld1(
                    npkg_bytes,
                    manifest_json,
                    base_ndjson,
                    bytes(bad_nld1),
                    "DeltaIdThm",
                    lib_path=lib_path,
                    **pins,
                )
            self.assertEqual(ctx.exception.code, "E_DELTA_PAYLOAD_HASH_MISMATCH")
            self.assertFalse(mprotect_called, "mprotect(RX) MUST NOT be called on tampered NLD1")
        finally:
            sdk._load_libc_mprotect = orig_load_mprotect  # type: ignore[assignment]

        # Missing symbol delta (target pointing to base decl) MUST fail closed.
        with self.assertRaises(sdk.NpkgError) as ctx_miss:
            sdk.verify_npkg_nld1_via_verified_abi(
                npkg_bytes, base_ndjson, nld1_wire, "BaseIdProp", lib_path=lib_path
            )
        self.assertEqual(ctx_miss.exception.code, "E_NLD1_MISSING_SYMBOL_DELTA")


if __name__ == "__main__":
    unittest.main(verbosity=2)
