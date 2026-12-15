"""Canonical Cross-Language `.npkg` Conformance Vector Runner v1 (`sdk-python`).

Executes `tests/npkg-conformance-v1/conformance_vectors.json` against `noble_npkg.py`
across all 27 positive and adversarial fail-closed vectors, including W^X post-auth
unpinned symbol lookup and explicit verification of recorded cross-verifier divergences.
Zero external dependencies (Python stdlib + `noble_npkg.py`).
"""

from __future__ import annotations

import ctypes
import json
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
    "unpinned_symbol_lookup": ("E_NPKG_UNPINNED_SYMBOL",),
    "witness_missing": ("E_NPKG_WITNESS_MISSING",),
    "witness_hash_mismatch": ("E_NPKG_WITNESS_HASH_MISMATCH",),
    "duplicate_json_key": ("E_NPKG_MANIFEST_DUPLICATE_KEY",),
    "too_short": ("E_NPKG_TOO_SHORT",),
    "length_mismatch": ("E_NPKG_LENGTH_MISMATCH",),
    "bad_magic": ("E_NPKG_BAD_MAGIC",),
    "padding_tamper": ("E_NPKG_PADDING_TAMPER",),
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
    raise AssertionError(f"{vec_id}: unsupported mutation kind `{kind}`")


class TestCanonicalNpkgConformanceV1Python(unittest.TestCase):
    def test_all_canonical_vectors(self) -> None:
        doc = json.loads((SUITE_ROOT / "conformance_vectors.json").read_text(encoding="utf-8"))
        self.assertEqual(doc["schema"], EXPECTED_SCHEMA)
        vectors = doc["vectors"]
        self.assertGreaterEqual(len(vectors), 20)

        applicable_ran = 0
        divergence_checked = 0

        for vec in vectors:
            vec_id = vec["id"]
            applies = VERIFIER_ID in vec["applicable_verifiers"]
            div = vec["verifier_divergences"].get(VERIFIER_ID)
            self.assertTrue(
                applies or div is not None,
                f"{vec_id}: vector must apply to {VERIFIER_ID} or record an explicit divergence",
            )

            base_bytes = (SUITE_ROOT / vec["npkg_file"]).read_bytes()
            npkg_bytes = apply_mutation(base_bytes, vec["mutation"], vec_id)
            manifest_json = (SUITE_ROOT / vec["manifest_file"]).read_text(encoding="utf-8")
            target_isa = vec["target_isa"]
            lookup_sym = vec["post_auth_lookup_symbol"]

            if applies:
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
                                with sdk.load_verified_npkg(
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
            else:
                assert div is not None
                divergence_checked += 1
                self.assertFalse(div["observed_accept"], vec_id)
                want_codes = ERROR_CLASS_TO_CODES[div["observed_error_class"]]
                with self.assertRaises(sdk.NpkgError, msg=f"{vec_id} divergence must reject") as ctx:
                    sdk.verify_npkg_with_pinned_manifest(
                        npkg_bytes, manifest_json, target_isa=target_isa
                    )
                self.assertIn(
                    ctx.exception.code,
                    want_codes,
                    f"{vec_id}: divergence got {ctx.exception.code}, want {want_codes}",
                )

        self.assertEqual(applicable_ran + divergence_checked, len(vectors))
        self.assertGreaterEqual(applicable_ran, 25)


if __name__ == "__main__":
    unittest.main(verbosity=2)
