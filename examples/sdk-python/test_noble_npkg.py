"""Automated verification & adversarial 1-bit tamper tests for `noble_npkg.py`."""

from __future__ import annotations

import ctypes
import json
import platform
import struct
import subprocess
import unittest
from typing import List, Tuple

import noble_npkg as sdk


def _align_up(val: int, align: int) -> int:
    rem = val % align
    return val if rem == 0 else val + (align - rem)


def _make_symtab_entry(name: str, offset: int, size: int, stack: int, isa: str) -> bytes:
    entry = bytearray(sdk.NPKG_SYMTAB_ENTRY_SIZE)
    name_b = name.encode("utf-8")
    isa_b = isa.encode("utf-8")
    entry[0 : len(name_b)] = name_b
    struct.pack_into("<IIII", entry, 64, offset, size, stack, 0)
    entry[80 : 80 + len(isa_b)] = isa_b
    return bytes(entry)


def _build_nfat_payload(slices: List[Tuple[int, bytes]]) -> bytes:
    dir_end = sdk.NFAT_PAYLOAD_HEADER_SIZE + len(slices) * sdk.NFAT_SLICE_RECORD_SIZE
    out = bytearray(dir_end)
    out[0:8] = sdk.NFAT_PAYLOAD_MAGIC
    struct.pack_into("<II", out, 8, len(slices), 0)
    for idx, (wire_id, data) in enumerate(slices):
        off = _align_up(len(out), 16)
        out.extend(b"\x00" * (off - len(out)))
        out.extend(data)
        rec = sdk.NFAT_PAYLOAD_HEADER_SIZE + idx * sdk.NFAT_SLICE_RECORD_SIZE
        struct.pack_into("<IIQQQ", out, rec, wire_id, 0, off, len(data), 0)
        out[rec + 32 : rec + 64] = sdk.blake3_256(data)
    return bytes(out)


def _build_demo_symbol_receipt_bundle(
    spec_id: bytes,
    contract_id: bytes,
    abi_id: bytes,
    so_blake3: bytes,
    x86_code: bytes,
) -> Tuple[bytes, str]:
    entry = {
        "symbol_name": "noble_add_u32",
        "spec_id": spec_id.hex(),
        "abi_id": abi_id.hex(),
        "artifact_blake3": sdk.blake3_256_hex(x86_code),
        "stmt_blake3": sdk.blake3_256_hex(b"demo-stmt"),
        "claim_id": sdk.blake3_256_hex(b"demo-claim"),
        "independent_kernel_verified": True,
        "release_receipt_blake3": sdk.blake3_256_hex(b"demo-receipt"),
        "lms_receipt_signature_hex": None,
    }
    bundle_b3 = sdk.compute_symbol_receipt_bundle_blake3_hex(
        sdk.SYMBOL_RECEIPT_BUNDLE_SCHEMA,
        spec_id.hex(),
        contract_id.hex(),
        abi_id.hex(),
        so_blake3.hex(),
        [entry],
    )
    bundle = {
        "schema": sdk.SYMBOL_RECEIPT_BUNDLE_SCHEMA,
        "spec_id": spec_id.hex(),
        "contract_id": contract_id.hex(),
        "abi_id": abi_id.hex(),
        "so_blake3": so_blake3.hex(),
        "bundle_blake3": bundle_b3,
        "signature_kind": "none",
        "lms_signature_hex": "",
        "symbols": [entry],
    }
    return json.dumps(bundle, separators=(",", ":")).encode("utf-8"), bundle_b3


def _build_demo_npkg_v2(
    extra_x86_symbol: bool = False,
    with_valid_witness: bool = False,
    witness_bytes_override: bytes | None = None,
    metadata_override: bytes | None = None,
) -> Tuple[bytes, str, bytes]:
    """Build a real x86_64 + aarch64 fat `.npkg` v2 with live executable `noble_add_u32` bytes."""
    # x86_64 SysV ABI: `mov eax, edi; add eax, esi; ret`
    x86_code = bytes([0x89, 0xF8, 0x01, 0xF0, 0xC3])
    # Extra x86_64 symbol (`mov eax, 7; ret`) for unpinned-symbol bijection test
    x86_extra = bytes([0xB8, 0x07, 0x00, 0x00, 0x00, 0xC3])
    # aarch64 AAPCS64: `add w0, w0, w1; ret`
    arm_code = bytes([0x00, 0x00, 0x01, 0x0B, 0xC0, 0x03, 0x5F, 0xD6])

    exec_text = bytearray(sdk.NPKG_PAGE_SIZE + len(arm_code))
    exec_text[0 : len(x86_code)] = x86_code
    if extra_x86_symbol:
        exec_text[16 : 16 + len(x86_extra)] = x86_extra
    exec_text[sdk.NPKG_PAGE_SIZE : sdk.NPKG_PAGE_SIZE + len(arm_code)] = arm_code
    exec_text_bytes = bytes(exec_text)

    sym_entries = [
        _make_symtab_entry("noble_add_u32", 0, len(x86_code), 0, "x86_64-baseline"),
        _make_symtab_entry("noble_add_u32", sdk.NPKG_PAGE_SIZE, len(arm_code), 0, "aarch64-neon"),
    ]
    if extra_x86_symbol:
        sym_entries.append(
            _make_symtab_entry("smuggled_extra_fn", 16, len(x86_extra), 0, "x86_64-baseline")
        )
    symtab = b"".join(sym_entries)
    x86_slice_bytes = b"\x7fELF-noble-demo-x86_64-baseline"
    nfat = _build_nfat_payload(
        [
            (3, x86_slice_bytes),
            (4, b"\x7fELF-noble-demo-aarch64-neon"),
        ]
    )

    spec_id = sdk.blake3_256(b"noble-sdk-demo/add_u32/spec")
    contract_id = sdk.blake3_256(b"noble-sdk-demo/add_u32/contract")
    abi_id = sdk.blake3_256(b"noble-sdk-demo/add_u32/abi")

    metadata = (
        metadata_override
        if metadata_override is not None
        else json.dumps(
            {
                "schema": "npkg-fat-metadata/v1",
                "demo": "sdk-python",
                "spec_id": spec_id.hex(),
                "contract_id": contract_id.hex(),
                "abi_id": abi_id.hex(),
            },
            separators=(",", ":"),
        ).encode("utf-8")
    )

    bundle_b3_hex = ""
    if witness_bytes_override is not None:
        witness_bytes = witness_bytes_override
    elif with_valid_witness:
        witness_bytes, bundle_b3_hex = _build_demo_symbol_receipt_bundle(
            spec_id, contract_id, abi_id, sdk.blake3_256(x86_slice_bytes), x86_code
        )
    else:
        witness_bytes = b""

    out = bytearray(sdk.NPKG_HEADER_SIZE)
    symtab_off = len(out)
    out.extend(symtab)
    metadata_off = _align_up(len(out), 8)
    out.extend(b"\x00" * (metadata_off - len(out)))
    out.extend(metadata)
    exec_text_off = _align_up(len(out), sdk.NPKG_PAGE_SIZE)
    out.extend(b"\x00" * (exec_text_off - len(out)))
    out.extend(exec_text_bytes)
    payload_off = _align_up(len(out), sdk.NPKG_PAGE_SIZE)
    out.extend(b"\x00" * (payload_off - len(out)))
    out.extend(nfat)
    if witness_bytes:
        witness_off = _align_up(len(out), 8)
        out.extend(b"\x00" * (witness_off - len(out)))
        out.extend(witness_bytes)
    else:
        witness_off = 0

    payload_b3 = sdk.blake3_256(nfat)
    symtab_b3 = sdk.blake3_256(symtab)
    metadata_b3 = sdk.blake3_256(metadata)
    exec_b3 = sdk.blake3_256(exec_text_bytes)
    witness_b3 = sdk.blake3_256(witness_bytes)
    empty_b3 = sdk.blake3_256(b"")

    flags = (
        sdk.NPKG_FLAG_HAS_EXEC_TEXT
        | sdk.NPKG_FLAG_ELF_DYN
        | sdk.NPKG_FLAG_FAT_MULTI_ISA
        | (sdk.NPKG_FLAG_HAS_WITNESS if witness_bytes else 0)
    )
    out[0:8] = sdk.NPKG_MAGIC_V2
    struct.pack_into("<II", out, 8, sdk.NPKG_VERSION_V2, flags)
    out[16:48] = spec_id
    out[48:80] = contract_id
    out[80:112] = abi_id
    out[112:144] = payload_b3
    struct.pack_into(
        "<QIIQQQQQQQQQQQQ",
        out,
        144,
        symtab_off,
        len(sym_entries),
        sdk.NPKG_SYMTAB_ENTRY_SIZE,
        metadata_off,
        len(metadata),
        payload_off,
        len(nfat),
        exec_text_off,
        len(exec_text_bytes),
        witness_off,
        len(witness_bytes),
        0,
        0,
        len(out),
        0,
    )
    out[256:288] = symtab_b3
    out[288:320] = metadata_b3
    out[320:352] = payload_b3
    out[352:384] = exec_b3
    out[384:416] = witness_b3
    out[416:448] = empty_b3
    out[480:512] = sdk.blake3_256(out[: sdk.NPKG_HEADER_HASH_COVERED])

    if witness_bytes:
        manifest_dict = {
            "schema": sdk.SCHEMA_PINNED_SPEC_MANIFEST_V2,
            "witness": "symbol_receipts",
            "symbol_receipts_blake3": bundle_b3_hex or witness_b3.hex(),
            "abi_id": abi_id.hex(),
            "contract_id": contract_id.hex(),
            "symbols": {
                "noble_add_u32": {
                    "spec_id": spec_id.hex(),
                    "artifact_blake3": sdk.blake3_256_hex(x86_code),
                    "exec_offset": 0,
                }
            },
        }
    else:
        manifest_dict = {
            "schema": sdk.SCHEMA_PINNED_SPEC_MANIFEST_V2,
            "witness": "none",
            "abi_id": abi_id.hex(),
            "contract_id": contract_id.hex(),
            "symbols": {
                "noble_add_u32": {
                    "artifact_blake3": sdk.blake3_256_hex(x86_code),
                    "exec_offset": 0,
                }
            },
        }
    manifest = json.dumps(manifest_dict)
    return bytes(out), manifest, x86_code


class TestNobleNpkgPythonSdk(unittest.TestCase):
    def test_pure_python_blake3_matches_official_vectors_and_b3sum(self) -> None:
        # Official BLAKE3-256 test vectors
        self.assertEqual(
            sdk.blake3_256_hex(b""),
            "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262",
        )
        self.assertEqual(
            sdk.blake3_256_hex(b"abc"),
            "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85",
        )
        # Multi-chunk tree hashing (0, 64, 1024, 1025, 2048, 10240 bytes)
        for length in (0, 1, 64, 1024, 1025, 2048, 10240):
            payload = bytes((i % 251) for i in range(length))
            proc = subprocess.run(
                ["b3sum", "--no-names", "-"],
                input=payload,
                capture_output=True,
                check=True,
            )
            expected = proc.stdout.decode("ascii").strip()
            self.assertEqual(sdk.blake3_256_hex(payload), expected, f"mismatch at len={length}")

    def test_verify_and_execute_real_npkg_v2_wx_mapping(self) -> None:
        npkg_bytes, manifest_json, _ = _build_demo_npkg_v2()
        auth = sdk.verify_npkg_with_pinned_manifest(
            npkg_bytes, manifest_json, target_isa="x86_64-baseline"
        )
        self.assertEqual(auth.trust_level, "authenticated_pinned_code")
        self.assertFalse(auth.lean_proof_replayed)
        self.assertEqual(auth.package.format_name, "fat_multi_isa_v2")
        self.assertEqual(len(auth.package.fat_slices), 2)
        selected = auth.package.select_isa_slice(sdk.detect_host_preferred_isas())
        self.assertIsNotNone(selected)

        if platform.machine().lower() in ("x86_64", "amd64"):
            with sdk.load_verified_npkg(
                npkg_bytes, manifest_json, target_isa="x86_64-baseline"
            ) as mod:
                self.assertEqual(mod.trust_level, "authenticated_pinned_code")
                self.assertFalse(mod.lean_proof_replayed)
                add_fn = mod.get_cfunc(
                    "noble_add_u32",
                    ctypes.c_uint32,
                    [ctypes.c_uint32, ctypes.c_uint32],
                    isa="x86_64-baseline",
                )
                self.assertEqual(add_fn(19, 23), 42)
                self.assertEqual(add_fn(1000, 2345), 3345)

    def test_one_bit_tamper_rejected_before_any_mmap(self) -> None:
        npkg_bytes, manifest_json, _ = _build_demo_npkg_v2()
        pkg = sdk.verify_npkg_structural(npkg_bytes)

        # 1. Flip 1 bit in header flags/spec_id -> header BLAKE3 mismatch
        bad_hdr = bytearray(npkg_bytes)
        bad_hdr[20] ^= 0x01
        with self.assertRaises(sdk.NpkgError) as ctx:
            sdk.load_verified_npkg(bytes(bad_hdr), manifest_json, target_isa="x86_64-baseline")
        self.assertEqual(ctx.exception.code, "E_NPKG_HEADER_HASH_MISMATCH")

        # 2. Flip 1 bit inside exec_text -> section BLAKE3 mismatch
        bad_exec = bytearray(npkg_bytes)
        bad_exec[sdk.NPKG_PAGE_SIZE] ^= 0x01
        with self.assertRaises(sdk.NpkgError) as ctx:
            sdk.load_verified_npkg(bytes(bad_exec), manifest_json, target_isa="x86_64-baseline")
        self.assertEqual(ctx.exception.code, "E_NPKG_SECTION_HASH_MISMATCH")

        # 3. Flip 1 bit inside zero-padding gap between metadata and exec_text -> padding tamper
        bad_pad = bytearray(npkg_bytes)
        bad_pad[sdk.NPKG_PAGE_SIZE - 1] ^= 0x01
        with self.assertRaises(sdk.NpkgError) as ctx:
            sdk.load_verified_npkg(bytes(bad_pad), manifest_json, target_isa="x86_64-baseline")
        self.assertEqual(ctx.exception.code, "E_NPKG_PADDING_TAMPER")

        # 4. Flip 1 bit inside NFAT payload slice -> section BLAKE3 mismatch
        bad_pay = bytearray(npkg_bytes)
        bad_pay[-1] ^= 0x01
        with self.assertRaises(sdk.NpkgError) as ctx:
            sdk.load_verified_npkg(bytes(bad_pay), manifest_json, target_isa="x86_64-baseline")
        self.assertEqual(ctx.exception.code, "E_NPKG_SECTION_HASH_MISMATCH")

        # 5. Reject noble-pinned-spec-manifest/v1 fail-closed
        v1_manifest = json.dumps(
            {
                "schema": sdk.SCHEMA_PINNED_SPEC_MANIFEST_V1,
                "symbols": {"noble_add_u32": pkg.spec_id.hex()},
            }
        )
        with self.assertRaises(sdk.NpkgError) as ctx:
            sdk.load_verified_npkg(npkg_bytes, v1_manifest, target_isa="x86_64-baseline")
        self.assertEqual(ctx.exception.code, "E_NPKG_PINNED_SPEC_V1_REJECTED")

        # 6. Flip 1 hex char in pinned artifact_blake3 -> E_NPKG_PIN_MISMATCH
        parsed_m = json.loads(manifest_json)
        orig_hex = parsed_m["symbols"]["noble_add_u32"]["artifact_blake3"]
        parsed_m["symbols"]["noble_add_u32"]["artifact_blake3"] = (
            ("1" if orig_hex[0] == "0" else "0") + orig_hex[1:]
        )
        with self.assertRaises(sdk.NpkgError) as ctx:
            sdk.load_verified_npkg(
                npkg_bytes, json.dumps(parsed_m), target_isa="x86_64-baseline"
            )
        self.assertEqual(ctx.exception.code, "E_NPKG_PIN_MISMATCH")

        # 7. Displaced exec_offset -> E_NPKG_PIN_OFFSET_MISMATCH
        parsed_m2 = json.loads(manifest_json)
        parsed_m2["symbols"]["noble_add_u32"]["exec_offset"] = 16
        with self.assertRaises(sdk.NpkgError) as ctx:
            sdk.load_verified_npkg(
                npkg_bytes, json.dumps(parsed_m2), target_isa="x86_64-baseline"
            )
        self.assertEqual(ctx.exception.code, "E_NPKG_PIN_OFFSET_MISMATCH")

        # 8. Duplicate JSON key in manifest -> E_NPKG_MANIFEST_DUPLICATE_KEY
        dup_manifest = '{"schema":"noble-pinned-spec-manifest/v2","schema":"noble-pinned-spec-manifest/v2","symbols":{}}'
        with self.assertRaises(sdk.NpkgError) as ctx:
            sdk.load_verified_npkg(npkg_bytes, dup_manifest, target_isa="x86_64-baseline")
        self.assertEqual(ctx.exception.code, "E_NPKG_MANIFEST_DUPLICATE_KEY")

    def test_bijection_pinned_lookup_and_symbol_receipts_witness_controls(self) -> None:
        # 1. Extra unpinned symbol in .npkg for the selected ISA MUST fail closed
        extra_npkg, manifest_json, _ = _build_demo_npkg_v2(extra_x86_symbol=True)
        with self.assertRaises(sdk.NpkgError) as ctx:
            sdk.verify_npkg_with_pinned_manifest(
                extra_npkg, manifest_json, target_isa="x86_64-baseline"
            )
        self.assertEqual(ctx.exception.code, "E_NPKG_PINNED_SPEC_MISSING")

        # 2. LoadedNpkgModule rejects unpinned symbol & wrong-ISA lookups AND resolves
        #    default get_cfunc(name) strictly to authenticated target_isa (never overwritten by aarch64!)
        npkg_bytes, manifest_ok, _ = _build_demo_npkg_v2()
        if platform.machine().lower() in ("x86_64", "amd64"):
            with sdk.load_verified_npkg(
                npkg_bytes, manifest_ok, target_isa="x86_64-baseline"
            ) as mod:
                # Default lookup without isa= resolves to x86_64-baseline (offset 0), not aarch64!
                add_default = mod.get_cfunc(
                    "noble_add_u32", ctypes.c_uint32, [ctypes.c_uint32, ctypes.c_uint32]
                )
                self.assertEqual(add_default(10, 32), 42)
                with self.assertRaises(sdk.NpkgError) as ctx_wrong_isa:
                    mod.get_cfunc(
                        "noble_add_u32",
                        ctypes.c_uint32,
                        [ctypes.c_uint32, ctypes.c_uint32],
                        isa="aarch64-neon",
                    )
                self.assertEqual(ctx_wrong_isa.exception.code, "E_NPKG_UNPINNED_SYMBOL")
                with self.assertRaises(sdk.NpkgError) as ctx_unpinned:
                    mod.get_cfunc("unpinned_symbol", ctypes.c_uint32, [])
                self.assertEqual(ctx_unpinned.exception.code, "E_NPKG_UNPINNED_SYMBOL")

        # 3. witness == "symbol_receipts" with empty container witness MUST fail closed
        pkg_empty_w = sdk.verify_npkg_structural(npkg_bytes)
        x86_code = bytes([0x89, 0xF8, 0x01, 0xF0, 0xC3])
        receipts_manifest_empty = json.dumps(
            {
                "schema": sdk.SCHEMA_PINNED_SPEC_MANIFEST_V2,
                "witness": "symbol_receipts",
                "symbol_receipts_blake3": sdk.blake3_256_hex(b"expected-receipts"),
                "symbols": {
                    "noble_add_u32": {
                        "spec_id": pkg_empty_w.spec_id.hex(),
                        "artifact_blake3": sdk.blake3_256_hex(x86_code),
                        "exec_offset": 0,
                    }
                },
            }
        )
        with self.assertRaises(sdk.NpkgError) as ctx_empty_w:
            sdk.verify_npkg_with_pinned_manifest(
                npkg_bytes, receipts_manifest_empty, target_isa="x86_64-baseline"
            )
        self.assertEqual(ctx_empty_w.exception.code, "E_NPKG_WITNESS_MISSING")

        # 4. witness == "symbol_receipts" with valid structured bundle passes; raw section digest & tampered digest fail closed
        witness_npkg, witness_manifest, _ = _build_demo_npkg_v2(with_valid_witness=True)
        auth_w = sdk.verify_npkg_with_pinned_manifest(
            witness_npkg, witness_manifest, target_isa="x86_64-baseline"
        )
        self.assertEqual(auth_w.trust_level, "authenticated_pinned_code")
        self.assertFalse(auth_w.lean_proof_replayed)

        # Raw BLAKE3(witness_bytes) MUST be rejected under witness=symbol_receipts (D1 closed)
        raw_w_doc = json.loads(witness_manifest)
        raw_w_doc["symbol_receipts_blake3"] = sdk.blake3_256_hex(auth_w.package.witness_bytes)
        with self.assertRaises(sdk.NpkgError) as ctx_raw_w:
            sdk.verify_npkg_with_pinned_manifest(
                witness_npkg, json.dumps(raw_w_doc), target_isa="x86_64-baseline"
            )
        self.assertEqual(ctx_raw_w.exception.code, "E_NPKG_WITNESS_HASH_MISMATCH")

        bad_w_doc = json.loads(witness_manifest)
        orig_wb3 = bad_w_doc["symbol_receipts_blake3"]
        bad_w_doc["symbol_receipts_blake3"] = ("1" if orig_wb3[0] == "0" else "0") + orig_wb3[1:]
        with self.assertRaises(sdk.NpkgError) as ctx_bad_w:
            sdk.verify_npkg_with_pinned_manifest(
                witness_npkg, json.dumps(bad_w_doc), target_isa="x86_64-baseline"
            )
        self.assertEqual(ctx_bad_w.exception.code, "E_NPKG_WITNESS_HASH_MISMATCH")

        # 5. witness == "none" against non-empty witness section MUST fail closed (D3 closed)
        with self.assertRaises(sdk.NpkgError) as ctx_unexp_w:
            sdk.verify_npkg_with_pinned_manifest(
                witness_npkg, manifest_ok, target_isa="x86_64-baseline"
            )
        self.assertEqual(ctx_unexp_w.exception.code, "E_NPKG_UNEXPECTED_WITNESS")

        # 6. Duplicate JSON key in metadata MUST fail closed (D3 closed)
        dup_meta_npkg, dup_meta_manifest, _ = _build_demo_npkg_v2(
            metadata_override=b'{"schema":"npkg-fat-metadata/v1","schema":"npkg-fat-metadata/v1"}'
        )
        with self.assertRaises(sdk.NpkgError) as ctx_dup_meta:
            sdk.verify_npkg_with_pinned_manifest(
                dup_meta_npkg, dup_meta_manifest, target_isa="x86_64-baseline"
            )
        self.assertEqual(ctx_dup_meta.exception.code, "E_NPKG_METADATA_DUPLICATE_KEY")

        # 7. Mismatched metadata spec_id vs header MUST fail closed (D3 closed)
        bad_meta_npkg, bad_meta_manifest, _ = _build_demo_npkg_v2(
            metadata_override=json.dumps({"spec_id": "00" * 32}).encode("utf-8")
        )
        with self.assertRaises(sdk.NpkgError) as ctx_bad_meta:
            sdk.verify_npkg_with_pinned_manifest(
                bad_meta_npkg, bad_meta_manifest, target_isa="x86_64-baseline"
            )
        self.assertEqual(ctx_bad_meta.exception.code, "E_NPKG_METADATA_ID_MISMATCH")

        # 8. Nonexistent target_isa MUST fail closed with E_NPKG_ISA_SLICE_NOT_FOUND
        with self.assertRaises(sdk.NpkgError) as ctx_bad_isa:
            sdk.verify_npkg_with_pinned_manifest(npkg_bytes, manifest_ok, target_isa="wasm32")
        self.assertEqual(ctx_bad_isa.exception.code, "E_NPKG_ISA_SLICE_NOT_FOUND")


if __name__ == "__main__":
    unittest.main(verbosity=2)
