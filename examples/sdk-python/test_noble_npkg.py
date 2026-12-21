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


def _sysv_hash(name: bytes) -> int:
    h = 0
    for b in name:
        h = ((h << 4) + b) & 0xFFFFFFFF
        g = h & 0xF0000000
        if g != 0:
            h ^= g >> 24
        h &= (~g) & 0xFFFFFFFF
    return h


def _build_compact_et_dyn(entries: List[Tuple[str, bytes]]) -> bytes:
    text_foff = 0x240
    text_vaddr = 0x1240
    text = bytearray()
    layout: List[Tuple[str, int, int]] = []
    for name, code in entries:
        layout.append((name, text_vaddr + len(text), len(code)))
        text.extend(code)
    dynstr = bytearray(b"\x00")
    str_offs: List[int] = []
    for name, _, _ in layout:
        str_offs.append(len(dynstr))
        dynstr.extend(name.encode("utf-8"))
        dynstr.append(0)
    nsyms = 1 + len(layout)
    dynsym = bytearray(nsyms * 24)
    for idx, (_, va, sz) in enumerate(layout):
        struct.pack_into("<IBBHQQ", dynsym, (idx + 1) * 24, str_offs[idx], 0x12, 0, 1, va, sz)
    nbucket = 5
    buckets = [0] * nbucket
    chains = [0] * nsyms
    for idx, (name, _, _) in enumerate(layout):
        b = _sysv_hash(name.encode("utf-8")) % nbucket
        chains[idx + 1] = buckets[b]
        buckets[b] = idx + 1
    hash_buf = bytearray(struct.pack("<II", nbucket, nsyms))
    for v in buckets + chains:
        hash_buf.extend(struct.pack("<I", v))
    phoff = 64
    hash_off = _align_up(phoff + 4 * 56, 8)
    dynsym_off = _align_up(hash_off + len(hash_buf), 8)
    dynstr_off = _align_up(dynsym_off + len(dynsym), 8)
    dynamic_off = _align_up(dynstr_off + len(dynstr), 8)
    dyn_entries = [(4, hash_off), (5, dynstr_off), (6, dynsym_off), (10, len(dynstr)), (11, 24), (0, 0)]
    dyn_sz = len(dyn_entries) * 16
    ro_sz = dynamic_off + dyn_sz
    img = bytearray(text_foff + len(text))
    img[0:4] = b"\x7fELF"
    img[4], img[5], img[6] = 2, 1, 1
    struct.pack_into("<HHI", img, 16, 3, 62, 1)
    struct.pack_into("<Q", img, 32, phoff)
    struct.pack_into("<HHH", img, 52, 64, 56, 4)
    phdrs = [
        (1, 4, 0, 0, ro_sz, 0x1000),
        (1, 5, text_foff, text_vaddr, len(text), 0x1000),
        (2, 4, dynamic_off, dynamic_off, dyn_sz, 8),
        (0x6474E551, 6, 0, 0, 0, 16),
    ]
    for idx, (pt, pf, po, pv, ps, pa) in enumerate(phdrs):
        struct.pack_into("<IIQQQQQQ", img, phoff + idx * 56, pt, pf, po, pv, pv, ps, ps, pa)
    img[hash_off : hash_off + len(hash_buf)] = hash_buf
    img[dynsym_off : dynsym_off + len(dynsym)] = dynsym
    img[dynstr_off : dynstr_off + len(dynstr)] = dynstr
    for idx, (tag, val) in enumerate(dyn_entries):
        struct.pack_into("<qQ", img, dynamic_off + idx * 16, tag, val)
    img[text_foff : text_foff + len(text)] = text
    return bytes(img)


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
    x86_elf_entries = [("noble_add_u32", x86_code)]
    if extra_x86_symbol:
        sym_entries.append(
            _make_symtab_entry("smuggled_extra_fn", 16, len(x86_extra), 0, "x86_64-baseline")
        )
        x86_elf_entries.append(("smuggled_extra_fn", x86_extra))
    symtab = b"".join(sym_entries)
    x86_slice_bytes = _build_compact_et_dyn(x86_elf_entries)
    nfat = _build_nfat_payload(
        [
            (3, x86_slice_bytes),
            (4, arm_code),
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
            with sdk.load_unadmitted_npkg(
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
            sdk.load_unadmitted_npkg(bytes(bad_hdr), manifest_json, target_isa="x86_64-baseline")
        self.assertEqual(ctx.exception.code, "E_NPKG_HEADER_HASH_MISMATCH")

        # 2. Flip 1 bit inside exec_text -> section BLAKE3 mismatch
        bad_exec = bytearray(npkg_bytes)
        bad_exec[sdk.NPKG_PAGE_SIZE] ^= 0x01
        with self.assertRaises(sdk.NpkgError) as ctx:
            sdk.load_unadmitted_npkg(bytes(bad_exec), manifest_json, target_isa="x86_64-baseline")
        self.assertEqual(ctx.exception.code, "E_NPKG_SECTION_HASH_MISMATCH")

        # 3. Flip 1 bit inside zero-padding gap between metadata and exec_text -> padding tamper
        bad_pad = bytearray(npkg_bytes)
        bad_pad[sdk.NPKG_PAGE_SIZE - 1] ^= 0x01
        with self.assertRaises(sdk.NpkgError) as ctx:
            sdk.load_unadmitted_npkg(bytes(bad_pad), manifest_json, target_isa="x86_64-baseline")
        self.assertEqual(ctx.exception.code, "E_NPKG_PADDING_TAMPER")

        # 4. Flip 1 bit inside NFAT payload slice -> section BLAKE3 mismatch
        bad_pay = bytearray(npkg_bytes)
        bad_pay[-1] ^= 0x01
        with self.assertRaises(sdk.NpkgError) as ctx:
            sdk.load_unadmitted_npkg(bytes(bad_pay), manifest_json, target_isa="x86_64-baseline")
        self.assertEqual(ctx.exception.code, "E_NPKG_SECTION_HASH_MISMATCH")

        # 5. Reject noble-pinned-spec-manifest/v1 fail-closed
        v1_manifest = json.dumps(
            {
                "schema": sdk.SCHEMA_PINNED_SPEC_MANIFEST_V1,
                "symbols": {"noble_add_u32": pkg.spec_id.hex()},
            }
        )
        with self.assertRaises(sdk.NpkgError) as ctx:
            sdk.load_unadmitted_npkg(npkg_bytes, v1_manifest, target_isa="x86_64-baseline")
        self.assertEqual(ctx.exception.code, "E_NPKG_PINNED_SPEC_V1_REJECTED")

        # 6. Flip 1 hex char in pinned artifact_blake3 -> E_NPKG_PIN_MISMATCH
        parsed_m = json.loads(manifest_json)
        orig_hex = parsed_m["symbols"]["noble_add_u32"]["artifact_blake3"]
        parsed_m["symbols"]["noble_add_u32"]["artifact_blake3"] = (
            ("1" if orig_hex[0] == "0" else "0") + orig_hex[1:]
        )
        with self.assertRaises(sdk.NpkgError) as ctx:
            sdk.load_unadmitted_npkg(
                npkg_bytes, json.dumps(parsed_m), target_isa="x86_64-baseline"
            )
        self.assertEqual(ctx.exception.code, "E_NPKG_PIN_MISMATCH")

        # 7. Displaced exec_offset -> E_NPKG_PIN_OFFSET_MISMATCH
        parsed_m2 = json.loads(manifest_json)
        parsed_m2["symbols"]["noble_add_u32"]["exec_offset"] = 16
        with self.assertRaises(sdk.NpkgError) as ctx:
            sdk.load_unadmitted_npkg(
                npkg_bytes, json.dumps(parsed_m2), target_isa="x86_64-baseline"
            )
        self.assertEqual(ctx.exception.code, "E_NPKG_PIN_OFFSET_MISMATCH")

        # 8. Duplicate JSON key in manifest -> E_NPKG_MANIFEST_DUPLICATE_KEY
        dup_manifest = '{"schema":"noble-pinned-spec-manifest/v2","schema":"noble-pinned-spec-manifest/v2","symbols":{}}'
        with self.assertRaises(sdk.NpkgError) as ctx:
            sdk.load_unadmitted_npkg(npkg_bytes, dup_manifest, target_isa="x86_64-baseline")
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
            with sdk.load_unadmitted_npkg(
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

    def test_riscv64_wire_id_and_v3_abi_rejects_legacy_v2_fail_closed(self) -> None:
        self.assertEqual(sdk.ISA_WIRE_ID_TO_NAME[6], "riscv64")
        self.assertEqual(sdk.ISA_NAME_TO_WIRE_ID["riscv64"], 6)
        lib_path = sdk.discover_verified_abi_lib()
        if not lib_path:
            self.skipTest("libnoble_verify_abi not built")
        npkg_v2_bytes, _, _ = _build_demo_npkg_v2()
        base_ndjson = (
            b'{"meta":{"format":{"version":"3.1.0"}}}\n'
            b'{"in":1,"str":{"pre":0,"str":"NobleBaseId"}}\n'
            b'{"in":2,"str":{"pre":0,"str":"P"}}\n'
            b'{"in":3,"str":{"pre":0,"str":"h"}}\n'
            b'{"ie":0,"sort":0}\n'
            b'{"ie":1,"bvar":0}\n'
            b'{"ie":2,"bvar":1}\n'
            b'{"ie":3,"forallE":{"binderInfo":"default","body":2,"name":3,"type":1}}\n'
            b'{"ie":4,"forallE":{"binderInfo":"default","body":3,"name":2,"type":0}}\n'
            b'{"ie":5,"lam":{"binderInfo":"default","body":1,"name":3,"type":1}}\n'
            b'{"ie":6,"lam":{"binderInfo":"default","body":5,"name":2,"type":0}}\n'
            b'{"thm":{"levelParams":[],"name":1,"type":4,"value":6}}\n'
        )
        with self.assertRaises(sdk.NpkgError) as ctx_leg:
            sdk.verify_npkg_v3(npkg_v2_bytes, base_ndjson, lib_path=lib_path)
        self.assertEqual(ctx_leg.exception.code, "E_NPKG_LEGACY_UNREPLAYED_RETIRED")

    def test_admit_npkg_v3_descriptor_layout_and_fail_closed_guards(self) -> None:
        # Exact 80-byte ABI parity with `NobleStdlibExpectedStmtDesc` on 64-bit platforms.
        if ctypes.sizeof(ctypes.c_void_p) == 8:
            self.assertEqual(ctypes.sizeof(sdk._CExpectedStmtDesc), 80)

        npkg_v2_bytes, _, _ = _build_demo_npkg_v2()
        base_ndjson = b'{"meta":{"format":{"version":"3.1.0"}}}\n'
        stmt = sdk.ExpectedStatementBinding(
            isa="x86_64-baseline",
            symbol="demo_fn",
            stmt_json='{"sort":0}',
            code_def="NobleDemo.x86Code",
            meaning_closure_blake3=bytes([0x42]) * 32,
            code_layout=sdk.CODE_LAYOUT_FLAT_U8,
        )
        dummy_pk = bytes([0x11]) * 56
        dummy_sig = bytes([0x22]) * 64

        # 1. Empty expected_statements MUST fail closed with E_NPKG_V3_UNBOUND_STATEMENT.
        with self.assertRaises(sdk.NpkgError) as ctx_empty:
            sdk.admit_npkg_v3(
                npkg_v2_bytes,
                base_ndjson,
                [],
                lms_pubkey=dummy_pk,
                lms_signature=dummy_sig,
            )
        self.assertEqual(ctx_empty.exception.code, "E_NPKG_V3_UNBOUND_STATEMENT")

        # 2. Keyless call (empty LMS key or sig) MUST fail closed with E_NPKG_V3_UNAUTHENTICATED.
        with self.assertRaises(sdk.NpkgError) as ctx_keyless:
            sdk.admit_npkg_v3(
                npkg_v2_bytes,
                base_ndjson,
                [stmt],
                lms_pubkey=b"",
                lms_signature=dummy_sig,
            )
        self.assertEqual(ctx_keyless.exception.code, "E_NPKG_V3_UNAUTHENTICATED")

        # 3. Missing code_def MUST fail closed with E_NPKG_V3_BINDING_REQUIRED.
        bad_binding = sdk.ExpectedStatementBinding(
            isa="x86_64-baseline",
            symbol="demo_fn",
            stmt_json='{"sort":0}',
            code_def="",
            meaning_closure_blake3=bytes([0x42]) * 32,
        )
        with self.assertRaises(sdk.NpkgError) as ctx_bind:
            sdk.admit_npkg_v3(
                npkg_v2_bytes,
                base_ndjson,
                [bad_binding],
                lms_pubkey=dummy_pk,
                lms_signature=dummy_sig,
            )
        self.assertEqual(ctx_bind.exception.code, "E_NPKG_V3_BINDING_REQUIRED")

        # 4. Non-32-byte meaning closure pin MUST fail closed with E_ABI_INVALID_ARG.
        bad_pin = sdk.ExpectedStatementBinding(
            isa="x86_64-baseline",
            symbol="demo_fn",
            stmt_json='{"sort":0}',
            code_def="NobleDemo.x86Code",
            meaning_closure_blake3=b"short",
        )
        with self.assertRaises(sdk.NpkgError) as ctx_pin:
            sdk.admit_npkg_v3(
                npkg_v2_bytes,
                base_ndjson,
                [bad_pin],
                lms_pubkey=dummy_pk,
                lms_signature=dummy_sig,
            )
        self.assertEqual(ctx_pin.exception.code, "E_ABI_INVALID_ARG")

        # 5. Live FFI negative control (when libnoble_verify_abi is built): legacy v2 rejected!
        lib_path = sdk.discover_verified_abi_lib()
        if lib_path:
            with self.assertRaises(sdk.NpkgError) as ctx_live:
                sdk.admit_npkg_v3(
                    npkg_v2_bytes,
                    base_ndjson,
                    [stmt],
                    lms_pubkey=dummy_pk,
                    lms_signature=dummy_sig,
                    lib_path=lib_path,
                )
            self.assertNotEqual(ctx_live.exception.code, "OK")


if __name__ == "__main__":
    unittest.main(verbosity=2)
