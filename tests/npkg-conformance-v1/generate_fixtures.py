#!/usr/bin/env python3
"""Deterministic generator for the Canonical Cross-Language `.npkg` Conformance Suite v1.

Generates:
  - tests/npkg-conformance-v1/fixtures/v1_single_isa.npkg
  - tests/npkg-conformance-v1/fixtures/v2_fat_multi_isa.npkg
  - tests/npkg-conformance-v1/fixtures/v1_with_witness.npkg
  - tests/npkg-conformance-v1/manifests/*.json
  - tests/npkg-conformance-v1/conformance_vectors.json

Zero external dependencies: uses Python stdlib + `examples/sdk-python/noble_npkg.py` pure-Python BLAKE3-256.
Guarantees total binary fixtures size < 32,768 bytes and zero host-local paths.
"""

from __future__ import annotations

import json
import os
import struct
import sys
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

SUITE_DIR = Path(__file__).resolve().parent
REPO_ROOT = SUITE_DIR.parent.parent
sys.path.insert(0, str(REPO_ROOT / "examples" / "sdk-python"))

import noble_npkg as sdk  # noqa: E402

FIXTURES_DIR = SUITE_DIR / "fixtures"
MANIFESTS_DIR = SUITE_DIR / "manifests"
VECTORS_PATH = SUITE_DIR / "conformance_vectors.json"
TOOLCHAIN_PINS_PATH = REPO_ROOT / "pins" / "verifier-toolchain.json"

RELEASE_RECEIPT_SCHEMA = "noble-pcc-release-receipt/v2"
RELEASE_RECEIPT_DIGEST_DOMAIN = "noble-pcc-release-receipt-digest/v2"
RELEASE_TRUST_MODEL = "lean4.35+nanoda-8MB+con-ron-verified+leanchecker-paranoid"
RELEASE_NANODA_STACK_BYTES = 8_388_608
SYMBOL_RECEIPT_BUNDLE_SCHEMA = "noble-symbol-receipt-bundle/v1"
SYMBOL_RECEIPT_BUNDLE_DIGEST_DOMAIN = "noble-symbol-receipt-bundle-digest/v1"

ELF_MAGIC = b"\x7fELF"
ELFCLASS64 = 2
ELFDATA2LSB = 1
EV_CURRENT = 1
ET_DYN = 3
EM_X86_64 = 62
ELF64_EHDR_SIZE = 64
ELF64_PHENTSIZE = 56
PF_X = 1
PF_W = 2
PF_R = 4

# Compact ET_DYN layout: PT_LOAD[0] RO @ file 0 / vaddr 0x0, PT_LOAD[1] RX @ file 0x240 / vaddr 0x1240.
# Disjoint 4 KiB virtual pages (page 0 vs page 1), congruent mod 4096, total .so size ~586 bytes.
COMPACT_TEXT_FOFF = 0x240
COMPACT_TEXT_VADDR = 0x1240


def align_up(val: int, align: int) -> int:
    rem = val % align
    return val if rem == 0 else val + (align - rem)


def b3hex(data: bytes) -> str:
    return sdk.blake3_256_hex(data)


def flip_first_hex_nibble(hex_str: str) -> str:
    return ("1" if hex_str[0] == "0" else "0") + hex_str[1:]


def sysv_hash(name: bytes) -> int:
    h = 0
    for b in name:
        h = ((h << 4) + b) & 0xFFFFFFFF
        g = h & 0xF0000000
        if g != 0:
            h ^= g >> 24
        h &= ~g & 0xFFFFFFFF
    return h


def build_compact_et_dyn(
    entries: Sequence[Tuple[str, bytes]],
) -> Tuple[bytes, bytes, List[Tuple[str, int, int]]]:
    """Build a minimal sectionless ET_DYN ELF64 matching LoaderImage<DynamicCarrier> & witness-check."""
    text = bytearray()
    layout: List[Tuple[str, int, int]] = []
    for name, code in entries:
        vaddr = COMPACT_TEXT_VADDR + len(text)
        layout.append((name, vaddr, len(code)))
        text.extend(code)

    dynstr = bytearray(b"\x00")
    str_offs: List[int] = []
    for name, _, _ in layout:
        str_offs.append(len(dynstr))
        dynstr.extend(name.encode("utf-8"))
        dynstr.append(0)

    nsyms = 1 + len(layout)
    dynsym = bytearray(nsyms * 24)
    for idx, (_, vaddr, size) in enumerate(layout):
        base = (idx + 1) * 24
        struct.pack_into("<IBBHQQ", dynsym, base, str_offs[idx], 0x12, 0, 1, vaddr, size)

    nbucket = 5
    buckets = [0] * nbucket
    chains = [0] * nsyms
    for idx, (name, _, _) in enumerate(layout):
        b = sysv_hash(name.encode("utf-8")) % nbucket
        chains[idx + 1] = buckets[b]
        buckets[b] = idx + 1

    hash_buf = bytearray()
    hash_buf.extend(struct.pack("<II", nbucket, nsyms))
    for v in buckets + chains:
        hash_buf.extend(struct.pack("<I", v))

    phoff = ELF64_EHDR_SIZE
    hash_off = align_up(phoff + 4 * ELF64_PHENTSIZE, 8)
    dynsym_off = align_up(hash_off + len(hash_buf), 8)
    dynstr_off = align_up(dynsym_off + len(dynsym), 8)
    dynamic_off = align_up(dynstr_off + len(dynstr), 8)
    dyn_entries = [
        (4, hash_off),
        (5, dynstr_off),
        (6, dynsym_off),
        (10, len(dynstr)),
        (11, 24),
        (0, 0),
    ]
    dyn_sz = len(dyn_entries) * 16
    ro_sz = dynamic_off + dyn_sz
    assert ro_sz <= COMPACT_TEXT_FOFF, f"RO segment ({ro_sz} B) exceeds COMPACT_TEXT_FOFF ({COMPACT_TEXT_FOFF})"

    img = bytearray(COMPACT_TEXT_FOFF + len(text))
    img[0:4] = ELF_MAGIC
    img[4] = ELFCLASS64
    img[5] = ELFDATA2LSB
    img[6] = EV_CURRENT
    struct.pack_into("<HHI", img, 16, ET_DYN, EM_X86_64, EV_CURRENT)
    struct.pack_into("<Q", img, 32, phoff)
    struct.pack_into("<HHH", img, 52, ELF64_EHDR_SIZE, ELF64_PHENTSIZE, 4)

    phdrs = [
        (1, PF_R, 0, 0, ro_sz, 0x1000),
        (1, PF_R | PF_X, COMPACT_TEXT_FOFF, COMPACT_TEXT_VADDR, len(text), 0x1000),
        (2, PF_R, dynamic_off, dynamic_off, dyn_sz, 8),
        (0x6474E551, PF_R | PF_W, 0, 0, 0, 16),
    ]
    for idx, (p_type, p_flags, p_off, p_va, p_sz, p_align) in enumerate(phdrs):
        b = phoff + idx * ELF64_PHENTSIZE
        struct.pack_into("<IIQQQQQQ", img, b, p_type, p_flags, p_off, p_va, p_va, p_sz, p_sz, p_align)

    img[hash_off : hash_off + len(hash_buf)] = hash_buf
    img[dynsym_off : dynsym_off + len(dynsym)] = dynsym
    img[dynstr_off : dynstr_off + len(dynstr)] = dynstr
    for idx, (tag, val) in enumerate(dyn_entries):
        p = dynamic_off + idx * 16
        struct.pack_into("<qQ", img, p, tag, val)
    img[COMPACT_TEXT_FOFF : COMPACT_TEXT_FOFF + len(text)] = text
    return bytes(img), bytes(text), layout


def make_symtab_entry(name: str, offset: int, size: int, stack: int, isa: str) -> bytes:
    e = bytearray(sdk.NPKG_SYMTAB_ENTRY_SIZE)
    nb = name.encode("utf-8")
    ib = isa.encode("utf-8")
    e[0 : len(nb)] = nb
    struct.pack_into("<IIII", e, 64, offset, size, stack, 0)
    e[80 : 80 + len(ib)] = ib
    return bytes(e)


def build_nfat_payload(slices: Sequence[Tuple[int, bytes]]) -> bytes:
    dir_end = sdk.NFAT_PAYLOAD_HEADER_SIZE + len(slices) * sdk.NFAT_SLICE_RECORD_SIZE
    out = bytearray(dir_end)
    out[0:8] = sdk.NFAT_PAYLOAD_MAGIC
    struct.pack_into("<II", out, 8, len(slices), 0)
    for idx, (wire_id, data) in enumerate(slices):
        off = align_up(len(out), 16)
        out.extend(b"\x00" * (off - len(out)))
        out.extend(data)
        rec = sdk.NFAT_PAYLOAD_HEADER_SIZE + idx * sdk.NFAT_SLICE_RECORD_SIZE
        struct.pack_into("<IIQQQ", out, rec, wire_id, 0, off, len(data), 0)
        out[rec + 32 : rec + 64] = sdk.blake3_256(data)
    return bytes(out)


def build_npkg_container(
    *,
    magic: bytes,
    version: int,
    extra_flags: int,
    spec_id: bytes,
    contract_id: bytes,
    abi_id: bytes,
    sym_entries: Sequence[bytes],
    metadata: bytes,
    exec_text: bytes,
    payload: bytes,
    witness: bytes = b"",
) -> Tuple[bytes, Dict[str, int]]:
    symtab = b"".join(sym_entries)
    out = bytearray(sdk.NPKG_HEADER_SIZE)
    symtab_off = len(out)
    out.extend(symtab)
    metadata_off = align_up(len(out), 8)
    out.extend(b"\x00" * (metadata_off - len(out)))
    out.extend(metadata)
    exec_text_off = align_up(len(out), sdk.NPKG_PAGE_SIZE)
    out.extend(b"\x00" * (exec_text_off - len(out)))
    out.extend(exec_text)
    payload_off = align_up(len(out), sdk.NPKG_PAGE_SIZE)
    out.extend(b"\x00" * (payload_off - len(out)))
    out.extend(payload)
    if witness:
        witness_off = align_up(len(out), 8)
        out.extend(b"\x00" * (witness_off - len(out)))
        out.extend(witness)
    else:
        witness_off = 0

    flags = (
        sdk.NPKG_FLAG_HAS_EXEC_TEXT
        | sdk.NPKG_FLAG_ELF_DYN
        | extra_flags
        | (sdk.NPKG_FLAG_HAS_WITNESS if witness else 0)
    )
    payload_b3 = sdk.blake3_256(payload)
    symtab_b3 = sdk.blake3_256(symtab)
    meta_b3 = sdk.blake3_256(metadata)
    exec_b3 = sdk.blake3_256(exec_text)
    witness_b3 = sdk.blake3_256(witness)
    empty_b3 = sdk.blake3_256(b"")

    out[0:8] = magic
    struct.pack_into("<II", out, 8, version, flags)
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
        len(payload),
        exec_text_off,
        len(exec_text),
        witness_off,
        len(witness),
        0,
        0,
        len(out),
        0,
    )
    out[256:288] = symtab_b3
    out[288:320] = meta_b3
    out[320:352] = payload_b3
    out[352:384] = exec_b3
    out[384:416] = witness_b3
    out[416:448] = empty_b3
    out[480:512] = sdk.blake3_256(out[: sdk.NPKG_HEADER_HASH_COVERED])
    offsets = {
        "symtab_off": symtab_off,
        "metadata_off": metadata_off,
        "exec_text_off": exec_text_off,
        "payload_off": payload_off,
        "witness_off": witness_off,
        "total_len": len(out),
    }
    return bytes(out), offsets


def compute_release_receipt_blake3(receipt: Dict[str, Any]) -> str:
    buf = bytearray()
    buf.extend(RELEASE_RECEIPT_DIGEST_DOMAIN.encode("utf-8"))
    buf.append(0)
    for k in (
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
    ):
        s = receipt[k].encode("utf-8")
        buf.extend(struct.pack("<Q", len(s)))
        buf.extend(s)
        buf.append(0)
    buf.extend(struct.pack("<Q", receipt["nanoda_stack_size_bytes"]))
    buf.extend(struct.pack("<Q", receipt["con_ron_declarations_checked"]))
    buf.extend(struct.pack("<Q", len(receipt["axioms"])))
    for ax in receipt["axioms"]:
        ab = ax.encode("utf-8")
        buf.extend(struct.pack("<Q", len(ab)))
        buf.extend(ab)
        buf.append(0)
    return b3hex(bytes(buf))


def compute_symbol_receipt_bundle_blake3(
    schema: str,
    spec_id: str,
    contract_id: str,
    abi_id: str,
    so_blake3: str,
    entries: Sequence[Dict[str, Any]],
) -> str:
    sorted_entries = sorted(entries, key=lambda e: e["symbol_name"])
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
        for field in (
            item["symbol_name"],
            item["spec_id"],
            item["abi_id"],
            item["artifact_blake3"],
            item["stmt_blake3"],
            item["claim_id"],
            item["release_receipt_blake3"],
            item["lms_receipt_signature_hex"] or "",
        ):
            fb = field.encode("utf-8")
            buf.extend(struct.pack("<Q", len(fb)))
            buf.extend(fb)
            buf.append(0)
        buf.append(1 if item["independent_kernel_verified"] else 0)
    return b3hex(bytes(buf))


def build_symbol_receipt_bundle(
    *,
    pins: Dict[str, Any],
    pkg_spec_hex: str,
    contract_hex: str,
    abi_hex: str,
    so_hex: str,
    symbol_name: str,
    symbol_code: bytes,
) -> Tuple[bytes, str]:
    bins = pins["binaries"]
    art_hex = b3hex(symbol_code)
    claim_hex = b3hex(f"conformance-v1:claim:{symbol_name}".encode("utf-8"))
    receipt: Dict[str, Any] = {
        "schema": RELEASE_RECEIPT_SCHEMA,
        "subject_kind": "store_world",
        "trust_model": RELEASE_TRUST_MODEL,
        "artifact_blake3": art_hex,
        "claim_id": claim_hex,
        "source_closure_blake3": b3hex(b"conformance-v1:source-closure"),
        "base_closure_blake3": b3hex(b"conformance-v1:base-closure"),
        "export_blake3": b3hex(b"conformance-v1:export"),
        "lean_binary_sha256": bins["lean"]["sha256"],
        "libleanshared_sha256": bins["libleanshared"]["sha256"],
        "leanexport_sha256": bins["leanexport"]["sha256"],
        "nanoda_sha256": bins["nanoda_bin"]["sha256"],
        "nanoda_stack_size_bytes": RELEASE_NANODA_STACK_BYTES,
        "con_ron_sha256": bins["con_ron"]["sha256"],
        "con_ron_declarations_checked": 1,
        "leanchecker_paranoid_sha256": bins["leanchecker_paranoid"]["sha256"],
        "axioms": [],
        "receipt_blake3": "",
    }
    receipt["receipt_blake3"] = compute_release_receipt_blake3(receipt)
    entry = {
        "symbol_name": symbol_name,
        "spec_id": pkg_spec_hex,
        "abi_id": abi_hex,
        "artifact_blake3": art_hex,
        "stmt_blake3": b3hex(b"conformance-v1:stmt"),
        "claim_id": claim_hex,
        "independent_kernel_verified": True,
        "release_receipt_blake3": receipt["receipt_blake3"],
        "release_receipt": receipt,
        "lms_receipt_signature_hex": None,
    }
    bundle_b3 = compute_symbol_receipt_bundle_blake3(
        SYMBOL_RECEIPT_BUNDLE_SCHEMA,
        pkg_spec_hex,
        contract_hex,
        abi_hex,
        so_hex,
        [entry],
    )
    bundle = {
        "schema": SYMBOL_RECEIPT_BUNDLE_SCHEMA,
        "spec_id": pkg_spec_hex,
        "contract_id": contract_hex,
        "abi_id": abi_hex,
        "so_blake3": so_hex,
        "bundle_blake3": bundle_b3,
        "signature_kind": "none",
        "lms_signature_hex": "",
        "symbols": [entry],
    }
    return json.dumps(bundle, separators=(",", ":")).encode("utf-8"), bundle_b3


def write_json(path: Path, obj: Any, pretty: bool = True) -> None:
    text = (json.dumps(obj, indent=2) if pretty else json.dumps(obj, separators=(",", ":"))) + "\n"
    path.write_text(text, encoding="utf-8")


def main() -> None:
    FIXTURES_DIR.mkdir(parents=True, exist_ok=True)
    MANIFESTS_DIR.mkdir(parents=True, exist_ok=True)
    toolchain_pins = json.loads(TOOLCHAIN_PINS_PATH.read_text(encoding="utf-8"))

    # Real SysV x86_64 and AAPCS64 machine bytes
    x86_add = bytes([0x89, 0xF8, 0x01, 0xF0, 0xC3])  # mov eax, edi; add eax, esi; ret
    x86_sub = bytes([0x89, 0xF8, 0x29, 0xF0, 0xC3])  # mov eax, edi; sub eax, esi; ret
    arm_add = bytes([0x00, 0x00, 0x01, 0x0B, 0xC0, 0x03, 0x5F, 0xD6])  # add w0, w0, w1; ret

    # ------------------------------------------------------------------
    # Fixture 1: v1_single_isa.npkg (2 symbols, real ET_DYN ELF64, no witness)
    # ------------------------------------------------------------------
    v1_spec = sdk.blake3_256(b"noble-conformance-v1/single-isa/spec")
    v1_contract = sdk.blake3_256(b"noble-conformance-v1/single-isa/contract")
    v1_abi = sdk.blake3_256(b"noble-conformance-v1/single-isa/abi")
    v1_so, v1_text, v1_layout = build_compact_et_dyn(
        [("noble_add_u32", x86_add), ("noble_sub_u32", x86_sub)]
    )
    v1_syms = [
        make_symtab_entry("noble_add_u32", 0, len(x86_add), 0, "x86_64-baseline"),
        make_symtab_entry("noble_sub_u32", len(x86_add), len(x86_sub), 0, "x86_64-baseline"),
    ]
    v1_meta = json.dumps(
        {
            "schema": "npkg-metadata/v1",
            "package_name": "libnoble_conformance_v1.so",
            "spec_id": v1_spec.hex(),
            "contract_id": v1_contract.hex(),
            "abi_id": v1_abi.hex(),
            "text_vaddr": COMPACT_TEXT_VADDR,
        },
        separators=(",", ":"),
    ).encode("utf-8")
    v1_bytes, v1_offs = build_npkg_container(
        magic=sdk.NPKG_MAGIC_V1,
        version=sdk.NPKG_VERSION_V1,
        extra_flags=0,
        spec_id=v1_spec,
        contract_id=v1_contract,
        abi_id=v1_abi,
        sym_entries=v1_syms,
        metadata=v1_meta,
        exec_text=v1_text,
        payload=v1_so,
    )
    (FIXTURES_DIR / "v1_single_isa.npkg").write_bytes(v1_bytes)

    # ------------------------------------------------------------------
    # Fixture 2: v2_fat_multi_isa.npkg (NFAT x86_64-baseline + aarch64-neon)
    # ------------------------------------------------------------------
    v2_spec = sdk.blake3_256(b"noble-conformance-v1/fat-multi-isa/spec")
    v2_contract = sdk.blake3_256(b"noble-conformance-v1/fat-multi-isa/contract")
    v2_abi = sdk.blake3_256(b"noble-conformance-v1/fat-multi-isa/abi")
    v2_exec = bytearray(16 + len(arm_add))
    v2_exec[0 : len(x86_add)] = x86_add
    v2_exec[16 : 16 + len(arm_add)] = arm_add
    v2_exec_bytes = bytes(v2_exec)
    v2_syms = [
        make_symtab_entry("noble_add_u32", 0, len(x86_add), 0, "x86_64-baseline"),
        make_symtab_entry("noble_add_u32", 16, len(arm_add), 0, "aarch64-neon"),
    ]
    v2_x86_so, _, _ = build_compact_et_dyn([("noble_add_u32", x86_add)])
    v2_nfat = build_nfat_payload(
        [
            (3, v2_x86_so),
            (4, arm_add),
        ]
    )
    v2_meta = json.dumps(
        {
            "schema": "npkg-fat-metadata/v1",
            "package_name": "libnoble_conformance_fat.npkg",
            "spec_id": v2_spec.hex(),
            "contract_id": v2_contract.hex(),
            "abi_id": v2_abi.hex(),
        },
        separators=(",", ":"),
    ).encode("utf-8")
    v2_bytes, v2_offs = build_npkg_container(
        magic=sdk.NPKG_MAGIC_V2,
        version=sdk.NPKG_VERSION_V2,
        extra_flags=sdk.NPKG_FLAG_FAT_MULTI_ISA,
        spec_id=v2_spec,
        contract_id=v2_contract,
        abi_id=v2_abi,
        sym_entries=v2_syms,
        metadata=v2_meta,
        exec_text=v2_exec_bytes,
        payload=v2_nfat,
    )
    (FIXTURES_DIR / "v2_fat_multi_isa.npkg").write_bytes(v2_bytes)

    # ------------------------------------------------------------------
    # Fixture 3: v1_with_witness.npkg (1 symbol, real ET_DYN ELF64 + real symbol-receipt-bundle/v1)
    # ------------------------------------------------------------------
    vw_spec = sdk.blake3_256(b"noble-conformance-v1/v1-witness/spec")
    vw_contract = sdk.blake3_256(b"noble-conformance-v1/v1-witness/contract")
    vw_abi = sdk.blake3_256(b"noble-conformance-v1/v1-witness/abi")
    vw_so, vw_text, _ = build_compact_et_dyn([("noble_add_u32", x86_add)])
    vw_witness, vw_bundle_b3 = build_symbol_receipt_bundle(
        pins=toolchain_pins,
        pkg_spec_hex=vw_spec.hex(),
        contract_hex=vw_contract.hex(),
        abi_hex=vw_abi.hex(),
        so_hex=b3hex(vw_so),
        symbol_name="noble_add_u32",
        symbol_code=x86_add,
    )
    vw_raw_witness_b3 = b3hex(vw_witness)
    assert vw_bundle_b3 != vw_raw_witness_b3
    vw_syms = [make_symtab_entry("noble_add_u32", 0, len(x86_add), 0, "x86_64-baseline")]
    vw_meta = json.dumps(
        {
            "schema": "npkg-metadata/v1",
            "package_name": "libnoble_conformance_witness.so",
            "spec_id": vw_spec.hex(),
            "contract_id": vw_contract.hex(),
            "abi_id": vw_abi.hex(),
            "text_vaddr": COMPACT_TEXT_VADDR,
        },
        separators=(",", ":"),
    ).encode("utf-8")
    vw_bytes, vw_offs = build_npkg_container(
        magic=sdk.NPKG_MAGIC_V1,
        version=sdk.NPKG_VERSION_V1,
        extra_flags=0,
        spec_id=vw_spec,
        contract_id=vw_contract,
        abi_id=vw_abi,
        sym_entries=vw_syms,
        metadata=vw_meta,
        exec_text=vw_text,
        payload=vw_so,
        witness=vw_witness,
    )
    (FIXTURES_DIR / "v1_with_witness.npkg").write_bytes(vw_bytes)

    total_fixture_bytes = sum(p.stat().st_size for p in FIXTURES_DIR.glob("*.npkg"))
    assert total_fixture_bytes < 32768, f"fixtures exceed 32 KB: {total_fixture_bytes} B"

    # ------------------------------------------------------------------
    # Manifests
    # ------------------------------------------------------------------
    x86_add_b3 = b3hex(x86_add)
    x86_sub_b3 = b3hex(x86_sub)
    arm_add_b3 = b3hex(arm_add)

    write_json(
        MANIFESTS_DIR / "v1_single_isa_valid.json",
        {
            "schema": "noble-pinned-spec-manifest/v2",
            "witness": "none",
            "abi_id": v1_abi.hex(),
            "contract_id": v1_contract.hex(),
            "symbols": {
                "noble_add_u32": {"artifact_blake3": x86_add_b3, "exec_offset": 0},
                "noble_sub_u32": {"artifact_blake3": x86_sub_b3, "exec_offset": len(x86_add)},
            },
        },
    )
    write_json(
        MANIFESTS_DIR / "v2_fat_x86_64_valid.json",
        {
            "schema": "noble-pinned-spec-manifest/v2",
            "witness": "none",
            "abi_id": v2_abi.hex(),
            "contract_id": v2_contract.hex(),
            "symbols": {
                "noble_add_u32": {"artifact_blake3": x86_add_b3, "exec_offset": 0},
            },
        },
    )
    write_json(
        MANIFESTS_DIR / "v2_fat_aarch64_valid.json",
        {
            "schema": "noble-pinned-spec-manifest/v2",
            "witness": "none",
            "abi_id": v2_abi.hex(),
            "contract_id": v2_contract.hex(),
            "symbols": {
                "noble_add_u32": {"artifact_blake3": arm_add_b3, "exec_offset": 16},
            },
        },
    )
    write_json(
        MANIFESTS_DIR / "v1_witness_default_valid.json",
        {
            "schema": "noble-pinned-spec-manifest/v2",
            "abi_id": vw_abi.hex(),
            "contract_id": vw_contract.hex(),
            "symbols": {
                "noble_add_u32": {
                    "spec_id": vw_spec.hex(),
                    "artifact_blake3": x86_add_b3,
                    "exec_offset": 0,
                }
            },
        },
    )
    write_json(
        MANIFESTS_DIR / "v1_symbol_receipts_bundle_digest.json",
        {
            "schema": "noble-pinned-spec-manifest/v2",
            "witness": "symbol_receipts",
            "symbol_receipts_blake3": vw_bundle_b3,
            "abi_id": vw_abi.hex(),
            "contract_id": vw_contract.hex(),
            "symbols": {
                "noble_add_u32": {
                    "spec_id": vw_spec.hex(),
                    "artifact_blake3": x86_add_b3,
                    "exec_offset": 0,
                }
            },
        },
    )
    write_json(
        MANIFESTS_DIR / "v1_symbol_receipts_raw_digest.json",
        {
            "schema": "noble-pinned-spec-manifest/v2",
            "witness": "symbol_receipts",
            "symbol_receipts_blake3": vw_raw_witness_b3,
            "abi_id": vw_abi.hex(),
            "contract_id": vw_contract.hex(),
            "symbols": {
                "noble_add_u32": {
                    "spec_id": vw_spec.hex(),
                    "artifact_blake3": x86_add_b3,
                    "exec_offset": 0,
                }
            },
        },
    )
    write_json(
        MANIFESTS_DIR / "neg_v1_spec_only.json",
        {
            "schema": "noble-pinned-spec-manifest/v1",
            "symbols": {
                "noble_add_u32": v1_spec.hex(),
                "noble_sub_u32": v1_spec.hex(),
            },
        },
    )
    write_json(
        MANIFESTS_DIR / "neg_missing_symbol.json",
        {
            "schema": "noble-pinned-spec-manifest/v2",
            "witness": "none",
            "abi_id": v1_abi.hex(),
            "contract_id": v1_contract.hex(),
            "symbols": {
                "noble_add_u32": {"artifact_blake3": x86_add_b3, "exec_offset": 0},
                "noble_sub_u32": {"artifact_blake3": x86_sub_b3, "exec_offset": len(x86_add)},
                "noble_missing_fn": {"artifact_blake3": x86_add_b3, "exec_offset": 0},
            },
        },
    )
    write_json(
        MANIFESTS_DIR / "neg_extra_unpinned_symbol.json",
        {
            "schema": "noble-pinned-spec-manifest/v2",
            "witness": "none",
            "abi_id": v1_abi.hex(),
            "contract_id": v1_contract.hex(),
            "symbols": {
                "noble_add_u32": {"artifact_blake3": x86_add_b3, "exec_offset": 0},
            },
        },
    )
    write_json(
        MANIFESTS_DIR / "neg_wrong_exec_offset.json",
        {
            "schema": "noble-pinned-spec-manifest/v2",
            "witness": "none",
            "abi_id": v1_abi.hex(),
            "contract_id": v1_contract.hex(),
            "symbols": {
                "noble_add_u32": {"artifact_blake3": x86_add_b3, "exec_offset": 0},
                "noble_sub_u32": {"artifact_blake3": x86_sub_b3, "exec_offset": 16},
            },
        },
    )
    write_json(
        MANIFESTS_DIR / "neg_wrong_artifact_blake3.json",
        {
            "schema": "noble-pinned-spec-manifest/v2",
            "witness": "none",
            "abi_id": v1_abi.hex(),
            "contract_id": v1_contract.hex(),
            "symbols": {
                "noble_add_u32": {
                    "artifact_blake3": flip_first_hex_nibble(x86_add_b3),
                    "exec_offset": 0,
                },
                "noble_sub_u32": {"artifact_blake3": x86_sub_b3, "exec_offset": len(x86_add)},
            },
        },
    )
    write_json(
        MANIFESTS_DIR / "neg_wrong_spec_id.json",
        {
            "schema": "noble-pinned-spec-manifest/v2",
            "abi_id": vw_abi.hex(),
            "contract_id": vw_contract.hex(),
            "symbols": {
                "noble_add_u32": {
                    "spec_id": flip_first_hex_nibble(vw_spec.hex()),
                    "artifact_blake3": x86_add_b3,
                    "exec_offset": 0,
                }
            },
        },
    )
    write_json(
        MANIFESTS_DIR / "neg_symbol_receipts_empty_witness.json",
        {
            "schema": "noble-pinned-spec-manifest/v2",
            "witness": "symbol_receipts",
            "symbol_receipts_blake3": b3hex(b"expected-non-empty-receipts"),
            "abi_id": v1_abi.hex(),
            "contract_id": v1_contract.hex(),
            "symbols": {
                "noble_add_u32": {
                    "spec_id": v1_spec.hex(),
                    "artifact_blake3": x86_add_b3,
                    "exec_offset": 0,
                },
                "noble_sub_u32": {
                    "spec_id": v1_spec.hex(),
                    "artifact_blake3": x86_sub_b3,
                    "exec_offset": len(x86_add),
                },
            },
        },
    )
    write_json(
        MANIFESTS_DIR / "neg_symbol_receipts_bad_digest.json",
        {
            "schema": "noble-pinned-spec-manifest/v2",
            "witness": "symbol_receipts",
            "symbol_receipts_blake3": "ff" * 32,
            "abi_id": vw_abi.hex(),
            "contract_id": vw_contract.hex(),
            "symbols": {
                "noble_add_u32": {
                    "spec_id": vw_spec.hex(),
                    "artifact_blake3": x86_add_b3,
                    "exec_offset": 0,
                }
            },
        },
    )
    write_json(
        MANIFESTS_DIR / "neg_witness_none_with_nonempty_witness.json",
        {
            "schema": "noble-pinned-spec-manifest/v2",
            "witness": "none",
            "abi_id": vw_abi.hex(),
            "contract_id": vw_contract.hex(),
            "symbols": {
                "noble_add_u32": {
                    "artifact_blake3": x86_add_b3,
                    "exec_offset": 0,
                }
            },
        },
    )
    # Raw duplicate-key JSON cannot be serialized via dict, write literal text
    (MANIFESTS_DIR / "neg_duplicate_key.json").write_text(
        '{"schema":"noble-pinned-spec-manifest/v2","schema":"noble-pinned-spec-manifest/v2",'
        '"witness":"none","symbols":{"noble_add_u32":{"artifact_blake3":"'
        + x86_add_b3
        + '","exec_offset":0},"noble_sub_u32":{"artifact_blake3":"'
        + x86_sub_b3
        + '","exec_offset":5}}}\n',
        encoding="utf-8",
    )

    all_five = ["noble-verify-core", "noble-witness-check", "sdk-python", "sdk-bun", "sdk-go"]
    hosted_four = ["noble-witness-check", "sdk-python", "sdk-bun", "sdk-go"]

    v1_pin = {
        "spec_id": v1_spec.hex(),
        "exec_text_blake3": b3hex(v1_text),
        "artifact_blake3": b3hex(v1_so),
    }
    v2_pin = {
        "spec_id": v2_spec.hex(),
        "exec_text_blake3": b3hex(v2_exec_bytes),
        "artifact_blake3": b3hex(v2_nfat),
    }
    vw_pin = {
        "spec_id": vw_spec.hex(),
        "exec_text_blake3": b3hex(vw_text),
        "artifact_blake3": b3hex(vw_so),
    }

    dup_meta_json = (
        '{"schema":"npkg-metadata/v1","schema":"npkg-metadata/v1",'
        f'"spec_id":"{v1_spec.hex()}","contract_id":"{v1_contract.hex()}","abi_id":"{v1_abi.hex()}"'
        "}"
    )
    assert len(dup_meta_json.encode("utf-8")) <= len(v1_meta), "dup_meta_json must fit inside v1_meta"

    bad_id_meta_json = json.dumps(
        {
            "schema": "npkg-metadata/v1",
            "package_name": "libnoble_conformance_v1.so",
            "spec_id": flip_first_hex_nibble(v1_spec.hex()),
            "contract_id": v1_contract.hex(),
            "abi_id": v1_abi.hex(),
            "text_vaddr": COMPACT_TEXT_VADDR,
        },
        separators=(",", ":"),
    )
    assert len(bad_id_meta_json.encode("utf-8")) == len(v1_meta), "bad_id_meta_json must match v1_meta len"

    bad_contract_meta_json = json.dumps(
        {
            "schema": "npkg-metadata/v1",
            "package_name": "libnoble_conformance_v1.so",
            "spec_id": v1_spec.hex(),
            "contract_id": flip_first_hex_nibble(v1_contract.hex()),
            "abi_id": v1_abi.hex(),
            "text_vaddr": COMPACT_TEXT_VADDR,
        },
        separators=(",", ":"),
    )
    assert len(bad_contract_meta_json.encode("utf-8")) == len(v1_meta)

    bad_abi_meta_json = json.dumps(
        {
            "schema": "npkg-metadata/v1",
            "package_name": "libnoble_conformance_v1.so",
            "spec_id": v1_spec.hex(),
            "contract_id": v1_contract.hex(),
            "abi_id": flip_first_hex_nibble(v1_abi.hex()),
            "text_vaddr": COMPACT_TEXT_VADDR,
        },
        separators=(",", ":"),
    )
    assert len(bad_abi_meta_json.encode("utf-8")) == len(v1_meta)

    # NFAT geometry for v2_fat_multi_isa.npkg mutations:
    nfat_dir_end = sdk.NFAT_PAYLOAD_HEADER_SIZE + 2 * sdk.NFAT_SLICE_RECORD_SIZE
    nfat_slice0_off = align_up(nfat_dir_end, 16)
    nfat_slice0_end = nfat_slice0_off + len(v2_x86_so)
    nfat_slice1_off = align_up(nfat_slice0_end, 16)
    assert nfat_slice1_off > nfat_slice0_end, "v2_nfat must have inter-slice zero padding"
    nfat_inter_slice_pad_abs_off = v2_offs["payload_off"] + nfat_slice0_end
    assert v2_bytes[nfat_inter_slice_pad_abs_off] == 0

    # Overlap patch for slice 1 record (starts at rec1 + 8: sl_off, sl_len, rsv1, sl_b3):
    # Points slice 1 at [nfat_slice0_off .. nfat_slice0_off + 8), overlapping slice 0 with valid BLAKE3.
    overlap_slice_bytes = v2_nfat[nfat_slice0_off : nfat_slice0_off + 8]
    overlap_rec1_patch = (
        struct.pack("<QQQ", nfat_slice0_off, len(overlap_slice_bytes), 0)
        + sdk.blake3_256(overlap_slice_bytes)
    ).hex()

    vectors: List[Dict[str, Any]] = [
        # --- Positive vectors (5) ---
        {
            "id": "pos_01_v1_single_isa_valid",
            "category": "positive",
            "description": "Valid v1 single-ISA .npkg (2 symbols, real ET_DYN ELF64) with exact v2 manifest pin (witness=none)",
            "npkg_file": "fixtures/v1_single_isa.npkg",
            "manifest_file": "manifests/v1_single_isa_valid.json",
            "target_isa": None,
            "mutation": None,
            "post_auth_lookup_symbol": None,
            "verify_core_pin": v1_pin,
            "expected_accept": True,
            "applicable_verifiers": all_five,
            "expected_error_class": None,
            "verifier_divergences": {},
        },
        {
            "id": "pos_02_v2_fat_multi_isa_x86_64_valid",
            "category": "positive",
            "description": "Valid v2 multi-ISA fat .npkg (NFAT x86_64-baseline + aarch64-neon) selecting x86_64-baseline (5/5 verifiers agree)",
            "npkg_file": "fixtures/v2_fat_multi_isa.npkg",
            "manifest_file": "manifests/v2_fat_x86_64_valid.json",
            "target_isa": "x86_64-baseline",
            "mutation": None,
            "post_auth_lookup_symbol": None,
            "verify_core_pin": v2_pin,
            "expected_accept": True,
            "applicable_verifiers": all_five,
            "expected_error_class": None,
            "verifier_divergences": {},
        },
        {
            "id": "pos_03_v2_fat_multi_isa_aarch64_valid",
            "category": "positive",
            "description": "Valid v2 multi-ISA fat .npkg (NFAT x86_64-baseline + aarch64-neon) selecting aarch64-neon (5/5 verifiers agree)",
            "npkg_file": "fixtures/v2_fat_multi_isa.npkg",
            "manifest_file": "manifests/v2_fat_aarch64_valid.json",
            "target_isa": "aarch64-neon",
            "mutation": None,
            "post_auth_lookup_symbol": None,
            "verify_core_pin": v2_pin,
            "expected_accept": True,
            "applicable_verifiers": all_five,
            "expected_error_class": None,
            "verifier_divergences": {},
        },
        {
            "id": "pos_04_v1_witness_default_receipts_valid",
            "category": "positive",
            "description": "Valid v1 .npkg with non-empty noble-symbol-receipt-bundle/v1 witness under default v2 receipts policy (5/5 verifiers agree)",
            "npkg_file": "fixtures/v1_with_witness.npkg",
            "manifest_file": "manifests/v1_witness_default_valid.json",
            "target_isa": None,
            "mutation": None,
            "post_auth_lookup_symbol": None,
            "verify_core_pin": vw_pin,
            "expected_accept": True,
            "applicable_verifiers": all_five,
            "expected_error_class": None,
            "verifier_divergences": {},
        },
        {
            "id": "pos_05_v1_symbol_receipts_bundle_digest",
            "category": "positive",
            "description": "Valid v1 .npkg with witness=symbol_receipts pinning canonical structured bundle_blake3 (noble-symbol-receipt-bundle-digest/v1; 5/5 verifiers agree)",
            "npkg_file": "fixtures/v1_with_witness.npkg",
            "manifest_file": "manifests/v1_symbol_receipts_bundle_digest.json",
            "target_isa": None,
            "mutation": None,
            "post_auth_lookup_symbol": None,
            "verify_core_pin": vw_pin,
            "expected_accept": True,
            "applicable_verifiers": all_five,
            "expected_error_class": None,
            "verifier_divergences": {},
        },
        # --- Adversarial fail-closed negative controls (25) ---
        {
            "id": "neg_01_flip_1bit_exec_text",
            "category": "negative",
            "description": "1-bit flip inside .text executable payload section",
            "npkg_file": "fixtures/v1_single_isa.npkg",
            "manifest_file": "manifests/v1_single_isa_valid.json",
            "target_isa": None,
            "mutation": {"kind": "xor_byte", "offset": v1_offs["exec_text_off"], "mask": 1},
            "post_auth_lookup_symbol": None,
            "verify_core_pin": v1_pin,
            "expected_accept": False,
            "applicable_verifiers": all_five,
            "expected_error_class": "section_hash_mismatch",
            "verifier_divergences": {},
        },
        {
            "id": "neg_02_flip_1bit_header",
            "category": "negative",
            "description": "1-bit flip inside 512-byte .npkg header (spec_id byte 20)",
            "npkg_file": "fixtures/v1_single_isa.npkg",
            "manifest_file": "manifests/v1_single_isa_valid.json",
            "target_isa": None,
            "mutation": {"kind": "xor_byte", "offset": 20, "mask": 1},
            "post_auth_lookup_symbol": None,
            "verify_core_pin": v1_pin,
            "expected_accept": False,
            "applicable_verifiers": all_five,
            "expected_error_class": "header_hash_mismatch",
            "verifier_divergences": {},
        },
        {
            "id": "neg_03_flip_1bit_nfat_directory",
            "category": "negative",
            "description": "1-bit flip inside NFAT slice directory record (second ISA entry hash)",
            "npkg_file": "fixtures/v2_fat_multi_isa.npkg",
            "manifest_file": "manifests/v2_fat_x86_64_valid.json",
            "target_isa": "x86_64-baseline",
            "mutation": {
                "kind": "xor_byte",
                "offset": v2_offs["payload_off"] + sdk.NFAT_PAYLOAD_HEADER_SIZE + sdk.NFAT_SLICE_RECORD_SIZE + 32,
                "mask": 1,
            },
            "post_auth_lookup_symbol": None,
            "verify_core_pin": v2_pin,
            "expected_accept": False,
            "applicable_verifiers": all_five,
            "expected_error_class": "section_hash_mismatch",
            "verifier_divergences": {},
        },
        {
            "id": "neg_04_flip_1bit_nfat_second_isa_slice",
            "category": "negative",
            "description": "1-bit flip inside NFAT second ISA slice (aarch64-neon) with recomputed outer payload/header hashes -> inner NFAT slice BLAKE3 mismatch",
            "npkg_file": "fixtures/v2_fat_multi_isa.npkg",
            "manifest_file": "manifests/v2_fat_x86_64_valid.json",
            "target_isa": "x86_64-baseline",
            "mutation": {
                "kind": "xor_byte_rehash_outer_payload",
                "offset": v2_offs["total_len"] - 1,
                "mask": 1,
            },
            "post_auth_lookup_symbol": None,
            "verify_core_pin": v2_pin,
            "expected_accept": False,
            "applicable_verifiers": all_five,
            "expected_error_class": "slice_hash_mismatch",
            "verifier_divergences": {},
        },
        {
            "id": "neg_05_v1_spec_only_manifest_rejected",
            "category": "negative",
            "description": "Spec-only noble-pinned-spec-manifest/v1 MUST be rejected fail-closed",
            "npkg_file": "fixtures/v1_single_isa.npkg",
            "manifest_file": "manifests/neg_v1_spec_only.json",
            "target_isa": None,
            "mutation": None,
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": hosted_four,
            "expected_error_class": "v1_manifest_rejected",
            "verifier_divergences": {},
        },
        {
            "id": "neg_06_missing_required_symbol_in_npkg",
            "category": "negative",
            "description": "Manifest pins a required symbol (noble_missing_fn) absent from .npkg",
            "npkg_file": "fixtures/v1_single_isa.npkg",
            "manifest_file": "manifests/neg_missing_symbol.json",
            "target_isa": None,
            "mutation": None,
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": hosted_four,
            "expected_error_class": "symbol_bijection_mismatch",
            "verifier_divergences": {},
        },
        {
            "id": "neg_07_extra_unpinned_symbol_in_npkg",
            "category": "negative",
            "description": ".npkg exports extra unpinned symbol (noble_sub_u32), violating symbol-set bijection",
            "npkg_file": "fixtures/v1_single_isa.npkg",
            "manifest_file": "manifests/neg_extra_unpinned_symbol.json",
            "target_isa": None,
            "mutation": None,
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": hosted_four,
            "expected_error_class": "symbol_bijection_mismatch",
            "verifier_divergences": {},
        },
        {
            "id": "neg_08_wrong_exec_offset_in_manifest",
            "category": "negative",
            "description": "Manifest pins wrong exec_offset (16 instead of 5) for noble_sub_u32",
            "npkg_file": "fixtures/v1_single_isa.npkg",
            "manifest_file": "manifests/neg_wrong_exec_offset.json",
            "target_isa": None,
            "mutation": None,
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": hosted_four,
            "expected_error_class": "pin_offset_mismatch",
            "verifier_divergences": {},
        },
        {
            "id": "neg_09_wrong_artifact_blake3_in_manifest",
            "category": "negative",
            "description": "Wrong artifact_blake3 pin (1 nibble flipped in manifest / keyless pin)",
            "npkg_file": "fixtures/v1_single_isa.npkg",
            "manifest_file": "manifests/neg_wrong_artifact_blake3.json",
            "target_isa": None,
            "mutation": None,
            "post_auth_lookup_symbol": None,
            "verify_core_pin": {
                "spec_id": v1_spec.hex(),
                "exec_text_blake3": b3hex(v1_text),
                "artifact_blake3": flip_first_hex_nibble(b3hex(v1_so)),
            },
            "expected_accept": False,
            "applicable_verifiers": all_five,
            "expected_error_class": "pin_artifact_mismatch",
            "verifier_divergences": {},
        },
        {
            "id": "neg_10_wrong_spec_id_in_manifest",
            "category": "negative",
            "description": "Wrong spec_id pin (1 nibble flipped in manifest / keyless pin)",
            "npkg_file": "fixtures/v1_with_witness.npkg",
            "manifest_file": "manifests/neg_wrong_spec_id.json",
            "target_isa": None,
            "mutation": None,
            "post_auth_lookup_symbol": None,
            "verify_core_pin": {
                "spec_id": flip_first_hex_nibble(vw_spec.hex()),
                "exec_text_blake3": b3hex(vw_text),
                "artifact_blake3": b3hex(vw_so),
            },
            "expected_accept": False,
            "applicable_verifiers": all_five,
            "expected_error_class": "pin_spec_id_mismatch",
            "verifier_divergences": {},
        },
        {
            "id": "neg_11_fat_npkg_without_target_isa",
            "category": "negative",
            "description": "Fat multi-ISA .npkg loaded without explicit target_isa",
            "npkg_file": "fixtures/v2_fat_multi_isa.npkg",
            "manifest_file": "manifests/v2_fat_x86_64_valid.json",
            "target_isa": None,
            "mutation": None,
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": hosted_four,
            "expected_error_class": "target_isa_required",
            "verifier_divergences": {},
        },
        {
            "id": "neg_12_fat_npkg_nonexistent_target_isa",
            "category": "negative",
            "description": "Wrong/nonexistent target_isa (wasm32) requested on x86_64+aarch64 fat .npkg -> E_NPKG_ISA_SLICE_NOT_FOUND",
            "npkg_file": "fixtures/v2_fat_multi_isa.npkg",
            "manifest_file": "manifests/v2_fat_x86_64_valid.json",
            "target_isa": "wasm32",
            "mutation": None,
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": hosted_four,
            "expected_error_class": "isa_slice_not_found",
            "verifier_divergences": {},
        },
        {
            "id": "neg_13_unpinned_symbol_lookup_after_auth",
            "category": "negative",
            "description": "Unpinned symbol lookup attempt (unpinned_smuggled_fn) after authenticated load",
            "npkg_file": "fixtures/v1_single_isa.npkg",
            "manifest_file": "manifests/v1_single_isa_valid.json",
            "target_isa": None,
            "mutation": None,
            "post_auth_lookup_symbol": "unpinned_smuggled_fn",
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": hosted_four,
            "expected_error_class": "unpinned_symbol_lookup",
            "verifier_divergences": {},
        },
        {
            "id": "neg_14_symbol_receipts_empty_witness",
            "category": "negative",
            "description": "Manifest specifies witness=symbol_receipts against container with witness_len == 0",
            "npkg_file": "fixtures/v1_single_isa.npkg",
            "manifest_file": "manifests/neg_symbol_receipts_empty_witness.json",
            "target_isa": None,
            "mutation": None,
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": hosted_four,
            "expected_error_class": "witness_missing",
            "verifier_divergences": {},
        },
        {
            "id": "neg_15_symbol_receipts_tampered_witness_bytes",
            "category": "negative",
            "description": "1-bit flip inside container witness section bytes -> container section BLAKE3 mismatch",
            "npkg_file": "fixtures/v1_with_witness.npkg",
            "manifest_file": "manifests/v1_witness_default_valid.json",
            "target_isa": None,
            "mutation": {"kind": "xor_byte", "offset": vw_offs["total_len"] - 2, "mask": 1},
            "post_auth_lookup_symbol": None,
            "verify_core_pin": vw_pin,
            "expected_accept": False,
            "applicable_verifiers": all_five,
            "expected_error_class": "section_hash_mismatch",
            "verifier_divergences": {},
        },
        {
            "id": "neg_16_symbol_receipts_blake3_mismatch",
            "category": "negative",
            "description": "witness=symbol_receipts with mismatched symbol_receipts_blake3 pin against intact witness container",
            "npkg_file": "fixtures/v1_with_witness.npkg",
            "manifest_file": "manifests/neg_symbol_receipts_bad_digest.json",
            "target_isa": None,
            "mutation": None,
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": hosted_four,
            "expected_error_class": "witness_hash_mismatch",
            "verifier_divergences": {},
        },
        {
            "id": "neg_17_duplicate_json_key_in_manifest",
            "category": "negative",
            "description": "Duplicate JSON key (schema) in noble-pinned-spec-manifest/v2",
            "npkg_file": "fixtures/v1_single_isa.npkg",
            "manifest_file": "manifests/neg_duplicate_key.json",
            "target_isa": None,
            "mutation": None,
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": hosted_four,
            "expected_error_class": "duplicate_json_key",
            "verifier_divergences": {},
        },
        {
            "id": "neg_18_truncated_npkg_lt_512",
            "category": "negative",
            "description": "Truncated .npkg container (< 512-byte header: 256 bytes)",
            "npkg_file": "fixtures/v1_single_isa.npkg",
            "manifest_file": "manifests/v1_single_isa_valid.json",
            "target_isa": None,
            "mutation": {"kind": "truncate", "len": 256},
            "post_auth_lookup_symbol": None,
            "verify_core_pin": v1_pin,
            "expected_accept": False,
            "applicable_verifiers": all_five,
            "expected_error_class": "too_short",
            "verifier_divergences": {},
        },
        {
            "id": "neg_19_trailing_garbage_appended",
            "category": "negative",
            "description": "4 trailing garbage bytes (0xdeadbeef) appended after end of valid .npkg",
            "npkg_file": "fixtures/v1_single_isa.npkg",
            "manifest_file": "manifests/v1_single_isa_valid.json",
            "target_isa": None,
            "mutation": {"kind": "append_hex", "bytes_hex": "deadbeef"},
            "post_auth_lookup_symbol": None,
            "verify_core_pin": v1_pin,
            "expected_accept": False,
            "applicable_verifiers": all_five,
            "expected_error_class": "length_mismatch",
            "verifier_divergences": {},
        },
        {
            "id": "neg_20_bad_magic_bytes",
            "category": "negative",
            "description": "Invalid .npkg header magic bytes (NOPE instead of NPKG)",
            "npkg_file": "fixtures/v1_single_isa.npkg",
            "manifest_file": "manifests/v1_single_isa_valid.json",
            "target_isa": None,
            "mutation": {"kind": "overwrite_hex", "offset": 0, "bytes_hex": "4e4f5045"},
            "post_auth_lookup_symbol": None,
            "verify_core_pin": v1_pin,
            "expected_accept": False,
            "applicable_verifiers": all_five,
            "expected_error_class": "bad_magic",
            "verifier_divergences": {},
        },
        {
            "id": "neg_21_zero_padding_gap_tamper",
            "category": "negative",
            "description": "1-bit flip in zero-padding gap immediately preceding exec_text (offset 4095)",
            "npkg_file": "fixtures/v1_single_isa.npkg",
            "manifest_file": "manifests/v1_single_isa_valid.json",
            "target_isa": None,
            "mutation": {"kind": "xor_byte", "offset": v1_offs["exec_text_off"] - 1, "mask": 1},
            "post_auth_lookup_symbol": None,
            "verify_core_pin": v1_pin,
            "expected_accept": False,
            "applicable_verifiers": all_five,
            "expected_error_class": "padding_tamper",
            "verifier_divergences": {},
        },
        {
            "id": "neg_22_symbol_receipts_raw_section_digest_rejected",
            "category": "negative",
            "description": "witness=symbol_receipts pinning raw BLAKE3(witness_bytes) instead of structured bundle_blake3 MUST be rejected fail-closed (D1 closed)",
            "npkg_file": "fixtures/v1_with_witness.npkg",
            "manifest_file": "manifests/v1_symbol_receipts_raw_digest.json",
            "target_isa": None,
            "mutation": None,
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": hosted_four,
            "expected_error_class": "witness_hash_mismatch",
            "verifier_divergences": {},
        },
        {
            "id": "neg_23_witness_none_rejects_nonempty_witness",
            "category": "negative",
            "description": "manifest witness=none against container carrying non-empty witness section MUST fail closed (D3 closed)",
            "npkg_file": "fixtures/v1_with_witness.npkg",
            "manifest_file": "manifests/neg_witness_none_with_nonempty_witness.json",
            "target_isa": None,
            "mutation": None,
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": hosted_four,
            "expected_error_class": "unexpected_witness",
            "verifier_divergences": {},
        },
        {
            "id": "neg_24_metadata_duplicate_json_key_rejected",
            "category": "negative",
            "description": "Duplicate JSON key inside .npkg metadata section (with recomputed metadata/header BLAKE3) MUST fail closed (D3 closed)",
            "npkg_file": "fixtures/v1_single_isa.npkg",
            "manifest_file": "manifests/v1_single_isa_valid.json",
            "target_isa": None,
            "mutation": {
                "kind": "overwrite_metadata_rehash",
                "metadata_json": dup_meta_json,
            },
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": hosted_four,
            "expected_error_class": "duplicate_json_key",
            "verifier_divergences": {},
        },
        {
            "id": "neg_25_metadata_spec_id_mismatch_rejected",
            "category": "negative",
            "description": "Mismatched spec_id inside .npkg metadata JSON vs container header (with recomputed metadata/header BLAKE3) MUST fail closed (D3 closed)",
            "npkg_file": "fixtures/v1_single_isa.npkg",
            "manifest_file": "manifests/v1_single_isa_valid.json",
            "target_isa": None,
            "mutation": {
                "kind": "overwrite_metadata_rehash",
                "metadata_json": bad_id_meta_json,
            },
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": hosted_four,
            "expected_error_class": "metadata_id_mismatch",
            "verifier_divergences": {},
        },
        {
            "id": "neg_26_metadata_missing_required_ids_rejected",
            "category": "negative",
            "description": "Missing spec_id/contract_id/abi_id inside .npkg metadata JSON (with recomputed metadata/header BLAKE3) MUST fail closed across all 4 hosted verifiers",
            "npkg_file": "fixtures/v1_single_isa.npkg",
            "manifest_file": "manifests/v1_single_isa_valid.json",
            "target_isa": None,
            "mutation": {
                "kind": "overwrite_metadata_rehash",
                "metadata_json": '{"schema":"npkg-metadata/v1","package_name":"missing_ids.so"}',
            },
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": hosted_four,
            "expected_error_class": "invalid_metadata",
            "verifier_divergences": {},
        },
        # --- Wave 53 Track D2 P0/P1 & NFAT/ELF structural edge cases (13) ---
        {
            "id": "neg_27_fat_corrupted_elf_stub_rejected",
            "category": "negative",
            "description": "Corrupted \\x7fELF NFAT slice (EI_CLASS=0xff) with recomputed valid NFAT slice + outer payload + header BLAKE3 MUST fail closed",
            "npkg_file": "fixtures/v2_fat_multi_isa.npkg",
            "manifest_file": "manifests/v2_fat_x86_64_valid.json",
            "target_isa": "x86_64-baseline",
            "mutation": {
                "kind": "overwrite_nfat_slice_hex_rehash",
                "slice_index": 0,
                "slice_rel_offset": 4,
                "bytes_hex": "ff",
            },
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": hosted_four,
            "expected_error_class": "invalid_elf_slice",
            "verifier_divergences": {},
        },
        {
            "id": "neg_28_fat_split_brain_elf_exec_text_rejected",
            "category": "negative",
            "description": "Split-brain ELF NFAT slice: mutated PF_X byte in slice 0 with recomputed valid NFAT + outer hashes while exec_text unchanged MUST fail closed",
            "npkg_file": "fixtures/v2_fat_multi_isa.npkg",
            "manifest_file": "manifests/v2_fat_x86_64_valid.json",
            "target_isa": "x86_64-baseline",
            "mutation": {
                "kind": "overwrite_nfat_slice_hex_rehash",
                "slice_index": 0,
                "slice_rel_offset": COMPACT_TEXT_FOFF,
                "bytes_hex": f"{(x86_add[0] ^ 1):02x}",
            },
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": hosted_four,
            "expected_error_class": "exec_text_mismatch",
            "verifier_divergences": {},
        },
        {
            "id": "neg_29_fat_split_brain_raw_isa_exec_text_rejected",
            "category": "negative",
            "description": "Split-brain raw ISA NFAT slice: mutated aarch64-neon slice 1 with recomputed valid NFAT + outer hashes while exec_text unchanged MUST fail closed",
            "npkg_file": "fixtures/v2_fat_multi_isa.npkg",
            "manifest_file": "manifests/v2_fat_aarch64_valid.json",
            "target_isa": "aarch64-neon",
            "mutation": {
                "kind": "overwrite_nfat_slice_hex_rehash",
                "slice_index": 1,
                "slice_rel_offset": 0,
                "bytes_hex": f"{(arm_add[0] ^ 0xFF):02x}",
            },
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": hosted_four,
            "expected_error_class": "exec_text_mismatch",
            "verifier_divergences": {},
        },
        {
            "id": "neg_30_nfat_duplicate_isa_wire_id_rejected",
            "category": "negative",
            "description": "Duplicate x86_64-baseline wire_id (3) in NFAT slice directory with valid outer payload/header hashes MUST fail closed across all 5 verifiers",
            "npkg_file": "fixtures/v2_fat_multi_isa.npkg",
            "manifest_file": "manifests/v2_fat_x86_64_valid.json",
            "target_isa": "x86_64-baseline",
            "mutation": {
                "kind": "overwrite_hex_rehash_outer_payload",
                "offset": v2_offs["payload_off"] + sdk.NFAT_PAYLOAD_HEADER_SIZE + sdk.NFAT_SLICE_RECORD_SIZE,
                "bytes_hex": "03000000",
            },
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": all_five,
            "expected_error_class": "duplicate_isa_profile",
            "verifier_divergences": {},
        },
        {
            "id": "neg_31_nfat_nonzero_inter_slice_padding_rejected",
            "category": "negative",
            "description": "Non-zero padding byte between NFAT slices 0 and 1 with valid inner slice + outer payload/header hashes MUST fail closed across all 5 verifiers",
            "npkg_file": "fixtures/v2_fat_multi_isa.npkg",
            "manifest_file": "manifests/v2_fat_x86_64_valid.json",
            "target_isa": "x86_64-baseline",
            "mutation": {
                "kind": "xor_byte_rehash_outer_payload",
                "offset": nfat_inter_slice_pad_abs_off,
                "mask": 1,
            },
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": all_five,
            "expected_error_class": "padding_tamper",
            "verifier_divergences": {},
        },
        {
            "id": "neg_32_nfat_overlapping_slices_rejected",
            "category": "negative",
            "description": "NFAT slice 1 overlaps slice 0 in directory with recomputed valid slice + outer payload/header hashes MUST fail closed across all 5 verifiers",
            "npkg_file": "fixtures/v2_fat_multi_isa.npkg",
            "manifest_file": "manifests/v2_fat_x86_64_valid.json",
            "target_isa": "x86_64-baseline",
            "mutation": {
                "kind": "overwrite_hex_rehash_outer_payload",
                "offset": v2_offs["payload_off"] + sdk.NFAT_PAYLOAD_HEADER_SIZE + sdk.NFAT_SLICE_RECORD_SIZE + 8,
                "bytes_hex": overlap_rec1_patch,
            },
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": all_five,
            "expected_error_class": "overlap",
            "verifier_divergences": {},
        },
        {
            "id": "neg_33_nfat_zero_slices_rejected",
            "category": "negative",
            "description": "NFAT directory declaring slice_count == 0 with recomputed valid outer payload/header hashes MUST fail closed across all 5 verifiers",
            "npkg_file": "fixtures/v2_fat_multi_isa.npkg",
            "manifest_file": "manifests/v2_fat_x86_64_valid.json",
            "target_isa": "x86_64-baseline",
            "mutation": {
                "kind": "overwrite_hex_rehash_outer_payload",
                "offset": v2_offs["payload_off"] + 8,
                "bytes_hex": "00000000",
            },
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": all_five,
            "expected_error_class": "invalid_fat",
            "verifier_divergences": {},
        },
        {
            "id": "neg_34_metadata_contract_id_mismatch_rejected",
            "category": "negative",
            "description": "Mismatched contract_id inside .npkg metadata JSON vs container header (with recomputed metadata/header BLAKE3) MUST fail closed",
            "npkg_file": "fixtures/v1_single_isa.npkg",
            "manifest_file": "manifests/v1_single_isa_valid.json",
            "target_isa": None,
            "mutation": {
                "kind": "overwrite_metadata_rehash",
                "metadata_json": bad_contract_meta_json,
            },
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": hosted_four,
            "expected_error_class": "metadata_id_mismatch",
            "verifier_divergences": {},
        },
        {
            "id": "neg_35_metadata_abi_id_mismatch_rejected",
            "category": "negative",
            "description": "Mismatched abi_id inside .npkg metadata JSON vs container header (with recomputed metadata/header BLAKE3) MUST fail closed",
            "npkg_file": "fixtures/v1_single_isa.npkg",
            "manifest_file": "manifests/v1_single_isa_valid.json",
            "target_isa": None,
            "mutation": {
                "kind": "overwrite_metadata_rehash",
                "metadata_json": bad_abi_meta_json,
            },
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": hosted_four,
            "expected_error_class": "metadata_id_mismatch",
            "verifier_divergences": {},
        },
        {
            "id": "neg_36_fat_unsupported_elf_machine_rejected",
            "category": "negative",
            "description": "Unsupported ELF64 e_machine (EM_AARCH64=183 instead of EM_X86_64=62) in NFAT ELF slice with valid recomputed hashes MUST fail closed (parse_elf64_header enforces EM_X86_64)",
            "npkg_file": "fixtures/v2_fat_multi_isa.npkg",
            "manifest_file": "manifests/v2_fat_x86_64_valid.json",
            "target_isa": "x86_64-baseline",
            "mutation": {
                "kind": "overwrite_nfat_slice_hex_rehash",
                "slice_index": 0,
                "slice_rel_offset": 18,
                "bytes_hex": "b700",
            },
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": hosted_four,
            "expected_error_class": "invalid_elf_slice",
            "verifier_divergences": {},
        },
        {
            "id": "neg_37_single_isa_split_brain_elf_exec_text_rejected",
            "category": "negative",
            "description": "Split-brain single-ISA ELF payload: mutated PF_X byte with recomputed outer payload/header hashes while exec_text unchanged MUST fail closed",
            "npkg_file": "fixtures/v1_single_isa.npkg",
            "manifest_file": "manifests/v1_single_isa_valid.json",
            "target_isa": None,
            "mutation": {
                "kind": "xor_byte_rehash_outer_payload",
                "offset": v1_offs["payload_off"] + COMPACT_TEXT_FOFF,
                "mask": 1,
            },
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": hosted_four,
            "expected_error_class": "exec_text_mismatch",
            "verifier_divergences": {},
        },
        {
            "id": "neg_38_v2_missing_fat_flag_rejected",
            "category": "negative",
            "description": ".npkg v2 header with NPKG_FLAG_FAT_MULTI_ISA cleared and recomputed header BLAKE3 MUST fail closed across all 5 verifiers",
            "npkg_file": "fixtures/v2_fat_multi_isa.npkg",
            "manifest_file": "manifests/v2_fat_x86_64_valid.json",
            "target_isa": "x86_64-baseline",
            "mutation": {
                "kind": "xor_header_rehash",
                "offset": 12,
                "mask": sdk.NPKG_FLAG_FAT_MULTI_ISA,
            },
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": all_five,
            "expected_error_class": "flag_mismatch",
            "verifier_divergences": {},
        },
        {
            "id": "neg_39_nonzero_header_reserved_rejected",
            "category": "negative",
            "description": "Non-zero header reserved_zero byte (offset 248) with recomputed header BLAKE3 MUST fail closed across all 5 verifiers",
            "npkg_file": "fixtures/v1_single_isa.npkg",
            "manifest_file": "manifests/v1_single_isa_valid.json",
            "target_isa": None,
            "mutation": {
                "kind": "xor_header_rehash",
                "offset": 248,
                "mask": 1,
            },
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": all_five,
            "expected_error_class": "nonzero_reserved",
            "verifier_divergences": {},
        },
        {
            "id": "neg_40_nfat_out_of_order_slices_rejected",
            "category": "negative",
            "description": "Swapped NFAT directory entries (descending slice offsets with valid per-slice and outer BLAKE3 hashes) MUST fail closed across all 5 verifiers",
            "npkg_file": "fixtures/v2_fat_multi_isa.npkg",
            "manifest_file": "manifests/v2_fat_x86_64_valid.json",
            "target_isa": "x86_64-baseline",
            "mutation": {
                "kind": "overwrite_hex_rehash_outer_payload",
                "offset": v2_offs["payload_off"] + sdk.NFAT_PAYLOAD_HEADER_SIZE,
                "bytes_hex": (
                    v2_nfat[
                        sdk.NFAT_PAYLOAD_HEADER_SIZE + sdk.NFAT_SLICE_RECORD_SIZE : sdk.NFAT_PAYLOAD_HEADER_SIZE
                        + 2 * sdk.NFAT_SLICE_RECORD_SIZE
                    ]
                    + v2_nfat[
                        sdk.NFAT_PAYLOAD_HEADER_SIZE : sdk.NFAT_PAYLOAD_HEADER_SIZE + sdk.NFAT_SLICE_RECORD_SIZE
                    ]
                ).hex(),
            },
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": all_five,
            "expected_error_class": "overlap",
            "verifier_divergences": {},
        },
        {
            "id": "neg_41_nfat_unaligned_slice_offset_rejected",
            "category": "negative",
            "description": "NFAT slice offset not 8-byte aligned (sl_off % 8 == 4 with valid slice and outer BLAKE3 hashes) MUST fail closed across all 5 verifiers",
            "npkg_file": "fixtures/v2_fat_multi_isa.npkg",
            "manifest_file": "manifests/v2_fat_aarch64_valid.json",
            "target_isa": "aarch64-neon",
            "mutation": {
                "kind": "overwrite_hex_rehash_outer_payload",
                "offset": v2_offs["payload_off"] + sdk.NFAT_PAYLOAD_HEADER_SIZE + sdk.NFAT_SLICE_RECORD_SIZE,
                "bytes_hex": (
                    struct.pack(
                        "<IIQQQ",
                        4,
                        0,
                        struct.unpack_from(
                            "<Q",
                            v2_nfat,
                            sdk.NFAT_PAYLOAD_HEADER_SIZE + sdk.NFAT_SLICE_RECORD_SIZE + 8,
                        )[0]
                        + 4,
                        4,
                        0,
                    )
                    + sdk.blake3_256(arm_add[4:8])
                ).hex(),
            },
            "post_auth_lookup_symbol": None,
            "verify_core_pin": None,
            "expected_accept": False,
            "applicable_verifiers": all_five,
            "expected_error_class": "unaligned_section",
            "verifier_divergences": {},
        },
    ]

    suite_doc = {
        "schema": "noble-npkg-conformance-vectors/v1",
        "scope_card_boundary": (
            "Per docs/SCOPE_CARD.md: noble-verify-core (#![no_std]) authenticates whole-container "
            "structure, NFAT multi-ISA slices, and whole-text keyless BLAKE3 / LMS / HSS pins; "
            "hosted verifiers (noble-witness-check, sdk-python, sdk-bun, sdk-go) additionally "
            "enforce noble-pinned-spec-manifest/v2 per-symbol exact code & offset pins, canonical "
            "noble-symbol-receipt-bundle-digest/v1 witness verification, strict metadata JSON, and "
            "symbol-set bijection. Keyless pin verification yields trust_level=authenticated_pinned_code "
            "(lean_proof_replayed=false), NOT Lean 4.35 proof replay."
        ),
        "verifiers": all_five,
        "fixtures_total_bytes": total_fixture_bytes,
        "known_divergences": [],
        "vectors": vectors,
    }
    write_json(VECTORS_PATH, suite_doc, pretty=True)
    print(
        f"Generated {len(vectors)} conformance vectors; "
        f"fixtures total = {total_fixture_bytes} bytes (< 32768 B)."
    )


if __name__ == "__main__":
    main()
