import { describe, expect, test } from "bun:test";
import {
  AdmittedNpkgHandle,
  admitNpkgV3,
  abiStatusCodeString,
  getVerifiedAbiLib,
  openAdmittedNpkg,
  blake3_256,
  blake3_256Hex,
  CODE_LAYOUT_FLAT_U8,
  computeSymbolReceiptBundleBlake3Hex,
  discoverVerifiedAbiLib,
  HONEST_TRUST_LEVEL,
  ISA_NAME_TO_WIRE_ID,
  ISA_WIRE_ID_TO_NAME,
  lookupAuthenticatedSymbol,
  NFAT_PAYLOAD_HEADER_SIZE,
  NFAT_PAYLOAD_MAGIC,
  NFAT_SLICE_RECORD_SIZE,
  NOBLE_EXPECTED_STMT_DESC_SIZE,
  NPKG_FLAG_ELF_DYN,
  NPKG_FLAG_FAT_MULTI_ISA,
  NPKG_FLAG_HAS_EXEC_TEXT,
  NPKG_FLAG_HAS_WITNESS,
  NPKG_HEADER_HASH_COVERED,
  NPKG_HEADER_SIZE,
  NPKG_MAGIC_V2,
  NPKG_PAGE_SIZE,
  NPKG_SYMTAB_ENTRY_SIZE,
  NPKG_VERSION_V2,
  NpkgError,
  SCHEMA_PINNED_SPEC_MANIFEST_V1,
  SCHEMA_PINNED_SPEC_MANIFEST_V2,
  selectIsaSlice,
  SYMBOL_RECEIPT_BUNDLE_SCHEMA,
  toHex,
  verifyNpkgStructural,
  verifyNpkgV3ViaVerifiedAbi,
  verifyNpkgWithPinnedManifest,
} from "./noble_npkg";

function alignUp(val: number, align: number): number {
  const rem = val % align;
  return rem === 0 ? val : val + (align - rem);
}

function makeSymtabEntry(
  name: string,
  offset: number,
  size: number,
  stack: number,
  isa: string
): Uint8Array {
  const out = new Uint8Array(NPKG_SYMTAB_ENTRY_SIZE);
  const enc = new TextEncoder();
  out.set(enc.encode(name), 0);
  const dv = new DataView(out.buffer);
  dv.setUint32(64, offset, true);
  dv.setUint32(68, size, true);
  dv.setUint32(72, stack, true);
  dv.setUint32(76, 0, true);
  out.set(enc.encode(isa), 80);
  return out;
}

function buildNfatPayload(slices: Array<[number, Uint8Array]>): Uint8Array {
  const dirEnd = NFAT_PAYLOAD_HEADER_SIZE + slices.length * NFAT_SLICE_RECORD_SIZE;
  const parts: Array<{ wireId: number; off: number; data: Uint8Array }> = [];
  let cursor = dirEnd;
  for (const [wireId, data] of slices) {
    const off = alignUp(cursor, 16);
    parts.push({ wireId, off, data });
    cursor = off + data.length;
  }
  const out = new Uint8Array(cursor);
  out.set(NFAT_PAYLOAD_MAGIC, 0);
  const dv = new DataView(out.buffer);
  dv.setUint32(8, slices.length, true);
  dv.setUint32(12, 0, true);
  parts.forEach((p, idx) => {
    out.set(p.data, p.off);
    const rec = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
    dv.setUint32(rec, p.wireId, true);
    dv.setUint32(rec + 4, 0, true);
    dv.setBigUint64(rec + 8, BigInt(p.off), true);
    dv.setBigUint64(rec + 16, BigInt(p.data.length), true);
    dv.setBigUint64(rec + 24, 0n, true);
    out.set(blake3_256(p.data), rec + 32);
  });
  return out;
}

function buildDemoSymbolReceiptBundle(
  specId: Uint8Array,
  contractId: Uint8Array,
  abiId: Uint8Array,
  soB3: Uint8Array,
  x86Code: Uint8Array
): { bytes: Uint8Array; bundleB3Hex: string } {
  const enc = new TextEncoder();
  const entry = {
    symbol_name: "noble_add_u32",
    spec_id: toHex(specId),
    abi_id: toHex(abiId),
    artifact_blake3: blake3_256Hex(x86Code),
    stmt_blake3: blake3_256Hex(enc.encode("bun-demo-stmt")),
    claim_id: blake3_256Hex(enc.encode("bun-demo-claim")),
    independent_kernel_verified: true,
    release_receipt_blake3: blake3_256Hex(enc.encode("bun-demo-receipt")),
    lms_receipt_signature_hex: null,
  };
  const bundleB3Hex = computeSymbolReceiptBundleBlake3Hex(
    SYMBOL_RECEIPT_BUNDLE_SCHEMA,
    toHex(specId),
    toHex(contractId),
    toHex(abiId),
    toHex(soB3),
    [entry]
  );
  const bundle = {
    schema: SYMBOL_RECEIPT_BUNDLE_SCHEMA,
    spec_id: toHex(specId),
    contract_id: toHex(contractId),
    abi_id: toHex(abiId),
    so_blake3: toHex(soB3),
    bundle_blake3: bundleB3Hex,
    signature_kind: "none",
    lms_signature_hex: "",
    symbols: [entry],
  };
  return { bytes: enc.encode(JSON.stringify(bundle)), bundleB3Hex };
}

function sysvHash(name: Uint8Array): number {
  let h = 0;
  for (let i = 0; i < name.length; i++) {
    h = (((h << 4) >>> 0) + name[i]) >>> 0;
    const g = (h & 0xf0000000) >>> 0;
    if (g !== 0) h = (h ^ (g >>> 24)) >>> 0;
    h = (h & (~g >>> 0)) >>> 0;
  }
  return h >>> 0;
}

function buildCompactEtDyn(entries: Array<[string, Uint8Array]>): Uint8Array {
  const enc = new TextEncoder();
  const textFoff = 0x240;
  const textVaddr = 0x1240;
  let textLen = 0;
  for (const [, code] of entries) textLen += code.length;
  const text = new Uint8Array(textLen);
  const layout: Array<[string, number, number]> = [];
  let tcur = 0;
  for (const [name, code] of entries) {
    layout.push([name, textVaddr + tcur, code.length]);
    text.set(code, tcur);
    tcur += code.length;
  }
  const strParts: Uint8Array[] = [new Uint8Array([0])];
  const strOffs: number[] = [];
  let dynstrLen = 1;
  for (const [name] of layout) {
    strOffs.push(dynstrLen);
    const nb = enc.encode(name);
    strParts.push(nb, new Uint8Array([0]));
    dynstrLen += nb.length + 1;
  }
  const dynstr = new Uint8Array(dynstrLen);
  let scur = 0;
  for (const p of strParts) {
    dynstr.set(p, scur);
    scur += p.length;
  }
  const nsyms = 1 + layout.length;
  const dynsym = new Uint8Array(nsyms * 24);
  const sdv = new DataView(dynsym.buffer);
  layout.forEach(([, va, sz], idx) => {
    const b = (idx + 1) * 24;
    sdv.setUint32(b, strOffs[idx], true);
    dynsym[b + 4] = 0x12;
    sdv.setUint16(b + 6, 1, true);
    sdv.setBigUint64(b + 8, BigInt(va), true);
    sdv.setBigUint64(b + 16, BigInt(sz), true);
  });
  const nbucket = 5;
  const buckets = new Uint32Array(nbucket);
  const chains = new Uint32Array(nsyms);
  layout.forEach(([name], idx) => {
    const b = sysvHash(enc.encode(name)) % nbucket;
    chains[idx + 1] = buckets[b];
    buckets[b] = idx + 1;
  });
  const hashBuf = new Uint8Array((2 + nbucket + nsyms) * 4);
  const hdv = new DataView(hashBuf.buffer);
  hdv.setUint32(0, nbucket, true);
  hdv.setUint32(4, nsyms, true);
  for (let i = 0; i < nbucket; i++) hdv.setUint32(8 + i * 4, buckets[i], true);
  for (let i = 0; i < nsyms; i++) hdv.setUint32(8 + (nbucket + i) * 4, chains[i], true);

  const phoff = 64;
  const hashOff = alignUp(phoff + 4 * 56, 8);
  const dynsymOff = alignUp(hashOff + hashBuf.length, 8);
  const dynstrOff = alignUp(dynsymOff + dynsym.length, 8);
  const dynamicOff = alignUp(dynstrOff + dynstr.length, 8);
  const dynEntries: Array<[bigint, bigint]> = [
    [4n, BigInt(hashOff)],
    [5n, BigInt(dynstrOff)],
    [6n, BigInt(dynsymOff)],
    [10n, BigInt(dynstr.length)],
    [11n, 24n],
    [0n, 0n],
  ];
  const dynSz = dynEntries.length * 16;
  const roSz = dynamicOff + dynSz;
  const img = new Uint8Array(textFoff + text.length);
  const dv = new DataView(img.buffer);
  img.set([0x7f, 0x45, 0x4c, 0x46, 2, 1, 1], 0);
  dv.setUint16(16, 3, true);
  dv.setUint16(18, 62, true);
  dv.setUint32(20, 1, true);
  dv.setBigUint64(32, BigInt(phoff), true);
  dv.setUint16(52, 64, true);
  dv.setUint16(54, 56, true);
  dv.setUint16(56, 4, true);
  const phdrs: Array<[number, number, number, number, number, number]> = [
    [1, 4, 0, 0, roSz, 0x1000],
    [1, 5, textFoff, textVaddr, text.length, 0x1000],
    [2, 4, dynamicOff, dynamicOff, dynSz, 8],
    [0x6474e551, 6, 0, 0, 0, 16],
  ];
  phdrs.forEach(([pt, pf, po, pv, ps, pa], idx) => {
    const b = phoff + idx * 56;
    dv.setUint32(b, pt, true);
    dv.setUint32(b + 4, pf, true);
    dv.setBigUint64(b + 8, BigInt(po), true);
    dv.setBigUint64(b + 16, BigInt(pv), true);
    dv.setBigUint64(b + 24, BigInt(pv), true);
    dv.setBigUint64(b + 32, BigInt(ps), true);
    dv.setBigUint64(b + 40, BigInt(ps), true);
    dv.setBigUint64(b + 48, BigInt(pa), true);
  });
  img.set(hashBuf, hashOff);
  img.set(dynsym, dynsymOff);
  img.set(dynstr, dynstrOff);
  dynEntries.forEach(([tag, val], idx) => {
    dv.setBigInt64(dynamicOff + idx * 16, tag, true);
    dv.setBigUint64(dynamicOff + idx * 16 + 8, val, true);
  });
  img.set(text, textFoff);
  return img;
}

function buildDemoNpkgV2(opts?: {
  extraX86Symbol?: boolean;
  withValidWitness?: boolean;
  witnessBytesOverride?: Uint8Array;
  metadataOverride?: Uint8Array;
}): { npkgBytes: Uint8Array; manifestJson: string } {
  const enc = new TextEncoder();
  const extraX86 = opts?.extraX86Symbol ?? false;
  // x86_64 SysV ABI: `mov eax, edi; add eax, esi; ret`
  const x86Code = new Uint8Array([0x89, 0xf8, 0x01, 0xf0, 0xc3]);
  const x86Extra = new Uint8Array([0xb8, 0x07, 0x00, 0x00, 0x00, 0xc3]);
  // aarch64 AAPCS64: `add w0, w0, w1; ret`
  const armCode = new Uint8Array([0x00, 0x00, 0x01, 0x0b, 0xc0, 0x03, 0x5f, 0xd6]);

  const execText = new Uint8Array(NPKG_PAGE_SIZE + armCode.length);
  execText.set(x86Code, 0);
  if (extraX86) execText.set(x86Extra, 16);
  execText.set(armCode, NPKG_PAGE_SIZE);

  const symList = [
    makeSymtabEntry("noble_add_u32", 0, x86Code.length, 0, "x86_64-baseline"),
    makeSymtabEntry("noble_add_u32", NPKG_PAGE_SIZE, armCode.length, 0, "aarch64-neon"),
  ];
  const x86ElfEntries: Array<[string, Uint8Array]> = [["noble_add_u32", x86Code]];
  if (extraX86) {
    symList.push(makeSymtabEntry("smuggled_extra_fn", 16, x86Extra.length, 0, "x86_64-baseline"));
    x86ElfEntries.push(["smuggled_extra_fn", x86Extra]);
  }
  const symtab = new Uint8Array(symList.length * NPKG_SYMTAB_ENTRY_SIZE);
  symList.forEach((s, idx) => symtab.set(s, idx * NPKG_SYMTAB_ENTRY_SIZE));

  const x86Slice = buildCompactEtDyn(x86ElfEntries);
  const nfat = buildNfatPayload([
    [3, x86Slice],
    [4, armCode],
  ]);

  const specId = blake3_256(enc.encode("noble-sdk-bun/add_u32/spec"));
  const contractId = blake3_256(enc.encode("noble-sdk-bun/add_u32/contract"));
  const abiId = blake3_256(enc.encode("noble-sdk-bun/add_u32/abi"));

  const metadata =
    opts?.metadataOverride ??
    enc.encode(
      JSON.stringify({
        schema: "npkg-fat-metadata/v1",
        demo: "sdk-bun",
        spec_id: toHex(specId),
        contract_id: toHex(contractId),
        abi_id: toHex(abiId),
      })
    );

  let witnessBytes: Uint8Array = new Uint8Array(0);
  let bundleB3Hex = "";
  if (opts?.witnessBytesOverride) {
    witnessBytes = opts.witnessBytesOverride;
  } else if (opts?.withValidWitness) {
    const built = buildDemoSymbolReceiptBundle(specId, contractId, abiId, blake3_256(x86Slice), x86Code);
    witnessBytes = built.bytes;
    bundleB3Hex = built.bundleB3Hex;
  }

  const symtabOff = NPKG_HEADER_SIZE;
  const metadataOff = alignUp(symtabOff + symtab.length, 8);
  const execTextOff = alignUp(metadataOff + metadata.length, NPKG_PAGE_SIZE);
  const payloadOff = alignUp(execTextOff + execText.length, NPKG_PAGE_SIZE);
  const witnessOff = witnessBytes.length > 0 ? alignUp(payloadOff + nfat.length, 8) : 0;
  const totalLen =
    witnessBytes.length > 0 ? witnessOff + witnessBytes.length : payloadOff + nfat.length;

  const out = new Uint8Array(totalLen);
  out.set(symtab, symtabOff);
  out.set(metadata, metadataOff);
  out.set(execText, execTextOff);
  out.set(nfat, payloadOff);
  if (witnessBytes.length > 0) out.set(witnessBytes, witnessOff);

  const payloadB3 = blake3_256(nfat);
  const symtabB3 = blake3_256(symtab);
  const metaB3 = blake3_256(metadata);
  const execB3 = blake3_256(execText);
  const witnessB3 = blake3_256(witnessBytes);
  const emptyB3 = blake3_256(new Uint8Array(0));

  const flags =
    NPKG_FLAG_HAS_EXEC_TEXT |
    NPKG_FLAG_ELF_DYN |
    NPKG_FLAG_FAT_MULTI_ISA |
    (witnessBytes.length > 0 ? NPKG_FLAG_HAS_WITNESS : 0);
  const dv = new DataView(out.buffer);
  out.set(NPKG_MAGIC_V2, 0);
  dv.setUint32(8, NPKG_VERSION_V2, true);
  dv.setUint32(12, flags, true);
  out.set(specId, 16);
  out.set(contractId, 48);
  out.set(abiId, 80);
  out.set(payloadB3, 112);
  dv.setBigUint64(144, BigInt(symtabOff), true);
  dv.setUint32(152, symList.length, true);
  dv.setUint32(156, NPKG_SYMTAB_ENTRY_SIZE, true);
  dv.setBigUint64(160, BigInt(metadataOff), true);
  dv.setBigUint64(168, BigInt(metadata.length), true);
  dv.setBigUint64(176, BigInt(payloadOff), true);
  dv.setBigUint64(184, BigInt(nfat.length), true);
  dv.setBigUint64(192, BigInt(execTextOff), true);
  dv.setBigUint64(200, BigInt(execText.length), true);
  dv.setBigUint64(208, BigInt(witnessOff), true);
  dv.setBigUint64(216, BigInt(witnessBytes.length), true);
  dv.setBigUint64(240, BigInt(totalLen), true);
  dv.setBigUint64(248, 0n, true);
  out.set(symtabB3, 256);
  out.set(metaB3, 288);
  out.set(payloadB3, 320);
  out.set(execB3, 352);
  out.set(witnessB3, 384);
  out.set(emptyB3, 416);
  out.set(blake3_256(out.subarray(0, NPKG_HEADER_HASH_COVERED)), 480);

  const manifestJson =
    witnessBytes.length > 0
      ? JSON.stringify({
          schema: SCHEMA_PINNED_SPEC_MANIFEST_V2,
          witness: "symbol_receipts",
          symbol_receipts_blake3: bundleB3Hex || toHex(witnessB3),
          abi_id: toHex(abiId),
          contract_id: toHex(contractId),
          symbols: {
            noble_add_u32: {
              spec_id: toHex(specId),
              artifact_blake3: blake3_256Hex(x86Code),
              exec_offset: 0,
            },
          },
        })
      : JSON.stringify({
          schema: SCHEMA_PINNED_SPEC_MANIFEST_V2,
          witness: "none",
          abi_id: toHex(abiId),
          contract_id: toHex(contractId),
          symbols: {
            noble_add_u32: {
              artifact_blake3: blake3_256Hex(x86Code),
              exec_offset: 0,
            },
          },
        });
  return { npkgBytes: out, manifestJson };
}

describe("Noble .npkg Bun TypeScript SDK", () => {
  test("pure-TS BLAKE3-256 matches official vectors and multi-chunk b3sum", () => {
    expect(blake3_256Hex(new Uint8Array(0))).toBe(
      "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
    );
    expect(blake3_256Hex(new TextEncoder().encode("abc"))).toBe(
      "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
    );
    for (const len of [64, 1024, 1025, 2048, 10240]) {
      const data = new Uint8Array(len);
      for (let i = 0; i < len; i++) data[i] = i % 251;
      const proc = Bun.spawnSync(["b3sum", "--no-names", "-"], { stdin: data });
      expect(proc.exitCode).toBe(0);
      const expected = proc.stdout.toString().trim();
      expect(blake3_256Hex(data)).toBe(expected);
    }
  });

  test("verifies fat .npkg v2, selects ISA slice, and resolves pinned symbol metadata", () => {
    const { npkgBytes, manifestJson } = buildDemoNpkgV2();
    const auth = verifyNpkgWithPinnedManifest(npkgBytes, manifestJson, "x86_64-baseline");
    expect(auth.trustLevel).toBe(HONEST_TRUST_LEVEL);
    expect(auth.leanProofReplayed).toBe(false);
    expect(auth.pkg.formatName).toBe("fat_multi_isa_v2");
    expect(auth.pkg.fatSlices.length).toBe(2);

    const x86Slice = selectIsaSlice(auth.pkg, ["x86_64-avx512vl", "x86_64-baseline"]);
    expect(x86Slice?.isaProfile).toBe("x86_64-baseline");
    const armSlice = selectIsaSlice(auth.pkg, ["aarch64-neon"]);
    expect(armSlice?.isaProfile).toBe("aarch64-neon");

    const sym = lookupAuthenticatedSymbol(auth, "noble_add_u32", "x86_64-baseline");
    expect(sym.execOffset).toBe(0);
    expect(sym.sizeBytes).toBe(5);
    expect(sym.isa).toBe("x86_64-baseline");
  });

  test("rejects 1-bit tamper, v1 manifests, duplicate keys, and offset displacement fail-closed", () => {
    const { npkgBytes, manifestJson } = buildDemoNpkgV2();
    const pkg = verifyNpkgStructural(npkgBytes);

    const expectErrCode = (fn: () => unknown, code: string) => {
      try {
        fn();
        throw new Error(`expected NpkgError(${code}) but succeeded`);
      } catch (err) {
        expect(err).toBeInstanceOf(NpkgError);
        expect((err as NpkgError).code).toBe(code);
      }
    };

    // 1. 1-bit flip in header
    const badHdr = new Uint8Array(npkgBytes);
    badHdr[20] ^= 0x01;
    expectErrCode(() => verifyNpkgWithPinnedManifest(badHdr, manifestJson, "x86_64-baseline"), "E_NPKG_HEADER_HASH_MISMATCH");

    // 2. 1-bit flip in exec_text
    const badExec = new Uint8Array(npkgBytes);
    badExec[NPKG_PAGE_SIZE] ^= 0x01;
    expectErrCode(() => verifyNpkgWithPinnedManifest(badExec, manifestJson, "x86_64-baseline"), "E_NPKG_SECTION_HASH_MISMATCH");

    // 3. 1-bit flip in zero-padding gap
    const badPad = new Uint8Array(npkgBytes);
    badPad[NPKG_PAGE_SIZE - 1] ^= 0x01;
    expectErrCode(() => verifyNpkgWithPinnedManifest(badPad, manifestJson, "x86_64-baseline"), "E_NPKG_PADDING_TAMPER");

    // 4. 1-bit flip in NFAT payload
    const badPay = new Uint8Array(npkgBytes);
    badPay[badPay.length - 1] ^= 0x01;
    expectErrCode(() => verifyNpkgWithPinnedManifest(badPay, manifestJson, "x86_64-baseline"), "E_NPKG_SECTION_HASH_MISMATCH");

    // 5. Reject v1 manifest
    const v1Manifest = JSON.stringify({
      schema: SCHEMA_PINNED_SPEC_MANIFEST_V1,
      symbols: { noble_add_u32: toHex(pkg.specId) },
    });
    expectErrCode(() => verifyNpkgWithPinnedManifest(npkgBytes, v1Manifest, "x86_64-baseline"), "E_NPKG_PINNED_SPEC_V1_REJECTED");

    // 6. Displaced exec_offset
    const displaced = JSON.parse(manifestJson);
    displaced.symbols.noble_add_u32.exec_offset = 16;
    expectErrCode(
      () => verifyNpkgWithPinnedManifest(npkgBytes, JSON.stringify(displaced), "x86_64-baseline"),
      "E_NPKG_PIN_OFFSET_MISMATCH"
    );

    // 7. Tampered artifact_blake3
    const tamperedPin = JSON.parse(manifestJson);
    const orig = tamperedPin.symbols.noble_add_u32.artifact_blake3 as string;
    tamperedPin.symbols.noble_add_u32.artifact_blake3 = (orig[0] === "0" ? "1" : "0") + orig.slice(1);
    expectErrCode(
      () => verifyNpkgWithPinnedManifest(npkgBytes, JSON.stringify(tamperedPin), "x86_64-baseline"),
      "E_NPKG_PIN_MISMATCH"
    );

    // 8. Duplicate JSON key
    const dupJson = '{"schema":"noble-pinned-spec-manifest/v2","schema":"noble-pinned-spec-manifest/v2","symbols":{}}';
    expectErrCode(() => verifyNpkgWithPinnedManifest(npkgBytes, dupJson, "x86_64-baseline"), "E_NPKG_MANIFEST_DUPLICATE_KEY");
  });

  test("enforces symbol-set bijection, pinned-only lookup, and symbol_receipts witness binding", () => {
    const expectErrCode = (fn: () => unknown, code: string) => {
      try {
        fn();
        throw new Error(`expected NpkgError(${code}) but succeeded`);
      } catch (err) {
        expect(err).toBeInstanceOf(NpkgError);
        expect((err as NpkgError).code).toBe(code);
      }
    };

    // 1. Extra unpinned symbol in .npkg for selected ISA MUST fail closed
    const extra = buildDemoNpkgV2({ extraX86Symbol: true });
    expectErrCode(
      () => verifyNpkgWithPinnedManifest(extra.npkgBytes, extra.manifestJson, "x86_64-baseline"),
      "E_NPKG_PINNED_SPEC_MISSING"
    );

    // 2. lookupAuthenticatedSymbol restricts lookup to pinned symbols & authenticated targetIsa
    const ok = buildDemoNpkgV2();
    const okAuth = verifyNpkgWithPinnedManifest(ok.npkgBytes, ok.manifestJson, "x86_64-baseline");
    expectErrCode(
      () => lookupAuthenticatedSymbol(okAuth, "noble_add_u32", "aarch64-neon"),
      "E_NPKG_UNPINNED_SYMBOL"
    );
    expectErrCode(
      () => lookupAuthenticatedSymbol(okAuth, "unpinned_symbol"),
      "E_NPKG_UNPINNED_SYMBOL"
    );

    // 3. witness == "symbol_receipts" with empty container witness MUST fail closed
    const pkgEmptyW = verifyNpkgStructural(ok.npkgBytes);
    const x86Code = new Uint8Array([0x89, 0xf8, 0x01, 0xf0, 0xc3]);
    const emptyReceiptsManifest = JSON.stringify({
      schema: SCHEMA_PINNED_SPEC_MANIFEST_V2,
      witness: "symbol_receipts",
      symbol_receipts_blake3: blake3_256Hex(new TextEncoder().encode("expected-receipts")),
      symbols: {
        noble_add_u32: {
          spec_id: toHex(pkgEmptyW.specId),
          artifact_blake3: blake3_256Hex(x86Code),
          exec_offset: 0,
        },
      },
    });
    expectErrCode(
      () => verifyNpkgWithPinnedManifest(ok.npkgBytes, emptyReceiptsManifest, "x86_64-baseline"),
      "E_NPKG_WITNESS_MISSING"
    );

    // 4. witness == "symbol_receipts" with structured bundle passes; raw section digest & tampered digest fail closed
    const withW = buildDemoNpkgV2({ withValidWitness: true });
    const authW = verifyNpkgWithPinnedManifest(
      withW.npkgBytes,
      withW.manifestJson,
      "x86_64-baseline"
    );
    expect(authW.trustLevel).toBe(HONEST_TRUST_LEVEL);
    expect(authW.leanProofReplayed).toBe(false);

    const rawW = JSON.parse(withW.manifestJson);
    rawW.symbol_receipts_blake3 = blake3_256Hex(authW.pkg.witnessBytes);
    expectErrCode(
      () => verifyNpkgWithPinnedManifest(withW.npkgBytes, JSON.stringify(rawW), "x86_64-baseline"),
      "E_NPKG_WITNESS_HASH_MISMATCH"
    );

    const badW = JSON.parse(withW.manifestJson);
    const origW = badW.symbol_receipts_blake3 as string;
    badW.symbol_receipts_blake3 = (origW[0] === "0" ? "1" : "0") + origW.slice(1);
    expectErrCode(
      () => verifyNpkgWithPinnedManifest(withW.npkgBytes, JSON.stringify(badW), "x86_64-baseline"),
      "E_NPKG_WITNESS_HASH_MISMATCH"
    );

    // 5. witness == "none" against non-empty witness section MUST fail closed
    expectErrCode(
      () => verifyNpkgWithPinnedManifest(withW.npkgBytes, ok.manifestJson, "x86_64-baseline"),
      "E_NPKG_UNEXPECTED_WITNESS"
    );

    // 6. Duplicate JSON key in metadata MUST fail closed
    const dupMeta = buildDemoNpkgV2({
      metadataOverride: new TextEncoder().encode(
        '{"schema":"npkg-fat-metadata/v1","schema":"npkg-fat-metadata/v1"}'
      ),
    });
    expectErrCode(
      () => verifyNpkgWithPinnedManifest(dupMeta.npkgBytes, dupMeta.manifestJson, "x86_64-baseline"),
      "E_NPKG_METADATA_DUPLICATE_KEY"
    );

    // 7. Metadata spec_id mismatch vs header MUST fail closed
    const badMeta = buildDemoNpkgV2({
      metadataOverride: new TextEncoder().encode(JSON.stringify({ spec_id: "00".repeat(32) })),
    });
    expectErrCode(
      () => verifyNpkgWithPinnedManifest(badMeta.npkgBytes, badMeta.manifestJson, "x86_64-baseline"),
      "E_NPKG_METADATA_ID_MISMATCH"
    );

    // 8. Nonexistent targetIsa MUST fail closed with E_NPKG_ISA_SLICE_NOT_FOUND
    expectErrCode(
      () => verifyNpkgWithPinnedManifest(ok.npkgBytes, ok.manifestJson, "wasm32"),
      "E_NPKG_ISA_SLICE_NOT_FOUND"
    );
  });

  test("riscv64 wire_id=6 and .npkg v3 ABI rejects legacy v2 fail-closed", () => {
    expect(ISA_WIRE_ID_TO_NAME[6]).toBe("riscv64");
    expect(ISA_NAME_TO_WIRE_ID["riscv64"]).toBe(6);
    const libPath = discoverVerifiedAbiLib();
    if (!libPath) return;
    const v2 = buildDemoNpkgV2();
    const baseNdjson = new TextEncoder().encode(
      '{"meta":{"format":{"version":"3.1.0"}}}\n' +
        '{"in":1,"str":{"pre":0,"str":"NobleBaseId"}}\n' +
        '{"in":2,"str":{"pre":0,"str":"P"}}\n' +
        '{"in":3,"str":{"pre":0,"str":"h"}}\n' +
        '{"ie":0,"sort":0}\n' +
        '{"ie":1,"bvar":0}\n' +
        '{"ie":2,"bvar":1}\n' +
        '{"ie":3,"forallE":{"binderInfo":"default","body":2,"name":3,"type":1}}\n' +
        '{"ie":4,"forallE":{"binderInfo":"default","body":3,"name":2,"type":0}}\n' +
        '{"ie":5,"lam":{"binderInfo":"default","body":1,"name":3,"type":1}}\n' +
        '{"ie":6,"lam":{"binderInfo":"default","body":5,"name":2,"type":0}}\n' +
        '{"thm":{"levelParams":[],"name":1,"type":4,"value":6}}\n'
    );
    let caughtCode = "";
    try {
      verifyNpkgV3ViaVerifiedAbi(v2.npkgBytes, baseNdjson, { libPath });
    } catch (e) {
      expect(e).toBeInstanceOf(NpkgError);
      caughtCode = (e as NpkgError).code;
    }
    expect(caughtCode).toBe("E_NPKG_LEGACY_UNREPLAYED_RETIRED");
  });

  test("admitNpkgV3 enforces 80-byte descriptor layout and fail-closed admission guards", () => {
    const expectCode = (fn: () => void, code: string) => {
      let caught = "";
      try {
        fn();
      } catch (e) {
        expect(e).toBeInstanceOf(NpkgError);
        caught = (e as NpkgError).code;
      }
      expect(caught).toBe(code);
    };
    expect(NOBLE_EXPECTED_STMT_DESC_SIZE).toBe(80);
    const v2 = buildDemoNpkgV2();
    const baseNdjson = new TextEncoder().encode('{"meta":{"format":{"version":"3.1.0"}}}\n');
    const pin = new Uint8Array(32).fill(0x42);
    const stmt = {
      isa: "x86_64-baseline",
      symbol: "demo_fn",
      stmtJson: '{"sort":0}',
      codeDef: "NobleDemo.x86Code",
      meaningClosureBlake3: pin,
      codeLayout: CODE_LAYOUT_FLAT_U8,
    };
    const dummyPk = new Uint8Array(56).fill(0x11);
    const dummySig = new Uint8Array(64).fill(0x22);

    expectCode(
      () => admitNpkgV3(v2.npkgBytes, baseNdjson, [], { lmsPubkey: dummyPk, lmsSignature: dummySig }),
      "E_NPKG_V3_UNBOUND_STATEMENT"
    );
    expectCode(
      () =>
        admitNpkgV3(v2.npkgBytes, baseNdjson, [stmt], {
          lmsPubkey: new Uint8Array(0),
          lmsSignature: dummySig,
        }),
      "E_NPKG_V3_UNAUTHENTICATED"
    );
    expectCode(
      () =>
        admitNpkgV3(
          v2.npkgBytes,
          baseNdjson,
          [{ ...stmt, codeDef: "" }],
          { lmsPubkey: dummyPk, lmsSignature: dummySig }
        ),
      "E_NPKG_V3_BINDING_REQUIRED"
    );
    expectCode(
      () =>
        admitNpkgV3(
          v2.npkgBytes,
          baseNdjson,
          [{ ...stmt, meaningClosureBlake3: new Uint8Array(8) }],
          { lmsPubkey: dummyPk, lmsSignature: dummySig }
        ),
      "E_ABI_INVALID_ARG"
    );

    const libPath = discoverVerifiedAbiLib();
    if (libPath) {
      let caught = false;
      try {
        admitNpkgV3(v2.npkgBytes, baseNdjson, [stmt], {
          lmsPubkey: dummyPk,
          lmsSignature: dummySig,
          libPath,
        });
      } catch (e) {
        expect(e).toBeInstanceOf(NpkgError);
        caught = true;
      }
      expect(caught).toBe(true);
    }
  });

  test("openAdmittedNpkg enforces fail-closed admission guards and delegates to noble_npkg_open_admitted_v3", () => {
    const expectCode = (fn: () => void, code: string) => {
      let caught = "";
      try {
        fn();
      } catch (e) {
        expect(e).toBeInstanceOf(NpkgError);
        caught = (e as NpkgError).code;
      }
      expect(caught).toBe(code);
    };
    const v2 = buildDemoNpkgV2();
    const baseNdjson = new TextEncoder().encode('{"meta":{"format":{"version":"3.1.0"}}}\n');
    const pin = new Uint8Array(32).fill(0x42);
    const stmt = {
      isa: "x86_64-baseline",
      symbol: "demo_fn",
      stmtJson: '{"kind":"sort","level":0}',
      codeDef: "NobleDemo.x86Code",
      meaningClosureBlake3: pin,
      codeLayout: CODE_LAYOUT_FLAT_U8,
    };
    const dummyPk = new Uint8Array(56).fill(0x11);
    const dummySig = new Uint8Array(64).fill(0x22);

    expectCode(
      () => openAdmittedNpkg(v2.npkgBytes, baseNdjson, [], { lmsPubkey: dummyPk, lmsSignature: dummySig }),
      "E_NPKG_V3_UNBOUND_STATEMENT"
    );
    expectCode(
      () =>
        openAdmittedNpkg(v2.npkgBytes, baseNdjson, [stmt], {
          lmsPubkey: new Uint8Array(0),
          lmsSignature: dummySig,
        }),
      "E_NPKG_V3_UNAUTHENTICATED"
    );
    expectCode(
      () =>
        openAdmittedNpkg(
          v2.npkgBytes,
          baseNdjson,
          [{ ...stmt, codeDef: "" }],
          { lmsPubkey: dummyPk, lmsSignature: dummySig }
        ),
      "E_NPKG_V3_BINDING_REQUIRED"
    );
    expectCode(
      () =>
        openAdmittedNpkg(
          v2.npkgBytes,
          baseNdjson,
          [{ ...stmt, meaningClosureBlake3: new Uint8Array(8) }],
          { lmsPubkey: dummyPk, lmsSignature: dummySig }
        ),
      "E_ABI_INVALID_ARG"
    );

    // External callers MUST NOT be able to forge an AdmittedNpkgHandle (Audit1-HIGH-2).
    expectCode(
      () =>
        new AdmittedNpkgHandle(
          Symbol("AdmittedNpkgHandle"),
          null as unknown as ReturnType<typeof getVerifiedAbiLib>,
          0xdeadbeefcafebaben,
          null as never
        ),
      "E_ADMITTED_HANDLE_FORGED"
    );

    const libPath = discoverVerifiedAbiLib();
    if (libPath) {
      expectCode(
        () =>
          openAdmittedNpkg(v2.npkgBytes, baseNdjson, [stmt], {
            lmsPubkey: dummyPk,
            lmsSignature: dummySig,
            libPath,
          }),
        "E_NPKG_LEGACY_UNREPLAYED_RETIRED"
      );

      // Direct 64-bit bigint FFI call with >53-bit forged handle ID must fail closed cleanly.
      const lib = getVerifiedAbiLib(libPath);
      const rcZero = lib.symbols.noble_npkg_admitted_close_v3(0n) as number;
      expect(rcZero).not.toBe(0);
      expect(abiStatusCodeString(lib, rcZero)).toBe("E_ABI_INVALID_ARG");
      const rcForged = lib.symbols.noble_npkg_admitted_close_v3(0xdeadbeefcafebaben) as number;
      expect(rcForged).not.toBe(0);
      expect(abiStatusCodeString(lib, rcForged)).toBe("E_ABI_INVALID_ARG");
    }
  });
});
