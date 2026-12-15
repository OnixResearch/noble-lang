import { describe, expect, test } from "bun:test";
import { FFIType } from "bun:ffi";
import {
  blake3_256,
  blake3_256Hex,
  HONEST_TRUST_LEVEL,
  loadVerifiedNpkg,
  NFAT_PAYLOAD_HEADER_SIZE,
  NFAT_PAYLOAD_MAGIC,
  NFAT_SLICE_RECORD_SIZE,
  NPKG_FLAG_ELF_DYN,
  NPKG_FLAG_FAT_MULTI_ISA,
  NPKG_FLAG_HAS_EXEC_TEXT,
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
  toHex,
  verifyNpkgStructural,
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

function buildDemoNpkgV2(): { npkgBytes: Uint8Array; manifestJson: string } {
  const enc = new TextEncoder();
  // x86_64 SysV ABI: `mov eax, edi; add eax, esi; ret`
  const x86Code = new Uint8Array([0x89, 0xf8, 0x01, 0xf0, 0xc3]);
  // aarch64 AAPCS64: `add w0, w0, w1; ret`
  const armCode = new Uint8Array([0x00, 0x00, 0x01, 0x0b, 0xc0, 0x03, 0x5f, 0xd6]);

  const execText = new Uint8Array(NPKG_PAGE_SIZE + armCode.length);
  execText.set(x86Code, 0);
  execText.set(armCode, NPKG_PAGE_SIZE);

  const sym0 = makeSymtabEntry("noble_add_u32", 0, x86Code.length, 0, "x86_64-baseline");
  const sym1 = makeSymtabEntry("noble_add_u32", NPKG_PAGE_SIZE, armCode.length, 0, "aarch64-neon");
  const symtab = new Uint8Array(sym0.length + sym1.length);
  symtab.set(sym0, 0);
  symtab.set(sym1, sym0.length);

  const metadata = enc.encode('{"schema":"npkg-fat-metadata/v1","demo":"sdk-bun"}');
  const nfat = buildNfatPayload([
    [3, enc.encode("\x7fELF-noble-bun-x86_64-baseline")],
    [4, enc.encode("\x7fELF-noble-bun-aarch64-neon")],
  ]);

  const symtabOff = NPKG_HEADER_SIZE;
  const metadataOff = alignUp(symtabOff + symtab.length, 8);
  const execTextOff = alignUp(metadataOff + metadata.length, NPKG_PAGE_SIZE);
  const payloadOff = alignUp(execTextOff + execText.length, NPKG_PAGE_SIZE);
  const totalLen = payloadOff + nfat.length;

  const out = new Uint8Array(totalLen);
  out.set(symtab, symtabOff);
  out.set(metadata, metadataOff);
  out.set(execText, execTextOff);
  out.set(nfat, payloadOff);

  const specId = blake3_256(enc.encode("noble-sdk-bun/add_u32/spec"));
  const contractId = blake3_256(enc.encode("noble-sdk-bun/add_u32/contract"));
  const abiId = blake3_256(enc.encode("noble-sdk-bun/add_u32/abi"));
  const payloadB3 = blake3_256(nfat);
  const symtabB3 = blake3_256(symtab);
  const metaB3 = blake3_256(metadata);
  const execB3 = blake3_256(execText);
  const emptyB3 = blake3_256(new Uint8Array(0));

  const flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN | NPKG_FLAG_FAT_MULTI_ISA;
  const dv = new DataView(out.buffer);
  out.set(NPKG_MAGIC_V2, 0);
  dv.setUint32(8, NPKG_VERSION_V2, true);
  dv.setUint32(12, flags, true);
  out.set(specId, 16);
  out.set(contractId, 48);
  out.set(abiId, 80);
  out.set(payloadB3, 112);
  dv.setBigUint64(144, BigInt(symtabOff), true);
  dv.setUint32(152, 2, true);
  dv.setUint32(156, NPKG_SYMTAB_ENTRY_SIZE, true);
  dv.setBigUint64(160, BigInt(metadataOff), true);
  dv.setBigUint64(168, BigInt(metadata.length), true);
  dv.setBigUint64(176, BigInt(payloadOff), true);
  dv.setBigUint64(184, BigInt(nfat.length), true);
  dv.setBigUint64(192, BigInt(execTextOff), true);
  dv.setBigUint64(200, BigInt(execText.length), true);
  dv.setBigUint64(240, BigInt(totalLen), true);
  dv.setBigUint64(248, 0n, true);
  out.set(symtabB3, 256);
  out.set(metaB3, 288);
  out.set(payloadB3, 320);
  out.set(execB3, 352);
  out.set(emptyB3, 384);
  out.set(emptyB3, 416);
  out.set(blake3_256(out.subarray(0, NPKG_HEADER_HASH_COVERED)), 480);

  const manifestJson = JSON.stringify({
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

  test("verifies fat .npkg v2, selects ISA slice, and executes native x86_64 via W^X bun:ffi", () => {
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

    if (process.arch === "x64") {
      const mod = loadVerifiedNpkg(npkgBytes, manifestJson, "x86_64-baseline");
      try {
        expect(mod.trustLevel).toBe("authenticated_pinned_code");
        expect(mod.leanProofReplayed).toBe(false);
        const fn = mod.getFunction(
          "noble_add_u32",
          { args: [FFIType.u32, FFIType.u32], returns: FFIType.u32 },
          "x86_64-baseline"
        );
        expect(fn.native(19, 23)).toBe(42);
        expect(fn.native(1234, 5678)).toBe(6912);
      } finally {
        mod.close();
      }
    }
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
    expectErrCode(() => loadVerifiedNpkg(badHdr, manifestJson, "x86_64-baseline"), "E_NPKG_HEADER_HASH_MISMATCH");

    // 2. 1-bit flip in exec_text
    const badExec = new Uint8Array(npkgBytes);
    badExec[NPKG_PAGE_SIZE] ^= 0x01;
    expectErrCode(() => loadVerifiedNpkg(badExec, manifestJson, "x86_64-baseline"), "E_NPKG_SECTION_HASH_MISMATCH");

    // 3. 1-bit flip in zero-padding gap
    const badPad = new Uint8Array(npkgBytes);
    badPad[NPKG_PAGE_SIZE - 1] ^= 0x01;
    expectErrCode(() => loadVerifiedNpkg(badPad, manifestJson, "x86_64-baseline"), "E_NPKG_PADDING_TAMPER");

    // 4. 1-bit flip in NFAT payload
    const badPay = new Uint8Array(npkgBytes);
    badPay[badPay.length - 1] ^= 0x01;
    expectErrCode(() => loadVerifiedNpkg(badPay, manifestJson, "x86_64-baseline"), "E_NPKG_SECTION_HASH_MISMATCH");

    // 5. Reject v1 manifest
    const v1Manifest = JSON.stringify({
      schema: SCHEMA_PINNED_SPEC_MANIFEST_V1,
      symbols: { noble_add_u32: toHex(pkg.specId) },
    });
    expectErrCode(() => loadVerifiedNpkg(npkgBytes, v1Manifest, "x86_64-baseline"), "E_NPKG_PINNED_SPEC_V1_REJECTED");

    // 6. Displaced exec_offset
    const displaced = JSON.parse(manifestJson);
    displaced.symbols.noble_add_u32.exec_offset = 16;
    expectErrCode(
      () => loadVerifiedNpkg(npkgBytes, JSON.stringify(displaced), "x86_64-baseline"),
      "E_NPKG_PIN_OFFSET_MISMATCH"
    );

    // 7. Tampered artifact_blake3
    const tamperedPin = JSON.parse(manifestJson);
    const orig = tamperedPin.symbols.noble_add_u32.artifact_blake3 as string;
    tamperedPin.symbols.noble_add_u32.artifact_blake3 = (orig[0] === "0" ? "1" : "0") + orig.slice(1);
    expectErrCode(
      () => loadVerifiedNpkg(npkgBytes, JSON.stringify(tamperedPin), "x86_64-baseline"),
      "E_NPKG_PIN_MISMATCH"
    );

    // 8. Duplicate JSON key
    const dupJson = '{"schema":"noble-pinned-spec-manifest/v2","schema":"noble-pinned-spec-manifest/v2","symbols":{}}';
    expectErrCode(() => loadVerifiedNpkg(npkgBytes, dupJson, "x86_64-baseline"), "E_NPKG_MANIFEST_DUPLICATE_KEY");
  });
});
