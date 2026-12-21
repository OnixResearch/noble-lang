/**
 * Canonical Cross-Language `.npkg` Conformance Vector Runner v1 (`sdk-bun`).
 *
 * Executes `tests/npkg-conformance-v1/conformance_vectors.json` against `./noble_npkg.ts`
 * across all 27 positive and adversarial fail-closed vectors, including W^X `bun:ffi`
 * post-auth unpinned symbol lookup and explicit verification of recorded divergences.
 */

import { describe, expect, test } from "bun:test";
import { FFIType } from "bun:ffi";
import { existsSync, readFileSync } from "node:fs";
import { resolve } from "node:path";
import {
  blake3_256,
  discoverVerifiedAbiLib,
  HONEST_TRUST_LEVEL,
  loadUnadmittedNpkg,
  loadUnadmittedNpkgNld1,
  NPKG_HEADER_HASH_COVERED,
  NpkgError,
  SCHEMA_PINNED_SPEC_MANIFEST_V2,
  verifyNpkgNld1ViaVerifiedAbi,
  verifyNpkgViaVerifiedAbi,
  verifyNpkgWithPinnedManifest,
} from "./noble_npkg";

const VERIFIER_ID = "sdk-bun";
const EXPECTED_SCHEMA = "noble-npkg-conformance-vectors/v1";
const SUITE_ROOT = resolve(import.meta.dir, "../../tests/npkg-conformance-v1");

interface Mutation {
  kind:
    | "xor_byte"
    | "xor_byte_rehash_outer_payload"
    | "overwrite_metadata_rehash"
    | "truncate"
    | "append_hex"
    | "overwrite_hex"
    | "xor_header_rehash"
    | "overwrite_hex_rehash_outer_payload"
    | "overwrite_nfat_slice_hex_rehash";
  offset?: number;
  mask?: number;
  len?: number;
  bytes_hex?: string;
  metadata_json?: string;
  slice_index?: number;
  slice_rel_offset?: number;
}

interface ConformanceVector {
  id: string;
  category: string;
  description: string;
  npkg_file: string;
  manifest_file: string;
  target_isa: string | null;
  mutation: Mutation | null;
  post_auth_lookup_symbol: string | null;
  expected_accept: boolean;
  applicable_verifiers: string[];
  expected_error_class: string | null;
  verifier_divergences: Record<string, unknown>;
}

interface ConformanceSuite {
  schema: string;
  known_divergences: unknown[];
  vectors: ConformanceVector[];
}

const ERROR_CLASS_TO_CODES: Record<string, readonly string[]> = {
  section_hash_mismatch: ["E_NPKG_SECTION_HASH_MISMATCH"],
  header_hash_mismatch: ["E_NPKG_HEADER_HASH_MISMATCH"],
  slice_hash_mismatch: ["E_NPKG_SLICE_HASH_MISMATCH"],
  v1_manifest_rejected: ["E_NPKG_PINNED_SPEC_V1_REJECTED"],
  symbol_bijection_mismatch: ["E_NPKG_PINNED_SPEC_MISSING"],
  pin_offset_mismatch: ["E_NPKG_PIN_OFFSET_MISMATCH"],
  pin_artifact_mismatch: ["E_NPKG_PIN_MISMATCH"],
  pin_spec_id_mismatch: ["E_NPKG_PIN_MISMATCH"],
  target_isa_required: ["E_NPKG_TARGET_ISA_REQUIRED"],
  isa_slice_not_found: ["E_NPKG_ISA_SLICE_NOT_FOUND"],
  unpinned_symbol_lookup: ["E_NPKG_UNPINNED_SYMBOL"],
  witness_missing: ["E_NPKG_WITNESS_MISSING"],
  unexpected_witness: ["E_NPKG_UNEXPECTED_WITNESS"],
  witness_hash_mismatch: ["E_NPKG_WITNESS_HASH_MISMATCH"],
  duplicate_json_key: [
    "E_NPKG_MANIFEST_DUPLICATE_KEY",
    "E_NPKG_METADATA_DUPLICATE_KEY",
    "E_NPKG_WITNESS_DUPLICATE_KEY",
  ],
  metadata_id_mismatch: ["E_NPKG_METADATA_ID_MISMATCH"],
  invalid_metadata: ["E_NPKG_INVALID_METADATA"],
  too_short: ["E_NPKG_TOO_SHORT"],
  length_mismatch: ["E_NPKG_LENGTH_MISMATCH"],
  bad_magic: ["E_NPKG_BAD_MAGIC"],
  padding_tamper: ["E_NPKG_PADDING_TAMPER"],
  invalid_elf_slice: ["E_NPKG_ELF_HEADER", "E_NPKG_ELF_INVALID"],
  exec_text_mismatch: ["E_NPKG_EXEC_TEXT_MISMATCH"],
  duplicate_isa_profile: ["E_NPKG_DUPLICATE_ISA"],
  overlap: ["E_NPKG_OVERLAP"],
  unaligned_section: ["E_NPKG_UNALIGNED_SECTION"],
  invalid_fat: ["E_NPKG_INVALID_FAT"],
  flag_mismatch: ["E_NPKG_FLAG_MISMATCH"],
  nonzero_reserved: ["E_NPKG_NONZERO_RESERVED"],
};

function decodeHex(hex: string): Uint8Array {
  if (hex.length % 2 !== 0) {
    throw new Error(`odd hex length: ${hex.length}`);
  }
  const out = new Uint8Array(hex.length / 2);
  for (let i = 0; i < out.length; i++) {
    out[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

function applyMutation(base: Uint8Array, mutation: Mutation | null, id: string): Uint8Array {
  if (!mutation) return base;
  const buf = new Uint8Array(base);
  switch (mutation.kind) {
    case "xor_byte": {
      buf[mutation.offset!] ^= mutation.mask!;
      return buf;
    }
    case "xor_byte_rehash_outer_payload": {
      buf[mutation.offset!] ^= mutation.mask!;
      const dv = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
      const payOff = Number(dv.getBigUint64(176, true));
      const payLen = Number(dv.getBigUint64(184, true));
      const payB3 = blake3_256(buf.subarray(payOff, payOff + payLen));
      buf.set(payB3, 112);
      buf.set(payB3, 320);
      buf.set(blake3_256(buf.subarray(0, NPKG_HEADER_HASH_COVERED)), 480);
      return buf;
    }
    case "overwrite_metadata_rehash": {
      const dv = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
      const metaOff = Number(dv.getBigUint64(160, true));
      const metaLen = Number(dv.getBigUint64(168, true));
      const replacement = new TextEncoder().encode(mutation.metadata_json!);
      if (replacement.length > metaLen) {
        throw new Error(`${id}: replacement metadata exceeds section`);
      }
      const padded = new Uint8Array(metaLen);
      padded.fill(0x20);
      padded.set(replacement, 0);
      buf.set(padded, metaOff);
      buf.set(blake3_256(padded), 288);
      buf.set(blake3_256(buf.subarray(0, NPKG_HEADER_HASH_COVERED)), 480);
      return buf;
    }
    case "truncate": {
      return buf.subarray(0, mutation.len!);
    }
    case "append_hex": {
      const extra = decodeHex(mutation.bytes_hex!);
      const out = new Uint8Array(buf.length + extra.length);
      out.set(buf, 0);
      out.set(extra, buf.length);
      return out;
    }
    case "overwrite_hex": {
      const patch = decodeHex(mutation.bytes_hex!);
      buf.set(patch, mutation.offset!);
      return buf;
    }
    case "xor_header_rehash": {
      buf[mutation.offset!] ^= mutation.mask!;
      buf.set(blake3_256(buf.subarray(0, NPKG_HEADER_HASH_COVERED)), 480);
      return buf;
    }
    case "overwrite_hex_rehash_outer_payload": {
      const patch = decodeHex(mutation.bytes_hex!);
      buf.set(patch, mutation.offset!);
      const dv = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
      const payOff = Number(dv.getBigUint64(176, true));
      const payLen = Number(dv.getBigUint64(184, true));
      const payB3 = blake3_256(buf.subarray(payOff, payOff + payLen));
      buf.set(payB3, 112);
      buf.set(payB3, 320);
      buf.set(blake3_256(buf.subarray(0, NPKG_HEADER_HASH_COVERED)), 480);
      return buf;
    }
    case "overwrite_nfat_slice_hex_rehash": {
      const sliceIdx = mutation.slice_index!;
      const relOff = mutation.slice_rel_offset!;
      const patch = decodeHex(mutation.bytes_hex!);
      const dv = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
      const payOff = Number(dv.getBigUint64(176, true));
      const payLen = Number(dv.getBigUint64(184, true));
      const rec = payOff + 16 + sliceIdx * 64;
      const sOff = Number(dv.getBigUint64(rec + 8, true));
      const sLen = Number(dv.getBigUint64(rec + 16, true));
      buf.set(patch, payOff + sOff + relOff);
      buf.set(blake3_256(buf.subarray(payOff + sOff, payOff + sOff + sLen)), rec + 32);
      const payB3 = blake3_256(buf.subarray(payOff, payOff + payLen));
      buf.set(payB3, 112);
      buf.set(payB3, 320);
      buf.set(blake3_256(buf.subarray(0, NPKG_HEADER_HASH_COVERED)), 480);
      return buf;
    }
    default:
      throw new Error(`${id}: unsupported mutation kind`);
  }
}

describe("Canonical .npkg Conformance Suite v1 (Bun TypeScript SDK)", () => {
  test("executes all 46 positive and adversarial vectors with 0 divergences", () => {
    const suite = JSON.parse(
      readFileSync(resolve(SUITE_ROOT, "conformance_vectors.json"), "utf8")
    ) as ConformanceSuite;
    expect(suite.schema).toBe(EXPECTED_SCHEMA);
    expect(suite.known_divergences).toEqual([]);
    expect(suite.vectors.length).toBeGreaterThanOrEqual(40);

    let applicableRan = 0;

    for (const vec of suite.vectors) {
      expect(Object.keys(vec.verifier_divergences)).toEqual([]);
      expect(vec.applicable_verifiers).toContain(VERIFIER_ID);

      const baseBytes = new Uint8Array(readFileSync(resolve(SUITE_ROOT, vec.npkg_file)));
      const npkgBytes = applyMutation(baseBytes, vec.mutation, vec.id);
      const manifestJson = readFileSync(resolve(SUITE_ROOT, vec.manifest_file), "utf8");
      const targetIsa = vec.target_isa ?? undefined;

      applicableRan++;
      if (vec.expected_accept) {
        const auth = verifyNpkgWithPinnedManifest(npkgBytes, manifestJson, targetIsa);
        expect(auth.trustLevel).toBe(HONEST_TRUST_LEVEL);
        expect(auth.leanProofReplayed).toBe(false);
        expect(auth.manifestSchema).toBe(SCHEMA_PINNED_SPEC_MANIFEST_V2);
      } else {
        const wantCodes = ERROR_CLASS_TO_CODES[vec.expected_error_class!];
        expect(wantCodes).toBeDefined();
        let caught: unknown = null;
        try {
          if (vec.post_auth_lookup_symbol !== null) {
            if (process.arch === "x64") {
              const mod = loadUnadmittedNpkg(npkgBytes, manifestJson, targetIsa);
              try {
                mod.getFunction(vec.post_auth_lookup_symbol, {
                  args: [FFIType.u32],
                  returns: FFIType.u32,
                });
              } finally {
                mod.close();
              }
            } else {
              const auth = verifyNpkgWithPinnedManifest(npkgBytes, manifestJson, targetIsa);
              if (!auth.pinnedSymbols.includes(vec.post_auth_lookup_symbol)) {
                throw new NpkgError("E_NPKG_UNPINNED_SYMBOL", "unpinned symbol");
              }
            }
          } else {
            verifyNpkgWithPinnedManifest(npkgBytes, manifestJson, targetIsa);
          }
        } catch (err) {
          caught = err;
        }
        expect(caught).toBeInstanceOf(NpkgError);
        expect(wantCodes).toContain((caught as NpkgError).code);
      }
    }

    expect(applicableRan).toBe(suite.vectors.length);
  });

  test("executes all 46 .npkg vectors via Verus-backed libnoble_verify_abi automatically", () => {
    const libPath = discoverVerifiedAbiLib();
    if (!libPath || !existsSync(libPath)) {
      return;
    }
    const suite = JSON.parse(
      readFileSync(resolve(SUITE_ROOT, "conformance_vectors.json"), "utf8")
    ) as ConformanceSuite;
    expect(suite.vectors.length).toBe(46);

    for (const vec of suite.vectors) {
      const baseBytes = new Uint8Array(readFileSync(resolve(SUITE_ROOT, vec.npkg_file)));
      const npkgBytes = applyMutation(baseBytes, vec.mutation, vec.id);
      const manifestJson = readFileSync(resolve(SUITE_ROOT, vec.manifest_file), "utf8");
      const targetIsa = vec.target_isa ?? undefined;
      const lookupSym = vec.post_auth_lookup_symbol ?? undefined;

      if (vec.expected_accept) {
        const res = verifyNpkgViaVerifiedAbi(npkgBytes, manifestJson, targetIsa, lookupSym, libPath);
        expect(res.trustLevel).toBe(HONEST_TRUST_LEVEL);
        expect(res.leanProofReplayed).toBe(false);
        expect(Buffer.from(res.npkgBlake3).toString("hex")).toBe(
          Buffer.from(blake3_256(npkgBytes)).toString("hex")
        );
      } else {
        const wantCodes = ERROR_CLASS_TO_CODES[vec.expected_error_class!];
        let caught: unknown = null;
        try {
          verifyNpkgViaVerifiedAbi(npkgBytes, manifestJson, targetIsa, lookupSym, libPath);
        } catch (err) {
          caught = err;
        }
        expect(caught).toBeInstanceOf(NpkgError);
        expect(wantCodes).toContain((caught as NpkgError).code);
      }
    }
  });

  test("replays a pinned NLD1 proof unadmitted and rejects 1-bit tampered NLD1 before mprotect(RX)", () => {
    const libPath = discoverVerifiedAbiLib();
    if (!libPath || !existsSync(libPath)) {
      return;
    }
    const npkgBytes = new Uint8Array(readFileSync(resolve(SUITE_ROOT, "fixtures/v1_single_isa.npkg")));
    const manifestJson = readFileSync(resolve(SUITE_ROOT, "manifests/v1_single_isa_valid.json"), "utf8");
    const baseNdjson = new TextEncoder().encode(
      '{"meta":{"format":{"version":"3.1.0"}}}\n' +
        '{"in":1,"str":{"pre":0,"str":"BaseIdProp"}}\n' +
        '{"in":2,"str":{"pre":0,"str":"p"}}\n' +
        '{"in":3,"str":{"pre":0,"str":"hp"}}\n' +
        '{"ie":0,"sort":0}\n' +
        '{"ie":1,"bvar":0}\n' +
        '{"ie":2,"bvar":1}\n' +
        '{"ie":3,"forallE":{"binderInfo":"default","body":2,"name":3,"type":1}}\n' +
        '{"ie":4,"forallE":{"binderInfo":"default","body":3,"name":2,"type":0}}\n' +
        '{"def":{"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":0,"value":4}}\n'
    );
    const nld1Wire = decodeHex(
      "4e4c443101000000380616808feeab039756ca68f588ae386f737b4acd3770ea" +
        "bab32ed714a0d540010000000100000004000000040000000000000005000000" +
        "17c0d29b6ac0a53fbbfbdb7913e29a105916cad2319767e483bc2afdd0262325" +
        "0a44656c7461496454686d0a42617365496450726f7001700268700100000100" +
        "0101000201000302020001000000040400020204030001030201000004"
    );

    // The ABI pairs a sidecar NLD1 with a package only through the package's witness
    // commitment or caller pins; without either it fails closed.
    let caughtUnbound: unknown = null;
    try {
      loadUnadmittedNpkgNld1(npkgBytes, manifestJson, baseNdjson, nld1Wire, "DeltaIdThm", undefined, libPath);
    } catch (err) {
      caughtUnbound = err;
    }
    expect(caughtUnbound).toBeInstanceOf(NpkgError);
    expect((caughtUnbound as NpkgError).code).toBe("E_NLD1_DELTA_PIN_MISMATCH");
    const pins = {
      expectedSpecId: npkgBytes.slice(16, 48),
      expectedExecTextBlake3: npkgBytes.slice(352, 384),
      expectedDeltaPayloadBlake3: nld1Wire.slice(64, 96),
    };

    const { mod, nld1 } = loadUnadmittedNpkgNld1(
      npkgBytes,
      manifestJson,
      baseNdjson,
      nld1Wire,
      "DeltaIdThm",
      undefined,
      libPath,
      pins
    );
    try {
      // Replayed, but bound to no consumer statement or code bytes: not admission (audit F2).
      expect(nld1.admitted).toBe(false);
      expect(nld1.trustLevel).toBe("replayed_unbound_unadmitted");
      expect(nld1.leanProofReplayed).toBe(true);
      expect(nld1.deltaCheckedTheorems).toBe(1);
      if (process.arch === "x64") {
        const addFn = mod.getFunction("noble_add_u32", {
          args: [FFIType.u32, FFIType.u32],
          returns: FFIType.u32,
        });
        expect(addFn(19, 23)).toBe(42);
      }
    } finally {
      mod.close();
    }

    // 1-bit tamper in NLD1 fails closed before mprotect(RX)
    const badNld1 = new Uint8Array(nld1Wire);
    badNld1[badNld1.length - 1] ^= 0x01;
    let caughtTamper: unknown = null;
    try {
      loadUnadmittedNpkgNld1(npkgBytes, manifestJson, baseNdjson, badNld1, "DeltaIdThm", undefined, libPath, pins);
    } catch (err) {
      caughtTamper = err;
    }
    expect(caughtTamper).toBeInstanceOf(NpkgError);
    expect((caughtTamper as NpkgError).code).toBe("E_DELTA_PAYLOAD_HASH_MISMATCH");

    // Missing symbol delta (target in base) fails closed
    let caughtMissing: unknown = null;
    try {
      verifyNpkgNld1ViaVerifiedAbi(npkgBytes, baseNdjson, nld1Wire, "BaseIdProp", { libPath });
    } catch (err) {
      caughtMissing = err;
    }
    expect(caughtMissing).toBeInstanceOf(NpkgError);
    expect((caughtMissing as NpkgError).code).toBe("E_NLD1_MISSING_SYMBOL_DELTA");
  });
});
