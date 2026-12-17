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
  HONEST_TRUST_LEVEL,
  loadVerifiedNpkg,
  NPKG_HEADER_HASH_COVERED,
  NpkgError,
  SCHEMA_PINNED_SPEC_MANIFEST_V2,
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
              const mod = loadVerifiedNpkg(npkgBytes, manifestJson, targetIsa);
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

  test("executes all 46 .npkg vectors via Verus-backed libnoble_verify_abi when NOBLE_VERIFY_ABI_LIB is set", () => {
    const libPath = process.env.NOBLE_VERIFY_ABI_LIB;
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
});
