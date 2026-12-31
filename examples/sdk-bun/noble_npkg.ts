/**
 * Zero-dependency Bun TypeScript consumer SDK for Noble `.npkg` v1/v2 containers.
 *
 * Honest Trust Boundary (matching docs/SCOPE_CARD.md and Vault #37):
 * - `trustLevel: "authenticated_pinned_code"`, `leanProofReplayed: false`:
 *   Authenticating an `.npkg` against `noble-pinned-spec-manifest/v2` proves container
 *   integrity, zero-padding gaps, all 6 section BLAKE3-256 digests, `NFAT` multi-ISA
 *   slices, and exact symbol code/offset pins. It does NOT replay Lean 4.35 proofs.
 * - Pure verification & `libnoble_verify_abi` admission delegation (`admitNpkgV3`):
 *   zero raw `libc` `mmap`/`mprotect` executable mapping inside TypeScript.
 */

import { CString, dlopen, FFIType, ptr } from "bun:ffi";
import { existsSync } from "node:fs";
import { resolve } from "node:path";

export const NPKG_MAGIC_V1 = new Uint8Array([0x4e, 0x50, 0x4b, 0x47, 0x01, 0x00, 0x00, 0x00]);
export const NPKG_MAGIC_V2 = new Uint8Array([0x4e, 0x50, 0x4b, 0x47, 0x02, 0x00, 0x00, 0x00]);
export const NPKG_VERSION_V1 = 1;
export const NPKG_VERSION_V2 = 2;
export const NPKG_HEADER_SIZE = 512;
export const NPKG_HEADER_HASH_COVERED = 480;
export const NPKG_PAGE_SIZE = 4096;
export const NPKG_SYMTAB_ENTRY_SIZE = 128;
export const NPKG_SYM_NAME_MAX = 64;
export const NPKG_MAX_SYMBOLS = 4096;
export const NPKG_MAX_METADATA_BYTES = 16 * 1024 * 1024;
export const NPKG_MAX_FILE_BYTES = 256 * 1024 * 1024;
export const NPKG_MAX_ISA_SLICES = 16;

export const NPKG_FLAG_HAS_EXEC_TEXT = 1 << 0;
export const NPKG_FLAG_HAS_WITNESS = 1 << 1;
export const NPKG_FLAG_HAS_APPROVAL = 1 << 2;
export const NPKG_FLAG_ELF_EXEC = 1 << 3;
export const NPKG_FLAG_ELF_DYN = 1 << 4;
export const NPKG_FLAG_FAT_MULTI_ISA = 1 << 5;
export const NPKG_KNOWN_FLAGS_MASK =
  NPKG_FLAG_HAS_EXEC_TEXT |
  NPKG_FLAG_HAS_WITNESS |
  NPKG_FLAG_HAS_APPROVAL |
  NPKG_FLAG_ELF_EXEC |
  NPKG_FLAG_ELF_DYN |
  NPKG_FLAG_FAT_MULTI_ISA;

export const NFAT_PAYLOAD_MAGIC = new Uint8Array([0x4e, 0x46, 0x41, 0x54, 0x01, 0x00, 0x00, 0x00]);
export const NFAT_PAYLOAD_HEADER_SIZE = 16;
export const NFAT_SLICE_RECORD_SIZE = 64;

export const SCHEMA_PINNED_SPEC_MANIFEST_V1 = "noble-pinned-spec-manifest/v1";
export const SCHEMA_PINNED_SPEC_MANIFEST_V2 = "noble-pinned-spec-manifest/v2";
export const SYMBOL_RECEIPT_BUNDLE_SCHEMA = "noble-symbol-receipt-bundle/v1";
export const SYMBOL_RECEIPT_BUNDLE_DIGEST_DOMAIN = "noble-symbol-receipt-bundle-digest/v1";

export const HONEST_TRUST_LEVEL = "authenticated_pinned_code" as const;
export const HONEST_SCOPE_NOTICE =
  "authenticated_pinned_code ONLY (leanProofReplayed=false): verifies .npkg container " +
  "integrity, NFAT multi-ISA slices, and noble-pinned-spec-manifest/v2 exact symbol code/offset " +
  "pins; does NOT replay Lean 4.35 proof exports.";

export const ISA_WIRE_ID_TO_NAME: Record<number, string> = {
  1: "x86_64-avx512vl",
  2: "x86_64-avx2",
  3: "x86_64-baseline",
  4: "aarch64-neon",
  5: "wasm32",
  6: "riscv64",
};

export const ISA_NAME_TO_WIRE_ID: Record<string, number> = {
  "x86_64-avx512vl": 1,
  "x86_64-avx2": 2,
  "x86_64-baseline": 3,
  "aarch64-neon": 4,
  wasm32: 5,
  riscv64: 6,
};

export class NpkgError extends Error {
  readonly code: string;
  constructor(code: string, message: string) {
    super(`${code}: ${message}`);
    this.name = "NpkgError";
    this.code = code;
  }
}

// ---------------------------------------------------------------------------
// Pure TypeScript BLAKE3-256 (zero external dependencies)
// ---------------------------------------------------------------------------

const B3_IV = new Uint32Array([
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
]);
const B3_MSG_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const B3_CHUNK_LEN = 1024;
const B3_BLOCK_LEN = 64;
const B3_CHUNK_START = 1;
const B3_CHUNK_END = 2;
const B3_PARENT = 4;
const B3_ROOT = 8;

function rotr32(x: number, n: number): number {
  return (x >>> n) | (x << (32 - n));
}

function b3G(
  s: Uint32Array,
  a: number,
  b: number,
  c: number,
  d: number,
  mx: number,
  my: number
): void {
  s[a] = (s[a] + s[b] + mx) >>> 0;
  s[d] = rotr32(s[d] ^ s[a], 16) >>> 0;
  s[c] = (s[c] + s[d]) >>> 0;
  s[b] = rotr32(s[b] ^ s[c], 12) >>> 0;
  s[a] = (s[a] + s[b] + my) >>> 0;
  s[d] = rotr32(s[d] ^ s[a], 8) >>> 0;
  s[c] = (s[c] + s[d]) >>> 0;
  s[b] = rotr32(s[b] ^ s[c], 7) >>> 0;
}

function b3Compress(
  cv: Uint32Array,
  blockWords: Uint32Array,
  counter: bigint,
  blockLen: number,
  flags: number
): Uint32Array {
  const s = new Uint32Array(16);
  s.set(cv, 0);
  s[8] = B3_IV[0];
  s[9] = B3_IV[1];
  s[10] = B3_IV[2];
  s[11] = B3_IV[3];
  s[12] = Number(counter & 0xffffffffn) >>> 0;
  s[13] = Number((counter >> 32n) & 0xffffffffn) >>> 0;
  s[14] = blockLen >>> 0;
  s[15] = flags >>> 0;

  let m = new Uint32Array(blockWords);
  const nextM = new Uint32Array(16);
  for (let r = 0; r < 7; r++) {
    b3G(s, 0, 4, 8, 12, m[0], m[1]);
    b3G(s, 1, 5, 9, 13, m[2], m[3]);
    b3G(s, 2, 6, 10, 14, m[4], m[5]);
    b3G(s, 3, 7, 11, 15, m[6], m[7]);
    b3G(s, 0, 5, 10, 15, m[8], m[9]);
    b3G(s, 1, 6, 11, 12, m[10], m[11]);
    b3G(s, 2, 7, 8, 13, m[12], m[13]);
    b3G(s, 3, 4, 9, 14, m[14], m[15]);
    if (r < 6) {
      for (let i = 0; i < 16; i++) {
        nextM[i] = m[B3_MSG_PERM[i]];
      }
      m.set(nextM);
    }
  }
  for (let i = 0; i < 8; i++) {
    s[i] = (s[i] ^ s[i + 8]) >>> 0;
    s[i + 8] = (s[i + 8] ^ cv[i]) >>> 0;
  }
  return s;
}

function blockBytesToWords(block: Uint8Array): Uint32Array {
  const padded = new Uint8Array(B3_BLOCK_LEN);
  padded.set(block);
  const dv = new DataView(padded.buffer);
  const words = new Uint32Array(16);
  for (let i = 0; i < 16; i++) {
    words[i] = dv.getUint32(i * 4, true);
  }
  return words;
}

function chunkCv(chunk: Uint8Array, counter: bigint, isRoot: boolean): Uint32Array {
  let cv = new Uint32Array(B3_IV);
  if (chunk.length === 0) {
    const flags = B3_CHUNK_START | B3_CHUNK_END | (isRoot ? B3_ROOT : 0);
    return b3Compress(cv, new Uint32Array(16), counter, 0, flags).slice(0, 8);
  }
  let offset = 0;
  let blockIdx = 0;
  while (offset < chunk.length) {
    const end = Math.min(offset + B3_BLOCK_LEN, chunk.length);
    const block = chunk.subarray(offset, end);
    let flags = 0;
    if (blockIdx === 0) flags |= B3_CHUNK_START;
    if (end === chunk.length) {
      flags |= B3_CHUNK_END;
      if (isRoot) flags |= B3_ROOT;
    }
    cv = b3Compress(cv, blockBytesToWords(block), counter, block.length, flags).slice(0, 8);
    offset = end;
    blockIdx++;
  }
  return cv;
}

function parentWords(left: Uint32Array, right: Uint32Array): Uint32Array {
  const out = new Uint32Array(16);
  out.set(left, 0);
  out.set(right, 8);
  return out;
}

function wordsToBytes32(words: Uint32Array): Uint8Array {
  const out = new Uint8Array(32);
  const dv = new DataView(out.buffer);
  for (let i = 0; i < 8; i++) {
    dv.setUint32(i * 4, words[i], true);
  }
  return out;
}

export function blake3_256(data: Uint8Array): Uint8Array {
  const total = data.length;
  if (total <= B3_CHUNK_LEN) {
    return wordsToBytes32(chunkCv(data, 0n, true));
  }
  const stack: Uint32Array[] = [];
  let counter = 0n;
  let pos = 0;
  while (pos + B3_CHUNK_LEN < total) {
    let cv = chunkCv(data.subarray(pos, pos + B3_CHUNK_LEN), counter, false);
    counter += 1n;
    pos += B3_CHUNK_LEN;
    let totalChunks = counter;
    while ((totalChunks & 1n) === 0n) {
      const left = stack.pop()!;
      cv = b3Compress(B3_IV, parentWords(left, cv), 0n, B3_BLOCK_LEN, B3_PARENT).slice(0, 8);
      totalChunks >>= 1n;
    }
    stack.push(cv);
  }
  let right = chunkCv(data.subarray(pos, total), counter, false);
  while (stack.length > 1) {
    const left = stack.pop()!;
    right = b3Compress(B3_IV, parentWords(left, right), 0n, B3_BLOCK_LEN, B3_PARENT).slice(0, 8);
  }
  const left = stack.pop()!;
  const root = b3Compress(
    B3_IV,
    parentWords(left, right),
    0n,
    B3_BLOCK_LEN,
    B3_PARENT | B3_ROOT
  ).slice(0, 8);
  return wordsToBytes32(root);
}

export function toHex(bytes: Uint8Array): string {
  let out = "";
  for (let i = 0; i < bytes.length; i++) {
    out += bytes[i].toString(16).padStart(2, "0");
  }
  return out;
}

export function blake3_256Hex(data: Uint8Array): string {
  return toHex(blake3_256(data));
}

function ctEqual(a: Uint8Array, b: Uint8Array): boolean {
  if (a.length !== b.length) return false;
  let diff = 0;
  for (let i = 0; i < a.length; i++) {
    diff |= a[i] ^ b[i];
  }
  return diff === 0;
}

// ---------------------------------------------------------------------------
// `.npkg` v1/v2 + `NFAT` Verification
// ---------------------------------------------------------------------------

export interface NpkgSymbol {
  readonly name: string;
  readonly execOffset: number;
  readonly sizeBytes: number;
  readonly stackBoundBytes: number;
  readonly isa: string;
}

export interface NpkgFatSlice {
  readonly isaProfile: string;
  readonly wireId: number;
  readonly payloadOffset: number;
  readonly payloadSizeBytes: number;
  readonly artifactBlake3: Uint8Array;
  readonly payloadBytes: Uint8Array;
}

export interface NpkgStructuralPackage {
  readonly formatName: "single_isa_v1" | "fat_multi_isa_v1" | "fat_multi_isa_v2";
  readonly version: number;
  readonly flags: number;
  readonly elfKind: "ET_EXEC" | "ET_DYN";
  readonly isFatMultiIsa: boolean;
  readonly specId: Uint8Array;
  readonly contractId: Uint8Array;
  readonly abiId: Uint8Array;
  readonly artifactBlake3: Uint8Array;
  readonly headerBlake3: Uint8Array;
  readonly execTextBlake3: Uint8Array;
  readonly witnessBlake3: Uint8Array;
  readonly execText: Uint8Array;
  readonly payload: Uint8Array;
  readonly metadataBytes: Uint8Array;
  readonly metadataTextVaddr: number | null;
  readonly witnessBytes: Uint8Array;
  readonly symbols: readonly NpkgSymbol[];
  readonly fatSlices: readonly NpkgFatSlice[];
}

export interface AuthenticatedNpkgPackage {
  readonly pkg: NpkgStructuralPackage;
  readonly manifestSchema: typeof SCHEMA_PINNED_SPEC_MANIFEST_V2;
  readonly manifestBlake3Hex: string;
  readonly targetIsa: string | undefined;
  readonly pinnedSymbols: readonly string[];
  readonly authenticatedSymbols: readonly NpkgSymbol[];
  readonly trustLevel: typeof HONEST_TRUST_LEVEL;
  readonly leanProofReplayed: false;
  readonly honestScopeNotice: string;
}

function readU64Safe(dv: DataView, off: number, label: string): number {
  const v = dv.getBigUint64(off, true);
  if (v > BigInt(Number.MAX_SAFE_INTEGER)) {
    throw new NpkgError("E_NPKG_SECTION_OOB", `${label} exceeds safe integer range`);
  }
  return Number(v);
}

function checkedSlice(buf: Uint8Array, off: number, len: number, label: string): Uint8Array {
  if (len === 0) {
    if (off !== 0) {
      throw new NpkgError("E_NPKG_SECTION_OOB", `empty section ${label} has non-zero offset ${off}`);
    }
    return new Uint8Array(0);
  }
  if (off < NPKG_HEADER_SIZE || off + len > buf.length) {
    throw new NpkgError("E_NPKG_SECTION_OOB", `section ${label} [${off}..+${len}) out of bounds`);
  }
  return buf.subarray(off, off + len);
}

function verifyZeroGaps(buf: Uint8Array, regions: Array<[number, number, string]>): void {
  regions.sort((a, b) => (a[0] !== b[0] ? a[0] - b[0] : a[1] - b[1]));
  let cursor = 0;
  let prev = "start";
  for (const [start, end, name] of regions) {
    if (start < cursor) {
      throw new NpkgError("E_NPKG_OVERLAP", `regions ${prev} and ${name} overlap`);
    }
    for (let i = cursor; i < start; i++) {
      if (buf[i] !== 0) {
        throw new NpkgError(
          "E_NPKG_PADDING_TAMPER",
          `non-zero padding byte 0x${buf[i].toString(16)} at offset ${i}`
        );
      }
    }
    cursor = end;
    prev = name;
  }
  for (let i = cursor; i < buf.length; i++) {
    if (buf[i] !== 0) {
      throw new NpkgError(
        "E_NPKG_PADDING_TAMPER",
        `non-zero trailing padding byte 0x${buf[i].toString(16)} at offset ${i}`
      );
    }
  }
}

function decodeNulPaddedStr(slice: Uint8Array, field: string): string {
  const nul = slice.indexOf(0);
  if (nul === -1) throw new NpkgError("E_NPKG_BAD_SYMBOL", `${field} missing NUL terminator`);
  if (nul === 0) throw new NpkgError("E_NPKG_BAD_SYMBOL", `${field} is empty`);
  for (let i = nul; i < slice.length; i++) {
    if (slice[i] !== 0) {
      throw new NpkgError("E_NPKG_BAD_SYMBOL", `${field} has non-zero bytes after NUL`);
    }
  }
  return new TextDecoder("utf-8", { fatal: true }).decode(slice.subarray(0, nul));
}

function decodeNfatDirectory(payload: Uint8Array): NpkgFatSlice[] {
  if (
    payload.length < NFAT_PAYLOAD_HEADER_SIZE ||
    !ctEqual(payload.subarray(0, 8), NFAT_PAYLOAD_MAGIC)
  ) {
    throw new NpkgError("E_NPKG_INVALID_FAT", "fat payload missing NFAT\\x01\\x00\\x00\\x00 magic");
  }
  const dv = new DataView(payload.buffer, payload.byteOffset, payload.byteLength);
  const count = dv.getUint32(8, true);
  const rsv = dv.getUint32(12, true);
  if (rsv !== 0 || count === 0 || count > NPKG_MAX_ISA_SLICES) {
    throw new NpkgError("E_NPKG_INVALID_FAT", `invalid NFAT header (count=${count}, rsv=${rsv})`);
  }
  const dirEnd = NFAT_PAYLOAD_HEADER_SIZE + count * NFAT_SLICE_RECORD_SIZE;
  if (dirEnd > payload.length) {
    throw new NpkgError("E_NPKG_INVALID_FAT", "NFAT payload truncated inside directory");
  }

  const seen = new Set<string>();
  const regions: Array<[number, number, string]> = [[0, dirEnd, "fat_dir"]];
  const slices: NpkgFatSlice[] = [];
  let prevEnd = dirEnd;

  for (let idx = 0; idx < count; idx++) {
    const recOff = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
    const wireId = dv.getUint32(recOff, true);
    const rsv0 = dv.getUint32(recOff + 4, true);
    const slOff = readU64Safe(dv, recOff + 8, "nfat.slice_off");
    const slLen = readU64Safe(dv, recOff + 16, "nfat.slice_len");
    const rsv1 = dv.getBigUint64(recOff + 24, true);
    const slB3 = payload.subarray(recOff + 32, recOff + 64);
    if (rsv0 !== 0 || rsv1 !== 0n) {
      throw new NpkgError("E_NPKG_INVALID_FAT", `NFAT record[${idx}] reserved non-zero`);
    }
    const isaProfile = ISA_WIRE_ID_TO_NAME[wireId];
    if (!isaProfile) {
      throw new NpkgError("E_NPKG_UNKNOWN_ISA", `NFAT record[${idx}] unknown wire_id=${wireId}`);
    }
    if (seen.has(isaProfile)) {
      throw new NpkgError("E_NPKG_DUPLICATE_ISA", `duplicate NFAT profile ${isaProfile}`);
    }
    seen.add(isaProfile);
    if (slLen === 0 || slOff < dirEnd || slOff + slLen > payload.length) {
      throw new NpkgError("E_NPKG_SECTION_OOB", `NFAT slice ${isaProfile} out of bounds`);
    }
    if ((slOff & 7) !== 0) {
      throw new NpkgError(
        "E_NPKG_UNALIGNED_SECTION",
        `NFAT slice ${isaProfile} offset ${slOff} is not 8-byte aligned`
      );
    }
    if (slOff < prevEnd) {
      throw new NpkgError(
        "E_NPKG_OVERLAP",
        `NFAT slice ${isaProfile} offset ${slOff} precedes previous end ${prevEnd}`
      );
    }
    prevEnd = slOff + slLen;
    const slBytes = payload.subarray(slOff, slOff + slLen);
    if (!ctEqual(blake3_256(slBytes), slB3)) {
      throw new NpkgError("E_NPKG_SLICE_HASH_MISMATCH", `NFAT slice ${isaProfile} BLAKE3 mismatch`);
    }
    regions.push([slOff, slOff + slLen, isaProfile]);
    slices.push({
      isaProfile,
      wireId,
      payloadOffset: slOff,
      payloadSizeBytes: slLen,
      artifactBlake3: new Uint8Array(slB3),
      payloadBytes: slBytes,
    });
  }
  verifyZeroGaps(payload, regions);
  return slices;
}

export function selectIsaSlice(
  pkg: NpkgStructuralPackage,
  preferredProfiles: readonly string[]
): NpkgFatSlice | null {
  for (const prof of preferredProfiles) {
    const hit = pkg.fatSlices.find((sl) => sl.isaProfile === prof);
    if (hit) return hit;
  }
  return null;
}

export function verifyNpkgStructural(bytes: Uint8Array): NpkgStructuralPackage {
  if (bytes.length < NPKG_HEADER_SIZE) {
    throw new NpkgError("E_NPKG_TOO_SHORT", `input ${bytes.length} B < ${NPKG_HEADER_SIZE} B`);
  }
  if (bytes.length > NPKG_MAX_FILE_BYTES) {
    throw new NpkgError("E_NPKG_TOO_LARGE", `input ${bytes.length} B > ${NPKG_MAX_FILE_BYTES} B`);
  }
  const dv = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const magic = bytes.subarray(0, 8);
  const version = dv.getUint32(8, true);
  const flags = dv.getUint32(12, true);

  const isFat = (flags & NPKG_FLAG_FAT_MULTI_ISA) !== 0;
  let formatName: "single_isa_v1" | "fat_multi_isa_v1" | "fat_multi_isa_v2";
  if (ctEqual(magic, NPKG_MAGIC_V1) && version === NPKG_VERSION_V1) {
    formatName = isFat ? "fat_multi_isa_v1" : "single_isa_v1";
  } else if (ctEqual(magic, NPKG_MAGIC_V2) && version === NPKG_VERSION_V2) {
    if (!isFat) {
      throw new NpkgError("E_NPKG_FLAG_MISMATCH", ".npkg v2 requires NPKG_FLAG_FAT_MULTI_ISA");
    }
    formatName = "fat_multi_isa_v2";
  } else if (ctEqual(magic, NPKG_MAGIC_V1) || ctEqual(magic, NPKG_MAGIC_V2)) {
    throw new NpkgError("E_NPKG_BAD_VERSION", `mismatched magic/version (${version})`);
  } else {
    throw new NpkgError("E_NPKG_BAD_MAGIC", "invalid .npkg magic bytes");
  }

  if ((flags & ~NPKG_KNOWN_FLAGS_MASK) !== 0) {
    throw new NpkgError("E_NPKG_UNKNOWN_FLAGS", `unknown flags 0x${flags.toString(16)}`);
  }
  const reservedZero = dv.getBigUint64(248, true);
  let paddingNonZero = false;
  for (let i = 448; i < 480; i++) {
    if (bytes[i] !== 0) paddingNonZero = true;
  }
  if (reservedZero !== 0n || paddingNonZero) {
    throw new NpkgError("E_NPKG_NONZERO_RESERVED", "header reserved/padding bytes must be zero");
  }

  const hasExec = (flags & NPKG_FLAG_ELF_EXEC) !== 0;
  const hasDyn = (flags & NPKG_FLAG_ELF_DYN) !== 0;
  if (hasExec === hasDyn) {
    throw new NpkgError("E_NPKG_FLAG_MISMATCH", "exactly one of ELF_EXEC or ELF_DYN must be set");
  }
  const elfKind: "ET_EXEC" | "ET_DYN" = hasExec ? "ET_EXEC" : "ET_DYN";

  const totalFileLen = readU64Safe(dv, 240, "total_file_len");
  if (totalFileLen !== bytes.length) {
    throw new NpkgError("E_NPKG_LENGTH_MISMATCH", `total_file_len ${totalFileLen} != ${bytes.length}`);
  }
  const headerB3 = bytes.subarray(480, 512);
  if (!ctEqual(blake3_256(bytes.subarray(0, NPKG_HEADER_HASH_COVERED)), headerB3)) {
    throw new NpkgError("E_NPKG_HEADER_HASH_MISMATCH", "header BLAKE3-256 mismatch");
  }

  const symtabOff = readU64Safe(dv, 144, "symtab_off");
  const symtabCount = dv.getUint32(152, true);
  const symtabEntrySize = dv.getUint32(156, true);
  const metadataOff = readU64Safe(dv, 160, "metadata_off");
  const metadataLen = readU64Safe(dv, 168, "metadata_len");
  const payloadOff = readU64Safe(dv, 176, "payload_off");
  const payloadLen = readU64Safe(dv, 184, "payload_len");
  const execTextOff = readU64Safe(dv, 192, "exec_text_off");
  const execTextLen = readU64Safe(dv, 200, "exec_text_len");
  const witnessOff = readU64Safe(dv, 208, "witness_off");
  const witnessLen = readU64Safe(dv, 216, "witness_len");
  const approvalOff = readU64Safe(dv, 224, "approval_off");
  const approvalLen = readU64Safe(dv, 232, "approval_len");

  if (symtabEntrySize !== NPKG_SYMTAB_ENTRY_SIZE || symtabCount > NPKG_MAX_SYMBOLS) {
    throw new NpkgError("E_NPKG_BAD_SYMTAB", "invalid symtab entry size or symbol count");
  }
  if (metadataLen === 0 || metadataLen > NPKG_MAX_METADATA_BYTES) {
    throw new NpkgError("E_NPKG_SECTION_OOB", "invalid metadata length");
  }
  if (payloadLen === 0 || payloadOff % NPKG_PAGE_SIZE !== 0) {
    throw new NpkgError("E_NPKG_UNALIGNED", "payload empty or not 4096-byte aligned");
  }
  if (
    ((flags & NPKG_FLAG_HAS_EXEC_TEXT) !== 0) !== (execTextLen > 0) ||
    ((flags & NPKG_FLAG_HAS_WITNESS) !== 0) !== (witnessLen > 0) ||
    ((flags & NPKG_FLAG_HAS_APPROVAL) !== 0) !== (approvalLen > 0)
  ) {
    throw new NpkgError("E_NPKG_FLAG_MISMATCH", "header section flags disagree with lengths");
  }
  if (execTextLen === 0 || execTextOff % NPKG_PAGE_SIZE !== 0) {
    throw new NpkgError("E_NPKG_UNALIGNED", "exec_text empty or not 4096-byte aligned");
  }
  if (symtabCount > 0 && symtabOff !== NPKG_HEADER_SIZE) {
    throw new NpkgError(
      "E_NPKG_UNALIGNED",
      `non-empty symtab must start at ${NPKG_HEADER_SIZE}, got ${symtabOff}`
    );
  }
  if (metadataOff % 8 !== 0) {
    throw new NpkgError("E_NPKG_UNALIGNED", `metadata_off ${metadataOff} not 8-byte aligned`);
  }
  if (witnessLen > 0 && witnessOff % 8 !== 0) {
    throw new NpkgError("E_NPKG_UNALIGNED", `witness_off ${witnessOff} not 8-byte aligned`);
  }
  if (approvalLen > 0 && approvalOff % 8 !== 0) {
    throw new NpkgError("E_NPKG_UNALIGNED", `approval_off ${approvalOff} not 8-byte aligned`);
  }

  const symtabLen = symtabCount * symtabEntrySize;
  const symtabSlice = checkedSlice(bytes, symtabOff, symtabLen, "symtab");
  const metadataSlice = checkedSlice(bytes, metadataOff, metadataLen, "metadata");
  const execTextSlice = checkedSlice(bytes, execTextOff, execTextLen, "exec_text");
  const payloadSlice = checkedSlice(bytes, payloadOff, payloadLen, "payload");
  const witnessSlice = checkedSlice(bytes, witnessOff, witnessLen, "witness");
  const approvalSlice = checkedSlice(bytes, approvalOff, approvalLen, "approval");

  const regions: Array<[number, number, string]> = [[0, NPKG_HEADER_SIZE, "header"]];
  for (const [off, len, name] of [
    [symtabOff, symtabLen, "symtab"],
    [metadataOff, metadataLen, "metadata"],
    [execTextOff, execTextLen, "exec_text"],
    [payloadOff, payloadLen, "payload"],
    [witnessOff, witnessLen, "witness"],
    [approvalOff, approvalLen, "approval"],
  ] as const) {
    if (len > 0) regions.push([off, off + len, name]);
  }
  verifyZeroGaps(bytes, regions);

  const sectionChecks: Array<[string, Uint8Array, Uint8Array]> = [
    ["symtab", symtabSlice, bytes.subarray(256, 288)],
    ["metadata", metadataSlice, bytes.subarray(288, 320)],
    ["payload", payloadSlice, bytes.subarray(320, 352)],
    ["exec_text", execTextSlice, bytes.subarray(352, 384)],
    ["witness", witnessSlice, bytes.subarray(384, 416)],
    ["approval", approvalSlice, bytes.subarray(416, 448)],
  ];
  for (const [label, slice, expected] of sectionChecks) {
    if (!ctEqual(blake3_256(slice), expected)) {
      throw new NpkgError("E_NPKG_SECTION_HASH_MISMATCH", `${label} BLAKE3-256 mismatch`);
    }
  }
  const artifactB3 = bytes.subarray(112, 144);
  if (!ctEqual(artifactB3, bytes.subarray(320, 352))) {
    throw new NpkgError("E_NPKG_ARTIFACT_HASH_MISMATCH", "artifact_blake3 != payload_blake3");
  }

  const metadataTextVaddr = validateNpkgMetadataJson(
    metadataSlice,
    bytes.subarray(16, 48),
    bytes.subarray(48, 80),
    bytes.subarray(80, 112)
  );

  const symbols: NpkgSymbol[] = [];
  const seenSingle = new Set<string>();
  const seenFat = new Set<string>();
  for (let idx = 0; idx < symtabCount; idx++) {
    const base = idx * NPKG_SYMTAB_ENTRY_SIZE;
    const entry = symtabSlice.subarray(base, base + NPKG_SYMTAB_ENTRY_SIZE);
    const edv = new DataView(entry.buffer, entry.byteOffset, entry.byteLength);
    const name = decodeNulPaddedStr(entry.subarray(0, NPKG_SYM_NAME_MAX), "sym.name");
    const execOffset = edv.getUint32(64, true);
    const sizeBytes = edv.getUint32(68, true);
    const stackBoundBytes = edv.getUint32(72, true);
    const rsv = edv.getUint32(76, true);
    if (rsv !== 0) {
      throw new NpkgError("E_NPKG_BAD_SYMBOL", `symtab[${idx}] reserved field non-zero`);
    }
    if (sizeBytes === 0 || execOffset + sizeBytes > execTextLen) {
      throw new NpkgError("E_NPKG_SYMBOL_FORGED", `symbol ${name} exceeds exec_text`);
    }
    const isa = decodeNulPaddedStr(entry.subarray(80, 128), "sym.isa");
    if (isFat) {
      if (!(isa in ISA_NAME_TO_WIRE_ID)) {
        throw new NpkgError("E_NPKG_UNKNOWN_ISA", `fat symtab[${idx}] unknown ISA ${isa}`);
      }
      const key = `${name}@${isa}`;
      if (seenFat.has(key)) {
        throw new NpkgError("E_NPKG_DUPLICATE_SYMBOL", `duplicate fat symbol ${key}`);
      }
      seenFat.add(key);
    } else {
      if (seenSingle.has(name)) {
        throw new NpkgError("E_NPKG_DUPLICATE_SYMBOL", `duplicate symbol ${name}`);
      }
      seenSingle.add(name);
    }
    symbols.push({ name, execOffset, sizeBytes, stackBoundBytes, isa });
  }

  const fatSlices = isFat ? decodeNfatDirectory(payloadSlice) : [];
  return {
    formatName,
    version,
    flags,
    elfKind,
    isFatMultiIsa: isFat,
    specId: new Uint8Array(bytes.subarray(16, 48)),
    contractId: new Uint8Array(bytes.subarray(48, 80)),
    abiId: new Uint8Array(bytes.subarray(80, 112)),
    artifactBlake3: new Uint8Array(artifactB3),
    headerBlake3: new Uint8Array(headerB3),
    execTextBlake3: new Uint8Array(bytes.subarray(352, 384)),
    witnessBlake3: new Uint8Array(bytes.subarray(384, 416)),
    execText: execTextSlice,
    payload: payloadSlice,
    metadataBytes: metadataSlice,
    metadataTextVaddr,
    witnessBytes: witnessSlice,
    symbols,
    fatSlices,
  };
}

// ---------------------------------------------------------------------------
// ELF64 ET_DYN Loader-View Auditor & NFAT / Single-ISA exec_text Binding
// ---------------------------------------------------------------------------

const ELF_MAGIC = new Uint8Array([0x7f, 0x45, 0x4c, 0x46]);
const ELFCLASS64 = 2;
const ELFDATA2LSB = 1;
const EV_CURRENT = 1;
const ET_DYN = 3;
const EM_X86_64 = 62;
const ELF64_EHDR_SIZE = 64;
const ELF64_PHENTSIZE = 56;
const ELF64_SYM_SIZE = 24;
const PT_LOAD = 1;
const PT_DYNAMIC = 2;
const PT_INTERP = 3;
const PT_TLS = 7;
const PT_GNU_STACK = 0x6474e551;
const PF_X = 1;
const PF_W = 2;
const PF_R = 4;
const DT_NULL = 0n;
const DT_HASH = 4n;
const DT_STRTAB = 5n;
const DT_SYMTAB = 6n;
const DT_STRSZ = 10n;
const DT_SYMENT = 11n;
const DT_SONAME = 14n;
const DT_FLAGS = 30n;
const DF_TEXTREL = 0x4n;
const STB_GLOBAL = 1;
const STT_FUNC = 2;
const STT_GNU_IFUNC = 10;
const SHN_LORESERVE = 0xff00;
const MAX_NPKG_TEXT_BYTES = 262144;
const MAX_NPKG_EXEC_PADDING_BYTES = 63;
const MAX_NPKG_DYNSYM_ENTRIES = 65536;

interface PtLoadRec {
  pFlags: number;
  pOffset: number;
  pVaddr: number;
  pFilesz: number;
  pMemsz: number;
}

interface ExportedElfSym {
  sliceB3: Uint8Array;
  size: number;
  vaddr: number;
}

function elfSysvHash(name: Uint8Array): number {
  let h = 0;
  for (let i = 0; i < name.length; i++) {
    h = (((h << 4) >>> 0) + name[i]) >>> 0;
    const g = (h & 0xf0000000) >>> 0;
    if (g !== 0) {
      h = (h ^ (g >>> 24)) >>> 0;
    }
    h = (h & (~g >>> 0)) >>> 0;
  }
  return h >>> 0;
}

function elfReadCstr(dynstr: Uint8Array, off: number): string {
  if (off < 0 || off >= dynstr.length) {
    throw new NpkgError("E_NPKG_ELF_INVALID", `st_name 0x${off.toString(16)} OOB in DT_STRTAB`);
  }
  const nul = dynstr.indexOf(0, off);
  if (nul === -1) {
    throw new NpkgError("E_NPKG_ELF_INVALID", "unterminated string in DT_STRTAB");
  }
  try {
    return new TextDecoder("utf-8", { fatal: true }).decode(dynstr.subarray(off, nul));
  } catch (err) {
    throw new NpkgError("E_NPKG_ELF_INVALID", `non-UTF8 symbol in DT_STRTAB: ${String(err)}`);
  }
}

function elfMapVaddr(
  soBytes: Uint8Array,
  ptLoads: readonly PtLoadRec[],
  vaddr: number,
  size: number,
  label: string
): Uint8Array {
  const vaddrEnd = vaddr + size;
  for (const seg of ptLoads) {
    if (vaddr >= seg.pVaddr && vaddrEnd <= seg.pVaddr + seg.pFilesz) {
      if ((seg.pFlags & PF_R) === 0 || (seg.pFlags & PF_X) !== 0) {
        throw new NpkgError(
          "E_NPKG_ELF_INVALID",
          `covering PT_LOAD for ${label} has invalid flags 0x${seg.pFlags.toString(16)}`
        );
      }
      const mappedOff = seg.pOffset + (vaddr - seg.pVaddr);
      if (mappedOff + size > soBytes.length) {
        throw new NpkgError("E_NPKG_ELF_INVALID", `${label} mapped slice OOB`);
      }
      return soBytes.subarray(mappedOff, mappedOff + size);
    }
  }
  throw new NpkgError(
    "E_NPKG_ELF_INVALID",
    `${label} range [0x${vaddr.toString(16)}, 0x${vaddrEnd.toString(16)}) not file-backed by PT_LOAD`
  );
}

function elfLookupSysvHash(
  hashTbl: Uint8Array,
  nbucket: number,
  nchain: number,
  dynsym: Uint8Array,
  dynstr: Uint8Array,
  target: string
): number | null {
  const hdv = new DataView(hashTbl.buffer, hashTbl.byteOffset, hashTbl.byteLength);
  const sdv = new DataView(dynsym.buffer, dynsym.byteOffset, dynsym.byteLength);
  const bucketIdx = elfSysvHash(new TextEncoder().encode(target)) % nbucket;
  const chainsBase = 8 + nbucket * 4;
  let cur = hdv.getUint32(8 + bucketIdx * 4, true);
  let steps = 0;
  while (cur !== 0) {
    if (steps >= nchain || cur >= nchain) {
      throw new NpkgError("E_NPKG_ELF_INVALID", `DT_HASH chain cycle or OOB index ${cur}`);
    }
    const stName = sdv.getUint32(cur * 24, true);
    if (elfReadCstr(dynstr, stName) === target) {
      return cur;
    }
    cur = hdv.getUint32(chainsBase + cur * 4, true);
    steps++;
  }
  return null;
}

function auditElf64EtDyn(soBytes: Uint8Array): {
  pfXBytes: Uint8Array;
  pfXVaddr: number;
  exported: Map<string, ExportedElfSym>;
} {
  if (soBytes.length < ELF64_EHDR_SIZE || !ctEqual(soBytes.subarray(0, 4), ELF_MAGIC)) {
    throw new NpkgError("E_NPKG_ELF_HEADER", "ELF64 header missing magic or truncated");
  }
  if (soBytes[4] !== ELFCLASS64 || soBytes[5] !== ELFDATA2LSB || soBytes[6] !== EV_CURRENT) {
    throw new NpkgError("E_NPKG_ELF_HEADER", "ELF64 header invalid class/endian/version");
  }
  const dv = new DataView(soBytes.buffer, soBytes.byteOffset, soBytes.byteLength);
  const eType = dv.getUint16(16, true);
  const eMachine = dv.getUint16(18, true);
  const eVersion = dv.getUint32(20, true);
  if (eType !== ET_DYN) {
    throw new NpkgError("E_NPKG_ELF_HEADER", `ELF64 e_type (${eType}) != ET_DYN (${ET_DYN})`);
  }
  if (eMachine !== EM_X86_64) {
    throw new NpkgError(
      "E_NPKG_ELF_HEADER",
      `unsupported ELF64 e_machine (${eMachine}); expected EM_X86_64 (${EM_X86_64})`
    );
  }
  if (eVersion !== EV_CURRENT) {
    throw new NpkgError("E_NPKG_ELF_HEADER", `ELF64 e_version (${eVersion}) != 1`);
  }
  const ePhoff = readU64Safe(dv, 32, "e_phoff");
  const eEhsize = dv.getUint16(52, true);
  const ePhentsize = dv.getUint16(54, true);
  const ePhnum = dv.getUint16(56, true);
  if (
    eEhsize !== ELF64_EHDR_SIZE ||
    ePhentsize !== ELF64_PHENTSIZE ||
    ePhnum === 0 ||
    ePhoff < ELF64_EHDR_SIZE ||
    ePhoff + ePhnum * ELF64_PHENTSIZE > soBytes.length
  ) {
    throw new NpkgError("E_NPKG_ELF_HEADER", "ELF64 program header table geometry invalid");
  }

  const ptLoads: PtLoadRec[] = [];
  const pageRanges: Array<[number, number]> = [];
  let ptDynamic: { pOffset: number; pVaddr: number; pFilesz: number; pMemsz: number } | null = null;
  let gnuStackCount = 0;

  for (let idx = 0; idx < ePhnum; idx++) {
    const base = ePhoff + idx * ELF64_PHENTSIZE;
    const pType = dv.getUint32(base, true);
    const pFlags = dv.getUint32(base + 4, true);
    const pOffset = readU64Safe(dv, base + 8, "p_offset");
    const pVaddr = readU64Safe(dv, base + 16, "p_vaddr");
    const pFilesz = readU64Safe(dv, base + 32, "p_filesz");
    const pMemsz = readU64Safe(dv, base + 40, "p_memsz");
    const pAlign = readU64Safe(dv, base + 48, "p_align");

    if (pType === PT_INTERP) throw new NpkgError("E_NPKG_ELF_INVALID", "forbidden PT_INTERP");
    if (pType === PT_TLS) throw new NpkgError("E_NPKG_ELF_INVALID", "forbidden PT_TLS");
    if (pType === PT_GNU_STACK) {
      if ((pFlags & PF_X) !== 0) {
        throw new NpkgError("E_NPKG_ELF_INVALID", "forbidden executable PT_GNU_STACK");
      }
      gnuStackCount++;
      continue;
    }
    if (pType === PT_LOAD) {
      if ((pFlags & (PF_W | PF_X)) === (PF_W | PF_X)) {
        throw new NpkgError("E_NPKG_ELF_INVALID", "PT_LOAD violates W^X");
      }
      if (pFilesz > pMemsz || pOffset + pFilesz > soBytes.length) {
        throw new NpkgError("E_NPKG_ELF_INVALID", "PT_LOAD file/mem bounds invalid");
      }
      if (pAlign < NPKG_PAGE_SIZE || (pAlign & (pAlign - 1)) !== 0) {
        throw new NpkgError("E_NPKG_ELF_INVALID", "PT_LOAD p_align invalid");
      }
      if (pOffset % NPKG_PAGE_SIZE !== pVaddr % NPKG_PAGE_SIZE) {
        throw new NpkgError("E_NPKG_ELF_INVALID", "PT_LOAD offset/vaddr not 4KiB congruent");
      }
      if (pMemsz > 0) {
        const pStart = Math.floor(pVaddr / NPKG_PAGE_SIZE) * NPKG_PAGE_SIZE;
        const pEnd = Math.ceil((pVaddr + pMemsz) / NPKG_PAGE_SIZE) * NPKG_PAGE_SIZE;
        pageRanges.push([pStart, pEnd]);
      }
      ptLoads.push({ pFlags, pOffset, pVaddr, pFilesz, pMemsz });
    } else if (pType === PT_DYNAMIC) {
      if (ptDynamic !== null) {
        throw new NpkgError("E_NPKG_ELF_INVALID", "multiple PT_DYNAMIC headers");
      }
      ptDynamic = { pOffset, pVaddr, pFilesz, pMemsz };
    }
  }

  pageRanges.sort((a, b) => (a[0] !== b[0] ? a[0] - b[0] : a[1] - b[1]));
  for (let i = 1; i < pageRanges.length; i++) {
    if (pageRanges[i][0] < pageRanges[i - 1][1]) {
      throw new NpkgError("E_NPKG_ELF_INVALID", "overlapping PT_LOAD virtual pages");
    }
  }
  if (ptDynamic === null) {
    throw new NpkgError("E_NPKG_ELF_INVALID", "expected exactly 1 PT_DYNAMIC");
  }
  if (gnuStackCount !== 1) {
    throw new NpkgError("E_NPKG_ELF_INVALID", "expected exactly 1 non-exec PT_GNU_STACK");
  }

  const execSegs = ptLoads.filter((s) => (s.pFlags & PF_X) !== 0);
  if (execSegs.length !== 1) {
    throw new NpkgError("E_NPKG_ELF_INVALID", `expected 1 PF_X PT_LOAD, got ${execSegs.length}`);
  }
  const ex = execSegs[0];
  if ((ex.pFlags & PF_W) !== 0 || ex.pMemsz !== ex.pFilesz || ex.pFilesz === 0) {
    throw new NpkgError("E_NPKG_ELF_INVALID", "invalid PF_X PT_LOAD flags or memsz");
  }
  const execSlice = soBytes.subarray(ex.pOffset, ex.pOffset + ex.pFilesz);
  const execEndVaddr = ex.pVaddr + ex.pFilesz;

  if (
    ptDynamic.pMemsz !== ptDynamic.pFilesz ||
    ptDynamic.pFilesz < 16 ||
    ptDynamic.pFilesz % 16 !== 0 ||
    ptDynamic.pOffset + ptDynamic.pFilesz > soBytes.length
  ) {
    throw new NpkgError("E_NPKG_ELF_INVALID", "PT_DYNAMIC size/memsz invalid");
  }
  const rawDyn = soBytes.subarray(ptDynamic.pOffset, ptDynamic.pOffset + ptDynamic.pFilesz);
  const mappedDyn = elfMapVaddr(soBytes, ptLoads, ptDynamic.pVaddr, ptDynamic.pFilesz, "PT_DYNAMIC");
  if (!ctEqual(mappedDyn, rawDyn)) {
    throw new NpkgError("E_NPKG_ELF_INVALID", "PT_DYNAMIC file slice disagrees with PT_LOAD view");
  }

  const dynDv = new DataView(rawDyn.buffer, rawDyn.byteOffset, rawDyn.byteLength);
  const dtVals = new Map<bigint, bigint>();
  let sawDtNull = false;
  for (let cur = 0; cur + 16 <= rawDyn.length; cur += 16) {
    const tag = dynDv.getBigInt64(cur, true);
    const val = dynDv.getBigUint64(cur + 8, true);
    if (tag === DT_NULL) {
      sawDtNull = true;
      break;
    }
    if (
      tag === DT_HASH ||
      tag === DT_STRTAB ||
      tag === DT_SYMTAB ||
      tag === DT_STRSZ ||
      tag === DT_SYMENT ||
      tag === DT_SONAME
    ) {
      if (dtVals.has(tag)) throw new NpkgError("E_NPKG_ELF_INVALID", `duplicate DT tag ${tag}`);
      dtVals.set(tag, val);
    } else if (tag === DT_FLAGS && (val & DF_TEXTREL) === 0n) {
      if (dtVals.has(tag)) throw new NpkgError("E_NPKG_ELF_INVALID", "duplicate DT_FLAGS");
      dtVals.set(tag, val);
    } else {
      throw new NpkgError("E_NPKG_ELF_INVALID", `forbidden PT_DYNAMIC tag ${tag}`);
    }
  }
  if (!sawDtNull) throw new NpkgError("E_NPKG_ELF_INVALID", "PT_DYNAMIC missing DT_NULL");
  if (dtVals.get(DT_SYMENT) !== BigInt(ELF64_SYM_SIZE)) {
    throw new NpkgError("E_NPKG_ELF_INVALID", "DT_SYMENT != 24");
  }
  for (const reqTag of [DT_HASH, DT_STRTAB, DT_SYMTAB, DT_STRSZ]) {
    if (!dtVals.has(reqTag)) {
      throw new NpkgError("E_NPKG_ELF_INVALID", "PT_DYNAMIC missing required DT_* entry");
    }
  }
  const dtStrsz = Number(dtVals.get(DT_STRSZ)!);
  if (dtStrsz === 0) throw new NpkgError("E_NPKG_ELF_INVALID", "DT_STRSZ must be > 0");

  const dynstr = elfMapVaddr(soBytes, ptLoads, Number(dtVals.get(DT_STRTAB)!), dtStrsz, "DT_STRTAB");
  if (dynstr[0] !== 0) throw new NpkgError("E_NPKG_ELF_INVALID", "DT_STRTAB must begin with NUL");
  const dtHash = Number(dtVals.get(DT_HASH)!);
  const hashHdr = elfMapVaddr(soBytes, ptLoads, dtHash, 8, "DT_HASH");
  const hHdrDv = new DataView(hashHdr.buffer, hashHdr.byteOffset, hashHdr.byteLength);
  const nbucket = hHdrDv.getUint32(0, true);
  const nchain = hHdrDv.getUint32(4, true);
  if (nbucket === 0 || nchain < 2 || nchain > MAX_NPKG_DYNSYM_ENTRIES) {
    throw new NpkgError("E_NPKG_ELF_INVALID", `invalid DT_HASH nbucket=${nbucket} nchain=${nchain}`);
  }
  const hashTbl = elfMapVaddr(soBytes, ptLoads, dtHash, (nbucket + nchain + 2) * 4, "DT_HASH");
  const hTblDv = new DataView(hashTbl.buffer, hashTbl.byteOffset, hashTbl.byteLength);
  for (let i = 0; i < nbucket + nchain; i++) {
    const val = hTblDv.getUint32(8 + i * 4, true);
    if (val >= nchain) {
      throw new NpkgError("E_NPKG_ELF_INVALID", `DT_HASH entry ${i} index ${val} >= ${nchain}`);
    }
  }
  const dynsym = elfMapVaddr(
    soBytes,
    ptLoads,
    Number(dtVals.get(DT_SYMTAB)!),
    nchain * ELF64_SYM_SIZE,
    "DT_SYMTAB"
  );
  for (let i = 0; i < 24; i++) {
    if (dynsym[i] !== 0) {
      throw new NpkgError("E_NPKG_ELF_INVALID", "STN_UNDEF dynsym[0] must be zero");
    }
  }
  const symDv = new DataView(dynsym.buffer, dynsym.byteOffset, dynsym.byteLength);
  const funcRanges: Array<[number, number]> = [];
  const exported = new Map<string, ExportedElfSym>();

  for (let idx = 1; idx < nchain; idx++) {
    const base = idx * 24;
    const stName = symDv.getUint32(base, true);
    const stInfo = dynsym[base + 4];
    const stShndx = symDv.getUint16(base + 6, true);
    const stValue = readU64Safe(symDv, base + 8, "st_value");
    const stSize = readU64Safe(symDv, base + 16, "st_size");
    const stBind = stInfo >> 4;
    const stType = stInfo & 0xf;
    if (stType === STT_GNU_IFUNC) {
      throw new NpkgError("E_NPKG_ELF_INVALID", "forbidden STT_GNU_IFUNC");
    }
    const symStr = elfReadCstr(dynstr, stName);
    if (stShndx === 0 || stShndx >= SHN_LORESERVE) {
      throw new NpkgError("E_NPKG_ELF_INVALID", `forbidden st_shndx 0x${stShndx.toString(16)}`);
    }
    if (stType === STT_FUNC) {
      if (stBind !== STB_GLOBAL || symStr.length === 0) {
        throw new NpkgError("E_NPKG_ELF_INVALID", "STT_FUNC must be named STB_GLOBAL");
      }
      if (stSize === 0 || stSize > MAX_NPKG_TEXT_BYTES) {
        throw new NpkgError("E_NPKG_ELF_INVALID", "invalid STT_FUNC st_size");
      }
      const symEnd = stValue + stSize;
      if (stValue < ex.pVaddr || symEnd > execEndVaddr) {
        throw new NpkgError("E_NPKG_ELF_INVALID", "STT_FUNC outside PF_X");
      }
      if (exported.has(symStr)) {
        throw new NpkgError("E_NPKG_ELF_INVALID", `duplicate STT_FUNC ${symStr}`);
      }
      if (elfLookupSysvHash(hashTbl, nbucket, nchain, dynsym, dynstr, symStr) !== idx) {
        throw new NpkgError("E_NPKG_ELF_INVALID", `DT_HASH mismatch for ${symStr}`);
      }
      const relS = stValue - ex.pVaddr;
      const relE = symEnd - ex.pVaddr;
      funcRanges.push([relS, relE]);
      exported.set(symStr, {
        sliceB3: blake3_256(execSlice.subarray(relS, relE)),
        size: relE - relS,
        vaddr: stValue,
      });
    } else if (stValue >= ex.pVaddr && stValue < execEndVaddr) {
      throw new NpkgError("E_NPKG_ELF_INVALID", "non-STT_FUNC symbol inside PF_X");
    }
  }

  if (funcRanges.length === 0) {
    throw new NpkgError("E_NPKG_ELF_INVALID", "no exported STT_FUNC symbols");
  }
  funcRanges.sort((a, b) => (a[0] !== b[0] ? a[0] - b[0] : a[1] - b[1]));
  const merged: Array<[number, number]> = [];
  for (const [s, e] of funcRanges) {
    if (merged.length > 0 && s <= merged[merged.length - 1][1]) {
      merged[merged.length - 1][1] = Math.max(merged[merged.length - 1][1], e);
    } else {
      merged.push([s, e]);
    }
  }
  let cursor = 0;
  for (const [s, e] of merged) {
    const gap = s - cursor;
    if (gap > MAX_NPKG_EXEC_PADDING_BYTES) {
      throw new NpkgError("E_NPKG_ELF_INVALID", `PF_X unverified gap (${gap} B)`);
    }
    for (let i = cursor; i < s; i++) {
      if (execSlice[i] !== 0xcc && execSlice[i] !== 0x90) {
        throw new NpkgError("E_NPKG_ELF_INVALID", `PF_X non-pad gap byte at ${i}`);
      }
    }
    cursor = e;
  }
  const trailing = execSlice.length - cursor;
  if (trailing > MAX_NPKG_EXEC_PADDING_BYTES) {
    throw new NpkgError("E_NPKG_ELF_INVALID", `PF_X trailing unverified bytes (${trailing} B)`);
  }
  for (let i = cursor; i < execSlice.length; i++) {
    if (execSlice[i] !== 0xcc && execSlice[i] !== 0x90) {
      throw new NpkgError("E_NPKG_ELF_INVALID", `PF_X non-pad trailing byte at ${i}`);
    }
  }
  return { pfXBytes: execSlice, pfXVaddr: ex.pVaddr, exported };
}

function verifyFatSliceExecBinding(
  pkg: NpkgStructuralPackage,
  selectedSlice: NpkgFatSlice,
  selectedSymbols: readonly NpkgSymbol[],
  targetIsa: string
): void {
  if (selectedSymbols.length === 0) {
    throw new NpkgError(
      "E_NPKG_ISA_SLICE_NOT_FOUND",
      `fat multi-ISA .npkg has 0 symbols for targetIsa ${targetIsa}`
    );
  }
  const slicePayload = selectedSlice.payloadBytes;
  if (slicePayload.length >= 4 && ctEqual(slicePayload.subarray(0, 4), ELF_MAGIC)) {
    const { exported } = auditElf64EtDyn(slicePayload);
    const seen = new Set<string>();
    for (const sym of selectedSymbols) {
      const elfSym = exported.get(sym.name);
      if (!elfSym) {
        throw new NpkgError(
          "E_NPKG_SYMTAB_MISMATCH",
          `fat symtab ${sym.name} missing from slice ELF .dynsym`
        );
      }
      const codeSlice = pkg.execText.subarray(sym.execOffset, sym.execOffset + sym.sizeBytes);
      if (sym.sizeBytes !== elfSym.size || !ctEqual(blake3_256(codeSlice), elfSym.sliceB3)) {
        throw new NpkgError(
          "E_NPKG_EXEC_TEXT_MISMATCH",
          `fat exec_text ${sym.name} disagrees with slice ELF PF_X`
        );
      }
      seen.add(sym.name);
    }
    if (seen.size !== exported.size) {
      throw new NpkgError(
        "E_NPKG_SYMTAB_MISMATCH",
        "fat slice ELF .dynsym count disagrees with targetIsa symtab"
      );
    }
  } else {
    const spans = selectedSymbols
      .map((s) => [s.execOffset, s.execOffset + s.sizeBytes] as [number, number])
      .sort((a, b) => (a[0] !== b[0] ? a[0] - b[0] : a[1] - b[1]));
    const baseOff = spans[0][0];
    let maxEnd = 0;
    for (const [, e] of spans) {
      if (e > maxEnd) maxEnd = e;
    }
    if (!ctEqual(pkg.execText.subarray(baseOff, maxEnd), slicePayload)) {
      throw new NpkgError(
        "E_NPKG_EXEC_TEXT_MISMATCH",
        "fat raw ISA exec_text disagrees with NFAT slice payload"
      );
    }
    let cursor = baseOff;
    for (const [s, e] of spans) {
      if (s > cursor) {
        throw new NpkgError("E_NPKG_EXEC_TEXT_MISMATCH", "uncovered gap inside fat raw ISA slice");
      }
      if (e > cursor) cursor = e;
    }
    if (cursor !== maxEnd) {
      throw new NpkgError("E_NPKG_EXEC_TEXT_MISMATCH", "uncovered tail inside fat raw ISA slice");
    }
  }
}

function verifySingleIsaElfBinding(pkg: NpkgStructuralPackage): void {
  if ((pkg.flags & NPKG_FLAG_ELF_DYN) === 0) {
    throw new NpkgError(
      "E_NPKG_UNSUPPORTED_ELF_KIND",
      "single-ISA .npkg verification requires FLAG_ELF_DYN shared library payload"
    );
  }
  const { pfXBytes, pfXVaddr, exported } = auditElf64EtDyn(pkg.payload);
  if (!ctEqual(pkg.execText, pfXBytes)) {
    throw new NpkgError(
      "E_NPKG_EXEC_TEXT_MISMATCH",
      ".npkg exec_text disagrees with ELF64 loader-view PF_X"
    );
  }
  if (pkg.metadataTextVaddr !== null && pkg.metadataTextVaddr !== pfXVaddr) {
    throw new NpkgError(
      "E_NPKG_METADATA_ID_MISMATCH",
      `metadata text_vaddr (0x${pkg.metadataTextVaddr.toString(16)}) != ELF64 PF_X p_vaddr (0x${pfXVaddr.toString(16)})`
    );
  }
  if (pkg.symbols.length === 0 || pkg.symbols.length !== exported.size) {
    throw new NpkgError(
      "E_NPKG_SYMTAB_MISMATCH",
      `.npkg symtab count (${pkg.symbols.length}) != ELF64 .dynsym count (${exported.size})`
    );
  }
  for (const sym of pkg.symbols) {
    const elfSym = exported.get(sym.name);
    if (!elfSym) {
      throw new NpkgError(
        "E_NPKG_SYMTAB_MISMATCH",
        `.npkg symtab ${sym.name} not exported in ELF64 .dynsym`
      );
    }
    if (sym.execOffset !== elfSym.vaddr - pfXVaddr || sym.sizeBytes !== elfSym.size) {
      throw new NpkgError(
        "E_NPKG_SYMTAB_MISMATCH",
        `.npkg symtab ${sym.name} offset/size disagrees with ELF64 .dynsym`
      );
    }
    const codeSlice = pkg.execText.subarray(sym.execOffset, sym.execOffset + sym.sizeBytes);
    if (!ctEqual(blake3_256(codeSlice), elfSym.sliceB3)) {
      throw new NpkgError(
        "E_NPKG_EXEC_TEXT_MISMATCH",
        `.npkg exec_text slice for ${sym.name} disagrees with ELF64 PF_X`
      );
    }
  }
}

// ---------------------------------------------------------------------------
// Strict JSON, Metadata, and `noble-symbol-receipt-bundle/v1` Digest Helpers
// ---------------------------------------------------------------------------

function decodeLowerHex32(
  val: unknown,
  label: string,
  errCode = "E_NPKG_PINNED_SPEC_INVALID"
): Uint8Array {
  if (typeof val !== "string" || val.length !== 64 || !/^[0-9a-f]{64}$/.test(val)) {
    throw new NpkgError(errCode, `${label} must be 64 lowercase hex chars`);
  }
  const out = new Uint8Array(32);
  for (let i = 0; i < 32; i++) {
    out[i] = parseInt(val.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

function rejectDuplicateJsonKeys(
  raw: string,
  dupCode = "E_NPKG_MANIFEST_DUPLICATE_KEY",
  invalidCode = "E_NPKG_PINNED_SPEC_INVALID"
): void {
  let pos = 0;
  const n = raw.length;
  function skipWs(): void {
    while (pos < n && (raw[pos] === " " || raw[pos] === "\n" || raw[pos] === "\r" || raw[pos] === "\t")) {
      pos++;
    }
  }
  function readString(): string {
    if (raw[pos] !== '"') throw new NpkgError(invalidCode, "expected string");
    const start = pos;
    pos++;
    while (pos < n) {
      const ch = raw[pos++];
      if (ch === '"') {
        try {
          return JSON.parse(raw.slice(start, pos)) as string;
        } catch (err) {
          throw new NpkgError(invalidCode, `invalid JSON string: ${String(err)}`);
        }
      }
      if (ch === "\\") {
        if (pos >= n) throw new NpkgError(invalidCode, "unterminated escape");
        pos++;
      }
    }
    throw new NpkgError(invalidCode, "unterminated string");
  }
  function scanValue(depth: number): void {
    if (depth > 64) throw new NpkgError(invalidCode, "JSON nesting too deep");
    skipWs();
    if (pos >= n) throw new NpkgError(invalidCode, "unexpected EOF");
    const ch = raw[pos];
    if (ch === "{") {
      pos++;
      skipWs();
      if (raw[pos] === "}") {
        pos++;
        return;
      }
      const seen = new Set<string>();
      while (true) {
        skipWs();
        const key = readString();
        if (seen.has(key)) {
          throw new NpkgError(dupCode, `duplicate JSON key ${key}`);
        }
        seen.add(key);
        skipWs();
        if (raw[pos] !== ":") throw new NpkgError(invalidCode, "expected ':'");
        pos++;
        scanValue(depth + 1);
        skipWs();
        if (raw[pos] === ",") {
          pos++;
        } else if (raw[pos] === "}") {
          pos++;
          return;
        } else {
          throw new NpkgError(invalidCode, "expected ',' or '}'");
        }
      }
    } else if (ch === "[") {
      pos++;
      skipWs();
      if (raw[pos] === "]") {
        pos++;
        return;
      }
      while (true) {
        scanValue(depth + 1);
        skipWs();
        if (raw[pos] === ",") {
          pos++;
        } else if (raw[pos] === "]") {
          pos++;
          return;
        } else {
          throw new NpkgError(invalidCode, "expected ',' or ']'");
        }
      }
    } else if (ch === '"') {
      readString();
    } else {
      while (pos < n && !",}] \n\r\t".includes(raw[pos])) pos++;
    }
  }
  scanValue(0);
  skipWs();
  if (pos !== n) {
    throw new NpkgError(invalidCode, "trailing JSON content");
  }
}

function parseStrictJsonObject(
  raw: string,
  dupCode: string,
  invalidCode: string,
  label: string
): Record<string, unknown> {
  rejectDuplicateJsonKeys(raw, dupCode, invalidCode);
  let doc: unknown;
  try {
    doc = JSON.parse(raw);
  } catch (err) {
    throw new NpkgError(invalidCode, `${label} JSON error: ${String(err)}`);
  }
  if (!doc || typeof doc !== "object" || Array.isArray(doc)) {
    throw new NpkgError(invalidCode, `${label} JSON root must be an object`);
  }
  return doc as Record<string, unknown>;
}

function validateNpkgMetadataJson(
  metadataSlice: Uint8Array,
  headerSpecId: Uint8Array,
  headerContractId: Uint8Array,
  headerAbiId: Uint8Array
): number | null {
  let metaStr: string;
  try {
    metaStr = new TextDecoder("utf-8", { fatal: true }).decode(metadataSlice);
  } catch (err) {
    throw new NpkgError("E_NPKG_INVALID_METADATA", `metadata is not valid UTF-8: ${String(err)}`);
  }
  const metaObj = parseStrictJsonObject(
    metaStr,
    "E_NPKG_METADATA_DUPLICATE_KEY",
    "E_NPKG_INVALID_METADATA",
    "npkg metadata"
  );
  const idChecks: Array<[string, Uint8Array]> = [
    ["spec_id", headerSpecId],
    ["contract_id", headerContractId],
    ["abi_id", headerAbiId],
  ];
  for (const [field, expected] of idChecks) {
    if (!Object.prototype.hasOwnProperty.call(metaObj, field)) {
      throw new NpkgError("E_NPKG_INVALID_METADATA", `metadata missing required ${field} field`);
    }
    const parsed = decodeLowerHex32(metaObj[field], `metadata.${field}`, "E_NPKG_METADATA_ID_MISMATCH");
    if (!ctEqual(parsed, expected)) {
      throw new NpkgError("E_NPKG_METADATA_ID_MISMATCH", `metadata ${field} disagrees with .npkg header`);
    }
  }
  let textVaddr: number | null = null;
  if (Object.prototype.hasOwnProperty.call(metaObj, "text_vaddr") && metaObj.text_vaddr !== null) {
    const tv = metaObj.text_vaddr;
    if (typeof tv !== "number" || !Number.isInteger(tv) || tv < 0) {
      throw new NpkgError("E_NPKG_INVALID_METADATA", "metadata text_vaddr must be unsigned integer");
    }
    textVaddr = tv;
  }
  return textVaddr;
}

export interface SymbolReceiptDigestEntry {
  readonly symbol_name: string;
  readonly spec_id: string;
  readonly abi_id: string;
  readonly artifact_blake3: string;
  readonly stmt_blake3: string;
  readonly claim_id: string;
  readonly independent_kernel_verified: boolean;
  readonly release_receipt_blake3: string;
  readonly lms_receipt_signature_hex?: string | null;
}

function compareUtf8Bytes(a: Uint8Array, b: Uint8Array): number {
  const minLen = Math.min(a.length, b.length);
  for (let i = 0; i < minLen; i++) {
    if (a[i] !== b[i]) return a[i] - b[i];
  }
  return a.length - b.length;
}

export function computeSymbolReceiptBundleBlake3(
  schema: string,
  specId: string,
  contractId: string,
  abiId: string,
  soBlake3: string,
  entries: readonly SymbolReceiptDigestEntry[]
): Uint8Array {
  const enc = new TextEncoder();
  const sorted = [...entries].sort((a, b) =>
    compareUtf8Bytes(enc.encode(a.symbol_name), enc.encode(b.symbol_name))
  );
  const chunks: Uint8Array[] = [];
  const pushU64 = (n: number) => {
    const b = new Uint8Array(8);
    new DataView(b.buffer).setBigUint64(0, BigInt(n), true);
    chunks.push(b);
  };
  const pushField = (s: string) => {
    const fb = enc.encode(s);
    pushU64(fb.length);
    chunks.push(fb);
    chunks.push(new Uint8Array([0]));
  };

  chunks.push(enc.encode(SYMBOL_RECEIPT_BUNDLE_DIGEST_DOMAIN));
  chunks.push(new Uint8Array([0]));
  for (const field of [schema, specId, contractId, abiId, soBlake3]) {
    pushField(field);
  }
  pushU64(sorted.length);
  for (const item of sorted) {
    for (const field of [
      item.symbol_name,
      item.spec_id,
      item.abi_id,
      item.artifact_blake3,
      item.stmt_blake3,
      item.claim_id,
      item.release_receipt_blake3,
      item.lms_receipt_signature_hex ?? "",
    ]) {
      pushField(field);
    }
    chunks.push(new Uint8Array([item.independent_kernel_verified ? 1 : 0]));
  }

  let totalLen = 0;
  for (const c of chunks) totalLen += c.length;
  const full = new Uint8Array(totalLen);
  let off = 0;
  for (const c of chunks) {
    full.set(c, off);
    off += c.length;
  }
  return blake3_256(full);
}

export function computeSymbolReceiptBundleBlake3Hex(
  schema: string,
  specId: string,
  contractId: string,
  abiId: string,
  soBlake3: string,
  entries: readonly SymbolReceiptDigestEntry[]
): string {
  return toHex(computeSymbolReceiptBundleBlake3(schema, specId, contractId, abiId, soBlake3, entries));
}

const ALLOWED_BUNDLE_FIELDS = new Set([
  "schema",
  "spec_id",
  "contract_id",
  "abi_id",
  "so_blake3",
  "bundle_blake3",
  "signature_kind",
  "lms_signature_hex",
  "symbols",
]);
const ALLOWED_BUNDLE_ENTRY_FIELDS = new Set([
  "symbol_name",
  "spec_id",
  "abi_id",
  "artifact_blake3",
  "stmt_blake3",
  "claim_id",
  "independent_kernel_verified",
  "release_receipt_blake3",
  "release_receipt",
  "lms_receipt_signature_hex",
  "option_b_export_path",
  "option_b_export",
]);

function verifySymbolReceiptBundleWitness(
  pkg: NpkgStructuralPackage,
  expectedSoB3: Uint8Array,
  expectedBundleB3: Uint8Array | null,
  selectedByName: Map<string, NpkgSymbol>,
  pinnedSpecIds: Map<string, Uint8Array>
): void {
  let witnessStr: string;
  try {
    witnessStr = new TextDecoder("utf-8", { fatal: true }).decode(pkg.witnessBytes);
  } catch (err) {
    throw new NpkgError("E_NPKG_WITNESS_INVALID", `witness is not valid UTF-8: ${String(err)}`);
  }
  const bundle = parseStrictJsonObject(
    witnessStr,
    "E_NPKG_WITNESS_DUPLICATE_KEY",
    "E_NPKG_WITNESS_INVALID",
    "witness symbol receipts"
  );
  for (const k of Object.keys(bundle)) {
    if (!ALLOWED_BUNDLE_FIELDS.has(k)) {
      throw new NpkgError("E_NPKG_WITNESS_INVALID", `unknown witness bundle field ${k}`);
    }
  }
  if (bundle.schema !== SYMBOL_RECEIPT_BUNDLE_SCHEMA) {
    throw new NpkgError("E_NPKG_WITNESS_INVALID", `unexpected witness bundle schema ${String(bundle.schema)}`);
  }
  if (typeof bundle.signature_kind !== "string" || typeof bundle.lms_signature_hex !== "string") {
    throw new NpkgError("E_NPKG_WITNESS_INVALID", "witness bundle missing string signature_kind/lms_signature_hex");
  }
  const bSpec = decodeLowerHex32(bundle.spec_id, "witness.spec_id", "E_NPKG_WITNESS_INVALID");
  const bContract = decodeLowerHex32(bundle.contract_id, "witness.contract_id", "E_NPKG_WITNESS_INVALID");
  const bAbi = decodeLowerHex32(bundle.abi_id, "witness.abi_id", "E_NPKG_WITNESS_INVALID");
  const bSo = decodeLowerHex32(bundle.so_blake3, "witness.so_blake3", "E_NPKG_WITNESS_INVALID");
  const declaredBundleB3 = decodeLowerHex32(
    bundle.bundle_blake3,
    "witness.bundle_blake3",
    "E_NPKG_WITNESS_INVALID"
  );
  if (
    !ctEqual(bSpec, pkg.specId) ||
    !ctEqual(bContract, pkg.contractId) ||
    !ctEqual(bAbi, pkg.abiId) ||
    !ctEqual(bSo, expectedSoB3)
  ) {
    throw new NpkgError(
      "E_NPKG_WITNESS_INVALID",
      "witness bundle identity disagrees with container"
    );
  }

  if (!Array.isArray(bundle.symbols) || bundle.symbols.length === 0 || bundle.symbols.length > NPKG_MAX_SYMBOLS) {
    throw new NpkgError("E_NPKG_WITNESS_INVALID", "witness bundle symbols must be non-empty array");
  }

  const entriesByName = new Map<string, { specId: Uint8Array; artifactB3: Uint8Array }>();
  const digestEntries: SymbolReceiptDigestEntry[] = [];
  for (let idx = 0; idx < bundle.symbols.length; idx++) {
    const rawItem = bundle.symbols[idx];
    if (!rawItem || typeof rawItem !== "object" || Array.isArray(rawItem)) {
      throw new NpkgError("E_NPKG_WITNESS_INVALID", `witness.symbols[${idx}] must be an object`);
    }
    const item = rawItem as Record<string, unknown>;
    for (const k of Object.keys(item)) {
      if (!ALLOWED_BUNDLE_ENTRY_FIELDS.has(k)) {
        throw new NpkgError("E_NPKG_WITNESS_INVALID", `unknown field ${k} in witness.symbols[${idx}]`);
      }
    }
    const symName = item.symbol_name;
    if (typeof symName !== "string" || symName.trim().length === 0 || symName !== symName.trim()) {
      throw new NpkgError("E_NPKG_WITNESS_INVALID", `witness.symbols[${idx}] invalid symbol_name`);
    }
    if (entriesByName.has(symName)) {
      throw new NpkgError("E_NPKG_WITNESS_INVALID", `duplicate witness symbol ${symName}`);
    }
    const entrySpec = decodeLowerHex32(item.spec_id, `witness.symbols[${idx}].spec_id`, "E_NPKG_WITNESS_INVALID");
    const entryAbi = decodeLowerHex32(item.abi_id, `witness.symbols[${idx}].abi_id`, "E_NPKG_WITNESS_INVALID");
    const entryArt = decodeLowerHex32(
      item.artifact_blake3,
      `witness.symbols[${idx}].artifact_blake3`,
      "E_NPKG_WITNESS_INVALID"
    );
    decodeLowerHex32(item.stmt_blake3, `witness.symbols[${idx}].stmt_blake3`, "E_NPKG_WITNESS_INVALID");
    decodeLowerHex32(item.claim_id, `witness.symbols[${idx}].claim_id`, "E_NPKG_WITNESS_INVALID");
    decodeLowerHex32(
      item.release_receipt_blake3,
      `witness.symbols[${idx}].release_receipt_blake3`,
      "E_NPKG_WITNESS_INVALID"
    );
    if (typeof item.independent_kernel_verified !== "boolean") {
      throw new NpkgError("E_NPKG_WITNESS_INVALID", `witness.symbols[${idx}] independent_kernel_verified must be bool`);
    }
    if (
      item.lms_receipt_signature_hex !== undefined &&
      item.lms_receipt_signature_hex !== null &&
      typeof item.lms_receipt_signature_hex !== "string"
    ) {
      throw new NpkgError("E_NPKG_WITNESS_INVALID", `witness.symbols[${idx}] lms_receipt_signature_hex invalid`);
    }
    if (!ctEqual(entryAbi, pkg.abiId)) {
      throw new NpkgError("E_NPKG_WITNESS_INVALID", `witness symbol ${symName} abi_id mismatch`);
    }
    if (!item.independent_kernel_verified) {
      throw new NpkgError("E_NPKG_WITNESS_INVALID", `witness symbol ${symName} unverified`);
    }
    entriesByName.set(symName, { specId: entrySpec, artifactB3: entryArt });
    digestEntries.push({
      symbol_name: symName,
      spec_id: item.spec_id as string,
      abi_id: item.abi_id as string,
      artifact_blake3: item.artifact_blake3 as string,
      stmt_blake3: item.stmt_blake3 as string,
      claim_id: item.claim_id as string,
      independent_kernel_verified: item.independent_kernel_verified,
      release_receipt_blake3: item.release_receipt_blake3 as string,
      lms_receipt_signature_hex: (item.lms_receipt_signature_hex as string | null | undefined) ?? null,
    });
  }

  const recomputedB3 = computeSymbolReceiptBundleBlake3(
    bundle.schema as string,
    bundle.spec_id as string,
    bundle.contract_id as string,
    bundle.abi_id as string,
    bundle.so_blake3 as string,
    digestEntries
  );
  if (!ctEqual(recomputedB3, declaredBundleB3)) {
    throw new NpkgError(
      "E_NPKG_WITNESS_HASH_MISMATCH",
      "witness bundle_blake3 disagrees with recomputed noble-symbol-receipt-bundle-digest/v1"
    );
  }
  if (expectedBundleB3 !== null && !ctEqual(recomputedB3, expectedBundleB3)) {
    throw new NpkgError(
      "E_NPKG_WITNESS_HASH_MISMATCH",
      "witness bundle_blake3 does not match manifest.symbol_receipts_blake3"
    );
  }

  if (entriesByName.size !== selectedByName.size) {
    throw new NpkgError("E_NPKG_WITNESS_INVALID", "witness bundle symbol set disagrees with container");
  }
  for (const [symName, sym] of selectedByName.entries()) {
    const entry = entriesByName.get(symName);
    if (!entry) {
      throw new NpkgError("E_NPKG_WITNESS_INVALID", `witness bundle missing symbol ${symName}`);
    }
    const codeSlice = pkg.execText.subarray(sym.execOffset, sym.execOffset + sym.sizeBytes);
    if (!ctEqual(entry.artifactB3, blake3_256(codeSlice))) {
      throw new NpkgError("E_NPKG_PIN_MISMATCH", `witness symbol ${symName} artifact_blake3 mismatch`);
    }
    const wantSpec = pinnedSpecIds.get(symName);
    if (!wantSpec || !ctEqual(entry.specId, wantSpec)) {
      throw new NpkgError("E_NPKG_PIN_MISMATCH", `symbols.${symName}.spec_id mismatch`);
    }
  }
}

// ---------------------------------------------------------------------------
// Strict `noble-pinned-spec-manifest/v2` Verification
// ---------------------------------------------------------------------------

function buildAuthenticatedFromVerifiedAbi(
  npkgBytes: Uint8Array,
  manifestJson: string,
  targetIsa: string | undefined,
  outBuf: Uint8Array
): AuthenticatedNpkgPackage {
  const dv = new DataView(outBuf.buffer, outBuf.byteOffset, outBuf.byteLength);
  const version = dv.getUint32(0, true);
  const flags = dv.getUint32(4, true);
  const elfKindNum = dv.getUint32(8, true);
  const isFat = dv.getUint32(12, true) !== 0;
  const symCount = dv.getUint32(16, true);
  const fatSliceCount = dv.getUint32(20, true);
  const symtabOff = Number(dv.getBigUint64(32, true));
  const metadataOff = Number(dv.getBigUint64(40, true));
  const metadataLen = Number(dv.getBigUint64(48, true));
  const payloadOff = Number(dv.getBigUint64(56, true));
  const payloadLen = Number(dv.getBigUint64(64, true));
  const execTextOff = Number(dv.getBigUint64(72, true));
  const execTextLen = Number(dv.getBigUint64(80, true));
  const witnessOff = Number(dv.getBigUint64(88, true));
  const witnessLen = Number(dv.getBigUint64(96, true));

  const formatName: "single_isa_v1" | "fat_multi_isa_v1" | "fat_multi_isa_v2" =
    version === NPKG_VERSION_V2 ? "fat_multi_isa_v2" : isFat ? "fat_multi_isa_v1" : "single_isa_v1";
  const elfKind: "ET_EXEC" | "ET_DYN" = elfKindNum === 0 ? "ET_EXEC" : "ET_DYN";

  const decoder = new TextDecoder("utf-8", { fatal: true });
  const symbols: NpkgSymbol[] = [];
  for (let idx = 0; idx < symCount; idx++) {
    const base = symtabOff + idx * NPKG_SYMTAB_ENTRY_SIZE;
    const entry = npkgBytes.subarray(base, base + NPKG_SYMTAB_ENTRY_SIZE);
    const edv = new DataView(entry.buffer, entry.byteOffset, entry.byteLength);
    const nameSlice = entry.subarray(0, NPKG_SYM_NAME_MAX);
    const nameNul = nameSlice.indexOf(0);
    const name = decoder.decode(nameSlice.subarray(0, nameNul === -1 ? nameSlice.length : nameNul));
    const execOffset = edv.getUint32(64, true);
    const sizeBytes = edv.getUint32(68, true);
    const stackBoundBytes = edv.getUint32(72, true);
    const isaSlice = entry.subarray(80, 128);
    const isaNul = isaSlice.indexOf(0);
    const isa = decoder.decode(isaSlice.subarray(0, isaNul === -1 ? isaSlice.length : isaNul));
    symbols.push({ name, execOffset, sizeBytes, stackBoundBytes, isa });
  }

  const payloadSlice = npkgBytes.subarray(payloadOff, payloadOff + payloadLen);
  const fatSlices: NpkgFatSlice[] = [];
  if (isFat && fatSliceCount > 0) {
    const pdv = new DataView(payloadSlice.buffer, payloadSlice.byteOffset, payloadSlice.byteLength);
    for (let idx = 0; idx < fatSliceCount; idx++) {
      const recOff = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
      const wireId = pdv.getUint32(recOff, true);
      const slOff = Number(pdv.getBigUint64(recOff + 8, true));
      const slLen = Number(pdv.getBigUint64(recOff + 16, true));
      const slB3 = payloadSlice.subarray(recOff + 32, recOff + 64);
      fatSlices.push({
        isaProfile: ISA_WIRE_ID_TO_NAME[wireId] ?? "unknown",
        wireId,
        payloadOffset: slOff,
        payloadSizeBytes: slLen,
        artifactBlake3: new Uint8Array(slB3),
        payloadBytes: payloadSlice.subarray(slOff, slOff + slLen),
      });
    }
  }

  const pkg: NpkgStructuralPackage = {
    formatName,
    version,
    flags,
    elfKind,
    isFatMultiIsa: isFat,
    specId: outBuf.slice(128, 160),
    contractId: outBuf.slice(160, 192),
    abiId: outBuf.slice(192, 224),
    artifactBlake3: outBuf.slice(224, 256),
    headerBlake3: new Uint8Array(npkgBytes.subarray(480, 512)),
    execTextBlake3: outBuf.slice(256, 288),
    witnessBlake3: new Uint8Array(npkgBytes.subarray(384, 416)),
    execText: npkgBytes.subarray(execTextOff, execTextOff + execTextLen),
    payload: payloadSlice,
    metadataBytes: npkgBytes.subarray(metadataOff, metadataOff + metadataLen),
    metadataTextVaddr: null,
    witnessBytes: npkgBytes.subarray(witnessOff, witnessOff + witnessLen),
    symbols,
    fatSlices,
  };
  const selected = symbols.filter((s) => targetIsa === undefined || s.isa === targetIsa);
  return {
    pkg,
    manifestSchema: SCHEMA_PINNED_SPEC_MANIFEST_V2,
    manifestBlake3Hex: blake3_256Hex(new TextEncoder().encode(manifestJson)),
    targetIsa,
    pinnedSymbols: selected.map((s) => s.name).sort(),
    authenticatedSymbols: selected,
    trustLevel: HONEST_TRUST_LEVEL,
    leanProofReplayed: false,
    honestScopeNotice: HONEST_SCOPE_NOTICE,
  };
}

export function verifyNpkgWithPinnedManifest(
  npkgBytes: Uint8Array,
  manifestJson: string,
  targetIsa?: string
): AuthenticatedNpkgPackage {
  if (process.env.NOBLE_DISABLE_VERIFIED_ABI !== "1") {
    const abiPath = discoverVerifiedAbiLib();
    if (abiPath) {
      const outBuf = verifyNpkgViaVerifiedAbiRaw(npkgBytes, manifestJson, targetIsa, undefined, abiPath);
      return buildAuthenticatedFromVerifiedAbi(npkgBytes, manifestJson, targetIsa, outBuf);
    }
  }

  const pkg = verifyNpkgStructural(npkgBytes);
  const obj = parseStrictJsonObject(
    manifestJson,
    "E_NPKG_MANIFEST_DUPLICATE_KEY",
    "E_NPKG_PINNED_SPEC_INVALID",
    "pinned spec manifest"
  );
  if (obj.schema === SCHEMA_PINNED_SPEC_MANIFEST_V1) {
    throw new NpkgError(
      "E_NPKG_PINNED_SPEC_V1_REJECTED",
      "noble-pinned-spec-manifest/v1 pins only spec_id and is rejected fail-closed; use v2"
    );
  }
  if (obj.schema !== SCHEMA_PINNED_SPEC_MANIFEST_V2) {
    throw new NpkgError("E_NPKG_PINNED_SPEC_INVALID", `unexpected manifest schema ${String(obj.schema)}`);
  }

  const allowedTop = new Set([
    "schema",
    "witness",
    "symbol_receipts_blake3",
    "abi_id",
    "contract_id",
    "symbols",
  ]);
  for (const key of Object.keys(obj)) {
    if (!allowedTop.has(key)) {
      throw new NpkgError("E_NPKG_PINNED_SPEC_INVALID", `unknown manifest field ${key}`);
    }
  }

  if (obj.abi_id !== undefined && obj.abi_id !== null) {
    if (!ctEqual(decodeLowerHex32(obj.abi_id, "manifest.abi_id"), pkg.abiId)) {
      throw new NpkgError("E_NPKG_PIN_MISMATCH", "manifest abi_id mismatch");
    }
  }
  if (obj.contract_id !== undefined && obj.contract_id !== null) {
    if (!ctEqual(decodeLowerHex32(obj.contract_id, "manifest.contract_id"), pkg.contractId)) {
      throw new NpkgError("E_NPKG_PIN_MISMATCH", "manifest contract_id mismatch");
    }
  }

  const witnessMode = obj.witness;
  const requiresSpecId = witnessMode !== "none";
  let expectedBundleB3: Uint8Array | null = null;
  if (witnessMode !== undefined && witnessMode !== "none" && witnessMode !== "symbol_receipts") {
    throw new NpkgError("E_NPKG_PINNED_SPEC_INVALID", `invalid witness policy ${String(witnessMode)}`);
  }
  if (witnessMode === "symbol_receipts") {
    expectedBundleB3 = decodeLowerHex32(
      obj.symbol_receipts_blake3,
      "manifest.symbol_receipts_blake3"
    );
    if (pkg.witnessBytes.length === 0) {
      throw new NpkgError(
        "E_NPKG_WITNESS_MISSING",
        "manifest requires witness=symbol_receipts but container witness section is empty"
      );
    }
  } else if (witnessMode === undefined) {
    if (obj.symbol_receipts_blake3 !== undefined && obj.symbol_receipts_blake3 !== null) {
      throw new NpkgError("E_NPKG_PINNED_SPEC_INVALID", "unexpected symbol_receipts_blake3");
    }
    if (pkg.witnessBytes.length === 0) {
      throw new NpkgError(
        "E_NPKG_WITNESS_MISSING",
        "default witness policy requires a non-empty container witness section"
      );
    }
  } else {
    if (obj.symbol_receipts_blake3 !== undefined && obj.symbol_receipts_blake3 !== null) {
      throw new NpkgError("E_NPKG_PINNED_SPEC_INVALID", "unexpected symbol_receipts_blake3");
    }
    if (pkg.witnessBytes.length > 0) {
      throw new NpkgError(
        "E_NPKG_UNEXPECTED_WITNESS",
        "container carries non-empty witness section when manifest witness=none"
      );
    }
  }

  const symsObj = obj.symbols;
  if (!symsObj || typeof symsObj !== "object" || Array.isArray(symsObj)) {
    throw new NpkgError("E_NPKG_PINNED_SPEC_MISSING", "manifest symbols map missing");
  }
  const symMap = symsObj as Record<string, unknown>;
  const symEntries = Object.entries(symMap);
  if (symEntries.length === 0) {
    throw new NpkgError("E_NPKG_PINNED_SPEC_MISSING", "manifest symbols map must be non-empty");
  }

  let expectedSoB3 = pkg.artifactBlake3;
  const selectedSymbols = pkg.symbols.filter(
    (s) => targetIsa === undefined || s.isa === targetIsa
  );
  if (pkg.isFatMultiIsa) {
    if (targetIsa === undefined) {
      throw new NpkgError(
        "E_NPKG_TARGET_ISA_REQUIRED",
        "fat multi-ISA .npkg requires an explicit targetIsa for pinned-manifest verification"
      );
    }
    const selectedSlice = selectIsaSlice(pkg, [targetIsa]);
    if (!selectedSlice) {
      throw new NpkgError(
        "E_NPKG_ISA_SLICE_NOT_FOUND",
        `fat multi-ISA .npkg does not contain NFAT slice for targetIsa ${targetIsa}`
      );
    }
    verifyFatSliceExecBinding(pkg, selectedSlice, selectedSymbols, targetIsa);
    expectedSoB3 = selectedSlice.artifactBlake3;
  } else {
    if (targetIsa !== undefined) {
      if (pkg.symbols.length === 0 || !pkg.symbols.every((s) => s.isa === targetIsa)) {
        throw new NpkgError(
          "E_NPKG_ISA_SLICE_NOT_FOUND",
          `single-ISA .npkg does not match requested targetIsa ${targetIsa}`
        );
      }
    }
    verifySingleIsaElfBinding(pkg);
  }

  if (selectedSymbols.length !== symEntries.length) {
    throw new NpkgError(
      "E_NPKG_PINNED_SPEC_MISSING",
      `.npkg exports ${selectedSymbols.length} symbol(s) for isa=${targetIsa ?? "single"} but manifest pins ${symEntries.length} (exact symbol-set bijection required)`
    );
  }
  const selectedByName = new Map<string, NpkgSymbol>();
  for (const s of selectedSymbols) {
    if (!Object.prototype.hasOwnProperty.call(symMap, s.name)) {
      throw new NpkgError(
        "E_NPKG_PINNED_SPEC_MISSING",
        `exported .npkg symbol ${s.name} is missing from pinned spec manifest`
      );
    }
    selectedByName.set(s.name, s);
  }

  const pinnedSymbols: string[] = [];
  const authenticatedSymbols: NpkgSymbol[] = [];
  const pinnedSpecIds = new Map<string, Uint8Array>();
  for (const [symName, rawPin] of symEntries) {
    if (!rawPin || typeof rawPin !== "object" || Array.isArray(rawPin)) {
      throw new NpkgError("E_NPKG_PINNED_SPEC_INVALID", `symbols.${symName} must be an object`);
    }
    const pin = rawPin as Record<string, unknown>;
    for (const k of Object.keys(pin)) {
      if (k !== "spec_id" && k !== "artifact_blake3" && k !== "exec_offset") {
        throw new NpkgError("E_NPKG_PINNED_SPEC_INVALID", `unknown field ${k} in symbols.${symName}`);
      }
    }
    const hasSpec = pin.spec_id !== undefined && pin.spec_id !== null;
    if (hasSpec !== requiresSpecId) {
      throw new NpkgError("E_NPKG_PINNED_SPEC_INVALID", `symbols.${symName}.spec_id policy mismatch`);
    }
    if (hasSpec) {
      pinnedSpecIds.set(symName, decodeLowerHex32(pin.spec_id, `symbols.${symName}.spec_id`));
    }
    const expectedArt = decodeLowerHex32(pin.artifact_blake3, `symbols.${symName}.artifact_blake3`);
    const execOffset = pin.exec_offset;
    if (typeof execOffset !== "number" || !Number.isInteger(execOffset) || execOffset < 0 || execOffset > 0xffffffff) {
      throw new NpkgError("E_NPKG_PINNED_SPEC_INVALID", `symbols.${symName}.exec_offset invalid`);
    }

    const sym = selectedByName.get(symName);
    if (!sym) {
      throw new NpkgError("E_NPKG_PIN_SYMBOL_MISSING", `pinned symbol ${symName} not found`);
    }
    if (sym.execOffset !== execOffset) {
      throw new NpkgError(
        "E_NPKG_PIN_OFFSET_MISMATCH",
        `symbol ${symName} exec_offset ${sym.execOffset} != pinned ${execOffset}`
      );
    }
    const codeSlice = pkg.execText.subarray(sym.execOffset, sym.execOffset + sym.sizeBytes);
    if (!ctEqual(blake3_256(codeSlice), expectedArt)) {
      throw new NpkgError("E_NPKG_PIN_MISMATCH", `symbol ${symName} artifact_blake3 mismatch`);
    }
    pinnedSymbols.push(symName);
    authenticatedSymbols.push(sym);
  }

  if (requiresSpecId) {
    verifySymbolReceiptBundleWitness(
      pkg,
      expectedSoB3,
      expectedBundleB3,
      selectedByName,
      pinnedSpecIds
    );
  }

  return {
    pkg,
    manifestSchema: SCHEMA_PINNED_SPEC_MANIFEST_V2,
    manifestBlake3Hex: blake3_256Hex(new TextEncoder().encode(manifestJson)),
    targetIsa,
    pinnedSymbols: pinnedSymbols.sort(),
    authenticatedSymbols,
    trustLevel: HONEST_TRUST_LEVEL,
    leanProofReplayed: false,
    honestScopeNotice: HONEST_SCOPE_NOTICE,
  };
}

// ---------------------------------------------------------------------------
// Authenticated Pinned Symbol Lookup (Pure Verifier — Zero Exec Mapping)
// ---------------------------------------------------------------------------

export function lookupAuthenticatedSymbol(
  authenticated: AuthenticatedNpkgPackage,
  symbolName: string,
  isa?: string
): NpkgSymbol {
  if (
    isa !== undefined &&
    authenticated.targetIsa !== undefined &&
    isa !== authenticated.targetIsa
  ) {
    throw new NpkgError(
      "E_NPKG_UNPINNED_SYMBOL",
      `symbol ${symbolName} requested for isa ${isa} != authenticated targetIsa ${authenticated.targetIsa}`
    );
  }
  const sym = authenticated.authenticatedSymbols.find((s) => s.name === symbolName);
  if (!sym || (isa !== undefined && sym.isa !== isa)) {
    throw new NpkgError(
      "E_NPKG_UNPINNED_SYMBOL",
      `symbol ${symbolName} is not in the authenticated pinned symbol set`
    );
  }
  return sym;
}

// ---------------------------------------------------------------------------
// Single Verus-Verified C-ABI Bridge Delegation (`libnoble_verify_abi.so`)
// ---------------------------------------------------------------------------

export interface VerifiedAbiNpkgSummary {
  readonly version: number;
  readonly flags: number;
  readonly elfKind: number;
  readonly isFatMultiIsa: boolean;
  readonly symCount: number;
  readonly fatSliceCount: number;
  readonly selectedIsaWireId: number;
  readonly execTextOff: number;
  readonly execTextLen: number;
  readonly specId: Uint8Array;
  readonly contractId: Uint8Array;
  readonly abiId: Uint8Array;
  readonly artifactBlake3: Uint8Array;
  readonly execTextBlake3: Uint8Array;
  readonly npkgBlake3: Uint8Array;
  readonly trustLevel: typeof HONEST_TRUST_LEVEL;
  readonly leanProofReplayed: false;
}

export interface VerifiedAbiNpkgNld1Summary {
  readonly admitted: boolean;
  readonly npkgVersion: number;
  readonly npkgFlags: number;
  readonly symCount: number;
  readonly baseDeclCount: number;
  readonly deltaCheckedDecls: number;
  readonly deltaCheckedTheorems: number;
  readonly deltaCheckedDefs: number;
  readonly execTextOff: number;
  readonly execTextLen: number;
  readonly stepsUsed: number;
  readonly deltaWireBytes: number;
  readonly specId: Uint8Array;
  readonly contractId: Uint8Array;
  readonly abiId: Uint8Array;
  readonly execTextBlake3: Uint8Array;
  readonly npkgBlake3: Uint8Array;
  readonly baseClosureBlake3: Uint8Array;
  readonly deltaPayloadBlake3: Uint8Array;
  readonly trustLevel: "spec_verified_nld1" | "replayed_unbound_unadmitted";
  readonly leanProofReplayed: true;
}

const NOBLE_NPKG_VERIFY_OUT_SIZE = 320;
const NOBLE_NPKG_NLD1_VERIFY_OUT_SIZE = 288;

const cachedAbiBridges = new Map<string, ReturnType<typeof openVerifiedAbiLib>>();

export function discoverVerifiedAbiLib(libPath?: string): string | null {
  if (libPath) return existsSync(libPath) ? libPath : null;
  const envLib = process.env.NOBLE_VERIFY_ABI_LIB;
  if (envLib) return existsSync(envLib) ? envLib : null;
  const ext = process.platform === "darwin" ? "dylib" : "so";
  const libName = `libnoble_verify_abi.${ext}`;
  const candidates: string[] = [];
  const cargoTarget = process.env.CARGO_TARGET_DIR;
  if (cargoTarget) {
    candidates.push(resolve(cargoTarget, "release", libName));
    candidates.push(resolve(cargoTarget, "debug", libName));
  }
  const repoRoot = resolve(import.meta.dir, "../..");
  for (const base of [resolve(repoRoot, "tools/noble-verify-abi/target"), resolve(repoRoot, "target")]) {
    candidates.push(resolve(base, "release", libName));
    candidates.push(resolve(base, "debug", libName));
  }
  for (const cand of candidates) {
    if (existsSync(cand)) return cand;
  }
  return null;
}

function openVerifiedAbiLib(libPath: string) {
  const lib = dlopen(libPath, {
    noble_verify_abi_version: {
      args: [],
      returns: FFIType.u32,
    },
    noble_verify_abi_status_code: {
      args: [FFIType.i32],
      returns: FFIType.ptr,
    },
    noble_verify_npkg_v2_abi: {
      args: [
        FFIType.ptr,
        FFIType.u64,
        FFIType.ptr,
        FFIType.u64,
        FFIType.u32,
        FFIType.ptr,
        FFIType.ptr,
        FFIType.ptr,
        FFIType.ptr,
        FFIType.u64,
        FFIType.ptr,
      ],
      returns: FFIType.i32,
    },
    noble_abi_verify_npkg_nld1: {
      args: [
        FFIType.ptr,
        FFIType.u64,
        FFIType.ptr,
        FFIType.u64,
        FFIType.ptr,
        FFIType.u64,
        FFIType.ptr,
        FFIType.u64,
        FFIType.ptr,
        FFIType.ptr,
        FFIType.ptr,
        FFIType.ptr,
        FFIType.ptr,
      ],
      returns: FFIType.i32,
    },
    noble_abi_verify_npkg_v3: {
      args: [
        FFIType.ptr,
        FFIType.u64,
        FFIType.ptr,
        FFIType.u64,
        FFIType.ptr,
        FFIType.ptr,
        FFIType.ptr,
        FFIType.u64,
        FFIType.ptr,
        FFIType.u64,
        FFIType.u32,
        FFIType.ptr,
      ],
      returns: FFIType.i32,
    },
    noble_stdlib_admit_npkg_v3: {
      args: [
        FFIType.ptr,
        FFIType.u64,
        FFIType.ptr,
        FFIType.u64,
        FFIType.ptr,
        FFIType.u64,
        FFIType.ptr,
        FFIType.u64,
        FFIType.ptr,
        FFIType.u64,
        FFIType.ptr,
      ],
      returns: FFIType.i32,
    },
    noble_npkg_open_admitted_v3: {
      args: [
        FFIType.ptr,
        FFIType.u64,
        FFIType.ptr,
        FFIType.u64,
        FFIType.ptr,
        FFIType.u64,
        FFIType.ptr,
        FFIType.u64,
        FFIType.ptr,
        FFIType.u64,
        FFIType.ptr,
        FFIType.ptr,
      ],
      returns: FFIType.i32,
    },
    noble_npkg_admitted_lookup_v3: {
      args: [
        FFIType.u64,
        FFIType.ptr,
        FFIType.u64,
        FFIType.ptr,
        FFIType.ptr,
        FFIType.ptr,
      ],
      returns: FFIType.i32,
    },
    noble_npkg_admitted_call_scalar6_v3: {
      args: [
        FFIType.u64,
        FFIType.ptr,
        FFIType.u64,
        FFIType.i64,
        FFIType.i64,
        FFIType.i64,
        FFIType.i64,
        FFIType.i64,
        FFIType.i64,
        FFIType.ptr,
      ],
      returns: FFIType.i32,
    },
    noble_npkg_admitted_close_v3: {
      args: [FFIType.u64],
      returns: FFIType.i32,
    },
    noble_verify_single_container_magic_abi: {
      args: [FFIType.ptr, FFIType.u64],
      returns: FFIType.i32,
    },
    noble_compute_base_table_blake3_abi: {
      args: [FFIType.ptr, FFIType.u64, FFIType.ptr],
      returns: FFIType.i32,
    },
  });
  const ver = lib.symbols.noble_verify_abi_version() as number;
  if (ver !== 1) {
    throw new NpkgError("E_ABI_VERSION_MISMATCH", `unsupported noble_verify_abi version ${ver}`);
  }
  return lib;
}

export function getVerifiedAbiLib(libPath?: string) {
  const resolved = discoverVerifiedAbiLib(libPath) ?? "";
  if (!resolved) {
    throw new NpkgError("E_ABI_NOT_CONFIGURED", "set NOBLE_VERIFY_ABI_LIB or build tools/noble-verify-abi");
  }
  let lib = cachedAbiBridges.get(resolved);
  if (!lib) {
    lib = openVerifiedAbiLib(resolved);
    cachedAbiBridges.set(resolved, lib);
  }
  return lib;
}

export function abiStatusCodeString(
  lib: ReturnType<typeof openVerifiedAbiLib>,
  status: number
): string {
  const rawPtr = lib.symbols.noble_verify_abi_status_code(status);
  if (!rawPtr) return "E_ABI_UNKNOWN_STATUS";
  return new CString(rawPtr).toString();
}

function verifyNpkgViaVerifiedAbiRaw(
  npkgBytes: Uint8Array,
  manifestJson?: string,
  targetIsa?: string,
  lookupSymbol?: string,
  libPath?: string
): Uint8Array {
  const lib = getVerifiedAbiLib(libPath);
  const enc = new TextEncoder();
  const npkgBuf = npkgBytes.length > 0 ? npkgBytes : new Uint8Array(1);
  const manifestBuf = manifestJson !== undefined ? enc.encode(manifestJson) : null;
  const lookupBuf = lookupSymbol !== undefined ? enc.encode(lookupSymbol) : null;

  let isaWire = 0;
  if (targetIsa !== undefined) {
    const mapped = ISA_NAME_TO_WIRE_ID[targetIsa];
    if (mapped === undefined) {
      throw new NpkgError("E_NPKG_UNKNOWN_ISA", `unknown targetIsa ${targetIsa}`);
    }
    isaWire = mapped;
  }

  const outBuf = new Uint8Array(NOBLE_NPKG_VERIFY_OUT_SIZE);
  const rc = lib.symbols.noble_verify_npkg_v2_abi(
    ptr(npkgBuf),
    BigInt(npkgBytes.length),
    manifestBuf && manifestBuf.length > 0 ? ptr(manifestBuf) : null,
    BigInt(manifestBuf ? manifestBuf.length : 0),
    isaWire,
    null,
    null,
    null,
    lookupBuf && lookupBuf.length > 0 ? ptr(lookupBuf) : null,
    BigInt(lookupBuf ? lookupBuf.length : 0),
    ptr(outBuf)
  ) as number;

  if (rc !== 0) {
    const code = abiStatusCodeString(lib, rc);
    throw new NpkgError(code, `libnoble_verify_abi rejected .npkg (status=${rc})`);
  }
  return outBuf;
}

export function verifyNpkgViaVerifiedAbi(
  npkgBytes: Uint8Array,
  manifestJson?: string,
  targetIsa?: string,
  lookupSymbol?: string,
  libPath?: string
): VerifiedAbiNpkgSummary {
  const outBuf = verifyNpkgViaVerifiedAbiRaw(npkgBytes, manifestJson, targetIsa, lookupSymbol, libPath);
  const dv = new DataView(outBuf.buffer, outBuf.byteOffset, outBuf.byteLength);
  return {
    version: dv.getUint32(0, true),
    flags: dv.getUint32(4, true),
    elfKind: dv.getUint32(8, true),
    isFatMultiIsa: dv.getUint32(12, true) !== 0,
    symCount: dv.getUint32(16, true),
    fatSliceCount: dv.getUint32(20, true),
    selectedIsaWireId: dv.getUint32(24, true),
    execTextOff: Number(dv.getBigUint64(72, true)),
    execTextLen: Number(dv.getBigUint64(80, true)),
    specId: outBuf.slice(128, 160),
    contractId: outBuf.slice(160, 192),
    abiId: outBuf.slice(192, 224),
    artifactBlake3: outBuf.slice(224, 256),
    execTextBlake3: outBuf.slice(256, 288),
    npkgBlake3: outBuf.slice(288, 320),
    trustLevel: HONEST_TRUST_LEVEL,
    leanProofReplayed: false,
  };
}

export function verifyNpkgNld1ViaVerifiedAbi(
  npkgBytes: Uint8Array,
  baseNdjson: Uint8Array,
  nld1Bytes: Uint8Array,
  targetRoot: string,
  opts: {
    expectedSpecId?: Uint8Array;
    expectedExecTextBlake3?: Uint8Array;
    expectedBaseClosureBlake3?: Uint8Array;
    expectedDeltaPayloadBlake3?: Uint8Array;
    libPath?: string;
  } = {}
): VerifiedAbiNpkgNld1Summary {
  const lib = getVerifiedAbiLib(opts.libPath);
  const enc = new TextEncoder();
  const npkgBuf = npkgBytes.length > 0 ? npkgBytes : new Uint8Array(1);
  const baseBuf = baseNdjson.length > 0 ? baseNdjson : new Uint8Array(1);
  const nld1Buf = nld1Bytes.length > 0 ? nld1Bytes : new Uint8Array(1);
  const rootBuf = enc.encode(targetRoot);
  const rootArg = rootBuf.length > 0 ? rootBuf : new Uint8Array(1);

  const checkPin32 = (p?: Uint8Array) => {
    if (!p) return null;
    if (p.length !== 32) throw new NpkgError("E_ABI_INVALID_ARG", "32-byte pin required");
    return ptr(p);
  };

  const outBuf = new Uint8Array(NOBLE_NPKG_NLD1_VERIFY_OUT_SIZE);
  const rc = lib.symbols.noble_abi_verify_npkg_nld1(
    ptr(npkgBuf),
    BigInt(npkgBytes.length),
    ptr(baseBuf),
    BigInt(baseNdjson.length),
    ptr(nld1Buf),
    BigInt(nld1Bytes.length),
    ptr(rootArg),
    BigInt(rootBuf.length),
    checkPin32(opts.expectedSpecId),
    checkPin32(opts.expectedExecTextBlake3),
    checkPin32(opts.expectedBaseClosureBlake3),
    checkPin32(opts.expectedDeltaPayloadBlake3),
    ptr(outBuf)
  ) as number;

  const dv = new DataView(outBuf.buffer, outBuf.byteOffset, outBuf.byteLength);
  const admitted = dv.getUint32(0, true);
  if (rc !== 0) {
    const code = abiStatusCodeString(lib, rc);
    throw new NpkgError(code, `libnoble_verify_abi rejected .npkg+NLD1 (status=${rc})`);
  }
  // The sidecar NLD1 theorem is checked against no consumer statement and bound to no code
  // bytes: the ABI reports admitted == 0 (audit F2).
  return {
    admitted: admitted === 1,
    npkgVersion: dv.getUint32(4, true),
    npkgFlags: dv.getUint32(8, true),
    symCount: dv.getUint32(12, true),
    baseDeclCount: dv.getUint32(16, true),
    deltaCheckedDecls: dv.getUint32(20, true),
    deltaCheckedTheorems: dv.getUint32(24, true),
    deltaCheckedDefs: dv.getUint32(28, true),
    execTextOff: Number(dv.getBigUint64(32, true)),
    execTextLen: Number(dv.getBigUint64(40, true)),
    stepsUsed: Number(dv.getBigUint64(48, true)),
    deltaWireBytes: Number(dv.getBigUint64(56, true)),
    specId: outBuf.slice(64, 96),
    contractId: outBuf.slice(96, 128),
    abiId: outBuf.slice(128, 160),
    execTextBlake3: outBuf.slice(160, 192),
    npkgBlake3: outBuf.slice(192, 224),
    baseClosureBlake3: outBuf.slice(224, 256),
    deltaPayloadBlake3: outBuf.slice(256, 288),
    trustLevel: admitted === 1 ? "spec_verified_nld1" : "replayed_unbound_unadmitted",
    leanProofReplayed: true,
  };
}

export const DEV_CI_LMS_PUBKEY_BLAKE3_HEX =
  "68b037bd70adb2f75b65676800f5b6b3623852fc8398415276368cce70f54ad8";
export const LMS_PUBKEY_BYTES = 56;
export const HSS_PUBKEY_BYTES = 60;

export function isDevCiLmsPubkey(pubkeyBytes: Uint8Array): boolean {
  let target: Uint8Array | null = null;
  if (pubkeyBytes.length === LMS_PUBKEY_BYTES) {
    target = pubkeyBytes;
  } else if (pubkeyBytes.length === HSS_PUBKEY_BYTES) {
    target = pubkeyBytes.subarray(4, 60);
  }
  if (!target) return false;
  const enc = new TextEncoder();
  return ctEqual(enc.encode(blake3_256Hex(target)), enc.encode(DEV_CI_LMS_PUBKEY_BLAKE3_HEX));
}

export function verifyNpkgV3ViaVerifiedAbi(
  npkgBytes: Uint8Array,
  baseNdjson: Uint8Array,
  opts: {
    expectedSpecId?: Uint8Array;
    expectedExecTextBlake3?: Uint8Array;
    lmsPubkey?: Uint8Array;
    lmsSignature?: Uint8Array;
    requireProdKeyCustody?: boolean;
    libPath?: string;
  } = {}
): VerifiedAbiNpkgNld1Summary {
  const prodCustody = opts.requireProdKeyCustody === false ? 0 : 1;
  if (prodCustody !== 0 && opts.lmsPubkey && isDevCiLmsPubkey(opts.lmsPubkey)) {
    throw new NpkgError(
      "E_RELEASE_DEV_KEY_FORBIDDEN",
      `CI dev LMS public key (blake3=${DEV_CI_LMS_PUBKEY_BLAKE3_HEX}) is forbidden in production custody`
    );
  }
  const lib = getVerifiedAbiLib(opts.libPath);
  const npkgBuf = npkgBytes.length > 0 ? npkgBytes : new Uint8Array(1);
  const baseBuf = baseNdjson.length > 0 ? baseNdjson : new Uint8Array(1);
  const checkPin32 = (p?: Uint8Array) => {
    if (!p) return null;
    if (p.length !== 32) throw new NpkgError("E_ABI_INVALID_ARG", "32-byte pin required");
    return ptr(p);
  };
  const pkPtr = opts.lmsPubkey && opts.lmsPubkey.length > 0 ? ptr(opts.lmsPubkey) : null;
  const sigPtr = opts.lmsSignature && opts.lmsSignature.length > 0 ? ptr(opts.lmsSignature) : null;

  const outBuf = new Uint8Array(NOBLE_NPKG_NLD1_VERIFY_OUT_SIZE);
  const rc = lib.symbols.noble_abi_verify_npkg_v3(
    ptr(npkgBuf),
    BigInt(npkgBytes.length),
    ptr(baseBuf),
    BigInt(baseNdjson.length),
    checkPin32(opts.expectedSpecId),
    checkPin32(opts.expectedExecTextBlake3),
    pkPtr,
    BigInt(opts.lmsPubkey ? opts.lmsPubkey.length : 0),
    sigPtr,
    BigInt(opts.lmsSignature ? opts.lmsSignature.length : 0),
    prodCustody,
    ptr(outBuf)
  ) as number;

  const dv = new DataView(outBuf.buffer, outBuf.byteOffset, outBuf.byteLength);
  const admitted = dv.getUint32(0, true);
  const ver = dv.getUint32(4, true);
  if (rc !== 0 || ver !== 3) {
    const code = abiStatusCodeString(lib, rc);
    throw new NpkgError(code, `libnoble_verify_abi rejected .npkg v3 (status=${rc})`);
  }
  return {
    admitted: admitted === 1,
    npkgVersion: ver,
    npkgFlags: dv.getUint32(8, true),
    symCount: dv.getUint32(12, true),
    baseDeclCount: dv.getUint32(16, true),
    deltaCheckedDecls: dv.getUint32(20, true),
    deltaCheckedTheorems: dv.getUint32(24, true),
    deltaCheckedDefs: dv.getUint32(28, true),
    execTextOff: Number(dv.getBigUint64(32, true)),
    execTextLen: Number(dv.getBigUint64(40, true)),
    stepsUsed: Number(dv.getBigUint64(48, true)),
    deltaWireBytes: Number(dv.getBigUint64(56, true)),
    specId: outBuf.slice(64, 96),
    contractId: outBuf.slice(96, 128),
    abiId: outBuf.slice(128, 160),
    execTextBlake3: outBuf.slice(160, 192),
    npkgBlake3: outBuf.slice(192, 224),
    baseClosureBlake3: outBuf.slice(224, 256),
    deltaPayloadBlake3: outBuf.slice(256, 288),
    trustLevel: admitted === 1 ? "spec_verified_nld1" : "replayed_unbound_unadmitted",
    leanProofReplayed: true,
  };
}

export const CODE_LAYOUT_FLAT_U8 = 0 as const;
export const CODE_LAYOUT_CHUNKED_LIST_U8 = 1 as const;
export const NOBLE_EXPECTED_STMT_DESC_SIZE = 80;

export interface ExpectedStatementBinding {
  isa: string;
  symbol: string;
  stmtJson: string;
  codeDef: string;
  meaningClosureBlake3: Uint8Array;
  codeLayout?: 0 | 1;
}

/**
 * First-class admitted-by-default `.npkg` v3 verification wrapper delegating to
 * `noble_stdlib_admit_npkg_v3`: requires consumer-owned expected theorem statements,
 * exact code-byte bindings, and a production LMS/HSS signature. Zero keyless bypass;
 * rejects CI dev keys fail-closed.
 */
export function admitNpkgV3(
  npkgBytes: Uint8Array,
  baseNdjson: Uint8Array,
  expectedStatements: readonly ExpectedStatementBinding[],
  opts: {
    lmsPubkey: Uint8Array;
    lmsSignature: Uint8Array;
    libPath?: string;
  }
): VerifiedAbiNpkgNld1Summary {
  if (!expectedStatements || expectedStatements.length === 0) {
    throw new NpkgError(
      "E_NPKG_V3_UNBOUND_STATEMENT",
      "admitNpkgV3 requires at least one consumer-owned ExpectedStatementBinding"
    );
  }
  if (!opts.lmsPubkey || opts.lmsPubkey.length === 0 || !opts.lmsSignature || opts.lmsSignature.length === 0) {
    throw new NpkgError(
      "E_NPKG_V3_UNAUTHENTICATED",
      "admitNpkgV3 requires non-empty production LMS/HSS public key and signature"
    );
  }
  if (isDevCiLmsPubkey(opts.lmsPubkey)) {
    throw new NpkgError(
      "E_RELEASE_DEV_KEY_FORBIDDEN",
      `CI dev LMS public key (blake3=${DEV_CI_LMS_PUBKEY_BLAKE3_HEX}) is forbidden in production custody`
    );
  }

  const enc = new TextEncoder();
  const descsBuf = new Uint8Array(expectedStatements.length * NOBLE_EXPECTED_STMT_DESC_SIZE);
  const descDv = new DataView(descsBuf.buffer, descsBuf.byteOffset, descsBuf.byteLength);
  const pinned: Uint8Array[] = [];

  for (let idx = 0; idx < expectedStatements.length; idx++) {
    const item = expectedStatements[idx];
    if (!item.isa || !item.symbol || !item.stmtJson || !item.codeDef) {
      throw new NpkgError(
        "E_NPKG_V3_BINDING_REQUIRED",
        `expectedStatements[${idx}] requires non-empty isa, symbol, stmtJson, and codeDef`
      );
    }
    const layout = item.codeLayout ?? CODE_LAYOUT_FLAT_U8;
    if (layout !== CODE_LAYOUT_FLAT_U8 && layout !== CODE_LAYOUT_CHUNKED_LIST_U8) {
      throw new NpkgError("E_ABI_INVALID_ARG", `expectedStatements[${idx}] invalid codeLayout=${layout}`);
    }
    if (item.meaningClosureBlake3.length !== 32) {
      throw new NpkgError(
        "E_ABI_INVALID_ARG",
        `expectedStatements[${idx}] meaningClosureBlake3 must be 32 bytes`
      );
    }
    const isaBuf = enc.encode(item.isa);
    const symBuf = enc.encode(item.symbol);
    const stmtBuf = enc.encode(item.stmtJson);
    const codeDefBuf = enc.encode(item.codeDef);
    const pinBuf = new Uint8Array(item.meaningClosureBlake3);
    pinned.push(isaBuf, symBuf, stmtBuf, codeDefBuf, pinBuf);

    const base = idx * NOBLE_EXPECTED_STMT_DESC_SIZE;
    descDv.setBigUint64(base + 0, BigInt(ptr(isaBuf)), true);
    descDv.setBigUint64(base + 8, BigInt(isaBuf.length), true);
    descDv.setBigUint64(base + 16, BigInt(ptr(symBuf)), true);
    descDv.setBigUint64(base + 24, BigInt(symBuf.length), true);
    descDv.setBigUint64(base + 32, BigInt(ptr(stmtBuf)), true);
    descDv.setBigUint64(base + 40, BigInt(stmtBuf.length), true);
    descDv.setBigUint64(base + 48, BigInt(ptr(codeDefBuf)), true);
    descDv.setBigUint64(base + 56, BigInt(codeDefBuf.length), true);
    descDv.setUint32(base + 64, layout, true);
    descDv.setUint32(base + 68, 0, true);
    descDv.setBigUint64(base + 72, BigInt(ptr(pinBuf)), true);
  }

  const lib = getVerifiedAbiLib(opts.libPath);
  const npkgBuf = npkgBytes.length > 0 ? npkgBytes : new Uint8Array(1);
  const baseBuf = baseNdjson.length > 0 ? baseNdjson : new Uint8Array(1);
  pinned.push(npkgBuf, baseBuf, descsBuf);

  const outBuf = new Uint8Array(NOBLE_NPKG_NLD1_VERIFY_OUT_SIZE);
  const rc = lib.symbols.noble_stdlib_admit_npkg_v3(
    ptr(npkgBuf),
    BigInt(npkgBytes.length),
    ptr(baseBuf),
    BigInt(baseNdjson.length),
    ptr(descsBuf),
    BigInt(expectedStatements.length),
    ptr(opts.lmsPubkey),
    BigInt(opts.lmsPubkey.length),
    ptr(opts.lmsSignature),
    BigInt(opts.lmsSignature.length),
    ptr(outBuf)
  ) as number;
  // Keep backing buffers live across FFI.
  if (pinned.length === 0) {
    throw new NpkgError("E_ABI_INVALID_ARG", "unreachable");
  }

  const dv = new DataView(outBuf.buffer, outBuf.byteOffset, outBuf.byteLength);
  const admitted = dv.getUint32(0, true);
  const ver = dv.getUint32(4, true);
  if (rc !== 0 || admitted !== 1 || ver !== 3) {
    const code = rc !== 0 ? abiStatusCodeString(lib, rc) : "E_NPKG_V3_UNBOUND_STATEMENT";
    throw new NpkgError(code, `noble_stdlib_admit_npkg_v3 rejected .npkg v3 (status=${rc})`);
  }
  return {
    admitted: true,
    npkgVersion: ver,
    npkgFlags: dv.getUint32(8, true),
    symCount: dv.getUint32(12, true),
    baseDeclCount: dv.getUint32(16, true),
    deltaCheckedDecls: dv.getUint32(20, true),
    deltaCheckedTheorems: dv.getUint32(24, true),
    deltaCheckedDefs: dv.getUint32(28, true),
    execTextOff: Number(dv.getBigUint64(32, true)),
    execTextLen: Number(dv.getBigUint64(40, true)),
    stepsUsed: Number(dv.getBigUint64(48, true)),
    deltaWireBytes: Number(dv.getBigUint64(56, true)),
    specId: outBuf.slice(64, 96),
    contractId: outBuf.slice(96, 128),
    abiId: outBuf.slice(128, 160),
    execTextBlake3: outBuf.slice(160, 192),
    npkgBlake3: outBuf.slice(192, 224),
    baseClosureBlake3: outBuf.slice(224, 256),
    deltaPayloadBlake3: outBuf.slice(256, 288),
    trustLevel: "spec_verified_nld1",
    leanProofReplayed: true,
  };
}

export interface AdmittedSymbolMetadata {
  execOffset: number;
  sizeBytes: number;
  stackBoundBytes: number;
}

const HANDLE_TOKEN = Symbol("AdmittedNpkgHandle");

/**
 * Live OS-W^X RX-sealed `.npkg` v3 handle managed exclusively inside `libnoble_verify_abi`
 * (`noble_npkg_open_admitted_v3`). Zero executable memory mapping occurs in TypeScript.
 */
export class AdmittedNpkgHandle {
  private readonly lib: ReturnType<typeof getVerifiedAbiLib>;
  private handleId: bigint;
  private closed = false;
  readonly summary: VerifiedAbiNpkgNld1Summary;

  constructor(
    token: symbol,
    lib: ReturnType<typeof getVerifiedAbiLib>,
    handleId: bigint,
    summary: VerifiedAbiNpkgNld1Summary
  ) {
    if (token !== HANDLE_TOKEN) {
      throw new NpkgError(
        "E_ADMITTED_HANDLE_FORGED",
        "AdmittedNpkgHandle can only be constructed by openAdmittedNpkg"
      );
    }
    if (handleId === 0n) {
      throw new NpkgError(
        "E_ABI_INVALID_ARG",
        "AdmittedNpkgHandle requires a non-zero generational handle ID"
      );
    }
    this.lib = lib;
    this.handleId = handleId;
    this.summary = summary;
  }

  lookupSymbol(symbolName: string): AdmittedSymbolMetadata {
    if (this.closed || this.handleId === 0n) {
      throw new NpkgError("E_ADMITTED_HANDLE_CLOSED", "admitted handle is closed");
    }
    if (!symbolName) {
      throw new NpkgError("E_ABI_INVALID_ARG", "symbolName must be non-empty");
    }
    const symBuf = new TextEncoder().encode(symbolName);
    const offBuf = new BigUint64Array(1);
    const sizeBuf = new BigUint64Array(1);
    const stackBuf = new Uint32Array(1);
    const rc = this.lib.symbols.noble_npkg_admitted_lookup_v3(
      this.handleId,
      ptr(symBuf),
      BigInt(symBuf.length),
      ptr(offBuf),
      ptr(sizeBuf),
      ptr(stackBuf)
    ) as number;
    if (rc !== 0) {
      throw new NpkgError(
        abiStatusCodeString(this.lib, rc),
        `noble_npkg_admitted_lookup_v3 failed for ${symbolName} (status=${rc})`
      );
    }
    return {
      execOffset: Number(offBuf[0]),
      sizeBytes: Number(sizeBuf[0]),
      stackBoundBytes: stackBuf[0],
    };
  }

  callScalar6(
    symbolName: string,
    a0 = 0n,
    a1 = 0n,
    a2 = 0n,
    a3 = 0n,
    a4 = 0n,
    a5 = 0n
  ): bigint {
    if (this.closed || this.handleId === 0n) {
      throw new NpkgError("E_ADMITTED_HANDLE_CLOSED", "admitted handle is closed");
    }
    if (!symbolName) {
      throw new NpkgError("E_ABI_INVALID_ARG", "symbolName must be non-empty");
    }
    const symBuf = new TextEncoder().encode(symbolName);
    const outRet = new BigInt64Array(1);
    const rc = this.lib.symbols.noble_npkg_admitted_call_scalar6_v3(
      this.handleId,
      ptr(symBuf),
      BigInt(symBuf.length),
      a0,
      a1,
      a2,
      a3,
      a4,
      a5,
      ptr(outRet)
    ) as number;
    if (rc !== 0) {
      throw new NpkgError(
        abiStatusCodeString(this.lib, rc),
        `noble_npkg_admitted_call_scalar6_v3 failed for ${symbolName} (status=${rc})`
      );
    }
    return outRet[0];
  }

  close(): void {
    if (this.closed || this.handleId === 0n) {
      return;
    }
    const rc = this.lib.symbols.noble_npkg_admitted_close_v3(this.handleId) as number;
    this.handleId = 0n;
    this.closed = true;
    if (rc !== 0) {
      throw new NpkgError(
        abiStatusCodeString(this.lib, rc),
        `noble_npkg_admitted_close_v3 failed (status=${rc})`
      );
    }
  }
}

/**
 * First-class admitted `.npkg` v3 opener delegating exclusively to `noble_npkg_open_admitted_v3`
 * (backed by the single verified Rust `verify_npkg_v3_and_admit` + `SealPermit` + `OsExecMemoryPort`
 * choke point). Refuses unadmitted, legacy v1/v2, keyless, tampered, or dev-key packages fail-closed.
 */
export function openAdmittedNpkg(
  npkgBytes: Uint8Array,
  baseNdjson: Uint8Array,
  expectedStatements: readonly ExpectedStatementBinding[],
  opts: {
    lmsPubkey: Uint8Array;
    lmsSignature: Uint8Array;
    libPath?: string;
  }
): AdmittedNpkgHandle {
  if (!expectedStatements || expectedStatements.length === 0) {
    throw new NpkgError(
      "E_NPKG_V3_UNBOUND_STATEMENT",
      "openAdmittedNpkg requires at least one consumer-owned ExpectedStatementBinding"
    );
  }
  if (!opts.lmsPubkey || opts.lmsPubkey.length === 0 || !opts.lmsSignature || opts.lmsSignature.length === 0) {
    throw new NpkgError(
      "E_NPKG_V3_UNAUTHENTICATED",
      "openAdmittedNpkg requires non-empty production LMS/HSS public key and signature"
    );
  }
  if (isDevCiLmsPubkey(opts.lmsPubkey)) {
    throw new NpkgError(
      "E_RELEASE_DEV_KEY_FORBIDDEN",
      `CI dev LMS public key (blake3=${DEV_CI_LMS_PUBKEY_BLAKE3_HEX}) is forbidden in production custody`
    );
  }

  const enc = new TextEncoder();
  const descsBuf = new Uint8Array(expectedStatements.length * NOBLE_EXPECTED_STMT_DESC_SIZE);
  const descDv = new DataView(descsBuf.buffer, descsBuf.byteOffset, descsBuf.byteLength);
  const pinned: Uint8Array[] = [];

  for (let idx = 0; idx < expectedStatements.length; idx++) {
    const item = expectedStatements[idx];
    if (!item.isa || !item.symbol || !item.stmtJson || !item.codeDef) {
      throw new NpkgError(
        "E_NPKG_V3_BINDING_REQUIRED",
        `expectedStatements[${idx}] requires non-empty isa, symbol, stmtJson, and codeDef`
      );
    }
    const layout = item.codeLayout ?? CODE_LAYOUT_FLAT_U8;
    if (layout !== CODE_LAYOUT_FLAT_U8 && layout !== CODE_LAYOUT_CHUNKED_LIST_U8) {
      throw new NpkgError("E_ABI_INVALID_ARG", `expectedStatements[${idx}] invalid codeLayout=${layout}`);
    }
    if (item.meaningClosureBlake3.length !== 32) {
      throw new NpkgError(
        "E_ABI_INVALID_ARG",
        `expectedStatements[${idx}] meaningClosureBlake3 must be 32 bytes`
      );
    }
    const isaBuf = enc.encode(item.isa);
    const symBuf = enc.encode(item.symbol);
    const stmtBuf = enc.encode(item.stmtJson);
    const codeDefBuf = enc.encode(item.codeDef);
    const pinBuf = new Uint8Array(item.meaningClosureBlake3);
    pinned.push(isaBuf, symBuf, stmtBuf, codeDefBuf, pinBuf);

    const base = idx * NOBLE_EXPECTED_STMT_DESC_SIZE;
    descDv.setBigUint64(base + 0, BigInt(ptr(isaBuf)), true);
    descDv.setBigUint64(base + 8, BigInt(isaBuf.length), true);
    descDv.setBigUint64(base + 16, BigInt(ptr(symBuf)), true);
    descDv.setBigUint64(base + 24, BigInt(symBuf.length), true);
    descDv.setBigUint64(base + 32, BigInt(ptr(stmtBuf)), true);
    descDv.setBigUint64(base + 40, BigInt(stmtBuf.length), true);
    descDv.setBigUint64(base + 48, BigInt(ptr(codeDefBuf)), true);
    descDv.setBigUint64(base + 56, BigInt(codeDefBuf.length), true);
    descDv.setUint32(base + 64, layout, true);
    descDv.setUint32(base + 68, 0, true);
    descDv.setBigUint64(base + 72, BigInt(ptr(pinBuf)), true);
  }

  const lib = getVerifiedAbiLib(opts.libPath);
  const npkgBuf = npkgBytes.length > 0 ? npkgBytes : new Uint8Array(1);
  const baseBuf = baseNdjson.length > 0 ? baseNdjson : new Uint8Array(1);
  pinned.push(npkgBuf, baseBuf, descsBuf);

  const handleOut = new BigUint64Array(1);
  const outBuf = new Uint8Array(NOBLE_NPKG_NLD1_VERIFY_OUT_SIZE);
  const rc = lib.symbols.noble_npkg_open_admitted_v3(
    ptr(npkgBuf),
    BigInt(npkgBytes.length),
    ptr(baseBuf),
    BigInt(baseNdjson.length),
    ptr(descsBuf),
    BigInt(expectedStatements.length),
    ptr(opts.lmsPubkey),
    BigInt(opts.lmsPubkey.length),
    ptr(opts.lmsSignature),
    BigInt(opts.lmsSignature.length),
    ptr(handleOut),
    ptr(outBuf)
  ) as number;
  if (pinned.length === 0) {
    throw new NpkgError("E_ABI_INVALID_ARG", "unreachable");
  }

  const dv = new DataView(outBuf.buffer, outBuf.byteOffset, outBuf.byteLength);
  const admitted = dv.getUint32(0, true);
  const ver = dv.getUint32(4, true);
  const handleId = handleOut[0];
  if (rc !== 0 || admitted !== 1 || ver !== 3 || handleId === 0n) {
    if (rc === 0 && handleId !== 0n) {
      lib.symbols.noble_npkg_admitted_close_v3(handleId);
    }
    const code = rc !== 0 ? abiStatusCodeString(lib, rc) : "E_NPKG_V3_UNBOUND_STATEMENT";
    throw new NpkgError(code, `noble_npkg_open_admitted_v3 rejected .npkg v3 (status=${rc})`);
  }
  const summary: VerifiedAbiNpkgNld1Summary = {
    admitted: true,
    npkgVersion: ver,
    npkgFlags: dv.getUint32(8, true),
    symCount: dv.getUint32(12, true),
    baseDeclCount: dv.getUint32(16, true),
    deltaCheckedDecls: dv.getUint32(20, true),
    deltaCheckedTheorems: dv.getUint32(24, true),
    deltaCheckedDefs: dv.getUint32(28, true),
    execTextOff: Number(dv.getBigUint64(32, true)),
    execTextLen: Number(dv.getBigUint64(40, true)),
    stepsUsed: Number(dv.getBigUint64(48, true)),
    deltaWireBytes: Number(dv.getBigUint64(56, true)),
    specId: outBuf.slice(64, 96),
    contractId: outBuf.slice(96, 128),
    abiId: outBuf.slice(128, 160),
    execTextBlake3: outBuf.slice(160, 192),
    npkgBlake3: outBuf.slice(192, 224),
    baseClosureBlake3: outBuf.slice(224, 256),
    deltaPayloadBlake3: outBuf.slice(256, 288),
    trustLevel: "spec_verified_nld1",
    leanProofReplayed: true,
  };
  return new AdmittedNpkgHandle(HANDLE_TOKEN, lib, handleId, summary);
}
