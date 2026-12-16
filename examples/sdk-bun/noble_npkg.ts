/**
 * Zero-dependency Bun TypeScript consumer SDK for Noble `.npkg` v1/v2 containers.
 *
 * Honest Trust Boundary (matching docs/SCOPE_CARD.md and Vault #37):
 * - `trustLevel: "authenticated_pinned_code"`, `leanProofReplayed: false`:
 *   Authenticating an `.npkg` against `noble-pinned-spec-manifest/v2` proves container
 *   integrity, zero-padding gaps, all 6 section BLAKE3-256 digests, `NFAT` multi-ISA
 *   slices, and exact symbol code/offset pins. It does NOT replay Lean 4.35 proofs.
 * - Strict fail-closed verification runs BEFORE any executable `mmap` (`W^X` via
 *   `bun:ffi` libc `mmap(PROT_READ|PROT_WRITE)` -> copy -> `mprotect(PROT_READ|PROT_EXEC)`).
 */

import { CFunction, dlopen, FFIType, ptr, toArrayBuffer } from "bun:ffi";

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
};

export const ISA_NAME_TO_WIRE_ID: Record<string, number> = {
  "x86_64-avx512vl": 1,
  "x86_64-avx2": 2,
  "x86_64-baseline": 3,
  "aarch64-neon": 4,
  wasm32: 5,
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

  validateNpkgMetadataJson(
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
    witnessBytes: witnessSlice,
    symbols,
    fatSlices,
  };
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
): void {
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
  if (Object.prototype.hasOwnProperty.call(metaObj, "text_vaddr") && metaObj.text_vaddr !== null) {
    const tv = metaObj.text_vaddr;
    if (typeof tv !== "number" || !Number.isInteger(tv) || tv < 0) {
      throw new NpkgError("E_NPKG_INVALID_METADATA", "metadata text_vaddr must be unsigned integer");
    }
  }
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

export function verifyNpkgWithPinnedManifest(
  npkgBytes: Uint8Array,
  manifestJson: string,
  targetIsa?: string
): AuthenticatedNpkgPackage {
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
    expectedSoB3 = selectedSlice.artifactBlake3;
  } else if (targetIsa !== undefined) {
    if (pkg.symbols.length === 0 || !pkg.symbols.every((s) => s.isa === targetIsa)) {
      throw new NpkgError(
        "E_NPKG_ISA_SLICE_NOT_FOUND",
        `single-ISA .npkg does not match requested targetIsa ${targetIsa}`
      );
    }
  }

  const selectedSymbols = pkg.symbols.filter(
    (s) => targetIsa === undefined || s.isa === targetIsa
  );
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
    if (typeof execOffset !== "number" || !Number.isInteger(execOffset) || execOffset < 0) {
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
// Strict W^X `bun:ffi` Executable Loader (ONLY from `AuthenticatedNpkgPackage`)
// ---------------------------------------------------------------------------

const PROT_READ = 1;
const PROT_WRITE = 2;
const PROT_EXEC = 4;
const MAP_PRIVATE = 0x02;
const MAP_ANONYMOUS = 0x20;

let cachedLibc: ReturnType<typeof dlopen> | null = null;

function getLibc() {
  if (!cachedLibc) {
    cachedLibc = dlopen("libc.so.6", {
      mmap: {
        args: [FFIType.ptr, FFIType.u64, FFIType.i32, FFIType.i32, FFIType.i32, FFIType.i64],
        returns: FFIType.ptr,
      },
      mprotect: {
        args: [FFIType.ptr, FFIType.u64, FFIType.i32],
        returns: FFIType.i32,
      },
      munmap: {
        args: [FFIType.ptr, FFIType.u64],
        returns: FFIType.i32,
      },
    });
  }
  return cachedLibc;
}

export class LoadedNpkgModule {
  readonly authenticated: AuthenticatedNpkgPackage;
  readonly trustLevel = HONEST_TRUST_LEVEL;
  readonly leanProofReplayed = false as const;
  private baseAddr: number | null;
  private readonly mapSize: number;
  private readonly pinnedByName: Map<string, NpkgSymbol>;

  constructor(authenticated: AuthenticatedNpkgPackage) {
    this.authenticated = authenticated;
    this.pinnedByName = new Map(authenticated.authenticatedSymbols.map((s) => [s.name, s]));
    const execText = authenticated.pkg.execText;
    const mapSize = Math.ceil(execText.length / NPKG_PAGE_SIZE) * NPKG_PAGE_SIZE;
    const libc = getLibc();

    // Step 1: Allocate anonymous RW pages (never RWX).
    const mapped = libc.symbols.mmap(
      0,
      BigInt(mapSize),
      PROT_READ | PROT_WRITE,
      MAP_PRIVATE | MAP_ANONYMOUS,
      -1,
      0n
    ) as number;
    if (!mapped || mapped === -1) {
      throw new NpkgError("E_NPKG_MMAP_FAILED", "libc mmap(PROT_READ|PROT_WRITE) failed");
    }

    const view = new Uint8Array(toArrayBuffer(mapped, 0, mapSize));
    view.set(execText, 0);

    // Step 2: Seal strictly to RX (`PROT_READ | PROT_EXEC`).
    const rc = libc.symbols.mprotect(mapped, BigInt(mapSize), PROT_READ | PROT_EXEC) as number;
    if (rc !== 0) {
      libc.symbols.munmap(mapped, BigInt(mapSize));
      throw new NpkgError("E_NPKG_MPROTECT_FAILED", `mprotect(PROT_READ|PROT_EXEC) failed (rc=${rc})`);
    }
    this.baseAddr = mapped;
    this.mapSize = mapSize;
  }

  getFunction<Args extends FFIType[], Ret extends FFIType>(
    symbolName: string,
    spec: { args: Args; returns: Ret },
    isa?: string
  ) {
    if (this.baseAddr === null) {
      throw new NpkgError("E_NPKG_CLOSED", "LoadedNpkgModule has been closed");
    }
    if (
      isa !== undefined &&
      this.authenticated.targetIsa !== undefined &&
      isa !== this.authenticated.targetIsa
    ) {
      throw new NpkgError(
        "E_NPKG_UNPINNED_SYMBOL",
        `symbol ${symbolName} requested for isa ${isa} != authenticated targetIsa ${this.authenticated.targetIsa}`
      );
    }
    const sym = this.pinnedByName.get(symbolName);
    if (!sym || (isa !== undefined && sym.isa !== isa)) {
      throw new NpkgError(
        "E_NPKG_UNPINNED_SYMBOL",
        `symbol ${symbolName} is not in the authenticated pinned symbol set`
      );
    }
    return new CFunction({
      ptr: (this.baseAddr + sym.execOffset) as unknown as ReturnType<typeof ptr>,
      args: spec.args,
      returns: spec.returns,
    });
  }

  close(): void {
    if (this.baseAddr !== null) {
      const libc = getLibc();
      libc.symbols.munmap(this.baseAddr, BigInt(this.mapSize));
      this.baseAddr = null;
    }
  }
}

export function loadVerifiedNpkg(
  npkgBytes: Uint8Array,
  manifestJson: string,
  targetIsa?: string
): LoadedNpkgModule {
  const auth = verifyNpkgWithPinnedManifest(npkgBytes, manifestJson, targetIsa);
  return new LoadedNpkgModule(auth);
}
