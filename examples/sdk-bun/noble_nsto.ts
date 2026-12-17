/**
 * Zero-dependency, zero-`dlopen` / zero-`ld.so` Bun TypeScript SDK for Noble `NSTO` v1
 * store-linked artifacts.
 *
 * Honest Trust Boundary (matching docs/SCOPE_CARD.md and Vault #02 §7):
 * - `trustLevel: "authenticated_store_linked_code"`, `leanProofReplayed: false`:
 *   Authenticates `NSTO` v1 structure, fixed-stride 8-byte W^X trampolines (zero indirect
 *   gadgets), strictly ascending disjoint function bodies, zero unverified gap/tail bytes,
 *   BLAKE3-256 content pins, and monotone hot-swap contract subsumption (`c_new <= c_old`).
 *   It does NOT replay Lean 4.35 proof exports.
 * - Strict fail-closed verification runs BEFORE any executable `mmap` (`PROT_READ|PROT_WRITE`
 *   -> copy verified RX bytes -> `mprotect(PROT_READ|PROT_EXEC)`): ZERO temp `.so` files,
 *   ZERO `dlopen` of user artifacts, ZERO `ld.so` dynamic linking!
 */

import { CFunction, dlopen, FFIType, ptr, toArrayBuffer } from "bun:ffi";
import { abiStatusCodeString, blake3_256, discoverVerifiedAbiLib, getVerifiedAbiLib } from "./noble_npkg";

// ---------------------------------------------------------------------------
// Canonical `NSTO` v1 Wire Constants (shared byte-for-byte across Wave 54)
// ---------------------------------------------------------------------------

export const NSTO_MAGIC = new Uint8Array([0x4e, 0x53, 0x54, 0x4f, 0x01, 0x00, 0x00, 0x00]);
export const NSTO_VERSION = 1;
export const NSTO_HEADER_SIZE = 48;
export const NSTO_DEP_RECORD_SIZE = 64;
export const NSTO_ENTRY_RECORD_SIZE = 64;
export const NSTO_TRAMPOLINE_STRIDE = 8;
export const NSTO_CODE_ALIGN = 16;
export const NSTO_MAX_ENTRIES = 4096;
export const NSTO_MAX_DEPS = 64;
export const NSTO_MAX_BASE_SLOTS = 64;
export const NSTO_MAX_GAP_BYTES = 15;
export const NSTO_MAX_FILE_BYTES = 64 * 1024 * 1024;
export const NSTO_PAGE_SIZE = 4096;

export const NSTO_ISA_X86_64_BASELINE = 3;
export const NSTO_ISA_AARCH64_NEON = 4;

export const NSTO_ISA_WIRE_ID_TO_NAME: Record<number, string> = {
  [NSTO_ISA_X86_64_BASELINE]: "x86_64-baseline",
  [NSTO_ISA_AARCH64_NEON]: "aarch64-neon",
};

const TEXT_ENCODER = new TextEncoder();
export const NSTO_CODE_BLAKE3_DOMAIN = TEXT_ENCODER.encode("noble-nsto-code/v1\0");
export const NSTO_TABLE_BLAKE3_DOMAIN = TEXT_ENCODER.encode("noble-nsto-base-table/v1\0");

const U64_MAX = 0xffffffffffffffffn;

export const NSTO_HONEST_TRUST_LEVEL = "authenticated_store_linked_code" as const;
export const NSTO_HONEST_SCOPE_NOTICE =
  "authenticated_store_linked_code ONLY (leanProofReplayed=false): verifies NSTO v1 " +
  "structure, fixed-stride 8-byte trampolines (zero indirect gadgets), zero unverified " +
  "gap bytes, BLAKE3-256 content pins, and monotone hot-swap subsumption; does NOT " +
  "replay Lean 4.35 proof exports.";

export class NstoError extends Error {
  readonly code: string;
  constructor(code: string, message: string) {
    super(`${code}: ${message}`);
    this.name = "NstoError";
    this.code = code;
  }
}

export interface NstoDep {
  readonly depArtifactBlake3: Uint8Array;
  readonly depAbiId: Uint8Array;
}

export interface NstoEntry {
  readonly contractId: Uint8Array;
  readonly slotIndex: number;
  readonly bodyOffset: number;
  readonly bodyLen: number;
  readonly stackBoundBytes: number;
  readonly capMask: bigint;
}

export interface VerifiedNstoArtifact {
  readonly version: number;
  readonly isaWireId: number;
  readonly isaName: string;
  readonly codeOffset: number;
  readonly codeLen: number;
  readonly deps: readonly NstoDep[];
  readonly entries: readonly NstoEntry[];
  readonly rxCode: Uint8Array;
  readonly codeBlake3: Uint8Array;
  readonly artifactBlake3: Uint8Array;
  readonly codeBlake3Hex: string;
  readonly artifactBlake3Hex: string;
  readonly entryCount: number;
  readonly depCount: number;
  readonly trustLevel: typeof NSTO_HONEST_TRUST_LEVEL;
  readonly leanProofReplayed: false;
  readonly admitted: false;
  readonly independentKernelVerified: false;
  readonly unverifiedTextBytes: 0;
  readonly wxClean: true;
  readonly honestScopeNotice: string;
}

export interface NstoPinOptions {
  readonly expectedArtifactBlake3?: Uint8Array | string | null;
  readonly expectedCodeBlake3?: Uint8Array | string | null;
  readonly expectedIsaWireId?: number | null;
}

// ---------------------------------------------------------------------------
// Internal helpers
// ---------------------------------------------------------------------------

function toHex(bytes: Uint8Array): string {
  let out = "";
  for (let i = 0; i < bytes.length; i++) {
    out += bytes[i].toString(16).padStart(2, "0");
  }
  return out;
}

function ctEqual(a: Uint8Array, b: Uint8Array): boolean {
  if (a.length !== b.length) return false;
  let diff = 0;
  for (let i = 0; i < a.length; i++) {
    diff |= a[i] ^ b[i];
  }
  return diff === 0;
}

function concatBytes(a: Uint8Array, b: Uint8Array): Uint8Array {
  const out = new Uint8Array(a.length + b.length);
  out.set(a, 0);
  out.set(b, a.length);
  return out;
}

function normalizePin32(pin: Uint8Array | string, label: string): Uint8Array {
  if (typeof pin === "string") {
    if (pin.length !== 64 || !/^[0-9a-f]{64}$/.test(pin)) {
      throw new NstoError("E_NSTO_BAD_PIN_FORMAT", `${label} must be 64 lowercase hex chars`);
    }
    const out = new Uint8Array(32);
    for (let i = 0; i < 32; i++) {
      out[i] = parseInt(pin.slice(i * 2, i * 2 + 2), 16);
    }
    return out;
  }
  if (pin instanceof Uint8Array && pin.length === 32) {
    return pin;
  }
  throw new NstoError("E_NSTO_BAD_PIN_FORMAT", `${label} must be 32 bytes or 64-char lower hex`);
}

function alignUp16(n: number): number {
  return (n + 15) & ~15;
}

function validateRxGap(isaWireId: number, gap: Uint8Array, label: string): void {
  if (gap.length > NSTO_MAX_GAP_BYTES) {
    throw new NstoError(
      "E_NSTO_GAP_TOO_LARGE",
      `${label} length ${gap.length} exceeds max ${NSTO_MAX_GAP_BYTES}`
    );
  }
  if (gap.length === 0) return;
  if (isaWireId === NSTO_ISA_X86_64_BASELINE) {
    for (let i = 0; i < gap.length; i++) {
      const b = gap[i];
      if (b !== 0xcc && b !== 0x90) {
        throw new NstoError(
          "E_NSTO_UNVERIFIED_GAP_BYTES",
          `x86_64 ${label} contains non-padding byte 0x${b.toString(16).padStart(2, "0")}`
        );
      }
    }
  } else {
    if (gap.length % 4 !== 0) {
      throw new NstoError(
        "E_NSTO_A64_UNALIGNED",
        `aarch64 ${label} length ${gap.length} is not 4-byte aligned`
      );
    }
    for (let off = 0; off < gap.length; off += 4) {
      const b0 = gap[off];
      const b1 = gap[off + 1];
      const b2 = gap[off + 2];
      const b3 = gap[off + 3];
      const isNop = b0 === 0x1f && b1 === 0x20 && b2 === 0x03 && b3 === 0xd5;
      const isBrk = b0 === 0x00 && b1 === 0x00 && b2 === 0x20 && b3 === 0xd4;
      if (!isNop && !isBrk) {
        throw new NstoError(
          "E_NSTO_UNVERIFIED_GAP_BYTES",
          `aarch64 ${label} contains non-NOP/BRK word`
        );
      }
    }
  }
}

function validateTrampoline(
  isaWireId: number,
  idx: number,
  entry: NstoEntry,
  rxCode: Uint8Array,
  rxView: DataView
): void {
  const slotOff = idx * NSTO_TRAMPOLINE_STRIDE;
  if (isaWireId === NSTO_ISA_X86_64_BASELINE) {
    const op = rxCode[slotOff];
    if (op === 0xff) {
      throw new NstoError(
        "E_NSTO_INDIRECT_GADGET_FORBIDDEN",
        `x86_64 trampoline slot ${idx} contains forbidden 0xFF indirect gadget`
      );
    }
    if (op !== 0xe9) {
      throw new NstoError(
        "E_NSTO_BAD_TRAMPOLINE_OPCODE",
        `x86_64 trampoline slot ${idx} opcode 0x${op.toString(16)} != 0xE9`
      );
    }
    const expectedRel = entry.bodyOffset - (slotOff + 5);
    if (expectedRel <= 0 || expectedRel > 0x7fffffff) {
      throw new NstoError(
        "E_NSTO_BAD_TRAMPOLINE_TARGET",
        `x86_64 trampoline slot ${idx} expected rel32 ${expectedRel} out of range`
      );
    }
    const actualRel = rxView.getInt32(slotOff + 1, true);
    if (actualRel !== expectedRel) {
      throw new NstoError(
        "E_NSTO_BAD_TRAMPOLINE_TARGET",
        `x86_64 trampoline slot ${idx} rel32 ${actualRel} != expected ${expectedRel}`
      );
    }
    if (
      rxCode[slotOff + 5] !== 0xcc ||
      rxCode[slotOff + 6] !== 0xcc ||
      rxCode[slotOff + 7] !== 0xcc
    ) {
      throw new NstoError(
        "E_NSTO_BAD_TRAMPOLINE_PAD",
        `x86_64 trampoline slot ${idx} trailing pad != 0xCC x 3`
      );
    }
  } else {
    const insn = rxView.getUint32(slotOff, true);
    const masked = (insn & 0xfffffc1f) >>> 0;
    if (masked === 0xd61f0000 || masked === 0xd63f0000) {
      throw new NstoError(
        "E_NSTO_INDIRECT_GADGET_FORBIDDEN",
        `aarch64 trampoline slot ${idx} contains forbidden BR/BLR indirect gadget`
      );
    }
    if (insn >>> 26 !== 0x05) {
      throw new NstoError(
        "E_NSTO_BAD_TRAMPOLINE_OPCODE",
        `aarch64 trampoline slot ${idx} opcode top6 != 0x05 (B imm26)`
      );
    }
    const delta = entry.bodyOffset - slotOff;
    if (delta <= 0 || delta % 4 !== 0 || delta >>> 2 >= 1 << 25) {
      throw new NstoError(
        "E_NSTO_BAD_TRAMPOLINE_TARGET",
        `aarch64 trampoline slot ${idx} delta ${delta} invalid for B imm26`
      );
    }
    const expectedInsn = (0x14000000 | (delta >>> 2)) >>> 0;
    if (insn !== expectedInsn) {
      throw new NstoError(
        "E_NSTO_BAD_TRAMPOLINE_TARGET",
        `aarch64 trampoline slot ${idx} insn 0x${insn.toString(16)} != expected 0x${expectedInsn.toString(16)}`
      );
    }
    if (
      rxCode[slotOff + 4] !== 0x00 ||
      rxCode[slotOff + 5] !== 0x00 ||
      rxCode[slotOff + 6] !== 0x20 ||
      rxCode[slotOff + 7] !== 0xd4
    ) {
      throw new NstoError(
        "E_NSTO_BAD_TRAMPOLINE_PAD",
        `aarch64 trampoline slot ${idx} trailing word != BRK #0`
      );
    }
  }
}

// ---------------------------------------------------------------------------
// Public `NSTO` v1 Parser, Verifier & Hot-Swap Subsumption Checker
// ---------------------------------------------------------------------------

export function parseAndVerifyNsto(input: Uint8Array): VerifiedNstoArtifact {
  // Single-read immutable snapshot copy.
  const raw = new Uint8Array(input);
  const totalLen = raw.length;
  if (totalLen < NSTO_HEADER_SIZE) {
    throw new NstoError(
      "E_NSTO_TRUNCATED",
      `NSTO buffer length ${totalLen} < ${NSTO_HEADER_SIZE}-byte header`
    );
  }
  if (totalLen > NSTO_MAX_FILE_BYTES) {
    throw new NstoError(
      "E_NSTO_TOO_LARGE",
      `NSTO buffer length ${totalLen} exceeds max ${NSTO_MAX_FILE_BYTES}`
    );
  }

  for (let i = 0; i < 8; i++) {
    if (raw[i] !== NSTO_MAGIC[i]) {
      throw new NstoError("E_NSTO_BAD_MAGIC", "invalid NSTO v1 magic");
    }
  }

  const view = new DataView(raw.buffer, raw.byteOffset, raw.byteLength);
  const version = view.getUint32(8, true);
  const flags = view.getUint32(12, true);
  const isaWireId = view.getUint32(16, true);
  const entryCount = view.getUint32(20, true);
  const depCount = view.getUint32(24, true);
  const trampolineStride = view.getUint32(28, true);
  const codeOffsetBig = view.getBigUint64(32, true);
  const codeLenBig = view.getBigUint64(40, true);

  if (version !== NSTO_VERSION) {
    throw new NstoError("E_NSTO_BAD_VERSION", `unsupported NSTO version ${version}`);
  }
  if (flags !== 0) {
    throw new NstoError("E_NSTO_BAD_FLAGS", `non-zero NSTO flags 0x${flags.toString(16)}`);
  }
  const isaName = NSTO_ISA_WIRE_ID_TO_NAME[isaWireId];
  if (!isaName) {
    throw new NstoError("E_NSTO_UNSUPPORTED_ISA", `unsupported isa_wire_id ${isaWireId}`);
  }
  if (entryCount < 1 || entryCount > NSTO_MAX_ENTRIES) {
    throw new NstoError(
      "E_NSTO_BAD_ENTRY_COUNT",
      `entry_count ${entryCount} outside 1..=${NSTO_MAX_ENTRIES}`
    );
  }
  if (depCount > NSTO_MAX_DEPS) {
    throw new NstoError(
      "E_NSTO_BAD_DEP_COUNT",
      `dep_count ${depCount} exceeds max ${NSTO_MAX_DEPS}`
    );
  }
  if (trampolineStride !== NSTO_TRAMPOLINE_STRIDE) {
    throw new NstoError(
      "E_NSTO_BAD_TRAMPOLINE_STRIDE",
      `trampoline_stride ${trampolineStride} != ${NSTO_TRAMPOLINE_STRIDE}`
    );
  }

  const depsOffset = NSTO_HEADER_SIZE;
  const entriesOffset = depsOffset + depCount * NSTO_DEP_RECORD_SIZE;
  const tableEnd = entriesOffset + entryCount * NSTO_ENTRY_RECORD_SIZE;
  const expectedCodeOffset = alignUp16(tableEnd);

  if (
    codeOffsetBig > BigInt(tableEnd) &&
    codeOffsetBig <= BigInt(totalLen) &&
    codeOffsetBig % BigInt(NSTO_CODE_ALIGN) === 0n &&
    codeOffsetBig + codeLenBig === BigInt(totalLen)
  ) {
    const co = Number(codeOffsetBig);
    for (let i = tableEnd; i < co; i++) {
      if (raw[i] !== 0) {
        throw new NstoError("E_NSTO_DIRTY_HEADER_GAP", "non-zero byte in header padding gap");
      }
    }
  }
  if (codeOffsetBig !== BigInt(expectedCodeOffset)) {
    throw new NstoError(
      "E_NSTO_BAD_CODE_OFFSET",
      `code_offset ${codeOffsetBig} != expected ${expectedCodeOffset}`
    );
  }
  const codeOffset = expectedCodeOffset;
  if (codeOffset > totalLen) {
    throw new NstoError(
      "E_NSTO_TRUNCATED",
      `code_offset ${codeOffset} exceeds totalLen ${totalLen}`
    );
  }

  const remaining = BigInt(totalLen - codeOffset);
  if (codeLenBig > remaining) {
    throw new NstoError(
      "E_NSTO_TRUNCATED",
      `code_offset + code_len exceeds totalLen ${totalLen}`
    );
  }
  if (codeLenBig < remaining) {
    throw new NstoError(
      "E_NSTO_TRAILING_BYTES",
      `trailing bytes after code image: ${remaining - codeLenBig} extra byte(s)`
    );
  }

  const codeLen = Number(codeLenBig);
  const trampLen = entryCount * NSTO_TRAMPOLINE_STRIDE;
  if (codeLen < trampLen || codeLen > 0x7fffffff) {
    throw new NstoError(
      "E_NSTO_BAD_CODE_BOUNDS",
      `code_len ${codeLen} invalid (trampLen=${trampLen})`
    );
  }
  if (isaWireId === NSTO_ISA_AARCH64_NEON && codeLen % 4 !== 0) {
    throw new NstoError(
      "E_NSTO_A64_UNALIGNED",
      `aarch64 code_len ${codeLen} is not 4-byte aligned`
    );
  }

  for (let i = tableEnd; i < codeOffset; i++) {
    if (raw[i] !== 0) {
      throw new NstoError("E_NSTO_DIRTY_HEADER_GAP", "non-zero byte in header padding gap");
    }
  }

  const deps: NstoDep[] = [];
  for (let d = 0; d < depCount; d++) {
    const off = depsOffset + d * NSTO_DEP_RECORD_SIZE;
    deps.push({
      depArtifactBlake3: raw.slice(off, off + 32),
      depAbiId: raw.slice(off + 32, off + 64),
    });
  }

  const rxCode = raw.slice(codeOffset, codeOffset + codeLen);
  const rxView = new DataView(rxCode.buffer, rxCode.byteOffset, rxCode.byteLength);

  const entries: NstoEntry[] = [];
  const seenContracts = new Set<string>();
  let prevEnd = trampLen;

  for (let idx = 0; idx < entryCount; idx++) {
    const off = entriesOffset + idx * NSTO_ENTRY_RECORD_SIZE;
    const contractId = raw.slice(off, off + 32);
    const contractHex = toHex(contractId);
    if (seenContracts.has(contractHex)) {
      throw new NstoError(
        "E_NSTO_DUPLICATE_CONTRACT_ID",
        `duplicate contract_id at entry ${idx}`
      );
    }
    seenContracts.add(contractHex);

    const slotIndex = view.getUint32(off + 32, true);
    const bodyOffset = view.getUint32(off + 36, true);
    const bodyLen = view.getUint32(off + 40, true);
    const stackBoundBytes = view.getUint32(off + 44, true);
    const capMask = view.getBigUint64(off + 48, true);
    const reserved = view.getBigUint64(off + 56, true);

    if (slotIndex !== idx) {
      throw new NstoError(
        "E_NSTO_BAD_SLOT_INDEX",
        `entry ${idx} has slot_index ${slotIndex} != ${idx}`
      );
    }
    if (bodyLen === 0) {
      throw new NstoError("E_NSTO_EMPTY_BODY", `entry ${idx} has zero body_len`);
    }
    if (reserved !== 0n) {
      throw new NstoError("E_NSTO_BAD_RESERVED", `entry ${idx} has non-zero reserved field`);
    }
    if (bodyOffset < trampLen) {
      throw new NstoError(
        "E_NSTO_BODY_IN_TRAMPOLINES",
        `entry ${idx} body_offset ${bodyOffset} < trampLen ${trampLen}`
      );
    }
    if (bodyOffset < prevEnd) {
      throw new NstoError(
        "E_NSTO_BODY_OVERLAP_OR_UNSORTED",
        `entry ${idx} body_offset ${bodyOffset} < prevEnd ${prevEnd}`
      );
    }
    if (bodyOffset > codeLen || bodyLen > codeLen - bodyOffset) {
      throw new NstoError(
        "E_NSTO_BODY_OOB",
        `entry ${idx} body [${bodyOffset}..${bodyOffset + bodyLen}) exceeds codeLen ${codeLen}`
      );
    }
    if (isaWireId === NSTO_ISA_AARCH64_NEON && (bodyOffset % 4 !== 0 || bodyLen % 4 !== 0)) {
      throw new NstoError(
        "E_NSTO_A64_UNALIGNED",
        `aarch64 entry ${idx} body_offset=${bodyOffset} body_len=${bodyLen} unaligned`
      );
    }

    validateRxGap(isaWireId, rxCode.subarray(prevEnd, bodyOffset), `gap before entry ${idx}`);
    prevEnd = bodyOffset + bodyLen;

    entries.push({
      contractId,
      slotIndex,
      bodyOffset,
      bodyLen,
      stackBoundBytes,
      capMask,
    });
  }

  validateRxGap(isaWireId, rxCode.subarray(prevEnd, codeLen), "tail gap");

  for (let idx = 0; idx < entries.length; idx++) {
    validateTrampoline(isaWireId, idx, entries[idx], rxCode, rxView);
  }

  const codeBlake3 = blake3_256(concatBytes(NSTO_CODE_BLAKE3_DOMAIN, rxCode));
  const artifactBlake3 = blake3_256(raw);

  return {
    version,
    isaWireId,
    isaName,
    codeOffset,
    codeLen,
    deps,
    entries,
    rxCode,
    codeBlake3,
    artifactBlake3,
    codeBlake3Hex: toHex(codeBlake3),
    artifactBlake3Hex: toHex(artifactBlake3),
    entryCount: entries.length,
    depCount: deps.length,
    trustLevel: NSTO_HONEST_TRUST_LEVEL,
    leanProofReplayed: false,
    admitted: false,
    independentKernelVerified: false,
    unverifiedTextBytes: 0,
    wxClean: true,
    honestScopeNotice: NSTO_HONEST_SCOPE_NOTICE,
  };
}

function projectVerifiedNstoFromAbi(
  raw: Uint8Array,
  summary: VerifiedAbiNstoSummary
): VerifiedNstoArtifact {
  const dv = new DataView(raw.buffer, raw.byteOffset, raw.byteLength);
  const deps: NstoDep[] = [];
  for (let idx = 0; idx < summary.depCount; idx++) {
    const off = NSTO_HEADER_SIZE + idx * NSTO_DEP_RECORD_SIZE;
    deps.push({
      depArtifactBlake3: raw.slice(off, off + 32),
      depAbiId: raw.slice(off + 32, off + 64),
    });
  }
  const entriesStart = NSTO_HEADER_SIZE + summary.depCount * NSTO_DEP_RECORD_SIZE;
  const entries: NstoEntry[] = [];
  for (let idx = 0; idx < summary.entryCount; idx++) {
    const off = entriesStart + idx * NSTO_ENTRY_RECORD_SIZE;
    entries.push({
      contractId: raw.slice(off, off + 32),
      slotIndex: dv.getUint32(off + 32, true),
      bodyOffset: dv.getUint32(off + 36, true),
      bodyLen: dv.getUint32(off + 40, true),
      stackBoundBytes: dv.getUint32(off + 44, true),
      capMask: dv.getBigUint64(off + 48, true),
    });
  }
  const rxCode = raw.subarray(summary.codeOffset, summary.codeOffset + summary.codeLen);
  return {
    version: summary.version,
    isaWireId: summary.isaWireId,
    isaName: summary.isaName,
    codeOffset: summary.codeOffset,
    codeLen: summary.codeLen,
    deps,
    entries,
    rxCode,
    codeBlake3: summary.codeBlake3,
    artifactBlake3: summary.artifactBlake3,
    codeBlake3Hex: toHex(summary.codeBlake3),
    artifactBlake3Hex: toHex(summary.artifactBlake3),
    entryCount: entries.length,
    depCount: deps.length,
    trustLevel: NSTO_HONEST_TRUST_LEVEL,
    leanProofReplayed: false,
    admitted: false,
    independentKernelVerified: false,
    unverifiedTextBytes: 0,
    wxClean: true,
    honestScopeNotice: NSTO_HONEST_SCOPE_NOTICE,
  };
}

export function verifyNstoPinned(
  input: Uint8Array,
  opts: NstoPinOptions = {}
): VerifiedNstoArtifact {
  if (process.env.NOBLE_DISABLE_VERIFIED_ABI !== "1") {
    const abiPath = discoverVerifiedAbiLib();
    if (abiPath) {
      const summary = verifyNstoViaVerifiedAbi(input, opts, abiPath);
      return projectVerifiedNstoFromAbi(input, summary);
    }
  }
  const art = parseAndVerifyNsto(input);
  if (opts.expectedIsaWireId !== undefined && opts.expectedIsaWireId !== null) {
    if (art.isaWireId !== opts.expectedIsaWireId) {
      throw new NstoError(
        "E_NSTO_ISA_MISMATCH",
        `artifact isa_wire_id ${art.isaWireId} != expected ${opts.expectedIsaWireId}`
      );
    }
  }
  if (opts.expectedArtifactBlake3 !== undefined && opts.expectedArtifactBlake3 !== null) {
    const expArt = normalizePin32(opts.expectedArtifactBlake3, "expectedArtifactBlake3");
    if (!ctEqual(art.artifactBlake3, expArt)) {
      throw new NstoError(
        "E_NSTO_ARTIFACT_PIN_MISMATCH",
        `artifact_blake3 ${art.artifactBlake3Hex} != pinned ${toHex(expArt)}`
      );
    }
  }
  if (opts.expectedCodeBlake3 !== undefined && opts.expectedCodeBlake3 !== null) {
    const expCode = normalizePin32(opts.expectedCodeBlake3, "expectedCodeBlake3");
    if (!ctEqual(art.codeBlake3, expCode)) {
      throw new NstoError(
        "E_NSTO_CODE_PIN_MISMATCH",
        `code_blake3 ${art.codeBlake3Hex} != pinned ${toHex(expCode)}`
      );
    }
  }
  return art;
}

export function checkNstoHotswapSubsumption(
  oldArt: VerifiedNstoArtifact,
  newArt: VerifiedNstoArtifact
): void {
  if (newArt.isaWireId !== oldArt.isaWireId) {
    throw new NstoError(
      "E_NSTO_HOTSWAP_ISA_MISMATCH",
      `hot-swap isa_wire_id ${newArt.isaWireId} != old ${oldArt.isaWireId}`
    );
  }
  if (newArt.entryCount < oldArt.entryCount) {
    throw new NstoError(
      "E_NSTO_HOTSWAP_ENTRY_SHRINK",
      `hot-swap entry_count ${newArt.entryCount} < old ${oldArt.entryCount}`
    );
  }
  for (let idx = 0; idx < oldArt.entryCount; idx++) {
    const oldE = oldArt.entries[idx];
    const newE = newArt.entries[idx];
    if (!ctEqual(newE.contractId, oldE.contractId)) {
      throw new NstoError(
        "E_NSTO_HOTSWAP_CONTRACT_MISMATCH",
        `hot-swap slot ${idx} contract_id mismatch`
      );
    }
    const escalated = newE.capMask & (oldE.capMask ^ U64_MAX);
    if (escalated !== 0n) {
      throw new NstoError(
        "E_NSTO_HOTSWAP_CAP_ESCALATION",
        `hot-swap slot ${idx} cap_mask 0x${newE.capMask.toString(16)} escalates old 0x${oldE.capMask.toString(16)}`
      );
    }
    if (newE.stackBoundBytes > oldE.stackBoundBytes) {
      throw new NstoError(
        "E_NSTO_HOTSWAP_STACK_WIDENED",
        `hot-swap slot ${idx} stack_bound ${newE.stackBoundBytes} > old ${oldE.stackBoundBytes}`
      );
    }
  }
}

// ---------------------------------------------------------------------------
// Strict W^X Direct `mmap` Execution & `O(artifacts)` `ArtifactBaseTable`
// (ZERO temp `.so` files, ZERO `dlopen` of user artifacts, ZERO `ld.so`!)
// ---------------------------------------------------------------------------

const PROT_READ = 1;
const PROT_WRITE = 2;
const PROT_EXEC = 4;
const MAP_PRIVATE = 0x02;
const MAP_ANONYMOUS = 0x20;

let cachedLibc: ReturnType<typeof dlopen> | null = null;
let cachedClearCacheLib: ReturnType<typeof dlopen> | null = null;
let clearCacheProbed = false;

export function isMmapFailedAddress(raw: bigint): boolean {
  return raw === 0n || raw === U64_MAX;
}

function assertSupportedLivePlatform(): void {
  if (process.platform !== "linux") {
    throw new NstoError(
      "E_NSTO_UNSUPPORTED_PLATFORM",
      `live NSTO mmap requires Linux (MAP_ANONYMOUS=0x20, libc.so.6); current platform is ${process.platform}`
    );
  }
}

function getLibcSyscalls() {
  assertSupportedLivePlatform();
  if (!cachedLibc) {
    // Obtain ONLY libc's mmap/mprotect/munmap wrappers — NEVER dlopen any user artifact.
    cachedLibc = dlopen("libc.so.6", {
      mmap: {
        args: [FFIType.ptr, FFIType.u64, FFIType.i32, FFIType.i32, FFIType.i32, FFIType.i64],
        returns: FFIType.u64,
      },
      mprotect: {
        args: [FFIType.u64, FFIType.u64, FFIType.i32],
        returns: FFIType.i32,
      },
      munmap: {
        args: [FFIType.u64, FFIType.u64],
        returns: FFIType.i32,
      },
    });
  }
  return cachedLibc;
}

function clearIcacheIfNeeded(rawAddr: bigint, mapSize: number): void {
  if (process.arch === "x64" || process.arch === "ia32") {
    return;
  }
  if (!clearCacheProbed) {
    clearCacheProbed = true;
    for (const libName of ["libgcc_s.so.1", "libc.so.6"]) {
      try {
        cachedClearCacheLib = dlopen(libName, {
          __clear_cache: {
            args: [FFIType.u64, FFIType.u64],
            returns: FFIType.void,
          },
        });
        break;
      } catch {
        // Try next candidate.
      }
    }
  }
  if (!cachedClearCacheLib) {
    throw new NstoError(
      "E_NSTO_ICACHE_FLUSH_UNAVAILABLE",
      `non-x86 architecture ${process.arch} requires __clear_cache before mprotect(RX), but symbol was not found`
    );
  }
  cachedClearCacheLib.symbols.__clear_cache(rawAddr, rawAddr + BigInt(mapSize));
}

class MappedNstoImage {
  readonly baseAddr: number;
  readonly rawAddr: bigint;
  readonly mapSize: number;
  private closed = false;

  constructor(artifact: VerifiedNstoArtifact) {
    const rx = artifact.rxCode;
    const mapSize = Math.ceil(rx.length / NSTO_PAGE_SIZE) * NSTO_PAGE_SIZE;
    const libc = getLibcSyscalls();

    // Step 1: Allocate anonymous RW pages (NEVER RWX, ZERO temp files).
    // Use FFIType.u64 / BigInt so MAP_FAILED ((void*)-1 == 0xffffffffffffffffn) is detected accurately.
    const raw = BigInt(
      libc.symbols.mmap(
        0,
        BigInt(mapSize),
        PROT_READ | PROT_WRITE,
        MAP_PRIVATE | MAP_ANONYMOUS,
        -1,
        0n
      ) as bigint | number
    );
    if (isMmapFailedAddress(raw)) {
      throw new NstoError("E_NSTO_MMAP_FAILED", "libc mmap(PROT_READ|PROT_WRITE) failed");
    }
    if (raw % BigInt(NSTO_PAGE_SIZE) !== 0n) {
      libc.symbols.munmap(raw, BigInt(mapSize));
      throw new NstoError(
        "E_NSTO_UNALIGNED_BASE",
        `libc mmap returned non-4KiB-aligned address 0x${raw.toString(16)}`
      );
    }
    if (raw > BigInt(Number.MAX_SAFE_INTEGER)) {
      libc.symbols.munmap(raw, BigInt(mapSize));
      throw new NstoError(
        "E_NSTO_MMAP_FAILED",
        `libc mmap returned address 0x${raw.toString(16)} outside JS safe integer range`
      );
    }

    const mapped = Number(raw);
    const view = new Uint8Array(
      toArrayBuffer(mapped as unknown as ReturnType<typeof ptr>, 0, mapSize)
    );
    view.set(rx, 0);

    // Step 1.5: Flush I-cache on non-x86 architectures (e.g. arm64) before sealing RX.
    try {
      clearIcacheIfNeeded(raw, mapSize);
    } catch (err) {
      libc.symbols.munmap(raw, BigInt(mapSize));
      throw err;
    }

    // Step 2: Seal strictly to RX (`PROT_READ | PROT_EXEC`).
    const rc = libc.symbols.mprotect(raw, BigInt(mapSize), PROT_READ | PROT_EXEC) as number;
    if (rc !== 0) {
      libc.symbols.munmap(raw, BigInt(mapSize));
      throw new NstoError(
        "E_NSTO_MPROTECT_FAILED",
        `mprotect(PROT_READ|PROT_EXEC) failed (rc=${rc})`
      );
    }

    this.baseAddr = mapped;
    this.rawAddr = raw;
    this.mapSize = mapSize;
  }

  close(): void {
    if (!this.closed) {
      const libc = getLibcSyscalls();
      libc.symbols.munmap(this.rawAddr, BigInt(this.mapSize));
      this.closed = true;
    }
  }
}

interface BaseTableSlot {
  artifact: VerifiedNstoArtifact;
  baseAddr: number;
  generation: bigint;
  mapped: MappedNstoImage | null;
}

export class ArtifactBaseTable {
  private readonly liveMmap: boolean;
  private readonly slots: BaseTableSlot[] = [];
  private readonly retiredSlabs: MappedNstoImage[] = [];
  private closed = false;
  mmapAllocCount = 0;
  hotswapCount = 0;

  constructor(options: { liveMmap?: boolean } = {}) {
    this.liveMmap = options.liveMmap ?? true;
  }

  get artifactCount(): number {
    return this.slots.length;
  }

  get retiredSlabCount(): number {
    return this.retiredSlabs.length;
  }

  retireOldSlabs(): number {
    this.assertOpen();
    const count = this.retiredSlabs.length;
    for (const slab of this.retiredSlabs) {
      slab.close();
    }
    this.retiredSlabs.length = 0;
    return count;
  }

  private assertOpen(): void {
    if (this.closed) {
      throw new NstoError("E_NSTO_CLOSED", "ArtifactBaseTable has been closed");
    }
  }

  private checkDisjoint(baseAddr: number, codeLen: number): void {
    if (!Number.isSafeInteger(baseAddr) || baseAddr <= 0) {
      throw new NstoError("E_NSTO_INVALID_BASE_ADDR", `invalid baseAddr ${baseAddr}`);
    }
    if (baseAddr % NSTO_PAGE_SIZE !== 0) {
      throw new NstoError(
        "E_NSTO_UNALIGNED_BASE",
        `baseAddr 0x${baseAddr.toString(16)} is not ${NSTO_PAGE_SIZE}-byte page aligned`
      );
    }
    if (codeLen <= 0) {
      throw new NstoError("E_NSTO_INVALID_BASE_ADDR", `invalid codeLen ${codeLen}`);
    }
    const newStart = BigInt(baseAddr);
    const newEnd = newStart + BigInt(codeLen);
    if (newEnd > U64_MAX) {
      throw new NstoError("E_NSTO_INVALID_BASE_ADDR", "base range overflows u64");
    }
    for (let i = 0; i < this.slots.length; i++) {
      const sStart = BigInt(this.slots[i].baseAddr);
      const sEnd = sStart + BigInt(this.slots[i].artifact.codeLen);
      if (newStart < sEnd && sStart < newEnd) {
        throw new NstoError(
          "E_NSTO_OVERLAPPING_BASE_RANGE",
          `base range overlaps existing slot ${i}`
        );
      }
    }
  }

  registerArtifact(
    nstoBytes: Uint8Array,
    opts: NstoPinOptions & { syntheticBaseAddr?: number } = {}
  ): number {
    this.assertOpen();
    if (this.slots.length >= NSTO_MAX_BASE_SLOTS) {
      throw new NstoError(
        "E_NSTO_TABLE_FULL",
        `ArtifactBaseTable full (max ${NSTO_MAX_BASE_SLOTS} artifacts)`
      );
    }

    // Fail-closed verification BEFORE any executable mmap!
    const art = verifyNstoPinned(nstoBytes, opts);
    if (this.liveMmap) {
      const mapped = new MappedNstoImage(art);
      this.mmapAllocCount += 1;
      try {
        this.checkDisjoint(mapped.baseAddr, art.codeLen);
      } catch (err) {
        mapped.close();
        throw err;
      }
      this.slots.push({ artifact: art, baseAddr: mapped.baseAddr, generation: 1n, mapped });
    } else {
      const baseAddr = opts.syntheticBaseAddr ?? 0x10000000 + this.slots.length * 0x01000000;
      this.checkDisjoint(baseAddr, art.codeLen);
      this.slots.push({ artifact: art, baseAddr, generation: 1n, mapped: null });
    }
    return this.slots.length - 1;
  }

  getArtifact(depIdx: number): VerifiedNstoArtifact {
    this.assertOpen();
    if (depIdx < 0 || depIdx >= this.slots.length) {
      throw new NstoError("E_NSTO_BAD_DEP_INDEX", `depIdx ${depIdx} out of bounds`);
    }
    return this.slots[depIdx].artifact;
  }

  getBaseAddr(depIdx: number): number {
    this.assertOpen();
    if (depIdx < 0 || depIdx >= this.slots.length) {
      throw new NstoError("E_NSTO_BAD_DEP_INDEX", `depIdx ${depIdx} out of bounds`);
    }
    return this.slots[depIdx].baseAddr;
  }

  getGeneration(depIdx: number): bigint {
    this.assertOpen();
    if (depIdx < 0 || depIdx >= this.slots.length) {
      throw new NstoError("E_NSTO_BAD_DEP_INDEX", `depIdx ${depIdx} out of bounds`);
    }
    return this.slots[depIdx].generation;
  }

  resolveSlotOffset(depIdx: number, slotIdx: number): number {
    const art = this.getArtifact(depIdx);
    if (!Number.isInteger(slotIdx) || slotIdx < 0 || slotIdx >= art.entryCount) {
      throw new NstoError(
        "E_NSTO_BAD_SLOT_LOOKUP",
        `slotIdx ${slotIdx} >= entryCount ${art.entryCount} for dep ${depIdx}`
      );
    }
    return slotIdx * NSTO_TRAMPOLINE_STRIDE;
  }

  resolveSlotAddress(depIdx: number, slotIdx: number): number {
    const off = this.resolveSlotOffset(depIdx, slotIdx);
    return this.slots[depIdx].baseAddr + off;
  }

  getCFunction<Args extends FFIType[], Ret extends FFIType>(
    depIdx: number,
    slotIdx: number,
    spec: { args: Args; returns: Ret }
  ) {
    this.assertOpen();
    if (!this.liveMmap) {
      throw new NstoError("E_NSTO_NOT_LIVE_MAPPED", "ArtifactBaseTable created with liveMmap=false");
    }
    const addr = this.resolveSlotAddress(depIdx, slotIdx);
    return new CFunction({
      ptr: addr as unknown as ReturnType<typeof ptr>,
      args: spec.args,
      returns: spec.returns,
    });
  }

  hotSwapArtifact(
    depIdx: number,
    newNstoBytes: Uint8Array,
    opts: NstoPinOptions & { syntheticBaseAddr?: number } = {}
  ): VerifiedNstoArtifact {
    this.assertOpen();
    if (depIdx < 0 || depIdx >= this.slots.length) {
      throw new NstoError("E_NSTO_BAD_DEP_INDEX", `depIdx ${depIdx} out of bounds`);
    }
    const oldSlot = this.slots[depIdx];

    // 1. Verify structure & pins BEFORE any mmap!
    const newArt = verifyNstoPinned(newNstoBytes, opts);
    // 2. Enforce monotone hot-swap subsumption `c_new <= c_old` BEFORE any mmap!
    checkNstoHotswapSubsumption(oldSlot.artifact, newArt);

    if (oldSlot.generation === U64_MAX) {
      throw new NstoError("E_NSTO_GENERATION_OVERFLOW", "slot generation overflows u64");
    }
    const nextGen = oldSlot.generation + 1n;

    // 3. Map new RX image and enforce 4 KiB alignment + pairwise disjointness against ALL
    //    active slots INCLUDING the retiring slot before swapping the base pointer.
    if (this.liveMmap) {
      const newMapped = new MappedNstoImage(newArt);
      this.mmapAllocCount += 1;
      try {
        this.checkDisjoint(newMapped.baseAddr, newArt.codeLen);
      } catch (err) {
        newMapped.close();
        throw err;
      }
      const oldMapped = oldSlot.mapped;
      this.slots[depIdx] = {
        artifact: newArt,
        baseAddr: newMapped.baseAddr,
        generation: nextGen,
        mapped: newMapped,
      };
      if (oldMapped) {
        // Retain retired slab until explicit `retireOldSlabs()` / `close()` so live
        // `CFunction` handles cannot UAF/SIGSEGV mid-flight.
        this.retiredSlabs.push(oldMapped);
      }
    } else {
      const newBase = opts.syntheticBaseAddr ?? oldSlot.baseAddr + 0x00100000;
      this.checkDisjoint(newBase, newArt.codeLen);
      this.slots[depIdx] = {
        artifact: newArt,
        baseAddr: newBase,
        generation: nextGen,
        mapped: null,
      };
    }

    this.hotswapCount += 1;
    return newArt;
  }

  tableBlake3(): Uint8Array {
    this.assertOpen();
    if (process.env.NOBLE_DISABLE_VERIFIED_ABI !== "1") {
      const abiPath = discoverVerifiedAbiLib();
      if (abiPath) {
        return computeBaseTableBlake3ViaVerifiedAbi(this, abiPath);
      }
    }
    const total = NSTO_TABLE_BLAKE3_DOMAIN.length + 4 + this.slots.length * 100;
    const buf = new Uint8Array(total);
    const dv = new DataView(buf.buffer);
    buf.set(NSTO_TABLE_BLAKE3_DOMAIN, 0);
    let off = NSTO_TABLE_BLAKE3_DOMAIN.length;
    dv.setUint32(off, this.slots.length, true);
    off += 4;
    for (let depIdx = 0; depIdx < this.slots.length; depIdx++) {
      const slot = this.slots[depIdx];
      dv.setUint32(off, depIdx, true);
      off += 4;
      dv.setBigUint64(off, BigInt(slot.baseAddr), true);
      off += 8;
      dv.setBigUint64(off, BigInt(slot.artifact.codeLen), true);
      off += 8;
      dv.setUint32(off, slot.artifact.entryCount, true);
      off += 4;
      dv.setUint32(off, slot.artifact.isaWireId, true);
      off += 4;
      dv.setBigUint64(off, slot.generation, true);
      off += 8;
      buf.set(slot.artifact.artifactBlake3, off);
      off += 32;
      buf.set(slot.artifact.codeBlake3, off);
      off += 32;
    }
    return blake3_256(buf);
  }

  close(): void {
    if (!this.closed) {
      for (const slot of this.slots) {
        if (slot.mapped) {
          slot.mapped.close();
          slot.mapped = null;
        }
      }
      for (const slab of this.retiredSlabs) {
        slab.close();
      }
      this.retiredSlabs.length = 0;
      this.slots.length = 0;
      this.closed = true;
    }
  }

  /** Export verified slot descriptors for `computeBaseTableBlake3ViaVerifiedAbi`. */
  slotDescriptors(): readonly {
    depIdx: number;
    entryCount: number;
    isaWireId: number;
    baseAddr: bigint;
    codeLen: bigint;
    generation: bigint;
    artifactBlake3: Uint8Array;
    codeBlake3: Uint8Array;
  }[] {
    this.assertOpen();
    return this.slots.map((slot, depIdx) => ({
      depIdx,
      entryCount: slot.artifact.entryCount,
      isaWireId: slot.artifact.isaWireId,
      baseAddr: BigInt(slot.baseAddr),
      codeLen: BigInt(slot.artifact.codeLen),
      generation: slot.generation,
      artifactBlake3: slot.artifact.artifactBlake3,
      codeBlake3: slot.artifact.codeBlake3,
    }));
  }
}

// ---------------------------------------------------------------------------
// Single Verus-Verified C-ABI Bridge Delegation (`libnoble_verify_abi.so`)
// ---------------------------------------------------------------------------

export interface VerifiedAbiNstoSummary {
  readonly version: number;
  readonly isaWireId: number;
  readonly isaName: string;
  readonly entryCount: number;
  readonly depCount: number;
  readonly trampolineStride: number;
  readonly codeOffset: number;
  readonly codeLen: number;
  readonly trampolineEnd: number;
  readonly artifactBlake3: Uint8Array;
  readonly codeBlake3: Uint8Array;
  readonly trustLevel: typeof NSTO_HONEST_TRUST_LEVEL;
  readonly leanProofReplayed: false;
}

const NOBLE_NSTO_VERIFY_OUT_SIZE = 112;
const NOBLE_BASE_TABLE_SLOT_DESC_SIZE = 104;

function decodeNstoAbiOut(outBuf: Uint8Array): VerifiedAbiNstoSummary {
  const dv = new DataView(outBuf.buffer, outBuf.byteOffset, outBuf.byteLength);
  const isaWireId = dv.getUint32(4, true);
  return {
    version: dv.getUint32(0, true),
    isaWireId,
    isaName: NSTO_ISA_WIRE_ID_TO_NAME[isaWireId] ?? "unknown",
    entryCount: dv.getUint32(8, true),
    depCount: dv.getUint32(12, true),
    trampolineStride: dv.getUint32(16, true),
    codeOffset: Number(dv.getBigUint64(24, true)),
    codeLen: Number(dv.getBigUint64(32, true)),
    trampolineEnd: Number(dv.getBigUint64(40, true)),
    artifactBlake3: outBuf.slice(48, 80),
    codeBlake3: outBuf.slice(80, 112),
    trustLevel: NSTO_HONEST_TRUST_LEVEL,
    leanProofReplayed: false,
  };
}

export function verifyNstoViaVerifiedAbi(
  input: Uint8Array,
  opts: NstoPinOptions = {},
  libPath?: string
): VerifiedAbiNstoSummary {
  const lib = getVerifiedAbiLib(libPath);
  const rawBuf = input.length > 0 ? input : new Uint8Array(1);
  const artPin =
    opts.expectedArtifactBlake3 != null
      ? normalizePin32(opts.expectedArtifactBlake3, "expectedArtifactBlake3")
      : null;
  const codePin =
    opts.expectedCodeBlake3 != null
      ? normalizePin32(opts.expectedCodeBlake3, "expectedCodeBlake3")
      : null;
  const outBuf = new Uint8Array(NOBLE_NSTO_VERIFY_OUT_SIZE);
  const rc = lib.symbols.noble_verify_nsto_v1_abi(
    ptr(rawBuf),
    BigInt(input.length),
    artPin ? ptr(artPin) : null,
    codePin ? ptr(codePin) : null,
    opts.expectedIsaWireId ?? 0,
    ptr(outBuf)
  ) as number;
  if (rc !== 0) {
    throw new NstoError(
      abiStatusCodeString(lib, rc),
      `libnoble_verify_abi rejected NSTO (status=${rc})`
    );
  }
  return decodeNstoAbiOut(outBuf);
}

export function verifyHotswapSubsumptionViaVerifiedAbi(
  oldNstoBytes: Uint8Array,
  newNstoBytes: Uint8Array,
  libPath?: string
): VerifiedAbiNstoSummary {
  const lib = getVerifiedAbiLib(libPath);
  const oldBuf = oldNstoBytes.length > 0 ? oldNstoBytes : new Uint8Array(1);
  const newBuf = newNstoBytes.length > 0 ? newNstoBytes : new Uint8Array(1);
  const outBuf = new Uint8Array(NOBLE_NSTO_VERIFY_OUT_SIZE);
  const rc = lib.symbols.noble_verify_hotswap_subsumption_abi(
    ptr(oldBuf),
    BigInt(oldNstoBytes.length),
    ptr(newBuf),
    BigInt(newNstoBytes.length),
    ptr(outBuf)
  ) as number;
  if (rc !== 0) {
    throw new NstoError(
      abiStatusCodeString(lib, rc),
      `libnoble_verify_abi rejected hotswap (status=${rc})`
    );
  }
  return decodeNstoAbiOut(outBuf);
}

export function computeBaseTableBlake3ViaVerifiedAbi(
  table: ArtifactBaseTable,
  libPath?: string
): Uint8Array {
  const lib = getVerifiedAbiLib(libPath);
  const descs = table.slotDescriptors();
  const buf = new Uint8Array(Math.max(1, descs.length * NOBLE_BASE_TABLE_SLOT_DESC_SIZE));
  const dv = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
  for (let i = 0; i < descs.length; i++) {
    const base = i * NOBLE_BASE_TABLE_SLOT_DESC_SIZE;
    const d = descs[i];
    dv.setUint32(base, d.depIdx, true);
    dv.setUint32(base + 4, d.entryCount, true);
    dv.setUint32(base + 8, d.isaWireId, true);
    dv.setUint32(base + 12, 0, true);
    dv.setBigUint64(base + 16, d.baseAddr, true);
    dv.setBigUint64(base + 24, d.codeLen, true);
    dv.setBigUint64(base + 32, d.generation, true);
    buf.set(d.artifactBlake3, base + 40);
    buf.set(d.codeBlake3, base + 72);
  }
  const digestOut = new Uint8Array(32);
  const rc = lib.symbols.noble_compute_base_table_blake3_abi(
    descs.length > 0 ? ptr(buf) : null,
    BigInt(descs.length),
    ptr(digestOut)
  ) as number;
  if (rc !== 0) {
    throw new NstoError(
      abiStatusCodeString(lib, rc),
      `libnoble_verify_abi rejected base table digest (status=${rc})`
    );
  }
  return digestOut;
}
