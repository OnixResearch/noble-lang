#!/usr/bin/env bun
/**
 * build-so.mjs — Deterministic builder for proof-carrying libnoble_crypto.so.
 *
 * Extracts verbatim verified x86-64 machine-code bytes from Noble's Lean 4.35
 * proofs in `verification/gpu-lower/proofs/` and emits a minimal, freestanding,
 * zero-DT_NEEDED, zero-PT_INTERP, zero-W+X, PT_DYNAMIC-mapped-byte-equal ELF64
 * shared library (`libnoble_crypto.so`) plus `noble-crypto-manifest.json`.
 *
 * Usage:
 *   bun tools/noble-crypto-so/build-so.mjs --out-dir <DIR>
 */

import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "..", "..");

// ---------------------------------------------------------------------------
// Pure-JS RFC-exact BLAKE3 (32-byte digest, zero external dependencies)
// ---------------------------------------------------------------------------
const IV = new Uint32Array([
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
]);
const MSG_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const CHUNK_START = 1;
const CHUNK_END = 2;
const PARENT = 4;
const ROOT = 8;

function rotr32(x, n) {
  return ((x >>> n) | (x << (32 - n))) >>> 0;
}

function g(s, a, b, c, d, mx, my) {
  s[a] = (s[a] + s[b] + mx) >>> 0;
  s[d] = rotr32(s[d] ^ s[a], 16);
  s[c] = (s[c] + s[d]) >>> 0;
  s[b] = rotr32(s[b] ^ s[c], 12);
  s[a] = (s[a] + s[b] + my) >>> 0;
  s[d] = rotr32(s[d] ^ s[a], 8);
  s[c] = (s[c] + s[d]) >>> 0;
  s[b] = rotr32(s[b] ^ s[c], 7);
}

function round(s, m) {
  g(s, 0, 4, 8, 12, m[0], m[1]);
  g(s, 1, 5, 9, 13, m[2], m[3]);
  g(s, 2, 6, 10, 14, m[4], m[5]);
  g(s, 3, 7, 11, 15, m[6], m[7]);
  g(s, 0, 5, 10, 15, m[8], m[9]);
  g(s, 1, 6, 11, 12, m[10], m[11]);
  g(s, 2, 7, 8, 13, m[12], m[13]);
  g(s, 3, 4, 9, 14, m[14], m[15]);
}

function compress(cv, blockWords, counter, blockLen, flags) {
  const s = new Uint32Array([
    cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
    IV[0], IV[1], IV[2], IV[3],
    counter >>> 0, Math.floor(counter / 0x100000000) >>> 0,
    blockLen >>> 0, flags >>> 0,
  ]);
  let m = new Uint32Array(blockWords);
  for (let r = 0; r < 7; r++) {
    round(s, m);
    if (r < 6) {
      const next = new Uint32Array(16);
      for (let i = 0; i < 16; i++) next[i] = m[MSG_PERM[i]];
      m = next;
    }
  }
  for (let i = 0; i < 8; i++) {
    s[i] = (s[i] ^ s[i + 8]) >>> 0;
    s[i + 8] = (s[i + 8] ^ cv[i]) >>> 0;
  }
  return s;
}

function wordsFromLe(bytes) {
  const out = new Uint32Array(16);
  const dv = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  for (let i = 0; i < 16; i++) {
    out[i] = dv.getUint32(i * 4, true);
  }
  return out;
}

export function blake3Bytes(input) {
  const data = input instanceof Uint8Array ? input : new Uint8Array(input);
  const cvStack = [];
  let chunkCounter = 0;
  let offset = 0;

  function compressChunk(chunkBytes, counter, isRoot) {
    let cv = new Uint32Array(IV);
    let pos = 0;
    let blockIdx = 0;
    const totalBlocks = Math.max(1, Math.ceil(chunkBytes.length / 64));
    while (blockIdx < totalBlocks) {
      const end = Math.min(pos + 64, chunkBytes.length);
      const block = new Uint8Array(64);
      block.set(chunkBytes.subarray(pos, end));
      const blockLen = end - pos;
      let flags = 0;
      if (blockIdx === 0) flags |= CHUNK_START;
      if (blockIdx === totalBlocks - 1) flags |= CHUNK_END;
      if (isRoot && blockIdx === totalBlocks - 1) flags |= ROOT;
      const out = compress(cv, wordsFromLe(block), counter, blockLen, flags);
      cv = out.subarray(0, 8);
      pos = end;
      blockIdx++;
    }
    return cv;
  }

  function parentCv(left, right, isRoot) {
    const blockWords = new Uint32Array(16);
    blockWords.set(left, 0);
    blockWords.set(right, 8);
    const flags = PARENT | (isRoot ? ROOT : 0);
    return compress(IV, blockWords, 0, 64, flags).subarray(0, 8);
  }

  if (data.length <= 1024) {
    const cv = compressChunk(data, 0, true);
    const out = new Uint8Array(32);
    const dv = new DataView(out.buffer);
    for (let i = 0; i < 8; i++) dv.setUint32(i * 4, cv[i], true);
    return out;
  }

  while (offset < data.length) {
    const end = Math.min(offset + 1024, data.length);
    const cv = compressChunk(data.subarray(offset, end), chunkCounter, false);
    chunkCounter++;
    offset = end;
    let totalChunks = chunkCounter;
    let cur = cv;
    while ((totalChunks & 1) === 0 && offset < data.length) {
      const left = cvStack.pop();
      cur = parentCv(left, cur, false);
      totalChunks >>>= 1;
    }
    cvStack.push(cur);
  }

  let right = cvStack.pop();
  while (cvStack.length > 0) {
    const left = cvStack.pop();
    right = parentCv(left, right, cvStack.length === 0);
  }
  const out = new Uint8Array(32);
  const dv = new DataView(out.buffer);
  for (let i = 0; i < 8; i++) dv.setUint32(i * 4, right[i], true);
  return out;
}

export function blake3Hex(input) {
  return Buffer.from(blake3Bytes(input)).toString("hex");
}

function blake3Domain(domain, parts) {
  const enc = new TextEncoder();
  const chunks = [enc.encode(domain), new Uint8Array([0])];
  for (const p of parts) {
    const b = typeof p === "string" ? enc.encode(p) : p;
    const lenBuf = new Uint8Array(8);
    new DataView(lenBuf.buffer).setBigUint64(0, BigInt(b.length), true);
    chunks.push(lenBuf, b, new Uint8Array([0]));
  }
  const total = chunks.reduce((acc, c) => acc + c.length, 0);
  const buf = new Uint8Array(total);
  let off = 0;
  for (const c of chunks) {
    buf.set(c, off);
    off += c.length;
  }
  return blake3Hex(buf);
}

// ---------------------------------------------------------------------------
// Lean 4.35 Verified Kernel Byte Extraction
// ---------------------------------------------------------------------------
export const KERNEL_SPECS = [
  {
    symbol: "noble_rfc8439_ct_verify",
    nssaPath: "kernels/crypto/rfc8439_ct_verify.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleChaCha20Poly1305E2E.lean",
    defName: "aeadCtVerifyChunks",
    stackBoundBytes: 256,
  },
  {
    symbol: "noble_chacha20_block",
    nssaPath: "kernels/crypto/chacha20_block.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleRfc8439LoopByteProof.lean",
    defName: "chacha20BlockChunks",
    stackBoundBytes: 1024,
  },
  {
    symbol: "noble_poly1305_mac",
    nssaPath: "kernels/crypto/poly1305_mac.nssa",
    leanPath: "verification/gpu-lower/proofs/NoblePoly1305FullByteProof.lean",
    defName: "poly1305Chunks",
    stackBoundBytes: 2048,
  },
  {
    symbol: "noble_mlkem1024_ntt",
    nssaPath: "kernels/crypto/mlkem1024_ntt.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleMlKem1024FullByteProof.lean",
    defName: "mlkem1024NttChunks",
    stackBoundBytes: 4096,
  },
  {
    symbol: "noble_mldsa87_ntt",
    nssaPath: "kernels/crypto/ml_dsa87_ntt.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleMlDsa87FullByteProof.lean",
    defName: "mlDsa87NttChunks",
    stackBoundBytes: 4096,
  },
  {
    symbol: "noble_keccak_f1600",
    nssaPath: "kernels/crypto/keccak_f1600.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleKeccakF1600FullByteProof.lean",
    defName: "keccakF1600Chunks",
    stackBoundBytes: 3072,
  },
];

export function extractLeanChunks(leanAbsPath, defName) {
  const src = fs.readFileSync(leanAbsPath, "utf8");
  const marker = `def ${defName} : List (List UInt8) :=`;
  const start = src.indexOf(marker);
  if (start === -1) {
    throw new Error(`Could not find '${marker}' in ${leanAbsPath}`);
  }
  const rest = src.slice(start + marker.length).trimStart();
  const openCh = rest[0];
  const closeCh = openCh === "(" ? ")" : openCh === "[" ? "]" : null;
  if (!closeCh) {
    throw new Error(`Malformed list for '${defName}' in ${leanAbsPath}`);
  }
  let depth = 0;
  let endIdx = -1;
  for (let i = 0; i < rest.length; i++) {
    const ch = rest[i];
    if (ch === openCh) depth++;
    else if (ch === closeCh) {
      depth--;
      if (depth === 0) {
        endIdx = i;
        break;
      }
    }
  }
  if (endIdx === -1) {
    throw new Error(`Unclosed list for '${defName}' in ${leanAbsPath}`);
  }
  const body = rest.slice(0, endIdx + 1);
  const matches = body.match(/0x[0-9a-fA-F]{1,2}/g);
  if (!matches || matches.length === 0) {
    throw new Error(`Zero hex bytes extracted for '${defName}'`);
  }
  const bytes = new Uint8Array(matches.length);
  for (let i = 0; i < matches.length; i++) {
    bytes[i] = Number.parseInt(matches[i], 16);
  }
  return bytes;
}

// ---------------------------------------------------------------------------
// Minimal, Freestanding, W^X-Clean ELF64 ET_DYN Shared Library Emitter
// ---------------------------------------------------------------------------
function elfHash(name) {
  let h = 0;
  for (let i = 0; i < name.length; i++) {
    h = ((h << 4) + name.charCodeAt(i)) >>> 0;
    const gBits = h & 0xf0000000;
    if (gBits !== 0) h = (h ^ (gBits >>> 24)) >>> 0;
    h = (h & ~gBits) >>> 0;
  }
  return h >>> 0;
}

function alignUp(val, align) {
  return (val + (align - 1)) & ~(align - 1);
}

export function buildElf64SharedObject(kernels) {
  const PAGE_SIZE = 0x1000;
  const EHDR_SIZE = 64;
  const PHENT_SIZE = 56;
  const PHNUM = 4; // PT_LOAD(R), PT_LOAD(RX), PT_DYNAMIC, PT_GNU_STACK(RW)

  // Concatenate kernel machine bytes with 16-byte 0xCC (int3) alignment padding
  // between symbols, and zero trailing padding after the last kernel.
  const symbolLayout = [];
  let textCursor = 0;
  for (let i = 0; i < kernels.length; i++) {
    if (i > 0) {
      textCursor = alignUp(textCursor, 16);
    }
    symbolLayout.push({
      ...kernels[i],
      textOffset: textCursor,
      vaddr: PAGE_SIZE + textCursor,
    });
    textCursor += kernels[i].bytes.length;
  }
  const textBytes = new Uint8Array(textCursor);
  textBytes.fill(0xcc);
  for (const sym of symbolLayout) {
    textBytes.set(sym.bytes, sym.textOffset);
  }

  // Build .dynstr (NUL + each symbol name + NUL)
  const strParts = [new Uint8Array([0])];
  const strOffsets = [];
  let strCursor = 1;
  for (const sym of symbolLayout) {
    strOffsets.push(strCursor);
    const enc = new TextEncoder().encode(sym.symbol + "\0");
    strParts.push(enc);
    strCursor += enc.length;
  }
  const dynstr = new Uint8Array(strCursor);
  let sPos = 0;
  for (const p of strParts) {
    dynstr.set(p, sPos);
    sPos += p.length;
  }

  // Build .dynsym (1 + N entries, 24 bytes each)
  const nsyms = 1 + symbolLayout.length;
  const dynsym = new Uint8Array(nsyms * 24);
  const symDv = new DataView(dynsym.buffer);
  for (let i = 0; i < symbolLayout.length; i++) {
    const base = (i + 1) * 24;
    const sym = symbolLayout[i];
    symDv.setUint32(base + 0, strOffsets[i], true);      // st_name
    symDv.setUint8(base + 4, (1 << 4) | 2);              // STB_GLOBAL | STT_FUNC
    symDv.setUint8(base + 5, 0);                         // STV_DEFAULT
    symDv.setUint16(base + 6, 1, true);                  // st_shndx (non-zero defined)
    symDv.setBigUint64(base + 8, BigInt(sym.vaddr), true);
    symDv.setBigUint64(base + 16, BigInt(sym.bytes.length), true);
  }

  // Build SysV .hash (nbucket = 17, nchain = nsyms)
  const nbucket = 17;
  const nchain = nsyms;
  const hashBuf = new Uint8Array((2 + nbucket + nchain) * 4);
  const hashDv = new DataView(hashBuf.buffer);
  hashDv.setUint32(0, nbucket, true);
  hashDv.setUint32(4, nchain, true);
  const buckets = new Uint32Array(nbucket);
  const chains = new Uint32Array(nchain);
  for (let i = 0; i < symbolLayout.length; i++) {
    const symIdx = i + 1;
    const b = elfHash(symbolLayout[i].symbol) % nbucket;
    chains[symIdx] = buckets[b];
    buckets[b] = symIdx;
  }
  for (let i = 0; i < nbucket; i++) hashDv.setUint32((2 + i) * 4, buckets[i], true);
  for (let i = 0; i < nchain; i++) hashDv.setUint32((2 + nbucket + i) * 4, chains[i], true);

  // Lay out RO segment (PT_LOAD[0] at offset 0, vaddr 0)
  const phdrOff = EHDR_SIZE;
  const hashOff = alignUp(phdrOff + PHNUM * PHENT_SIZE, 8);
  const dynsymOff = alignUp(hashOff + hashBuf.length, 8);
  const dynstrOff = alignUp(dynsymOff + dynsym.length, 8);
  const dynamicOff = alignUp(dynstrOff + dynstr.length, 8);

  // .dynamic: DT_HASH, DT_STRTAB, DT_SYMTAB, DT_STRSZ, DT_SYMENT, DT_NULL (6 * 16 = 96 B)
  const dynEntries = [
    [4n, BigInt(hashOff)],           // DT_HASH
    [5n, BigInt(dynstrOff)],         // DT_STRTAB
    [6n, BigInt(dynsymOff)],         // DT_SYMTAB
    [10n, BigInt(dynstr.length)],    // DT_STRSZ
    [11n, 24n],                      // DT_SYMENT
    [0n, 0n],                        // DT_NULL
  ];
  const dynamicSize = dynEntries.length * 16;
  const roSize = dynamicOff + dynamicSize;
  if (roSize > PAGE_SIZE) {
    throw new Error(`RO metadata (${roSize} B) exceeded 4096 B page`);
  }

  const totalSize = PAGE_SIZE + textBytes.length;
  const elf = new Uint8Array(totalSize);
  const dv = new DataView(elf.buffer);

  // ELF64 Header
  elf.set([0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0], 0); // ELF64, LSB, EV_CURRENT, SYSV
  dv.setUint16(16, 3, true);          // e_type = ET_DYN
  dv.setUint16(18, 62, true);         // e_machine = EM_X86_64
  dv.setUint32(20, 1, true);          // e_version = EV_CURRENT
  dv.setBigUint64(24, 0n, true);      // e_entry = 0
  dv.setBigUint64(32, BigInt(phdrOff), true);
  dv.setBigUint64(40, 0n, true);      // e_shoff = 0
  dv.setUint32(48, 0, true);          // e_flags
  dv.setUint16(52, EHDR_SIZE, true);  // e_ehsize
  dv.setUint16(54, PHENT_SIZE, true); // e_phentsize
  dv.setUint16(56, PHNUM, true);      // e_phnum
  dv.setUint16(58, 0, true);          // e_shentsize
  dv.setUint16(60, 0, true);          // e_shnum
  dv.setUint16(62, 0, true);          // e_shstrndx

  function writePhdr(idx, pType, pFlags, pOff, pVaddr, pFilesz, pMemsz, pAlign) {
    const base = phdrOff + idx * PHENT_SIZE;
    dv.setUint32(base + 0, pType, true);
    dv.setUint32(base + 4, pFlags, true);
    dv.setBigUint64(base + 8, BigInt(pOff), true);
    dv.setBigUint64(base + 16, BigInt(pVaddr), true);
    dv.setBigUint64(base + 24, BigInt(pVaddr), true);
    dv.setBigUint64(base + 32, BigInt(pFilesz), true);
    dv.setBigUint64(base + 40, BigInt(pMemsz), true);
    dv.setBigUint64(base + 48, BigInt(pAlign), true);
  }

  // PT_LOAD[0]: PF_R (0x4)
  writePhdr(0, 1, 0x4, 0, 0, roSize, roSize, PAGE_SIZE);
  // PT_LOAD[1]: PF_R | PF_X (0x5) — W^X clean, 0 unverified exec bytes
  writePhdr(1, 1, 0x5, PAGE_SIZE, PAGE_SIZE, textBytes.length, textBytes.length, PAGE_SIZE);
  // PT_DYNAMIC: PF_R (0x4) — exact mapped-byte equality with PT_LOAD[0]
  writePhdr(2, 2, 0x4, dynamicOff, dynamicOff, dynamicSize, dynamicSize, 8);
  // PT_GNU_STACK: PF_R | PF_W (0x6) — non-executable stack
  writePhdr(3, 0x6474e551, 0x6, 0, 0, 0, 0, 16);

  // Copy RO tables
  elf.set(hashBuf, hashOff);
  elf.set(dynsym, dynsymOff);
  elf.set(dynstr, dynstrOff);
  for (let i = 0; i < dynEntries.length; i++) {
    const base = dynamicOff + i * 16;
    dv.setBigInt64(base, dynEntries[i][0], true);
    dv.setBigUint64(base + 8, dynEntries[i][1], true);
  }

  // Copy verified executable bytes
  elf.set(textBytes, PAGE_SIZE);

  return { elf, textBytes, symbolLayout };
}

export function buildLibNobleCrypto(outDir) {
  fs.mkdirSync(outDir, { recursive: true });
  const kernels = KERNEL_SPECS.map((spec) => {
    const leanAbs = path.join(REPO_ROOT, spec.leanPath);
    const nssaAbs = path.join(REPO_ROOT, spec.nssaPath);
    const bytes = extractLeanChunks(leanAbs, spec.defName);
    const nssaBytes = fs.readFileSync(nssaAbs);
    return {
      ...spec,
      bytes,
      artifact_blake3: blake3Hex(bytes),
      nssa_blake3: blake3Hex(nssaBytes),
    };
  });

  const { elf, textBytes, symbolLayout } = buildElf64SharedObject(kernels);
  const soBlake3 = blake3Hex(elf);
  const textBlake3 = blake3Hex(textBytes);

  const specId = blake3Domain("noble-spec/v1", [
    "libnoble_crypto/v1",
    ...symbolLayout.map((s) => `${s.symbol}:${s.nssa_blake3}`),
  ]);
  const contractId = blake3Domain("noble-contract/v1", [
    specId,
    "x86_64-storeworld-4arg",
    "wx_clean:true",
    "zero_dt_needed:true",
  ]);
  const abiId = blake3Domain("noble-abi/v1", [
    contractId,
    "x86_64-unknown-linux-gnu",
    "sysv_amd64",
    `max_stack_bytes:${Math.max(...symbolLayout.map((s) => s.stackBoundBytes))}`,
  ]);

  const soPath = path.join(outDir, "libnoble_crypto.so");
  fs.writeFileSync(soPath, elf);

  const manifest = {
    schema: "noble-crypto-so-manifest/v1",
    library_name: "libnoble_crypto.so",
    verification_tier: "T1_NATIVE_BYTES",
    isa_required: "x86_64",
    spec_id: specId,
    contract_id: contractId,
    abi_id: abiId,
    so_blake3: soBlake3,
    so_size_bytes: elf.length,
    text_vaddr: 0x1000,
    text_len_bytes: textBytes.length,
    text_blake3: textBlake3,
    max_stack_bound_bytes: Math.max(...symbolLayout.map((s) => s.stackBoundBytes)),
    elf_security: {
      elf_type: "ET_DYN",
      wx_clean: true,
      pt_load_count: 2,
      exec_pt_load_count: 1,
      dt_needed_count: 0,
      pt_interp_present: false,
      pt_tls_present: false,
      pt_gnu_stack_nx: true,
      pt_dynamic_mapped_equal: true,
    },
    symbols: symbolLayout.map((s) => ({
      name: s.symbol,
      vaddr: s.vaddr,
      size_bytes: s.bytes.length,
      artifact_blake3: s.artifact_blake3,
      nssa_source: s.nssaPath,
      nssa_blake3: s.nssa_blake3,
      lean_proof: s.leanPath,
      lean_def: s.defName,
      stack_bound_bytes: s.stackBoundBytes,
    })),
  };

  const manifestPath = path.join(outDir, "noble-crypto-manifest.json");
  fs.writeFileSync(manifestPath, JSON.stringify(manifest, null, 2) + "\n");

  return { soPath, manifestPath, manifest, elf, textBytes };
}

if (import.meta.main) {
  const args = process.argv.slice(2);
  let outDir = null;
  for (let i = 0; i < args.length; i++) {
    if (args[i] === "--out-dir" && args[i + 1]) {
      outDir = args[++i];
    }
  }
  if (!outDir) {
    console.error("Usage: bun tools/noble-crypto-so/build-so.mjs --out-dir <DIR>");
    process.exit(2);
  }
  const { soPath, manifestPath, manifest } = buildLibNobleCrypto(outDir);
  console.log(JSON.stringify({
    so_path: soPath,
    manifest_path: manifestPath,
    abi_id: manifest.abi_id,
    so_blake3: manifest.so_blake3,
    so_size_bytes: manifest.so_size_bytes,
    text_len_bytes: manifest.text_len_bytes,
    symbols: manifest.symbols.map((s) => ({ name: s.name, size_bytes: s.size_bytes, vaddr: `0x${s.vaddr.toString(16)}` })),
  }, null, 2));
}
