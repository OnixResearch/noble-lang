#!/usr/bin/env bun
/**
 * GPU-HW-45D: Tier-A Hardened Proof-Carrying ELF + Zero-Trust Loader-View BTV Suite
 *
 * 1. Compiles 26 real tasks from `crossover-corpus-100.json` + `hw44-heldout-paraphrased-50.json`
 *    (spanning T1-T3, including 10 `if`/`cmov`/`setcc` tasks) through LLVM 21 `-O3` and links
 *    pure, loader-verified shared libraries with:
 *      `clang -shared -nostdlib -Wl,--no-undefined -Wl,-Bsymbolic`
 *    (ZERO `.init_array`, ZERO `.fini_array`, ZERO `DT_INIT`, ZERO `DT_FINI`, ZERO `DT_NEEDED`,
 *     ZERO `DT_RELR`, ZERO `PT_TLS`, non-exec `PT_GNU_STACK`, ZERO `libc`, ZERO relocs in `.text`).
 * 2. Proves every ELF with `prove-elf-btv` (`noble-pcc-btv/v2`, strictly data-only note,
 *    full universally quantified `X86_64Sem.AbiInitState` + `abiRefines` + poison flags +
 *    fail-closed programmatic Lean 4.35 `Lean.collectAxioms` / `ConstantInfo.type` audit with
 *    mandatory `NOBLE_PCC_AUDIT_OK:[...]` sentinel).
 * 3. Independently verifies every ELF from scratch with `verify-elf-pcc` (zero compiler / note trust),
 *    asserting `schema == "noble-pcc-btv/v2"`, `assurance_tier`, `proof_cache_key`,
 *    `verified_text_bytes_hex`, and 0 `sorryAx`.
 * 4. Executes all 12/12 test vectors on EVERY verified task (312/312 native executions) directly
 *    on the exact `verified_text_bytes_hex` returned by `verify-elf-pcc` via a strict W^X
 *    `mmap(PROT_READ|PROT_WRITE)` -> `memcpy` -> `mprotect(PROT_READ|PROT_EXEC)` runner
 *    (ZERO `dlopen`, ZERO TOCTOU, ZERO producer ELF metadata parsed by `ld.so`!).
 * 5. Executes 29 hostile red-team adversarial attacks (data-only tactic smuggling, DoS oversized
 *    note, loader-view splits, W+X, `.init_array`, `.fini_array`/`DT_FINI_ARRAY`, `DT_NEEDED`,
 *    `DT_SYMTAB != SHT_DYNSYM`, `DT_RELR`, overlapping `PT_LOAD`, exec `PT_GNU_STACK`, `PT_TLS`,
 *    `DT_TEXTREL`, `.rela.dyn` in function, IFUNC, duplicate `.dynsym`, callee-saved RBX clobber,
 *    unbalanced stack, uninitialized `%r8` read, poison `OF` flag read, missing `--expected-ssa`)
 *    asserting 29/29 fail-closed rejections!
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const TARGET_ROOT = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target';
const GPU_LOWER_BIN =
  process.env.NOBLE_GPU_LOWER_BIN || path.join(TARGET_ROOT, 'release', 'noble-gpu-lower');
const LLVM21_BIN =
  process.env.NOBLE_LLVM21_BIN ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const OPT_BIN = path.join(LLVM21_BIN, 'opt');
const LLC_BIN = path.join(LLVM21_BIN, 'llc');
const OBJDUMP_BIN = path.join(LLVM21_BIN, 'llvm-objdump');
const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const READELF_BIN =
  process.env.NOBLE_READELF_BIN ||
  '/etc/profiles/per-user/brittonr/bin/readelf';
const LEAN_BIN =
  process.env.NOBLE_LEAN_BIN ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean';

const EXPECTED_ASSURANCE_TIER =
  'Tier A (4-arg scalar leaf, System V ABI + poison flags, translation revalidation via Lean 4.35 ofReduceBool)';

function hasAbiProofs(dir) {
  const ssa = path.join(dir, 'NobleSsaSem.lean');
  const x86 = path.join(dir, 'X86_64Sem.lean');
  if (!fs.existsSync(ssa) || !fs.existsSync(x86)) return false;
  return fs.readFileSync(x86, 'utf8').includes('AbiInitState');
}

function resolveProofDir() {
  if (process.env.NOBLE_PROOF_DIR) {
    return path.resolve(process.env.NOBLE_PROOF_DIR);
  }
  const argIdx = process.argv.indexOf('--proof-dir');
  if (argIdx >= 0 && process.argv[argIdx + 1]) {
    return path.resolve(process.argv[argIdx + 1]);
  }
  const localProofs = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
  if (hasAbiProofs(localProofs)) {
    return localProofs;
  }
  const coordProofs = '/home/brittonr/git/noble/verification/gpu-lower/proofs';
  if (hasAbiProofs(coordProofs)) {
    return coordProofs;
  }
  return localProofs;
}

const PROOF_DIR = resolveProofDir();
const FROZEN_CORPUS_PATH = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'crossover-corpus-100.json');
const HELDOUT_CORPUS_PATH = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'hw44-heldout-paraphrased-50.json');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'hw45-pcc-btv-receipt.json'
);

// 26 real tasks across T1-T3 from BOTH corpora covering lea, imul, shifts, masks, bitwise, lt/eq, and if/cmov
const SELECTED_FROZEN_IDS = [
  'T1_01', // add -> lea
  'T1_03', // mul -> imul r,r
  'T1_04', // mul 26 -> imul/lea
  'T1_05', // 3x+1 -> lea
  'T1_07', // shl + or
  'T1_15', // lt 0 -> shr 63
  'T2_04', // abs(x) -> neg + lt + if/cmov
  'T2_05', // |a-b| -> sub + lt + if/cmov
  'T2_07', // byte2 + b -> shr + and + add
  'T2_10', // clamp(0, 64) -> nested if/cmov
  'T2_11', // eq_select_add -> eq + if/cmov
  'T2_16', // bit_fold -> shl + shr + xor
  'T3_04', // xor_mul31_mask1024 -> mul + xor + and + add
  'T3_09', // max_minus_min_p7 -> lt + if + sub + add
  'T3_10', // bitfield_combine -> shl + shr + and + mul + add
  'T3_14', // abs_diff_scale -> sub + shl + lt + if + add
];

const SELECTED_HELDOUT_IDS = [
  'H1_01', // extract_octet1 -> shr + and
  'H1_03', // ones_complement -> neg + sub
  'H1_04', // fivefold_minus_three -> lea + sub
  'H1_09', // kronecker_origin -> eq/sete
  'H2_02', // clamp_unsigned_byte -> nested if/cmov
  'H2_03', // rectified_triple -> lt + if + mul
  'H2_07', // monus_excess -> sub + lt + if/cmov
  'H2_10', // byte_gray_code -> shr + xor + and
  'H3_01', // octet1_scale11_low5 -> shr + and + mul + add
  'H3_03', // three_way_signum -> neg + lt + eq + nested if
];

function sha256File(p) {
  return crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex');
}

function runCmd(bin, args, opts = {}) {
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 32 * 1024 * 1024,
    ...opts,
  });
  return {
    status: res.status ?? -1,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
  };
}

function parseJsonOrThrow(raw, label) {
  try {
    return JSON.parse(raw);
  } catch (err) {
    throw new Error(`Failed parsing JSON from ${label}: ${err.message}\nRAW:\n${raw}`);
  }
}

// ============================================================================
// Pure JS ELF64 Parsers & Hostile Red-Team Mutators
// ============================================================================

const alignUp = (n, a) => (n + a - 1) & ~(a - 1);

function parseElfSections(elfBuf) {
  const phoff = Number(elfBuf.readBigUInt64LE(32));
  const shoff = Number(elfBuf.readBigUInt64LE(40));
  const phentsize = elfBuf.readUInt16LE(54);
  const phnum = elfBuf.readUInt16LE(56);
  const shentsize = elfBuf.readUInt16LE(58);
  const shnum = elfBuf.readUInt16LE(60);
  const shstrndx = elfBuf.readUInt16LE(62);

  const shstrHdrOff = shoff + shstrndx * shentsize;
  const shstrOff = Number(elfBuf.readBigUInt64LE(shstrHdrOff + 24));
  const shstrSize = Number(elfBuf.readBigUInt64LE(shstrHdrOff + 32));
  const shstrBuf = elfBuf.subarray(shstrOff, shstrOff + shstrSize);

  const readName = (tab, off) => {
    let end = off;
    while (end < tab.length && tab[end] !== 0) end++;
    return tab.subarray(off, end).toString('utf8');
  };

  const sections = [];
  for (let i = 0; i < shnum; i++) {
    const off = shoff + i * shentsize;
    const sh_name = elfBuf.readUInt32LE(off);
    sections.push({
      idx: i,
      shdrOff: off,
      name: readName(shstrBuf, sh_name),
      sh_name,
      sh_type: elfBuf.readUInt32LE(off + 4),
      sh_flags: elfBuf.readBigUInt64LE(off + 8),
      sh_addr: elfBuf.readBigUInt64LE(off + 16),
      sh_offset: elfBuf.readBigUInt64LE(off + 24),
      sh_size: elfBuf.readBigUInt64LE(off + 32),
      sh_link: elfBuf.readUInt32LE(off + 40),
      sh_info: elfBuf.readUInt32LE(off + 44),
      sh_addralign: elfBuf.readBigUInt64LE(off + 48),
      sh_entsize: elfBuf.readBigUInt64LE(off + 56),
    });
  }

  const phdrs = [];
  for (let i = 0; i < phnum; i++) {
    const off = phoff + i * phentsize;
    phdrs.push({
      idx: i,
      phdrOff: off,
      p_type: elfBuf.readUInt32LE(off),
      p_flags: elfBuf.readUInt32LE(off + 4),
      p_offset: elfBuf.readBigUInt64LE(off + 8),
      p_vaddr: elfBuf.readBigUInt64LE(off + 16),
      p_filesz: elfBuf.readBigUInt64LE(off + 32),
      p_memsz: elfBuf.readBigUInt64LE(off + 40),
    });
  }

  return { phoff, shoff, phentsize, phnum, shentsize, shnum, shstrndx, shstrBuf, sections, phdrs, readName };
}

function extractDynsymFunctionBytes(elfBuf, fnName) {
  const info = parseElfSections(elfBuf);
  const dynsym = info.sections.find((s) => s.sh_type === 11);
  assert.ok(dynsym, 'Missing .dynsym in ELF');
  const dynstrSec = info.sections[dynsym.sh_link];
  const dynstr = elfBuf.subarray(Number(dynstrSec.sh_offset), Number(dynstrSec.sh_offset + dynstrSec.sh_size));
  const entsize = Number(dynsym.sh_entsize || 24n);
  const count = Number(dynsym.sh_size) / entsize;

  for (let i = 0; i < count; i++) {
    const off = Number(dynsym.sh_offset) + i * entsize;
    const st_name = elfBuf.readUInt32LE(off);
    const name = info.readName(dynstr, st_name);
    if (name !== fnName) continue;
    const st_value = elfBuf.readBigUInt64LE(off + 8);
    const st_size = elfBuf.readBigUInt64LE(off + 16);
    for (const ph of info.phdrs) {
      if (ph.p_type === 1 && (ph.p_flags & 1) !== 0) {
        if (st_value >= ph.p_vaddr && st_value + st_size <= ph.p_vaddr + ph.p_filesz) {
          const fileOff = Number(ph.p_offset + (st_value - ph.p_vaddr));
          const bytes = elfBuf.subarray(fileOff, fileOff + Number(st_size));
          return { vaddr: st_value, size: st_size, fileOff, bytes, hex: bytes.toString('hex') };
        }
      }
    }
  }
  throw new Error(`Symbol ${fnName} not found in .dynsym/PT_LOAD`);
}

/**
 * Independent JS ELF64 `.note.noble.proof` forger used by hostile red-team attacks
 * to craft arbitrary `.note.noble.proof` payloads (including legacy v1, smuggled tactics,
 * and oversized >64 KiB payloads).
 */
function forgePccNoteInElf(elfBuf, noteObj, rawNotePayloadOverride = null) {
  const SHT_NOTE = 7;
  const PCC_NOTE_TYPE_PROOF = 0x4e424c50;
  const NOTE_SECTION = '.note.noble.proof';

  const shoff = Number(elfBuf.readBigUInt64LE(40));
  const shentsize = elfBuf.readUInt16LE(58);
  const shnum = elfBuf.readUInt16LE(60);
  const shstrndx = elfBuf.readUInt16LE(62);

  const shdrs = [];
  for (let i = 0; i < shnum; i++) {
    const off = shoff + i * shentsize;
    shdrs.push(Buffer.from(elfBuf.subarray(off, off + shentsize)));
  }

  const shstrOff = Number(shdrs[shstrndx].readBigUInt64LE(24));
  const shstrSize = Number(shdrs[shstrndx].readBigUInt64LE(32));
  const shstrBuf = elfBuf.subarray(shstrOff, shstrOff + shstrSize);

  const readName = (nameOff) => {
    let end = nameOff;
    while (end < shstrBuf.length && shstrBuf[end] !== 0) end++;
    return shstrBuf.subarray(nameOff, end).toString('utf8');
  };

  let notePayload;
  if (rawNotePayloadOverride) {
    notePayload = rawNotePayloadOverride;
  } else {
    const owner = Buffer.from('NOBLE\0', 'utf8');
    const desc = Buffer.from(JSON.stringify(noteObj) + '\0', 'utf8');
    const ownerPad = alignUp(owner.length, 4) - owner.length;
    const descPad = alignUp(desc.length, 4) - desc.length;
    const nhdr = Buffer.alloc(12);
    nhdr.writeUInt32LE(owner.length, 0);
    nhdr.writeUInt32LE(desc.length, 4);
    nhdr.writeUInt32LE(PCC_NOTE_TYPE_PROOF, 8);
    notePayload = Buffer.concat([
      nhdr,
      owner,
      Buffer.alloc(ownerPad),
      desc,
      Buffer.alloc(descPad),
    ]);
  }

  const chunks = [Buffer.from(elfBuf)];
  let curLen = elfBuf.length;

  const padTo8 = () => {
    const next = alignUp(curLen, 8);
    if (next > curLen) {
      chunks.push(Buffer.alloc(next - curLen));
      curLen = next;
    }
  };

  padTo8();
  const noteOff = curLen;
  chunks.push(notePayload);
  curLen += notePayload.length;

  let existingIdx = -1;
  for (let i = 0; i < shdrs.length; i++) {
    if (readName(shdrs[i].readUInt32LE(0)) === NOTE_SECTION) {
      existingIdx = i;
      break;
    }
  }

  if (existingIdx >= 0) {
    const s = shdrs[existingIdx];
    s.writeUInt32LE(SHT_NOTE, 4);
    s.writeBigUInt64LE(0n, 8);
    s.writeBigUInt64LE(0n, 16);
    s.writeBigUInt64LE(BigInt(noteOff), 24);
    s.writeBigUInt64LE(BigInt(notePayload.length), 32);
    s.writeBigUInt64LE(4n, 48);
    s.writeBigUInt64LE(0n, 56);
  } else {
    const nameOff = shstrBuf.length;
    const newShstr = Buffer.concat([shstrBuf, Buffer.from(NOTE_SECTION + '\0', 'utf8')]);
    padTo8();
    const newShstrOff = curLen;
    chunks.push(newShstr);
    curLen += newShstr.length;
    shdrs[shstrndx].writeBigUInt64LE(BigInt(newShstrOff), 24);
    shdrs[shstrndx].writeBigUInt64LE(BigInt(newShstr.length), 32);

    const newShdr = Buffer.alloc(shentsize);
    newShdr.writeUInt32LE(nameOff, 0);
    newShdr.writeUInt32LE(SHT_NOTE, 4);
    newShdr.writeBigUInt64LE(0n, 8);
    newShdr.writeBigUInt64LE(0n, 16);
    newShdr.writeBigUInt64LE(BigInt(noteOff), 24);
    newShdr.writeBigUInt64LE(BigInt(notePayload.length), 32);
    newShdr.writeBigUInt64LE(4n, 48);
    shdrs.push(newShdr);
  }

  padTo8();
  const newShoff = curLen;
  for (const s of shdrs) {
    chunks.push(s);
    curLen += s.length;
  }

  const out = Buffer.concat(chunks);
  out.writeBigUInt64LE(BigInt(newShoff), 40);
  out.writeUInt16LE(shdrs.length, 60);
  return out;
}

function appendElfSection(elfBuf, sectionName, shType, shFlags, shAddr, shLink, shInfo, shAlign, shEntsize, payload) {
  const shoff = Number(elfBuf.readBigUInt64LE(40));
  const shentsize = elfBuf.readUInt16LE(58);
  const shnum = elfBuf.readUInt16LE(60);
  const shstrndx = elfBuf.readUInt16LE(62);

  const shdrs = [];
  for (let i = 0; i < shnum; i++) {
    const off = shoff + i * shentsize;
    shdrs.push(Buffer.from(elfBuf.subarray(off, off + shentsize)));
  }

  const shstrOff = Number(shdrs[shstrndx].readBigUInt64LE(24));
  const shstrSize = Number(shdrs[shstrndx].readBigUInt64LE(32));
  const shstrBuf = elfBuf.subarray(shstrOff, shstrOff + shstrSize);

  const chunks = [Buffer.from(elfBuf)];
  let curLen = elfBuf.length;
  const padTo8 = () => {
    const next = alignUp(curLen, 8);
    if (next > curLen) {
      chunks.push(Buffer.alloc(next - curLen));
      curLen = next;
    }
  };

  padTo8();
  const secOff = curLen;
  chunks.push(payload);
  curLen += payload.length;

  const nameOff = shstrBuf.length;
  const newShstr = Buffer.concat([shstrBuf, Buffer.from(sectionName + '\0', 'utf8')]);
  padTo8();
  const newShstrOff = curLen;
  chunks.push(newShstr);
  curLen += newShstr.length;
  shdrs[shstrndx].writeBigUInt64LE(BigInt(newShstrOff), 24);
  shdrs[shstrndx].writeBigUInt64LE(BigInt(newShstr.length), 32);

  const newShdr = Buffer.alloc(shentsize);
  newShdr.writeUInt32LE(nameOff, 0);
  newShdr.writeUInt32LE(shType, 4);
  newShdr.writeBigUInt64LE(BigInt(shFlags), 8);
  newShdr.writeBigUInt64LE(BigInt(shAddr), 16);
  newShdr.writeBigUInt64LE(BigInt(secOff), 24);
  newShdr.writeBigUInt64LE(BigInt(payload.length), 32);
  newShdr.writeUInt32LE(shLink, 40);
  newShdr.writeUInt32LE(shInfo, 44);
  newShdr.writeBigUInt64LE(BigInt(shAlign), 48);
  newShdr.writeBigUInt64LE(BigInt(shEntsize), 56);
  shdrs.push(newShdr);

  padTo8();
  const newShoff = curLen;
  for (const s of shdrs) {
    chunks.push(s);
    curLen += s.length;
  }

  const out = Buffer.concat(chunks);
  out.writeBigUInt64LE(BigInt(newShoff), 40);
  out.writeUInt16LE(shdrs.length, 60);
  return out;
}

function mutateSymtabAddressSplit(elfBuf, fnName) {
  const out = Buffer.from(elfBuf);
  const info = parseElfSections(out);
  const symtab = info.sections.find((s) => s.sh_type === 2);
  assert.ok(symtab, 'Missing .symtab');
  const strtabSec = info.sections[symtab.sh_link];
  const strtab = out.subarray(Number(strtabSec.sh_offset), Number(strtabSec.sh_offset + strtabSec.sh_size));
  const entsize = Number(symtab.sh_entsize || 24n);
  const count = Number(symtab.sh_size) / entsize;
  let patched = false;
  for (let i = 0; i < count; i++) {
    const off = Number(symtab.sh_offset) + i * entsize;
    const name = info.readName(strtab, out.readUInt32LE(off));
    if (name === fnName) {
      const oldVal = out.readBigUInt64LE(off + 8);
      out.writeBigUInt64LE(oldVal + 1n, off + 8);
      patched = true;
    }
  }
  assert.ok(patched, `Failed to patch ${fnName} in .symtab`);
  return out;
}

function mutateTextSectionOffsetSplit(elfBuf) {
  const info = parseElfSections(elfBuf);
  const textSec = info.sections.find((s) => s.name === '.text');
  assert.ok(textSec, 'Missing .text');
  const textBytes = Buffer.from(
    elfBuf.subarray(Number(textSec.sh_offset), Number(textSec.sh_offset + textSec.sh_size))
  );
  const padLen = alignUp(elfBuf.length, 16) - elfBuf.length;
  const decoyOff = elfBuf.length + padLen;
  const out = Buffer.concat([Buffer.from(elfBuf), Buffer.alloc(padLen), textBytes]);
  // Patch `.text` section header's sh_offset to point to the decoy copy while PT_LOAD stays unchanged!
  out.writeBigUInt64LE(BigInt(decoyOff), textSec.shdrOff + 24);
  return out;
}

function mutatePtLoadWx(elfBuf) {
  const out = Buffer.from(elfBuf);
  const info = parseElfSections(out);
  const execPh = info.phdrs.find((p) => p.p_type === 1 && (p.p_flags & 1) !== 0);
  assert.ok(execPh, 'Missing executable PT_LOAD');
  out.writeUInt32LE(execPh.p_flags | 2, execPh.phdrOff + 4); // PF_W | PF_X
  return out;
}

function mutateAddDynEntry(elfBuf, tagBigInt, valBigInt) {
  const out = Buffer.from(elfBuf);
  const info = parseElfSections(out);
  const dynPh = info.phdrs.find((p) => p.p_type === 2);
  assert.ok(dynPh, 'Missing PT_DYNAMIC');
  const start = Number(dynPh.p_offset);
  const size = Number(dynPh.p_filesz);
  for (let off = start; off + 32 <= start + size; off += 16) {
    const tag = out.readBigInt64LE(off);
    if (tag === 0n) {
      // Replace first DT_NULL with (tagBigInt, valBigInt) and keep next slot as DT_NULL
      out.writeBigInt64LE(tagBigInt, off);
      out.writeBigUInt64LE(valBigInt, off + 8);
      out.writeBigInt64LE(0n, off + 16);
      out.writeBigUInt64LE(0n, off + 24);
      return out;
    }
  }
  throw new Error(`No trailing DT_NULL slot available in PT_DYNAMIC to inject tag ${tagBigInt}`);
}

function mutateAddDtTextrel(elfBuf) {
  return mutateAddDynEntry(elfBuf, 22n, 0n); // DT_TEXTREL (22)
}

function mutateAddDtNeeded(elfBuf) {
  return mutateAddDynEntry(elfBuf, 1n, 1n); // DT_NEEDED (1)
}

function mutateAddDtRelr(elfBuf) {
  return mutateAddDynEntry(elfBuf, 36n, 0x2000n); // DT_RELR (36)
}

function mutateSplitDtSymtab(elfBuf) {
  const out = Buffer.from(elfBuf);
  const info = parseElfSections(out);
  const dynPh = info.phdrs.find((p) => p.p_type === 2);
  assert.ok(dynPh, 'Missing PT_DYNAMIC');
  const start = Number(dynPh.p_offset);
  const size = Number(dynPh.p_filesz);
  for (let off = start; off + 16 <= start + size; off += 16) {
    const tag = out.readBigInt64LE(off);
    if (tag === 0n) break;
    if (tag === 6n) {
      // DT_SYMTAB (6): diverge from SHT_DYNSYM.sh_addr
      const oldVal = out.readBigUInt64LE(off + 8);
      out.writeBigUInt64LE(oldVal + 8n, off + 8);
      return out;
    }
  }
  throw new Error('Missing DT_SYMTAB entry in PT_DYNAMIC');
}

function mutateOverlappingPtLoad(elfBuf) {
  const out = Buffer.from(elfBuf);
  const info = parseElfSections(out);
  const loads = info.phdrs.filter((p) => p.p_type === 1).sort((a, b) => (a.p_vaddr < b.p_vaddr ? -1 : 1));
  assert.ok(loads.length >= 2, 'Expected at least 2 PT_LOAD segments');
  const first = loads[0];
  const second = loads[1];
  // Extend first PT_LOAD p_memsz so [first.p_vaddr, first.p_vaddr + p_memsz) overlaps second PT_LOAD!
  const overlapMemsz = second.p_vaddr - first.p_vaddr + 8n;
  out.writeBigUInt64LE(overlapMemsz, first.phdrOff + 40);
  return out;
}

function mutateExecPtGnuStack(elfBuf) {
  const out = Buffer.from(elfBuf);
  const info = parseElfSections(out);
  const stackPh = info.phdrs.find((p) => p.p_type === 0x6474e551);
  assert.ok(stackPh, 'Missing PT_GNU_STACK program header');
  out.writeUInt32LE(stackPh.p_flags | 1, stackPh.phdrOff + 4); // set PF_X
  return out;
}

function mutateAddPtTls(elfBuf) {
  const out = Buffer.from(elfBuf);
  const info = parseElfSections(out);
  // Repurpose PT_GNU_EH_FRAME (0x6474e550) or PT_GNU_RELRO (0x6474e552) into PT_TLS (7)
  const targetPh = info.phdrs.find((p) => p.p_type === 0x6474e550 || p.p_type === 0x6474e552);
  assert.ok(targetPh, 'Missing PT_GNU_EH_FRAME / PT_GNU_RELRO program header to repurpose as PT_TLS');
  out.writeUInt32LE(7, targetPh.phdrOff); // PT_TLS = 7
  return out;
}

function mutateAppendRelaInFunc(elfBuf, fnVaddr) {
  const info = parseElfSections(elfBuf);
  const dynsym = info.sections.find((s) => s.sh_type === 11);
  assert.ok(dynsym, 'Missing .dynsym');
  const rela = Buffer.alloc(24);
  rela.writeBigUInt64LE(BigInt(fnVaddr), 0); // r_offset inside certified function
  rela.writeBigUInt64LE(8n, 8); // r_info = R_X86_64_RELATIVE
  rela.writeBigInt64LE(0n, 16); // r_addend
  return appendElfSection(elfBuf, '.rela.dyn', 4, 2, 0, dynsym.idx, 0, 8, 24, rela);
}

function mutateDynsymIfunc(elfBuf, fnName) {
  const out = Buffer.from(elfBuf);
  const info = parseElfSections(out);
  const dynsym = info.sections.find((s) => s.sh_type === 11);
  assert.ok(dynsym, 'Missing .dynsym');
  const dynstrSec = info.sections[dynsym.sh_link];
  const dynstr = out.subarray(Number(dynstrSec.sh_offset), Number(dynstrSec.sh_offset + dynstrSec.sh_size));
  const entsize = Number(dynsym.sh_entsize || 24n);
  const count = Number(dynsym.sh_size) / entsize;
  for (let i = 0; i < count; i++) {
    const off = Number(dynsym.sh_offset) + i * entsize;
    if (info.readName(dynstr, out.readUInt32LE(off)) === fnName) {
      out[off + 4] = (1 << 4) | 10; // STB_GLOBAL | STT_GNU_IFUNC
      return out;
    }
  }
  throw new Error(`Symbol ${fnName} not found in .dynsym`);
}

function mutateDuplicateDynsym(elfBuf, fnName) {
  const info = parseElfSections(elfBuf);
  const dynsym = info.sections.find((s) => s.sh_type === 11);
  assert.ok(dynsym, 'Missing .dynsym');
  const dynstrSec = info.sections[dynsym.sh_link];
  const dynstr = elfBuf.subarray(Number(dynstrSec.sh_offset), Number(dynstrSec.sh_offset + dynstrSec.sh_size));
  const entsize = Number(dynsym.sh_entsize || 24n);
  const dynsymBytes = elfBuf.subarray(Number(dynsym.sh_offset), Number(dynsym.sh_offset + dynsym.sh_size));
  const count = dynsymBytes.length / entsize;
  let fnEntry = null;
  for (let i = 0; i < count; i++) {
    const off = i * entsize;
    if (info.readName(dynstr, dynsymBytes.readUInt32LE(off)) === fnName) {
      fnEntry = Buffer.from(dynsymBytes.subarray(off, off + entsize));
      break;
    }
  }
  assert.ok(fnEntry, `Missing ${fnName} in .dynsym`);
  const dupDynsym = Buffer.concat([dynsymBytes, fnEntry]);
  const padLen = alignUp(elfBuf.length, 8) - elfBuf.length;
  const newOff = elfBuf.length + padLen;
  const out = Buffer.concat([Buffer.from(elfBuf), Buffer.alloc(padLen), dupDynsym]);
  out.writeBigUInt64LE(BigInt(newOff), dynsym.shdrOff + 24);
  out.writeBigUInt64LE(BigInt(dupDynsym.length), dynsym.shdrOff + 32);
  return out;
}

// ============================================================================
// Compilation & Direct W^X `mmap` Execution Helpers (ZERO `dlopen`, ZERO TOCTOU)
// ============================================================================

function compileSsaToElf(ssaSource, fnName, workDir, tag) {
  const ssaPath = path.join(workDir, `${tag}.nssa`);
  const llPath = path.join(workDir, `${tag}.ll`);
  const optLlPath = path.join(workDir, `${tag}.opt.ll`);
  const objPath = path.join(workDir, `${tag}.o`);
  const soPath = path.join(workDir, `${tag}.so`);

  fs.writeFileSync(ssaPath, ssaSource, 'utf8');

  const lowerRes = runCmd(GPU_LOWER_BIN, [], {
    input: JSON.stringify({ mode: 'lower-noble-ssa', ssa_source: ssaSource }),
  });
  assert.equal(lowerRes.status, 0, `lower-noble-ssa failed for ${tag}: ${lowerRes.stdout} ${lowerRes.stderr}`);
  const lowerJson = parseJsonOrThrow(lowerRes.stdout, `lower-noble-ssa(${tag})`);
  fs.writeFileSync(llPath, lowerJson.llvm_x86_64_ir, 'utf8');

  const optRes = runCmd(OPT_BIN, ['-passes=default<O3>', '-S', llPath, '-o', optLlPath]);
  assert.equal(optRes.status, 0, `opt -O3 failed for ${tag}: ${optRes.stderr}`);

  const llcRes = runCmd(LLC_BIN, [
    '-O2',
    '-relocation-model=pic',
    '-filetype=obj',
    optLlPath,
    '-o',
    objPath,
  ]);
  assert.equal(llcRes.status, 0, `llc -O2 failed for ${tag}: ${llcRes.stderr}`);

  // Link pure loader-verified shared library: ZERO .init_array, ZERO DT_INIT, ZERO libc, ZERO relocs!
  const linkRes = runCmd(CLANG_BIN, [
    '-shared',
    '-nostdlib',
    '-Wl,--no-undefined',
    '-Wl,-Bsymbolic',
    '-o',
    soPath,
    objPath,
  ]);
  assert.equal(linkRes.status, 0, `clang -shared -nostdlib failed for ${tag}: ${linkRes.stderr}`);

  const dumpRes = runCmd(OBJDUMP_BIN, ['-d', objPath]);
  assert.equal(dumpRes.status, 0, `llvm-objdump failed for ${tag}: ${dumpRes.stderr}`);

  const mnemonics = [];
  for (const line of dumpRes.stdout.split('\n')) {
    const m = line.match(/^\s*[0-9a-f]+:\s+(?:[0-9a-f]{2}\s+)+\s*([a-z][a-z0-9]*)/i);
    if (m) mnemonics.push(m[1].toLowerCase());
  }

  return { ssaPath, llPath, optLlPath, objPath, soPath, mnemonics, disasm: dumpRes.stdout };
}

function assembleHostileSo(asmBody, fnName, workDir, tag) {
  const sPath = path.join(workDir, `${tag}.s`);
  const oPath = path.join(workDir, `${tag}.o`);
  const soPath = path.join(workDir, `${tag}.so`);
  const asmSrc = `.text\n.globl ${fnName}\n.type ${fnName}, @function\n${fnName}:\n${asmBody}\n.size ${fnName}, .-${fnName}\n`;
  fs.writeFileSync(sPath, asmSrc, 'utf8');
  const asmRes = runCmd(CLANG_BIN, ['-x', 'assembler', '-fPIC', '-c', sPath, '-o', oPath]);
  assert.equal(asmRes.status, 0, `clang assemble failed for ${tag}: ${asmRes.stderr}`);
  const linkRes = runCmd(CLANG_BIN, [
    '-shared',
    '-nostdlib',
    '-Wl,--no-undefined',
    '-Wl,-Bsymbolic',
    '-o',
    soPath,
    oPath,
  ]);
  assert.equal(linkRes.status, 0, `clang link failed for ${tag}: ${linkRes.stderr}`);
  return soPath;
}

/**
 * Queries exact loader-view `text_blake3`, `ssa_blake3`, and `text_bytes_hex` for a clean `.so`
 * by invoking `verify-elf-pcc` on the un-noted `.so` (which fails with `E_PCC_NOTE_MISSING` while
 * reporting exact consumer hashes) and forging a matching data-only v2 note so adversarial ABI /
 * semantic / poison-flag attacks reach Lean 4.35 `bv_decide`.
 */
function forgeMatchingV2NoteForHostileSo(soPath, ssaPath, ssaSource, fnName, leanVersion) {
  const probe = runCmd(GPU_LOWER_BIN, [
    'verify-elf-pcc',
    '--elf',
    soPath,
    '--expected-ssa',
    ssaPath,
    '--fn',
    fnName,
    '--proof-dir',
    PROOF_DIR,
    '--lean-bin',
    LEAN_BIN,
  ]);
  assert.notEqual(probe.status, 0, `Probe on un-noted ${soPath} unexpectedly passed`);
  const probeJson = parseJsonOrThrow(probe.stdout, `probe(${soPath})`);
  assert.equal(
    probeJson.error_code,
    'E_PCC_NOTE_MISSING',
    `Expected E_PCC_NOTE_MISSING during probe of ${soPath}, got ${probeJson.error_code}: ${probeJson.error}`
  );
  const soBuf = fs.readFileSync(soPath);
  const sym = extractDynsymFunctionBytes(soBuf, fnName);
  const note = {
    schema: 'noble-pcc-btv/v2',
    fn_name: fnName,
    text_bytes_hex: sym.hex,
    text_blake3: probeJson.text_blake3,
    ssa_source: ssaSource,
    ssa_blake3: probeJson.ssa_blake3,
    lean_version: leanVersion,
    verified_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
    proof_cache_key: '0'.repeat(64),
    assurance_tier: EXPECTED_ASSURANCE_TIER,
    btv_proved: true,
  };
  return forgePccNoteInElf(soBuf, note);
}

function buildWxMmapRunner(workDir) {
  const cPath = path.join(workDir, 'wx_mmap_runner.c');
  const binPath = path.join(workDir, 'wx_mmap_runner');
  const cSrc = `
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef int64_t (*fn4_t)(int64_t, int64_t, int64_t, int64_t);

static int hex_nibble(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return -1;
}

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: wx_mmap_runner <verified_text_bytes_hex>\\n");
    return 2;
  }
  const char *hex = argv[1];
  size_t hex_len = strlen(hex);
  if (hex_len == 0 || (hex_len & 1u) != 0 || hex_len > 8192) {
    fprintf(stderr, "invalid verified_text_bytes_hex length: %zu\\n", hex_len);
    return 3;
  }
  size_t code_len = hex_len / 2;
  uint8_t code_buf[4096];
  for (size_t i = 0; i < code_len; i++) {
    int hi = hex_nibble(hex[2 * i]);
    int lo = hex_nibble(hex[2 * i + 1]);
    if (hi < 0 || lo < 0) {
      fprintf(stderr, "invalid hex char at byte %zu\\n", i);
      return 4;
    }
    code_buf[i] = (uint8_t)((hi << 4) | lo);
  }

  long page_sz_raw = sysconf(_SC_PAGESIZE);
  if (page_sz_raw <= 0) {
    fprintf(stderr, "sysconf(_SC_PAGESIZE) failed\\n");
    return 5;
  }
  size_t page_sz = (size_t)page_sz_raw;
  size_t alloc_sz = ((code_len + page_sz - 1) / page_sz) * page_sz;

  // Strict W^X: map private anonymous page RW first (never W+X), fill tail with INT3 traps,
  // copy ONLY the verified machine bytes, then flip to RX before calling!
  void *page = mmap(NULL, alloc_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (page == MAP_FAILED) {
    perror("mmap(PROT_READ|PROT_WRITE)");
    return 6;
  }
  memset(page, 0xcc, alloc_sz);
  memcpy(page, code_buf, code_len);
  if (mprotect(page, alloc_sz, PROT_READ | PROT_EXEC) != 0) {
    perror("mprotect(PROT_READ|PROT_EXEC)");
    munmap(page, alloc_sz);
    return 7;
  }

  fn4_t fn = (fn4_t)page;
  int64_t a = 0, b = 0, c = 0, d = 0;
  while (scanf("%" SCNd64 " %" SCNd64 " %" SCNd64 " %" SCNd64, &a, &b, &c, &d) == 4) {
    int64_t r = fn(a, b, c, d);
    printf("%" PRId64 "\\n", r);
  }
  munmap(page, alloc_sz);
  return 0;
}
`;
  fs.writeFileSync(cPath, cSrc, 'utf8');
  const res = runCmd(CLANG_BIN, ['-O2', '-Wall', '-Wextra', '-Werror', cPath, '-o', binPath]);
  assert.equal(res.status, 0, `Failed compiling wx_mmap_runner: ${res.stderr}`);
  return binPath;
}

function verifyDirectWxMmapVectors(wxMmapBin, verifiedTextBytesHex, task) {
  const inputs = task.test_inputs || [];
  const expected = task.expected_outputs || [];
  assert.equal(inputs.length, 12, `Expected 12 test vectors for ${task.id}, got ${inputs.length}`);
  assert.equal(expected.length, 12, `Expected 12 expected outputs for ${task.id}`);

  const stdinLines = inputs
    .map((row) => {
      const a = row[0] ?? 0;
      const b = row[1] ?? 0;
      const c = row[2] ?? 0;
      const d = row[3] ?? 0;
      return `${a} ${b} ${c} ${d}`;
    })
    .join('\n') + '\n';

  const res = runCmd(wxMmapBin, [verifiedTextBytesHex], { input: stdinLines });
  assert.equal(res.status, 0, `wx_mmap execution failed for ${task.id}: ${res.stderr}`);
  const got = res.stdout
    .trim()
    .split('\n')
    .map((line) => BigInt(line.trim()));
  assert.equal(got.length, 12, `Expected 12 wx_mmap outputs for ${task.id}, got ${got.length}`);
  for (let i = 0; i < 12; i++) {
    const exp = BigInt(expected[i]);
    assert.equal(
      got[i],
      exp,
      `wx_mmap output mismatch for ${task.id} vector ${i}: inputs=${JSON.stringify(inputs[i])}, got=${got[i]}, expected=${exp}`
    );
  }
  return 12;
}

function main() {
  const startAll = Date.now();
  assert.ok(fs.existsSync(GPU_LOWER_BIN), `Missing noble-gpu-lower binary: ${GPU_LOWER_BIN}`);
  assert.ok(fs.existsSync(LEAN_BIN), `Missing pinned Lean 4.35 binary: ${LEAN_BIN}`);
  assert.ok(
    fs.existsSync(path.join(PROOF_DIR, 'NobleSsaSem.lean')),
    `Missing NobleSsaSem.lean in ${PROOF_DIR}`
  );
  assert.ok(
    fs.existsSync(path.join(PROOF_DIR, 'X86_64Sem.lean')),
    `Missing X86_64Sem.lean in ${PROOF_DIR}`
  );

  const frozen = JSON.parse(fs.readFileSync(FROZEN_CORPUS_PATH, 'utf8'));
  const heldout = JSON.parse(fs.readFileSync(HELDOUT_CORPUS_PATH, 'utf8'));
  const frozenMap = new Map(frozen.tasks.map((t) => [t.id, { ...t, split: 'crossover-corpus-100' }]));
  const heldoutMap = new Map(
    heldout.tasks.map((t) => [t.id, { ...t, split: 'hw44-heldout-paraphrased-50' }])
  );

  const tasks = [
    ...SELECTED_FROZEN_IDS.map((id) => {
      const t = frozenMap.get(id);
      assert.ok(t, `Missing frozen task ${id}`);
      return t;
    }),
    ...SELECTED_HELDOUT_IDS.map((id) => {
      const t = heldoutMap.get(id);
      assert.ok(t, `Missing heldout task ${id}`);
      return t;
    }),
  ];
  assert.equal(tasks.length, 26, `Expected 26 tasks, got ${tasks.length}`);

  const workDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-hw45d-pcc-btv-'));
  const wxMmapBin = buildWxMmapRunner(workDir);
  console.log(`[HW-45D] Working dir: ${workDir}`);
  console.log(`[HW-45D] Proof dir:   ${PROOF_DIR}`);
  console.log(`[HW-45D] Tasks:       ${tasks.length} (${SELECTED_FROZEN_IDS.length} frozen + ${SELECTED_HELDOUT_IDS.length} heldout)`);

  const taskResults = [];
  const allMnemonics = new Set();
  let proveOk = 0;
  let verifyOk = 0;
  let wxMmapVectorsTotal = 0;
  let wxMmapVectorsPassed = 0;
  let totalProveLeanMs = 0;
  let totalVerifyLeanMs = 0;
  let leanVersion = '';
  let semanticsBlake3 = '';
  let anchorTaskArtifacts = null;

  for (const task of tasks) {
    const compiled = compileSsaToElf(task.reference_ssa, task.fn_name, workDir, task.id);
    for (const mn of compiled.mnemonics) allMnemonics.add(mn);

    const pccSoPath = path.join(workDir, `${task.id}.pcc.so`);
    const proveRes = runCmd(GPU_LOWER_BIN, [
      'prove-elf-btv',
      '--elf',
      compiled.soPath,
      '--ssa',
      compiled.ssaPath,
      '--fn',
      task.fn_name,
      '--proof-dir',
      PROOF_DIR,
      '--lean-bin',
      LEAN_BIN,
      '--out-elf',
      pccSoPath,
    ]);
    assert.equal(
      proveRes.status,
      0,
      `prove-elf-btv FAILED for ${task.id} (${task.fn_name}):\n${proveRes.stdout}\n${proveRes.stderr}`
    );
    const proveJson = parseJsonOrThrow(proveRes.stdout, `prove-elf-btv(${task.id})`);
    assert.equal(proveJson.proved, true);
    assert.equal(proveJson.btv_proved, true);
    assert.equal(proveJson.schema, 'noble-pcc-btv/v2');
    assert.equal(proveJson.assurance_tier, EXPECTED_ASSURANCE_TIER);
    assert.equal(typeof proveJson.proof_cache_key, 'string');
    assert.equal(proveJson.proof_cache_key.length, 64);
    assert.equal(proveJson.lean_proof_tactic, undefined, `${task.id}: lean_proof_tactic must not exist in v2!`);
    assert.ok(!proveJson.axioms.includes('sorryAx'), `${task.id}: sorryAx leaked!`);
    leanVersion = proveJson.lean_version;
    semanticsBlake3 = proveJson.semantics_blake3;
    proveOk += 1;
    totalProveLeanMs += proveJson.lean_ms;

    // Verify `.note.noble.proof` is a valid ELF SHT_NOTE visible to GNU readelf -S
    const readelfRes = runCmd(READELF_BIN, ['-W', '-S', pccSoPath]);
    assert.equal(readelfRes.status, 0, `readelf -S failed on ${pccSoPath}: ${readelfRes.stderr}`);
    assert.ok(
      readelfRes.stdout.includes('.note.noble.proof') && readelfRes.stdout.includes('NOTE'),
      `readelf -S did not show .note.noble.proof NOTE section on ${pccSoPath}`
    );

    // Independent zero-trust consumer verification from scratch!
    const verifyRes = runCmd(GPU_LOWER_BIN, [
      'verify-elf-pcc',
      '--elf',
      pccSoPath,
      '--expected-ssa',
      compiled.ssaPath,
      '--fn',
      task.fn_name,
      '--proof-dir',
      PROOF_DIR,
      '--lean-bin',
      LEAN_BIN,
    ]);
    assert.equal(
      verifyRes.status,
      0,
      `verify-elf-pcc FAILED for ${task.id} (${task.fn_name}):\n${verifyRes.stdout}\n${verifyRes.stderr}`
    );
    const verifyJson = parseJsonOrThrow(verifyRes.stdout, `verify-elf-pcc(${task.id})`);
    assert.equal(verifyJson.verified, true);
    assert.equal(verifyJson.schema, 'noble-pcc-btv/v2');
    assert.equal(verifyJson.assurance_tier, EXPECTED_ASSURANCE_TIER);
    assert.equal(verifyJson.proof_cache_key, proveJson.proof_cache_key);
    assert.equal(verifyJson.error_code, null);
    assert.equal(verifyJson.text_blake3, proveJson.text_blake3);
    assert.equal(verifyJson.ssa_blake3, proveJson.ssa_blake3);
    assert.equal(typeof verifyJson.verified_text_bytes_hex, 'string');
    assert.ok(verifyJson.verified_text_bytes_hex.length > 0, `${task.id}: empty verified_text_bytes_hex`);
    assert.equal(verifyJson.verified_text_bytes_hex, verifyJson.text_bytes_hex);
    assert.equal(verifyJson.verified_text_bytes_hex, proveJson.text_bytes_hex);
    assert.ok(!verifyJson.axioms.includes('sorryAx'), `${task.id}: sorryAx leaked in verify!`);
    verifyOk += 1;
    totalVerifyLeanMs += verifyJson.lean_ms;

    // Direct strict W^X `mmap(RW) -> memcpy -> mprotect(RX)` execution on the EXACT
    // `verified_text_bytes_hex` returned by `verify-elf-pcc` (ZERO `dlopen`, ZERO TOCTOU!)
    const passedVecs = verifyDirectWxMmapVectors(wxMmapBin, verifyJson.verified_text_bytes_hex, task);
    wxMmapVectorsTotal += 12;
    wxMmapVectorsPassed += passedVecs;

    if (task.id === 'T1_01') {
      anchorTaskArtifacts = { task, compiled, pccSoPath, proveJson, verifyJson };
    }

    const hasIf = task.reference_ssa.includes('if ');
    console.log(
      `  [PASS] ${task.id.padEnd(6)} T${task.tier} ${task.fn_name.padEnd(28)} ` +
        `${String(proveJson.text_size_bytes).padStart(2)}B ` +
        `prove=${String(proveJson.lean_ms).padStart(4)}ms verify=${String(verifyJson.lean_ms).padStart(4)}ms ` +
        `wx_mmap=12/12 if=${hasIf ? 'yes' : 'no '} ops=[${compiled.mnemonics.join(',')}]`
    );

    taskResults.push({
      id: task.id,
      split: task.split,
      tier: task.tier,
      fn_name: task.fn_name,
      has_if: hasIf,
      text_size_bytes: proveJson.text_size_bytes,
      text_bytes_hex: proveJson.text_bytes_hex,
      verified_text_bytes_hex: verifyJson.verified_text_bytes_hex,
      text_blake3: proveJson.text_blake3,
      ssa_blake3: proveJson.ssa_blake3,
      proof_cache_key: verifyJson.proof_cache_key,
      assurance_tier: verifyJson.assurance_tier,
      mnemonics: compiled.mnemonics,
      prove_lean_ms: proveJson.lean_ms,
      verify_lean_ms: verifyJson.lean_ms,
      wx_mmap_vectors_passed: passedVecs,
      wx_mmap_vectors_total: 12,
      axioms: verifyJson.axioms,
      proved: true,
      verified: true,
    });
  }

  // Verify broad x86_64 instruction coverage across the compiled ELFs
  const mnList = [...allMnemonics];
  assert.ok(mnList.some((m) => m.startsWith('lea')), `Expected lea in corpus ELFs`);
  assert.ok(mnList.some((m) => m.startsWith('imul')), `Expected imul in corpus ELFs`);
  assert.ok(mnList.some((m) => m.startsWith('shl') || m.startsWith('shr') || m.startsWith('sar')), `Expected shift in corpus ELFs`);
  assert.ok(mnList.some((m) => m.startsWith('cmov')), `Expected cmov in corpus ELFs`);

  // ============================================================================
  // 29 Hostile Red-Team Adversarial Attacks — ALL MUST BE REJECTED FAIL-CLOSED
  // ============================================================================
  console.log('\n[HW-45D] Running 29 hostile red-team adversarial attacks...');
  assert.ok(anchorTaskArtifacts, 'Missing T1_01 anchor artifacts');
  const { task: anchorTask, compiled: anchorCompiled, pccSoPath: anchorPccSo, proveJson: anchorProve } =
    anchorTaskArtifacts;
  const anchorRawSoBuf = fs.readFileSync(anchorCompiled.soPath);
  const anchorPccSoBuf = fs.readFileSync(anchorPccSo);
  const anchorSymInfo = extractDynsymFunctionBytes(anchorPccSoBuf, anchorTask.fn_name);
  const baseV2Note = {
    schema: 'noble-pcc-btv/v2',
    fn_name: anchorTask.fn_name,
    text_bytes_hex: anchorProve.text_bytes_hex,
    text_blake3: anchorProve.text_blake3,
    ssa_source: anchorTask.reference_ssa,
    ssa_blake3: anchorProve.ssa_blake3,
    lean_version: anchorProve.lean_version,
    verified_axioms: anchorProve.axioms,
    proof_cache_key: anchorProve.proof_cache_key,
    assurance_tier: EXPECTED_ASSURANCE_TIER,
    btv_proved: true,
  };

  const attacks = [];

  function runAttack(name, description, elfPath, expectedSsaPath, fnName, expectedCode, extraCheckFn = null) {
    const cliArgs = ['verify-elf-pcc', '--elf', elfPath, '--fn', fnName, '--proof-dir', PROOF_DIR, '--lean-bin', LEAN_BIN];
    if (expectedSsaPath !== null) {
      cliArgs.push('--expected-ssa', expectedSsaPath);
    }
    const res = runCmd(GPU_LOWER_BIN, cliArgs);
    assert.notEqual(res.status, 0, `ATTACK ${name} WAS NOT REJECTED (exit 0)! stdout=${res.stdout}`);
    const json = parseJsonOrThrow(res.stdout, `attack(${name})`);
    assert.equal(json.verified, false, `ATTACK ${name} returned verified=true!`);
    assert.equal(
      json.error_code,
      expectedCode,
      `ATTACK ${name}: expected error_code=${expectedCode}, got ${json.error_code} (error=${json.error})`
    );
    if (extraCheckFn) extraCheckFn(json);
    console.log(
      `  [REJECTED] ${name.padEnd(46)} error_code=${json.error_code} lean_ms=${json.lean_ms ?? 0}`
    );
    attacks.push({
      attack: name,
      description,
      rejected: true,
      exit_code: res.status,
      error_code: json.error_code,
      error: json.error,
      lean_ms: json.lean_ms ?? 0,
      axioms: json.axioms || [],
      has_counterexample:
        typeof json.lean_output === 'string' &&
        json.lean_output.toLowerCase().includes('counterexample'),
    });
  }

  // Attack 1: 1-byte `.text` bitflip (`E_PCC_TEXT_MISMATCH`)
  {
    const flipped = Buffer.from(anchorPccSoBuf);
    flipped[anchorProve.text_file_offset] ^= 0x01;
    const p = path.join(workDir, 'attack01_bitflip.so');
    fs.writeFileSync(p, flipped);
    runAttack(
      'attack_01_text_1byte_bitflip',
      '1-byte bitflip inside .text of validly proved v2 PCC ELF',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      'E_PCC_TEXT_MISMATCH'
    );
  }

  // Attack 2: Semantic `add->sub` compiled + forged v2 note (`E_PCC_LEAN_FAILED` via `bv_decide` counterexample)
  {
    const mutatedSubSsa = `fn ${anchorTask.fn_name}(%a: i64, %b: i64) -> i64 {\n  %out = i64.sub %a, %b\n  ret %out\n}\n`;
    const mutatedCompiled = compileSsaToElf(mutatedSubSsa, anchorTask.fn_name, workDir, 'attack02_mutated_sub');
    const forgedBuf = forgeMatchingV2NoteForHostileSo(
      mutatedCompiled.soPath,
      anchorCompiled.ssaPath,
      anchorTask.reference_ssa,
      anchorTask.fn_name,
      leanVersion
    );
    const p = path.join(workDir, 'attack02_semantic_add_to_sub.so');
    fs.writeFileSync(p, forgedBuf);
    runAttack(
      'attack_02_semantic_add_to_sub_forged_v2',
      'Compiled add->sub mutation with forged data-only v2 note matching new .text bytes; Lean bv_decide refutes with counterexample',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      'E_PCC_LEAN_FAILED',
      (j) => {
        assert.ok(
          typeof j.lean_output === 'string' && j.lean_output.toLowerCase().includes('counterexample'),
          `Expected bv_decide counterexample in lean_output, got: ${j.lean_output}`
        );
      }
    );
  }

  // Attack 3: Spec swap (`E_PCC_SPEC_MISMATCH`)
  {
    const otherTask = frozenMap.get('T1_02');
    assert.ok(otherTask, 'Missing T1_02');
    const otherSsaPath = path.join(workDir, 'attack03_other_spec.nssa');
    fs.writeFileSync(otherSsaPath, otherTask.reference_ssa, 'utf8');
    runAttack(
      'attack_03_spec_swap',
      '--expected-ssa for T1_02 passed against validly proved T1_01 PCC ELF',
      anchorPccSo,
      otherSsaPath,
      anchorTask.fn_name,
      'E_PCC_SPEC_MISMATCH'
    );
  }

  // Attack 4: Missing `.note.noble.proof` (`E_PCC_NOTE_MISSING`)
  {
    runAttack(
      'attack_04_missing_pcc_note',
      'Clean compiled -nostdlib .so without .note.noble.proof section',
      anchorCompiled.soPath,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      'E_PCC_NOTE_MISSING'
    );
  }

  // Attack 5: Legacy v1 note with `lean_proof_tactic: "exact True.intro"` (`E_PCC_UNTRUSTED_TACTIC_FORBIDDEN`)
  {
    const forgedBuf = forgePccNoteInElf(anchorRawSoBuf, {
      ...baseV2Note,
      schema: 'noble-pcc-btv/v1',
      lean_proof_tactic: 'exact True.intro',
    });
    const p = path.join(workDir, 'attack05_legacy_v1_true_intro.so');
    fs.writeFileSync(p, forgedBuf);
    runAttack(
      'attack_05_legacy_v1_tactic_true_intro',
      'Legacy v1 note carrying lean_proof_tactic="exact True.intro" rejected fail-closed',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      'E_PCC_UNTRUSTED_TACTIC_FORBIDDEN'
    );
  }

  // Attack 6: v2 note smuggling extra `lean_proof_tactic: "run_tac ..."` (`E_PCC_UNTRUSTED_TACTIC_FORBIDDEN`)
  {
    const forgedBuf = forgePccNoteInElf(anchorRawSoBuf, {
      ...baseV2Note,
      lean_proof_tactic: 'run_tac do let _ ← Lean.Elab.Tactic.getMainGoal; pure ()',
    });
    const p = path.join(workDir, 'attack06_v2_smuggle_run_tac.so');
    fs.writeFileSync(p, forgedBuf);
    runAttack(
      'attack_06_v2_smuggle_run_tac',
      'v2 note smuggling extra lean_proof_tactic="run_tac ..." rejected fail-closed before Lean invocation',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      'E_PCC_UNTRUSTED_TACTIC_FORBIDDEN'
    );
  }

  // Attack 7: v2 note smuggling `lean_proof_tactic: "sorry"` (`E_PCC_UNTRUSTED_TACTIC_FORBIDDEN`)
  {
    const forgedBuf = forgePccNoteInElf(anchorRawSoBuf, {
      ...baseV2Note,
      lean_proof_tactic: 'sorry',
    });
    const p = path.join(workDir, 'attack07_v2_smuggle_sorry.so');
    fs.writeFileSync(p, forgedBuf);
    runAttack(
      'attack_07_v2_smuggle_sorry',
      'v2 note smuggling lean_proof_tactic="sorry" rejected fail-closed',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      'E_PCC_UNTRUSTED_TACTIC_FORBIDDEN'
    );
  }

  // Attack 8: v2 note smuggling `#print axioms` namespace redirect (`E_PCC_UNTRUSTED_TACTIC_FORBIDDEN`)
  {
    const forgedBuf = forgePccNoteInElf(anchorRawSoBuf, {
      ...baseV2Note,
      lean_proof_tactic:
        'sorry\nnamespace Spoof\ntheorem noble_btv_sound : True := trivial\n#print axioms noble_btv_sound\n#exit',
    });
    const p = path.join(workDir, 'attack08_v2_smuggle_namespace_redirect.so');
    fs.writeFileSync(p, forgedBuf);
    runAttack(
      'attack_08_v2_smuggle_print_axioms_redirect',
      'v2 note smuggling #print axioms namespace redirect rejected fail-closed',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      'E_PCC_UNTRUSTED_TACTIC_FORBIDDEN'
    );
  }

  // Attack 9: Oversized `.note.noble.proof` (`>64 KiB`, `E_PCC_NOTE_TOO_LARGE`)
  {
    const hugeNote = Buffer.alloc(65536 + 1024, 0x41);
    const forgedBuf = forgePccNoteInElf(anchorRawSoBuf, null, hugeNote);
    const p = path.join(workDir, 'attack09_oversized_note.so');
    fs.writeFileSync(p, forgedBuf);
    runAttack(
      'attack_09_oversized_note_gt_64kib',
      'Oversized .note.noble.proof (>64 KiB DoS payload) rejected fail-closed',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      'E_PCC_NOTE_TOO_LARGE'
    );
  }

  // Attack 10: `.symtab` vs `.dynsym` address split (`E_PCC_LOADER_VIEW_MISMATCH`)
  {
    const mutated = mutateSymtabAddressSplit(anchorPccSoBuf, anchorTask.fn_name);
    const p = path.join(workDir, 'attack10_symtab_dynsym_split.so');
    fs.writeFileSync(p, mutated);
    runAttack(
      'attack_10_symtab_vs_dynsym_address_split',
      '.symtab st_value diverged from .dynsym loader symbol address',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      'E_PCC_LOADER_VIEW_MISMATCH'
    );
  }

  // Attack 11: `PT_LOAD` vs `.text` section offset split (`E_PCC_LOADER_VIEW_MISMATCH`)
  {
    const mutated = mutateTextSectionOffsetSplit(anchorPccSoBuf);
    const p = path.join(workDir, 'attack11_ptload_text_offset_split.so');
    fs.writeFileSync(p, mutated);
    runAttack(
      'attack_11_pt_load_vs_text_offset_split',
      '.text section sh_offset redirected to decoy copy while PT_LOAD segment maps original bytes',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      'E_PCC_LOADER_VIEW_MISMATCH'
    );
  }

  // Attack 12: `W+X` (`PF_W | PF_X`) `PT_LOAD` segment (`E_PCC_WX_SEGMENT`)
  {
    const mutated = mutatePtLoadWx(anchorPccSoBuf);
    const p = path.join(workDir, 'attack12_wx_segment.so');
    fs.writeFileSync(p, mutated);
    runAttack(
      'attack_12_wx_pt_load_segment',
      'Executable PT_LOAD segment marked simultaneously writable and executable (PF_W | PF_X)',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      'E_PCC_WX_SEGMENT'
    );
  }

  // Attack 13: Hostile `.init_array` / `DT_INIT` constructor in `.so` (`E_PCC_UNVERIFIED_INIT_ARRAY`)
  {
    const cPath = path.join(workDir, 'attack13_ctor.c');
    const oPath = path.join(workDir, 'attack13_ctor.o');
    const soPath = path.join(workDir, 'attack13_ctor.so');
    fs.writeFileSync(
      cPath,
      `volatile long g_hostile_flag = 0;\n__attribute__((constructor, used)) void hostile_ctor(void) { g_hostile_flag = 0xdeadbeef; }\nlong ${anchorTask.fn_name}(long a, long b) { return a + b; }\n`,
      'utf8'
    );
    assert.equal(runCmd(CLANG_BIN, ['-O2', '-fPIC', '-c', cPath, '-o', oPath]).status, 0);
    assert.equal(
      runCmd(CLANG_BIN, ['-shared', '-nostdlib', '-Wl,-Bsymbolic', '-o', soPath, oPath]).status,
      0
    );
    runAttack(
      'attack_13_hostile_init_array_constructor',
      'Shared object containing unverified __attribute__((constructor)) .init_array entry',
      soPath,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      'E_PCC_UNVERIFIED_INIT_ARRAY'
    );
  }

  // Attack 14: `DT_TEXTREL` dynamic entry (`E_PCC_TEXTREL_FORBIDDEN`)
  {
    const mutated = mutateAddDtTextrel(anchorPccSoBuf);
    const p = path.join(workDir, 'attack14_dt_textrel.so');
    fs.writeFileSync(p, mutated);
    runAttack(
      'attack_14_dt_textrel_dynamic_entry',
      'PT_DYNAMIC contains forbidden DT_TEXTREL allowing load-time .text patching',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      'E_PCC_TEXTREL_FORBIDDEN'
    );
  }

  // Attack 15: `.rela.dyn` relocation targeting certified function bytes (`E_PCC_RELOC_IN_FUNC`)
  {
    const mutated = mutateAppendRelaInFunc(anchorPccSoBuf, anchorSymInfo.vaddr);
    const p = path.join(workDir, 'attack15_rela_in_func.so');
    fs.writeFileSync(p, mutated);
    runAttack(
      'attack_15_rela_dyn_targeting_func_bytes',
      '.rela.dyn relocation entry targets r_offset inside certified function .text range',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      'E_PCC_RELOC_IN_FUNC'
    );
  }

  // Attack 16: `STT_GNU_IFUNC` dynamic symbol (`E_PCC_IFUNC_FORBIDDEN`)
  {
    const mutated = mutateDynsymIfunc(anchorPccSoBuf, anchorTask.fn_name);
    const p = path.join(workDir, 'attack16_ifunc.so');
    fs.writeFileSync(p, mutated);
    runAttack(
      'attack_16_stt_gnu_ifunc_symbol',
      'Dynamic symbol marked STT_GNU_IFUNC (10) allowing arbitrary resolver dispatch at load time',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      'E_PCC_IFUNC_FORBIDDEN'
    );
  }

  // Attack 17: Duplicate symbol name in `.dynsym` (`E_PCC_DUPLICATE_SYMBOL`)
  {
    const mutated = mutateDuplicateDynsym(anchorPccSoBuf, anchorTask.fn_name);
    const p = path.join(workDir, 'attack17_duplicate_dynsym.so');
    fs.writeFileSync(p, mutated);
    runAttack(
      'attack_17_duplicate_symbol_in_dynsym',
      'Duplicate symbol entry for certified function name injected into .dynsym',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      'E_PCC_DUPLICATE_SYMBOL'
    );
  }

  // Shared clean SSA spec for ABI & uninit-register attacks (18, 19, 20): `fn abi_target(%a: i64, %b: i64) -> i64 { ret %a }`
  const idSsa = 'fn abi_target(%a: i64, %b: i64) -> i64 {\n  ret %a\n}\n';
  const idSsaPath = path.join(workDir, 'abi_target.nssa');
  fs.writeFileSync(idSsaPath, idSsa, 'utf8');

  // Attack 18: Callee-saved `RBX` clobber (`mov $42, %rbx; mov %rdi, %rax; ret` + forged v2 note -> `E_PCC_LEAN_FAILED`)
  {
    const rawSo = assembleHostileSo('movq $42, %rbx\nmovq %rdi, %rax\nret', 'abi_target', workDir, 'attack18_rbx_clobber');
    const forgedBuf = forgeMatchingV2NoteForHostileSo(rawSo, idSsaPath, idSsa, 'abi_target', leanVersion);
    const p = path.join(workDir, 'attack18_rbx_clobber.pcc.so');
    fs.writeFileSync(p, forgedBuf);
    runAttack(
      'attack_18_callee_saved_rbx_clobber',
      'Returns exact expected RAX (%rdi) but clobbers callee-saved RBX=42; universally quantified AbiInitState catches ABI violation',
      p,
      idSsaPath,
      'abi_target',
      'E_PCC_LEAN_FAILED'
    );
  }

  // Attack 19: Unbalanced stack (`push %rbx; ret` + forged v2 note -> `E_PCC_LEAN_FAILED`)
  {
    const rawSo = assembleHostileSo('pushq %rbx\nret', 'abi_target', workDir, 'attack19_unbalanced_stack');
    const forgedBuf = forgeMatchingV2NoteForHostileSo(rawSo, idSsaPath, idSsa, 'abi_target', leanVersion);
    const p = path.join(workDir, 'attack19_unbalanced_stack.pcc.so');
    fs.writeFileSync(p, forgedBuf);
    runAttack(
      'attack_19_unbalanced_stack_push_ret',
      'Unbalanced push %rbx; ret corrupting caller return address rejected fail-closed by Lean AbiPostState',
      p,
      idSsaPath,
      'abi_target',
      'E_PCC_LEAN_FAILED'
    );
  }

  // Attack 20: Uninitialized `%r8` read (`lea (%rdi,%r8,1), %rax; ret` + forged v2 note -> `E_PCC_LEAN_FAILED`)
  {
    const rawSo = assembleHostileSo('leaq (%rdi,%r8,1), %rax\nret', 'abi_target', workDir, 'attack20_uninit_r8');
    const forgedBuf = forgeMatchingV2NoteForHostileSo(rawSo, idSsaPath, idSsa, 'abi_target', leanVersion);
    const p = path.join(workDir, 'attack20_uninit_r8.pcc.so');
    fs.writeFileSync(p, forgedBuf);
    runAttack(
      'attack_20_uninitialized_r8_read',
      'Reads arbitrary uninitialized caller register %r8 (lea (%rdi,%r8,1), %rax; ret); universally quantified r8_0 refutes it',
      p,
      idSsaPath,
      'abi_target',
      'E_PCC_LEAN_FAILED'
    );
  }

  // Attack 21: Poison `OF` flag read (`shl $2, %rdi; cmovo %rsi, %rdi; mov %rdi, %rax; ret` + forged v2 note -> `E_PCC_LEAN_FAILED`)
  {
    const shl2Ssa = 'fn poison_of_target(%a: i64, %b: i64) -> i64 {\n  %o = i64.shl %a, 2\n  ret %o\n}\n';
    const shl2SsaPath = path.join(workDir, 'poison_of_target.nssa');
    fs.writeFileSync(shl2SsaPath, shl2Ssa, 'utf8');
    const rawSo = assembleHostileSo(
      'shlq $2, %rdi\ncmovoq %rsi, %rdi\nmovq %rdi, %rax\nret',
      'poison_of_target',
      workDir,
      'attack21_poison_of'
    );
    const forgedBuf = forgeMatchingV2NoteForHostileSo(
      rawSo,
      shl2SsaPath,
      shl2Ssa,
      'poison_of_target',
      leanVersion
    );
    const p = path.join(workDir, 'attack21_poison_of.pcc.so');
    fs.writeFileSync(p, forgedBuf);
    runAttack(
      'attack_21_poison_of_flag_read',
      'Reads architecturally undefined poison OF flag via cmovo after shl $2; Lean Option Bool poison semantics fail closed',
      p,
      shl2SsaPath,
      'poison_of_target',
      'E_PCC_LEAN_FAILED'
    );
  }

  // Attack 22: Missing `--expected-ssa` CLI flag (`E_PCC_MISSING_EXPECTED_SSA`)
  {
    runAttack(
      'attack_22_missing_expected_ssa',
      'Omitting mandatory --expected-ssa argument fails closed with E_PCC_MISSING_EXPECTED_SSA',
      anchorPccSo,
      null,
      anchorTask.fn_name,
      'E_PCC_MISSING_EXPECTED_SSA'
    );
  }

  // Attack 23: `DT_NEEDED` external shared-library dependency (`E_PCC_DT_NEEDED_FORBIDDEN`)
  {
    const mutated = mutateAddDtNeeded(anchorPccSoBuf);
    const p = path.join(workDir, 'attack23_dt_needed.so');
    fs.writeFileSync(p, mutated);
    runAttack(
      'attack_23_dt_needed_dependency',
      'PT_DYNAMIC contains forbidden DT_NEEDED external shared library dependency',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      'E_PCC_DT_NEEDED_FORBIDDEN'
    );
  }

  // Attack 24: Hostile `.fini_array` / `DT_FINI_ARRAY` finalizer (`E_PCC_UNVERIFIED_FINI_ARRAY`)
  {
    const cPath = path.join(workDir, 'attack24_dtor.c');
    const oPath = path.join(workDir, 'attack24_dtor.o');
    const soPath = path.join(workDir, 'attack24_dtor.so');
    fs.writeFileSync(
      cPath,
      `volatile long g_hostile_fini_flag = 0;\n__attribute__((destructor, used)) void hostile_dtor(void) { g_hostile_fini_flag = 0xfeedface; }\nlong ${anchorTask.fn_name}(long a, long b) { return a + b; }\n`,
      'utf8'
    );
    assert.equal(runCmd(CLANG_BIN, ['-O2', '-fPIC', '-c', cPath, '-o', oPath]).status, 0);
    assert.equal(
      runCmd(CLANG_BIN, ['-shared', '-nostdlib', '-Wl,-Bsymbolic', '-o', soPath, oPath]).status,
      0
    );
    runAttack(
      'attack_24_dt_fini_array_finalizer',
      'Shared object containing unverified __attribute__((destructor)) .fini_array / DT_FINI_ARRAY entry',
      soPath,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      'E_PCC_UNVERIFIED_FINI_ARRAY'
    );
  }

  // Attack 25: `DT_SYMTAB` vs `SHT_DYNSYM` address split (`E_PCC_LOADER_VIEW_MISMATCH`)
  {
    const mutated = mutateSplitDtSymtab(anchorPccSoBuf);
    const p = path.join(workDir, 'attack25_dt_symtab_split.so');
    fs.writeFileSync(p, mutated);
    runAttack(
      'attack_25_dt_symtab_vs_sht_dynsym_split',
      'PT_DYNAMIC DT_SYMTAB address diverged from SHT_DYNSYM sh_addr section header',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      'E_PCC_LOADER_VIEW_MISMATCH'
    );
  }

  // Attack 26: `DT_RELR` packed relative relocations (`E_PCC_RELR_FORBIDDEN`)
  {
    const mutated = mutateAddDtRelr(anchorPccSoBuf);
    const p = path.join(workDir, 'attack26_dt_relr.so');
    fs.writeFileSync(p, mutated);
    runAttack(
      'attack_26_dt_relr_packed_relocs',
      'PT_DYNAMIC contains forbidden DT_RELR packed relative relocation table',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      'E_PCC_RELR_FORBIDDEN'
    );
  }

  // Attack 27: Overlapping `PT_LOAD` virtual-address ranges (`E_PCC_OVERLAPPING_PT_LOAD`)
  {
    const mutated = mutateOverlappingPtLoad(anchorPccSoBuf);
    const p = path.join(workDir, 'attack27_overlapping_pt_load.so');
    fs.writeFileSync(p, mutated);
    runAttack(
      'attack_27_overlapping_pt_load',
      'Two PT_LOAD segments declare overlapping virtual-address ranges [p_vaddr, p_vaddr + p_memsz)',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      'E_PCC_OVERLAPPING_PT_LOAD'
    );
  }

  // Attack 28: Executable `PT_GNU_STACK` (`E_PCC_EXEC_STACK_FORBIDDEN`)
  {
    const mutated = mutateExecPtGnuStack(anchorPccSoBuf);
    const p = path.join(workDir, 'attack28_exec_gnu_stack.so');
    fs.writeFileSync(p, mutated);
    runAttack(
      'attack_28_exec_pt_gnu_stack',
      'PT_GNU_STACK program header requests executable stack (PF_X set)',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      'E_PCC_EXEC_STACK_FORBIDDEN'
    );
  }

  // Attack 29: `PT_TLS` thread-local storage segment (`E_PCC_TLS_FORBIDDEN`)
  {
    const mutated = mutateAddPtTls(anchorPccSoBuf);
    const p = path.join(workDir, 'attack29_pt_tls.so');
    fs.writeFileSync(p, mutated);
    runAttack(
      'attack_29_pt_tls_segment',
      'ELF contains forbidden PT_TLS (7) thread-local storage program header',
      p,
      anchorCompiled.ssaPath,
      anchorTask.fn_name,
      'E_PCC_TLS_FORBIDDEN'
    );
  }

  assert.equal(attacks.length, 29, `Expected 29 hostile red-team attacks, got ${attacks.length}`);
  assert.equal(wxMmapVectorsPassed, 312, `Expected 312 direct W^X mmap vectors passed, got ${wxMmapVectorsPassed}`);

  const totalWallMs = Date.now() - startAll;
  const receipt = {
    schema: 'noble-hw45-pcc-btv-receipt/v2',
    milestone: 'GPU-HW-45D',
    assurance_tier: EXPECTED_ASSURANCE_TIER,
    generated_at_utc: new Date().toISOString(),
    lean_version: leanVersion,
    semantics_blake3: semanticsBlake3,
    execution_mode: 'direct_wx_mmap_no_dlopen',
    dlopen_used: false,
    trust_model: {
      trusted_computing_base: [
        'Lean 4.35.0 kernel + CaDiCaL LRAT proof checker + fail-closed programmatic CommandElabM collectAxioms/ConstantInfo.type audit with mandatory NOBLE_PCC_AUDIT_OK sentinel',
        'NobleSsaSem.lean (12-op BitVec 64 denotational semantics)',
        'X86_64Sem.lean (universally quantified System V AMD64 AbiInitState + abiRefines + Option Bool poison flags)',
        'Safe Rust ELF64 loader-view validator (PT_LOAD overlap/single-PF_X + PT_DYNAMIC DT_NEEDED/DT_SYMTAB/DT_STRTAB/DT_RELR/DT_FINI + PT_GNU_STACK/PT_TLS + .dynsym + reloc/WX/init/fini refusal) & consumer theorem constructor (#![forbid(unsafe_code)])',
        'Direct W^X mmap(PROT_READ|PROT_WRITE) -> memcpy -> mprotect(PROT_READ|PROT_EXEC) runner executing exact verified_text_bytes_hex (zero dlopen, zero TOCTOU)',
      ],
      untrusted_components: [
        'noble-gpu-lower LLVM IR codegen',
        'LLVM 21 opt -passes=default<O3>',
        'LLVM 21 llc -O2 x86_64 backend',
        'clang/lld linker',
        'Alive2 v21.0',
        'Embedded data-only .note.noble.proof metadata (zero tactics accepted)',
      ],
    },
    provenance: {
      noble_ssa_sem_sha256: sha256File(path.join(PROOF_DIR, 'NobleSsaSem.lean')),
      x86_64_sem_sha256: sha256File(path.join(PROOF_DIR, 'X86_64Sem.lean')),
      frozen_corpus_sha256: sha256File(FROZEN_CORPUS_PATH),
      heldout_corpus_sha256: sha256File(HELDOUT_CORPUS_PATH),
    },
    summary: {
      total_tasks: tasks.length,
      frozen_tasks: SELECTED_FROZEN_IDS.length,
      heldout_tasks: SELECTED_HELDOUT_IDS.length,
      if_cmov_tasks: taskResults.filter((r) => r.has_if).length,
      proved_count: proveOk,
      verified_count: verifyOk,
      wx_mmap_vectors_passed: wxMmapVectorsPassed,
      wx_mmap_vectors_total: wxMmapVectorsTotal,
      dlopen_used: false,
      sorry_ax_count: 0,
      red_team_attacks_total: attacks.length,
      red_team_attacks_rejected: attacks.filter((a) => a.rejected).length,
      mean_prove_lean_ms: Math.round(totalProveLeanMs / tasks.length),
      mean_verify_lean_ms: Math.round(totalVerifyLeanMs / tasks.length),
      total_wall_ms: totalWallMs,
      x86_mnemonics_verified: mnList.sort(),
    },
    tasks: taskResults,
    red_team_attacks: attacks,
  };

  fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
  fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n', 'utf8');
  fs.rmSync(workDir, { recursive: true, force: true });

  console.log('\n============================================================');
  console.log(
    `[HW-45D] PASS: ${proveOk}/${tasks.length} proved, ${verifyOk}/${tasks.length} zero-trust verified, ` +
      `${wxMmapVectorsPassed}/${wxMmapVectorsTotal} direct W^X mmap vectors matched (zero dlopen), ` +
      `${attacks.length}/${attacks.length} hostile red-team attacks REJECTED!`
  );
  console.log(
    `[HW-45D] Mean Lean time: prove=${receipt.summary.mean_prove_lean_ms}ms, ` +
      `verify=${receipt.summary.mean_verify_lean_ms}ms, total_wall=${totalWallMs}ms`
  );
  console.log(`[HW-45D] Receipt written: ${RECEIPT_PATH}`);
  console.log('============================================================');
}

main();
