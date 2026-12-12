#!/usr/bin/env bun
/**
 * Shared helpers & candidate/baseline descriptors for Noble's RSI Factory
 * (`tools/noble-rsi-factory/`, strictly outside Noble's TCB).
 *
 * Reuses:
 *  - `tools/noble-crypto-so/build-so.mjs` (Lean byte extraction, ELF64 builder, `noble-pack`)
 *  - `tools/noble-crypto-so/iroh-bundle-hotswap.mjs` (SP 800-208 LMS signer & witness-check locator)
 *  - `tools/noble-spec-dossier/dossier.mjs` (`verifyDossier`, `preconditionImplies`, `checkSubsumption`)
 */

import fs from "node:fs";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

import {
  blake3Hex,
  buildElf64SharedObject,
  extractLeanChunks,
  extractLeanStaticStackBound,
  findNoblePackBin,
  packLibNobleCryptoNpkg,
} from "../noble-crypto-so/build-so.mjs";
import {
  findClangBin,
  findWitnessCheckBin,
  TestLmsSigner,
} from "../noble-crypto-so/iroh-bundle-hotswap.mjs";
import {
  AUTHENTICATED_BYTES_TIER,
  buildBoundaryPackageEnvelopeV2,
} from "../noble-crypto-so/evidence-transport.mjs";
import {
  blake3Domain,
  checkSubsumption,
  enforceSpecWriteSeparation,
  preconditionImplies,
  verifyDossier,
} from "../noble-spec-dossier/dossier.mjs";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
export const REPO_ROOT = path.resolve(__dirname, "..", "..");
export const FACTORY_DIR = __dirname;
export const RFC8439_V2_DOSSIER_REL =
  "tools/noble-spec-dossier/dossiers/rfc8439-chacha20-poly1305.v2.json";
export const BLAKE3_V1_DOSSIER_REL =
  "tools/noble-rsi-factory/dossiers/blake3-compress.v1.json";
export const PARSE_UTF8_DOSSIER_REL =
  "tools/noble-spec-dossier/dossiers/parse-utf8.v1.json";
export const PARSE_HTTP1_DOSSIER_REL =
  "tools/noble-spec-dossier/dossiers/parse-http1.v1.json";
export const PARSE_DNS_DOSSIER_REL =
  "tools/noble-spec-dossier/dossiers/parse-dns.v1.json";

export {
  blake3Domain,
  blake3Hex,
  buildElf64SharedObject,
  checkSubsumption,
  enforceSpecWriteSeparation,
  extractLeanChunks,
  extractLeanStaticStackBound,
  findClangBin,
  findNoblePackBin,
  findWitnessCheckBin,
  packLibNobleCryptoNpkg,
  preconditionImplies,
  AUTHENTICATED_BYTES_TIER,
  buildBoundaryPackageEnvelopeV2,
  TestLmsSigner,
  verifyDossier,
};

/**
 * Canonical Poly1305 baseline & candidate descriptors backed directly by
 * Lean 4.35 proofs on disk (zero fabricated byte arrays).
 */
export const POLY1305_KERNEL_PROFILES = Object.freeze({
  wave15_poly1305_mac: {
    id: "wave15_poly1305_mac",
    label: "Wave 15 noble_poly1305_mac (radix-2^26 StoreWorld regalloc)",
    symbol: "noble_poly1305_mac",
    nssaPath: "kernels/crypto/poly1305_mac.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleCryptoRegAllocByteProof.lean",
    defName: "poly1305RegAllocChunks",
    progName: "poly1305Prog",
    planName: "poly1305RegAllocPlan",
    isaRequired: "x86_64",
    dossierRel: RFC8439_V2_DOSSIER_REL,
    preconditions: {
      min_buffer_bytes: { ctx: 128, io: 1024 },
      max_input_bytes: 1024,
      required_alignment_bytes: 1,
      required_isa: ["x86_64"],
      disjoint_buffers: true,
      custom_predicates: ["op_in_1_2_else_neg44", "len_le_1024_else_neg1"],
    },
    capabilities: ["crypto.rfc8439.poly1305"],
    allowed_clobbers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
    mutation: null,
  },
  wave16_poly1305_fast: {
    id: "wave16_poly1305_fast",
    label: "Wave 16 noble_poly1305_fast (radix-2^64 mul/add/adc, 454 B, 72 B stack)",
    symbol: "noble_poly1305_mac",
    nssaPath: "kernels/crypto/poly1305_mac.nssa",
    leanPath: "verification/gpu-lower/proofs/NoblePoly1305FastByteProof.lean",
    defName: "poly1305FastChunks",
    progName: "poly1305FastProg",
    planName: null,
    isaRequired: "x86_64",
    dossierRel: RFC8439_V2_DOSSIER_REL,
    preconditions: {
      min_buffer_bytes: { ctx: 128, io: 1024 },
      max_input_bytes: 1024,
      required_alignment_bytes: 1,
      required_isa: ["x86_64"],
      disjoint_buffers: true,
      custom_predicates: ["op_in_1_2_else_neg44", "len_le_1024_else_neg1"],
    },
    capabilities: ["crypto.rfc8439.poly1305"],
    allowed_clobbers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
    mutation: null,
  },
  neg_1bit_bug: {
    id: "neg_1bit_bug",
    label: "Negative Control 1: 1-bit flip in poly1305FastChunks[0x083] (adc r10,1 -> 0)",
    symbol: "noble_poly1305_mac",
    nssaPath: "kernels/crypto/poly1305_mac.nssa",
    leanPath: "verification/gpu-lower/proofs/NoblePoly1305FastByteProof.lean",
    defName: "poly1305FastChunks",
    progName: "poly1305FastProg",
    planName: null,
    isaRequired: "x86_64",
    dossierRel: RFC8439_V2_DOSSIER_REL,
    preconditions: {
      min_buffer_bytes: { ctx: 128, io: 1024 },
      max_input_bytes: 1024,
      required_alignment_bytes: 1,
      required_isa: ["x86_64"],
      disjoint_buffers: true,
      custom_predicates: ["op_in_1_2_else_neg44", "len_le_1024_else_neg1"],
    },
    capabilities: ["crypto.rfc8439.poly1305"],
    allowed_clobbers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
    mutation: { kind: "flip_bit", offset: 0x83, xor_mask: 0x01 },
  },
  neg_stronger_precond_64b: {
    id: "neg_stronger_precond_64b",
    label: "Negative Control 2: Candidate strengthening required_alignment_bytes 1 -> 64",
    symbol: "noble_poly1305_mac",
    nssaPath: "kernels/crypto/poly1305_mac.nssa",
    leanPath: "verification/gpu-lower/proofs/NoblePoly1305FastByteProof.lean",
    defName: "poly1305FastChunks",
    progName: "poly1305FastProg",
    planName: null,
    isaRequired: "x86_64",
    dossierRel: RFC8439_V2_DOSSIER_REL,
    preconditions: {
      min_buffer_bytes: { ctx: 128, io: 1024 },
      max_input_bytes: 1024,
      required_alignment_bytes: 64,
      required_isa: ["x86_64"],
      disjoint_buffers: true,
      custom_predicates: ["op_in_1_2_else_neg44", "len_le_1024_else_neg1"],
    },
    capabilities: ["crypto.rfc8439.poly1305"],
    allowed_clobbers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
    mutation: null,
  },
});

/**
 * Self-hosted BLAKE3 7-round compression profiles backed directly by
 * `verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean` (Wave 18 Track 3).
 */
export const BLAKE3_KERNEL_PROFILES = Object.freeze({
  blake3_compress_v1: {
    id: "blake3_compress_v1",
    kernelFamily: "blake3",
    label: "Round 1 noble_blake3_compress v1 (473 B pure AVX2 shift-or-shift, 8 B stack)",
    symbol: "noble_blake3_compress",
    nssaPath: "kernels/crypto/blake3_compress.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean",
    defName: "blake3CompressV1Chunks",
    progName: "blake3CompressV1Prog",
    planName: null,
    isaRequired: "x86_64+avx2",
    dossierRel: BLAKE3_V1_DOSSIER_REL,
    preconditions: {
      min_buffer_bytes: { ctx: 128, io: 128 },
      max_input_bytes: 64,
      required_alignment_bytes: 1,
      required_isa: ["x86_64", "avx2"],
      disjoint_buffers: true,
      custom_predicates: ["op_in_1_2_else_neg44"],
    },
    capabilities: ["crypto.blake3.compress"],
    allowed_clobbers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
    mutation: null,
  },
  blake3_compress_v2: {
    id: "blake3_compress_v2",
    kernelFamily: "blake3",
    label: "Round 2 noble_blake3_compress v2 (427 B AVX2+AVX-512VL EVEX vprord + row-1-fixed, 8 B stack)",
    symbol: "noble_blake3_compress",
    nssaPath: "kernels/crypto/blake3_compress.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean",
    defName: "blake3CompressFastChunks",
    progName: "blake3CompressFastProg",
    planName: null,
    isaRequired: "x86_64+avx2+avx512f+avx512vl",
    dossierRel: BLAKE3_V1_DOSSIER_REL,
    preconditions: {
      min_buffer_bytes: { ctx: 128, io: 128 },
      max_input_bytes: 64,
      required_alignment_bytes: 1,
      required_isa: ["x86_64", "avx2"],
      disjoint_buffers: true,
      custom_predicates: ["op_in_1_2_else_neg44"],
    },
    capabilities: ["crypto.blake3.compress"],
    allowed_clobbers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
    mutation: null,
  },
  blake3_neg_1bit_rot: {
    id: "blake3_neg_1bit_rot",
    kernelFamily: "blake3",
    label: "Round 3 Negative Control: 1-bit flip in blake3CompressFastChunks[0x08b] (vprord $16 -> $17)",
    symbol: "noble_blake3_compress",
    nssaPath: "kernels/crypto/blake3_compress.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean",
    defName: "blake3CompressFastChunks",
    progName: "blake3CompressFastProg",
    planName: null,
    isaRequired: "x86_64+avx2+avx512f+avx512vl",
    dossierRel: BLAKE3_V1_DOSSIER_REL,
    preconditions: {
      min_buffer_bytes: { ctx: 128, io: 128 },
      max_input_bytes: 64,
      required_alignment_bytes: 1,
      required_isa: ["x86_64", "avx2"],
      disjoint_buffers: true,
      custom_predicates: ["op_in_1_2_else_neg44"],
    },
    capabilities: ["crypto.blake3.compress"],
    allowed_clobbers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
    mutation: { kind: "flip_bit", offset: 0x8b, xor_mask: 0x01 },
  },
  blake3_neg_stronger_precond: {
    id: "blake3_neg_stronger_precond",
    kernelFamily: "blake3",
    label: "Negative Control: BLAKE3 candidate strengthening required_alignment_bytes 1 -> 64",
    symbol: "noble_blake3_compress",
    nssaPath: "kernels/crypto/blake3_compress.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean",
    defName: "blake3CompressFastChunks",
    progName: "blake3CompressFastProg",
    planName: null,
    isaRequired: "x86_64+avx2+avx512f+avx512vl",
    dossierRel: BLAKE3_V1_DOSSIER_REL,
    preconditions: {
      min_buffer_bytes: { ctx: 128, io: 128 },
      max_input_bytes: 64,
      required_alignment_bytes: 64,
      required_isa: ["x86_64", "avx2"],
      disjoint_buffers: true,
      custom_predicates: ["op_in_1_2_else_neg44"],
    },
    capabilities: ["crypto.blake3.compress"],
    allowed_clobbers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
    mutation: null,
  },
});

/**
 * Hostile-Input Zero-CVE Parser profiles backed directly by
 * `verification/gpu-lower/proofs/NobleParseFastByteProof.lean` and `kernels/parse/*.nssa`
 * (Wave 21+ Track 5).
 */
export const PARSE_KERNEL_PROFILES = Object.freeze({
  utf8_validate_v1: {
    id: "utf8_validate_v1",
    kernelFamily: "utf8",
    label: "Round 1 noble_utf8_validate_v1 (422 B pure x86_64 scalar RFC 3629, 8 B stack)",
    symbol: "noble_utf8_validate_fast",
    nssaPath: "kernels/parse/utf8_validate_simd.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleParseFastByteProof.lean",
    defName: "utf8ValidateV1Chunks",
    progName: "utf8ValidateV1StackBound",
    planName: null,
    isaRequired: "x86_64",
    dossierRel: PARSE_UTF8_DOSSIER_REL,
    preconditions: {
      min_buffer_bytes: { ctx: 128, io: 65536 },
      max_input_bytes: 65536,
      required_alignment_bytes: 1,
      required_isa: ["x86_64"],
      disjoint_buffers: true,
      custom_predicates: ["op_eq_1_else_neg44", "len_le_65536_else_neg1"],
    },
    capabilities: ["parse.rfc3629.utf8_validate"],
    allowed_clobbers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
    mutation: null,
  },
  utf8_validate_fast: {
    id: "utf8_validate_fast",
    kernelFamily: "utf8",
    label: "Round 2 noble_utf8_validate_fast (506 B x86_64+avx2 64B+32B ASCII fast-path, 8 B stack)",
    symbol: "noble_utf8_validate_fast",
    nssaPath: "kernels/parse/utf8_validate_simd.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleParseFastByteProof.lean",
    defName: "utf8ValidateFastChunks",
    progName: "utf8ValidateFastStackBound",
    planName: null,
    isaRequired: "x86_64+avx2",
    dossierRel: PARSE_UTF8_DOSSIER_REL,
    preconditions: {
      min_buffer_bytes: { ctx: 128, io: 65536 },
      max_input_bytes: 65536,
      required_alignment_bytes: 1,
      required_isa: ["x86_64"],
      disjoint_buffers: true,
      custom_predicates: ["op_eq_1_else_neg44", "len_le_65536_else_neg1"],
    },
    capabilities: ["parse.rfc3629.utf8_validate"],
    allowed_clobbers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
    mutation: null,
  },
  utf8_neg_1bit_tamper: {
    id: "utf8_neg_1bit_tamper",
    kernelFamily: "utf8",
    label: "Negative Control: 1-bit flip in utf8ValidateFastChunks[0x037] (vpmovmskb opcode tamper)",
    symbol: "noble_utf8_validate_fast",
    nssaPath: "kernels/parse/utf8_validate_simd.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleParseFastByteProof.lean",
    defName: "utf8ValidateFastChunks",
    progName: "utf8ValidateFastStackBound",
    planName: null,
    isaRequired: "x86_64+avx2",
    dossierRel: PARSE_UTF8_DOSSIER_REL,
    preconditions: {
      min_buffer_bytes: { ctx: 128, io: 65536 },
      max_input_bytes: 65536,
      required_alignment_bytes: 1,
      required_isa: ["x86_64"],
      disjoint_buffers: true,
      custom_predicates: ["op_eq_1_else_neg44", "len_le_65536_else_neg1"],
    },
    capabilities: ["parse.rfc3629.utf8_validate"],
    allowed_clobbers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
    mutation: { kind: "flip_bit", offset: 0x037, xor_mask: 0x01 },
  },
  utf8_neg_stronger_precond_64b: {
    id: "utf8_neg_stronger_precond_64b",
    kernelFamily: "utf8",
    label: "Negative Control: UTF-8 candidate strengthening required_alignment_bytes 1 -> 64",
    symbol: "noble_utf8_validate_fast",
    nssaPath: "kernels/parse/utf8_validate_simd.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleParseFastByteProof.lean",
    defName: "utf8ValidateFastChunks",
    progName: "utf8ValidateFastStackBound",
    planName: null,
    isaRequired: "x86_64+avx2",
    dossierRel: PARSE_UTF8_DOSSIER_REL,
    preconditions: {
      min_buffer_bytes: { ctx: 128, io: 65536 },
      max_input_bytes: 65536,
      required_alignment_bytes: 64,
      required_isa: ["x86_64"],
      disjoint_buffers: true,
      custom_predicates: ["op_eq_1_else_neg44", "len_le_65536_else_neg1"],
    },
    capabilities: ["parse.rfc3629.utf8_validate"],
    allowed_clobbers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
    mutation: null,
  },
  http1_req_parse_v1: {
    id: "http1_req_parse_v1",
    kernelFamily: "http1",
    label: "RFC 9112 Strict HTTP/1.1 Anti-Smuggling Parser (kernels/parse/http1_req_parse.nssa)",
    symbol: "noble_http1_req_parse",
    nssaPath: "kernels/parse/http1_req_parse.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleParseFastByteProof.lean",
    defName: null,
    progName: null,
    planName: null,
    isaRequired: "x86_64",
    dossierRel: PARSE_HTTP1_DOSSIER_REL,
    preconditions: {
      min_buffer_bytes: { ctx: 128, io: 4096 },
      max_input_bytes: 4096,
      required_alignment_bytes: 1,
      required_isa: ["x86_64"],
      disjoint_buffers: true,
      custom_predicates: ["op_eq_1_else_neg44", "len_in_1_4096_else_neg1"],
    },
    capabilities: ["parse.rfc9112.http1_req"],
    allowed_clobbers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
    mutation: null,
  },
  http1_smuggling_gate_fast: {
    id: "http1_smuggling_gate_fast",
    kernelFamily: "http1",
    label: "RFC 9112 Branch-Free HTTP/1.1 Anti-Smuggling Gate (89 B reflective x86_64, 8 B stack)",
    symbol: "noble_http1_smuggling_gate",
    nssaPath: "kernels/parse/http1_req_parse.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleReflectiveParseByteProof.lean",
    defName: "http1SmugglingGateCodeBytes",
    progName: null,
    certName: "http1SmugglingGateCert",
    planName: null,
    staticStackBytes: 8,
    isaRequired: "x86_64",
    dossierRel: PARSE_HTTP1_DOSSIER_REL,
    preconditions: {
      min_buffer_bytes: { ctx: 128, io: 4096 },
      max_input_bytes: 4096,
      required_alignment_bytes: 1,
      required_isa: ["x86_64"],
      disjoint_buffers: true,
      custom_predicates: ["op_eq_1_else_neg44", "len_in_1_4096_else_neg1"],
    },
    capabilities: ["parse.rfc9112.http1_req"],
    allowed_clobbers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
    mutation: null,
  },
  http1_neg_1bit_tamper: {
    id: "http1_neg_1bit_tamper",
    kernelFamily: "http1",
    label: "Negative Control: 1-bit opcode flip in http1SmugglingGateCodeBytes[0x01] (0x8b -> 0x8a)",
    symbol: "noble_http1_smuggling_gate",
    nssaPath: "kernels/parse/http1_req_parse.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleReflectiveParseByteProof.lean",
    defName: "http1SmugglingGateCodeBytes",
    progName: null,
    certName: "http1SmugglingGateCert",
    planName: null,
    staticStackBytes: 8,
    isaRequired: "x86_64",
    dossierRel: PARSE_HTTP1_DOSSIER_REL,
    preconditions: {
      min_buffer_bytes: { ctx: 128, io: 4096 },
      max_input_bytes: 4096,
      required_alignment_bytes: 1,
      required_isa: ["x86_64"],
      disjoint_buffers: true,
      custom_predicates: ["op_eq_1_else_neg44", "len_in_1_4096_else_neg1"],
    },
    capabilities: ["parse.rfc9112.http1_req"],
    allowed_clobbers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
    mutation: { kind: "flip_bit", offset: 0x01, xor_mask: 0x01 },
  },
  dns_wire_parse_v1: {
    id: "dns_wire_parse_v1",
    kernelFamily: "dns",
    label: "RFC 1035 Strict DNS Wire & Compression-Loop-Free Parser (kernels/parse/dns_wire_parse.nssa)",
    symbol: "noble_dns_wire_parse",
    nssaPath: "kernels/parse/dns_wire_parse.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleParseFastByteProof.lean",
    defName: null,
    progName: null,
    planName: null,
    isaRequired: "x86_64",
    dossierRel: PARSE_DNS_DOSSIER_REL,
    preconditions: {
      min_buffer_bytes: { ctx: 128, io: 512 },
      max_input_bytes: 512,
      required_alignment_bytes: 1,
      required_isa: ["x86_64"],
      disjoint_buffers: true,
      custom_predicates: ["op_eq_1_else_neg44", "len_in_12_512_else_neg1"],
    },
    capabilities: ["parse.rfc1035.dns_wire"],
    allowed_clobbers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
    mutation: null,
  },
  dns_ptr_loop_gate_fast: {
    id: "dns_ptr_loop_gate_fast",
    kernelFamily: "dns",
    label: "RFC 1035 Branch-Free DNS Compression-Loop Gate (85 B reflective x86_64, 8 B stack)",
    symbol: "noble_dns_ptr_loop_gate",
    nssaPath: "kernels/parse/dns_wire_parse.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleReflectiveParseByteProof.lean",
    defName: "dnsPtrLoopGateCodeBytes",
    progName: null,
    certName: "dnsPtrLoopGateCert",
    planName: null,
    staticStackBytes: 8,
    isaRequired: "x86_64",
    dossierRel: PARSE_DNS_DOSSIER_REL,
    preconditions: {
      min_buffer_bytes: { ctx: 128, io: 512 },
      max_input_bytes: 512,
      required_alignment_bytes: 1,
      required_isa: ["x86_64"],
      disjoint_buffers: true,
      custom_predicates: ["op_eq_1_else_neg44", "len_in_12_512_else_neg1"],
    },
    capabilities: ["parse.rfc1035.dns_wire"],
    allowed_clobbers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
    mutation: null,
  },
  dns_neg_1bit_tamper: {
    id: "dns_neg_1bit_tamper",
    kernelFamily: "dns",
    label: "Negative Control: 1-bit opcode flip in dnsPtrLoopGateCodeBytes[0x01] (0x8b -> 0x8a)",
    symbol: "noble_dns_ptr_loop_gate",
    nssaPath: "kernels/parse/dns_wire_parse.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleReflectiveParseByteProof.lean",
    defName: "dnsPtrLoopGateCodeBytes",
    progName: null,
    certName: "dnsPtrLoopGateCert",
    planName: null,
    staticStackBytes: 8,
    isaRequired: "x86_64",
    dossierRel: PARSE_DNS_DOSSIER_REL,
    preconditions: {
      min_buffer_bytes: { ctx: 128, io: 512 },
      max_input_bytes: 512,
      required_alignment_bytes: 1,
      required_isa: ["x86_64"],
      disjoint_buffers: true,
      custom_predicates: ["op_eq_1_else_neg44", "len_in_12_512_else_neg1"],
    },
    capabilities: ["parse.rfc1035.dns_wire"],
    allowed_clobbers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
    mutation: { kind: "flip_bit", offset: 0x01, xor_mask: 0x01 },
  },
});

export const ALL_KERNEL_PROFILES = Object.freeze({
  ...POLY1305_KERNEL_PROFILES,
  ...BLAKE3_KERNEL_PROFILES,
  ...PARSE_KERNEL_PROFILES,
});

export function getProfile(profileId) {
  const p = ALL_KERNEL_PROFILES[profileId];
  if (!p) {
    throw new Error(
      `Unknown RSI profile '${profileId}'; expected one of: ${Object.keys(ALL_KERNEL_PROFILES).join(", ")}`,
    );
  }
  return p;
}

function extractLeanByteChunks(leanAbs, defName) {
  const src = fs.readFileSync(leanAbs, "utf8");
  const markers = [
    `def ${defName} : List (List Nat) :=`,
    `def ${defName} : List UInt8 :=`,
  ];
  for (const marker of markers) {
    const idx = src.indexOf(marker);
    if (idx !== -1) {
      const tail = src.slice(idx + marker.length);
      const open = tail.indexOf("[");
      if (open === -1) throw new Error(`Missing '[' after '${marker}' in ${leanAbs}`);
      let depth = 0;
      let end = -1;
      for (let i = open; i < tail.length; i++) {
        const ch = tail[i];
        if (ch === "[") depth++;
        else if (ch === "]") {
          depth--;
          if (depth === 0) {
            end = i + 1;
            break;
          }
        }
      }
      if (end === -1) throw new Error(`Unclosed '[' after '${marker}' in ${leanAbs}`);
      const body = tail.slice(open, end).replace(/--[^\n]*/g, "");
      const nums = body.match(/0x[0-9a-fA-F]+|\b\d+\b/g) || [];
      const bytes = nums.map((tok) => {
        const v = tok.startsWith("0x") || tok.startsWith("0X") ? parseInt(tok, 16) : parseInt(tok, 10);
        if (!Number.isInteger(v) || v < 0 || v > 255) {
          throw new Error(`Invalid byte literal '${tok}' in ${defName} (${leanAbs})`);
        }
        return v;
      });
      if (bytes.length === 0) throw new Error(`Empty byte list in ${defName} (${leanAbs})`);
      return bytes;
    }
  }
  return extractLeanChunks(leanAbs, defName);
}

export function materializeProfile(profileId) {
  const profile = getProfile(profileId);
  const leanAbs = path.join(REPO_ROOT, profile.leanPath);
  const rawBytes = extractLeanByteChunks(leanAbs, profile.defName);
  const bytes = Buffer.from(rawBytes);
  if (profile.mutation?.kind === "flip_bit") {
    const { offset, xor_mask } = profile.mutation;
    if (offset < 0 || offset >= bytes.length) {
      throw new Error(`Invalid flip_bit offset ${offset} for ${profileId} (len=${bytes.length})`);
    }
    bytes[offset] ^= xor_mask;
  }
  const src = fs.readFileSync(leanAbs, "utf8");
  let stackBoundBytes;
  if (Number.isInteger(profile.staticStackBytes)) {
    stackBoundBytes = profile.staticStackBytes;
  } else {
    const directStackRe = new RegExp(`def\\s+${profile.progName}\\s*:\\s*Nat\\s*:=\\s*(\\d+)`);
    const directStackMatch = src.match(directStackRe);
    stackBoundBytes = directStackMatch
      ? parseInt(directStackMatch[1], 10)
      : extractLeanStaticStackBound(leanAbs, profile.progName, profile.planName ?? null);
  }
  const nssaBytes = fs.readFileSync(path.join(REPO_ROOT, profile.nssaPath));
  return {
    ...profile,
    bytes,
    sizeBytes: bytes.length,
    stackBoundBytes,
    artifactBlake3: blake3Hex(bytes),
    nssaBlake3: blake3Hex(nssaBytes),
  };
}

export function ensureZen5ScreenBin(outRoot) {
  const binDir = path.join(outRoot, "bin");
  fs.mkdirSync(binDir, { recursive: true });
  const binPath = path.join(binDir, "zen5_rsi_screen");
  const refObjPath = path.join(binDir, "clang_blake3_ref.o");
  const polyRefObjPath = path.join(binDir, "clang_poly1305_ref.o");
  const srcPath = path.join(FACTORY_DIR, "zen5_rsi_screen.c");
  const refSrcPath = path.join(FACTORY_DIR, "clang_blake3_ref.c");
  const polyRefSrcPath = path.join(FACTORY_DIR, "clang_poly1305_ref.c");
  const needBuild =
    !fs.existsSync(binPath) ||
    !fs.existsSync(refObjPath) ||
    !fs.existsSync(polyRefObjPath) ||
    fs.statSync(srcPath).mtimeMs > fs.statSync(binPath).mtimeMs ||
    fs.statSync(refSrcPath).mtimeMs > fs.statSync(binPath).mtimeMs ||
    fs.statSync(polyRefSrcPath).mtimeMs > fs.statSync(binPath).mtimeMs;
  if (needBuild) {
    const clang = findClangBin();
    const tmpB3 = `${refObjPath}.tmp.${process.pid}`;
    const tmpPoly = `${polyRefObjPath}.tmp.${process.pid}`;
    const tmpBin = `${binPath}.tmp.${process.pid}`;
    const refRes = spawnSync(
      clang,
      ["-std=c99", "-O3", "-march=native", "-Wall", "-Wextra", "-Werror", "-c", refSrcPath, "-o", tmpB3],
      { encoding: "utf8", env: { ...process.env, NIX_ENFORCE_NO_NATIVE: "0" } },
    );
    if (refRes.status !== 0) {
      throw new Error(`Failed compiling clang_blake3_ref.c:\n${refRes.stdout}\n${refRes.stderr}`);
    }
    fs.renameSync(tmpB3, refObjPath);
    const polyRes = spawnSync(
      clang,
      ["-std=c99", "-O3", "-march=native", "-Wall", "-Wextra", "-Werror", "-c", polyRefSrcPath, "-o", tmpPoly],
      { encoding: "utf8", env: { ...process.env, NIX_ENFORCE_NO_NATIVE: "0" } },
    );
    if (polyRes.status !== 0) {
      throw new Error(`Failed compiling clang_poly1305_ref.c:\n${polyRes.stdout}\n${polyRes.stderr}`);
    }
    fs.renameSync(tmpPoly, polyRefObjPath);
    const res = spawnSync(
      clang,
      ["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", srcPath, refObjPath, polyRefObjPath, "-o", tmpBin],
      { encoding: "utf8" },
    );
    if (res.status !== 0) {
      throw new Error(`Failed compiling zen5_rsi_screen.c:\n${res.stdout}\n${res.stderr}`);
    }
    fs.renameSync(tmpBin, binPath);
  }
  return binPath;
}

export function ensureZen5GateScreenBin(outRoot) {
  const binDir = path.join(outRoot, "bin");
  fs.mkdirSync(binDir, { recursive: true });
  const binPath = path.join(binDir, "zen5_gate_screen");
  const refObjPath = path.join(binDir, "clang_gate_ref.o");
  const srcPath = path.join(FACTORY_DIR, "zen5_gate_screen.c");
  const refSrcPath = path.join(FACTORY_DIR, "clang_gate_ref.c");
  const needBuild =
    !fs.existsSync(binPath) ||
    !fs.existsSync(refObjPath) ||
    fs.statSync(srcPath).mtimeMs > fs.statSync(binPath).mtimeMs ||
    fs.statSync(refSrcPath).mtimeMs > fs.statSync(binPath).mtimeMs;
  if (needBuild) {
    const clang = findClangBin();
    const tmpObj = `${refObjPath}.tmp.${process.pid}`;
    const tmpBin = `${binPath}.tmp.${process.pid}`;
    const refRes = spawnSync(
      clang,
      ["-std=c99", "-O3", "-march=native", "-Wall", "-Wextra", "-Werror", "-c", refSrcPath, "-o", tmpObj],
      { encoding: "utf8", env: { ...process.env, NIX_ENFORCE_NO_NATIVE: "0" } },
    );
    if (refRes.status !== 0) {
      throw new Error(`Failed compiling clang_gate_ref.c:\n${refRes.stdout}\n${refRes.stderr}`);
    }
    fs.renameSync(tmpObj, refObjPath);
    const res = spawnSync(
      clang,
      ["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", srcPath, refObjPath, "-o", tmpBin],
      { encoding: "utf8" },
    );
    if (res.status !== 0) {
      throw new Error(`Failed compiling zen5_gate_screen.c:\n${res.stdout}\n${res.stderr}`);
    }
    fs.renameSync(tmpBin, binPath);
  }
  return binPath;
}

export function ensureZen5ParseScreenBin(outRoot) {
  const binDir = path.join(outRoot, "bin");
  fs.mkdirSync(binDir, { recursive: true });
  const binPath = path.join(binDir, "zen5_parse_screen");
  const refObjPath = path.join(binDir, "clang_utf8_ref.o");
  const srcPath = path.join(FACTORY_DIR, "zen5_parse_screen.c");
  const refSrcPath = path.join(FACTORY_DIR, "clang_utf8_ref.c");
  const needBuild =
    !fs.existsSync(binPath) ||
    !fs.existsSync(refObjPath) ||
    fs.statSync(srcPath).mtimeMs > fs.statSync(binPath).mtimeMs ||
    fs.statSync(refSrcPath).mtimeMs > fs.statSync(binPath).mtimeMs;
  if (needBuild) {
    const clang = findClangBin();
    const tmpObj = `${refObjPath}.tmp.${process.pid}`;
    const tmpBin = `${binPath}.tmp.${process.pid}`;
    const refRes = spawnSync(
      clang,
      ["-std=c99", "-O3", "-march=native", "-Wall", "-Wextra", "-Werror", "-c", refSrcPath, "-o", tmpObj],
      { encoding: "utf8", env: { ...process.env, NIX_ENFORCE_NO_NATIVE: "0" } },
    );
    if (refRes.status !== 0) {
      throw new Error(`Failed compiling clang_utf8_ref.c:\n${refRes.stdout}\n${refRes.stderr}`);
    }
    fs.renameSync(tmpObj, refObjPath);
    const res = spawnSync(
      clang,
      ["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", srcPath, refObjPath, "-o", tmpBin],
      { encoding: "utf8" },
    );
    if (res.status !== 0) {
      throw new Error(`Failed compiling zen5_parse_screen.c:\n${res.stdout}\n${res.stderr}`);
    }
    fs.renameSync(tmpBin, binPath);
  }
  return binPath;
}

export function findNobleLowerBin() {
  if (process.env.NOBLE_LOWER_BIN && fs.existsSync(process.env.NOBLE_LOWER_BIN)) {
    return process.env.NOBLE_LOWER_BIN;
  }
  const home = process.env.HOME || "";
  const candidates = [
    process.env.CARGO_TARGET_DIR && path.join(process.env.CARGO_TARGET_DIR, "release", "noble-lower"),
    process.env.CARGO_TARGET_DIR && path.join(process.env.CARGO_TARGET_DIR, "debug", "noble-lower"),
    path.join(REPO_ROOT, "target", "release", "noble-lower"),
    path.join(REPO_ROOT, "target", "debug", "noble-lower"),
    home && path.join(home, ".cargo-target", "release", "noble-lower"),
    home && path.join(home, ".cargo-target", "debug", "noble-lower"),
  ].filter((c) => Boolean(c) && fs.existsSync(c));
  if (candidates.length > 0) {
    candidates.sort((a, b) => fs.statSync(b).mtimeMs - fs.statSync(a).mtimeMs);
    return candidates[0];
  }
  throw new Error("noble-lower binary not found");
}

export function findSqlite3Bin() {
  if (process.env.SQLITE3_BIN && fs.existsSync(process.env.SQLITE3_BIN)) {
    return process.env.SQLITE3_BIN;
  }
  const which = spawnSync("which", ["sqlite3"], { encoding: "utf8" });
  if (which.status === 0 && which.stdout.trim()) {
    return which.stdout.trim();
  }
  const nixCandidates = [
    "/nix/store/24gq3bi2yzf7g386p5j32mn78hhanf49-sqlite-3.53.3-bin/bin/sqlite3",
    "/nix/store/iy2zkfn4l0w24xabv6ryi0vh7bpjvqm6-sqlite-3.53.3-bin/bin/sqlite3",
    "/run/current-system/sw/bin/sqlite3",
  ];
  for (const c of nixCandidates) {
    if (fs.existsSync(c)) return c;
  }
  return null;
}

export function currentGitCommit() {
  const res = spawnSync("git", ["rev-parse", "HEAD"], { cwd: REPO_ROOT, encoding: "utf8" });
  return res.status === 0 ? res.stdout.trim() : "unknown";
}

export function makeDeterministicFactorySigner() {
  const treeI = Uint8Array.from({ length: 16 }, (_, i) => (0x31 + i) & 0xff);
  const seed = Uint8Array.from({ length: 32 }, (_, i) => (0x77 + i * 3) & 0xff);
  return new TestLmsSigner(treeI, seed);
}

export function parseCliArgs(argv) {
  const out = {};
  for (let i = 0; i < argv.length; i++) {
    const tok = argv[i];
    if (tok.startsWith("--")) {
      const key = tok.slice(2);
      const next = argv[i + 1];
      if (next !== undefined && !next.startsWith("--")) {
        out[key] = next;
        i++;
      } else {
        out[key] = true;
      }
    }
  }
  return out;
}

export function toRepoRelativeOrBasename(absPath) {
  const rel = path.relative(REPO_ROOT, absPath);
  if (rel && !rel.startsWith("..") && !path.isAbsolute(rel)) {
    return rel.replace(/\\/g, "/");
  }
  return path.basename(absPath);
}
