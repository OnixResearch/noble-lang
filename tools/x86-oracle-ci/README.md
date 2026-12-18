# Noble Isolated Non-TCB x86-64 Differential Oracle (`tools/x86-oracle-ci/`)

Offline, strictly non-TCB Lean 4.35.0 differential decoder, cross-vendor encoding
portability checker (`portableEncodings`), and single-instruction semantic step
oracle shimmed from Apache-2.0 `x86-model/x86/lean` (see `LICENSE` and `NOTICE`).

## Explicit Honest Role & Trust Boundaries

Every report emitted by this tool carries the fixed, explicit declaration:

```json
{
  "role": "offline_non_tcb_differential_oracle",
  "replaces_silicon_fuzzing": false,
  "replaces_lean_proofs": false,
  "tcb_loc": 0,
  "evidence_mode": "manual_only"
}
```

1. **Hard Guard #1 — Strict TCB Isolation (`0` TCB LOC):**
   - Lives exclusively under `tools/x86-oracle-ci/`.
   - Never imported by `verification/gpu-lower/proofs/`, `crates/noble-pcc/`,
     `crates/noble-pcc-core/`, or `crates/noble-witness-check/`.
   - Verified automatically on every run (`[GUARD-1 ISOLATION]`).
2. **Hard Guard #2 — `manual`-Only Evidence Lock (Compile-Time + Static + Runtime):**
   - `X86.Chip.*` (`measured` chip-specific profiles) is completely absent from this tree.
   - `X86/Config/Profile.lean` removes all narrowing combinators (`withExactTraps`,
     `withCurrentCode`, `withOrderedShootdowns`, `withOrderedStartup`).
   - `Oracle/ManualLock.lean` enforces a **compile-time Lean 4.35.0 elaborator check**
     (`#assert_manual_only_oracle_env`) that inspects the live Lean `Environment` and
     aborts compilation if any `X86.Chip.*`, `measured`, or `Profile.with*` declaration
     is present, paired with a closed single-variant `OracleEvidenceMode.manualOnly` type
     and a static source-tree scanner across all `X86/**/*.lean` modules.
3. **Hard Guard #3 — Single Pinned Lean 4.35.0 Toolchain & Zero In-Repo `.olean`s:**
   - Runs strictly on Noble's single pinned Lean 4.35.0 toolchain (never introduces a
     second Lean version).
   - `OracleBuild.lean` writes all temporary `.olean` artifacts to an explicit external
     `--out <external-olean-dir>` outside the repository (and refuses in-repo paths).

## Usage (Pure Lean 4.35.0, Zero `.sh`/`.py` Scripts)

Build all 155 shimmed `X86` + `Oracle` modules into an external `.olean` directory and
run the full Noble kernel audit + single-instruction step checks + fail-closed negative
controls:

```text
lean --run tools/x86-oracle-ci/OracleBuild.lean \
  --out /path/to/external-olean-dir \
  --jobs 8 \
  --run-audit
```

Audit an arbitrary hex machine-code sequence against the manual-only cross-vendor oracle:

```text
LEAN_PATH=/path/to/external-olean-dir \
  lean --run tools/x86-oracle-ci/OracleAudit.lean \
  --profile avx512 \
  --hex "62 f1 65 08 72 c3 10"
```

## Audited Noble Kernels & Fail-Closed Controls

- **`noble_blake3_compress` (427 B, AVX-512VL + AVX2):** `NobleBlake3FastByteProof.blake3CompressFastBytes`
- **`noble_blake3_v1_avx2` (473 B, AVX2):** `NobleBlake3FastByteProof.blake3CompressV1Bytes`
- **`noble_literal_find` (412 B, AVX2 + POPCNT):** `NobleLiteralFindAvx2ByteProof.literalFindAvx2Bytes`
- **`NobleMyersBytes` (1,917 B, scalar x86-64):** `NobleMyersBytes.image` (87 fragments)
- **`resp_index_lf_avx512` (191 B, AVX-512BW + BMI1/BMI2):** `X86_64RespIndexSem.respIndexLfAvx512Bytes`
- **`NobleExt2Ext3Bmi1Suite` (127 B):** `bswap16/32/64`, `rol64`, `imul-imm32`, 32-bit zero-extending ALU/shifts, AVX2 `vmovdqu`/`vpcmpeqb`/`vpmovmskb`/`vpaddq`/`vpxor`/`vpshufb`/`vzeroupper`, and BMI1 `tzcnt`/`andn`/`blsr`/`blsi` from `NobleNativeRefineExt2`, `NobleNativeRefineExt3`, and `X86_64EncodingDiff`.
- **Single-Instruction Semantic Steps (`Oracle/StepChecks.lean`):** 10 architectural register/SIMD step checks through `X86.Insn.*.run`.
- **Fail-Closed Negative Controls (`Oracle/NegativeControls.lean`):** 15 controls covering AMD erratum-1339 EVEX zeroing/broadcast prefixes, invalid/unmodelled opcodes, truncated instruction bytes, and forbidden `measured`/`with*` configs and source injections.
