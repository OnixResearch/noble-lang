#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};

use serde_json::Value;

use crate::mneme_vault;
use crate::util::{
    contains_nix_attr_word, ensure, extract_flake_checks_body, fail_with_violations, git_ls_files,
    is_executable_file, parse_no_args_help, repo_root, require_dir, require_file, run_capture,
    run_status, walk_files,
};
use crate::zero_posix::resolve_freestanding_clang;

const AGENTS_MD_MAX_BYTES: u64 = 22_000;
pub(crate) const PCC_PROD_LOC_CEILING: usize = 0;
pub const UNVERIFIED_TCB_PROD_LOC_CEILING: usize = 0;
pub const TCB_MAX_CODE_LINE_LEN: usize = 160;
pub const PCC_NON_WS_BYTES_CEILING: usize = 0;
pub const UNVERIFIED_TCB_NON_WS_BYTES_CEILING: usize = 0;
const UNVERIFIED_TCB_CRATE_SRC_DIRS: &[&str] = &[];
/// Fully Verus-verified (`verus --no-cheating`, `entire_crate=true`) `#![no_std]` TCB crates
/// whose source files remain continuously audited for anti-line-packing
/// (`max_code_line <= 160`, `line_packing == 0`) and protected from automated hook rewriting.
pub const VERUS_VERIFIED_TCB_CRATE_SRC_DIRS: &[&str] = &[
    "crates/noble-pcc-core/src",
    "crates/noble-pcc-elf-core/src",
    "crates/noble-verified-cores/src",
    "crates/noble-verify-core/src",
    "crates/noble-ssa-ast/src",
    "crates/noble-pcc/src",
    "crates/noble-witness-check/src",
];
/// Non-Verus TCB facade directories whose source files are continuously audited for
/// anti-line-packing (`max_code_line <= 160`, `line_packing == 0`) and protected from automated
/// hook rewriting (honestly separated from `VERUS_VERIFIED_TCB_CRATE_SRC_DIRS`).
pub const LINE_PACKING_AUDITED_NON_VERUS_DIRS: &[&str] = &["tools/noble-pcc-self/src"];
/// Irreducible POSIX/Linux OS syscall shell files isolated outside the `#![no_std]` Verus-verified
/// TCB libraries (`HostIoPort`, CLI dispatchers, `mmap`/`mprotect` RX seal). Openly disclosed,
/// ratcheted by `audited_os_syscall_shell_prod_loc`, and statically banned from containing crypto,
/// JSON/NDJSON/NLD1 parsing, or policy/admission verification logic.
pub const AUDITED_OS_SYSCALL_SHELL_FILES: &[&str] = &[
    "crates/noble-os-port/src/lib.rs",
    "crates/noble-pcc/bin/main.rs",
    "crates/noble-witness-check/bin/main.rs",
    "tools/noble-verify-abi/src/os_exec_memory.rs",
];
pub const AUDITED_OS_SYSCALL_SHELL_PROD_LOC_CEILING: usize = 533;
const OS_SYSCALL_SHELL_FORBIDDEN_SYMBOLS: &[&str] = &[
    "blake3::",
    "sha256",
    "shake256",
    "verify_lms_signature",
    "verify_lms_manifest_json",
    "serde_json",
    "parse_strict_json",
    "ExportDag",
    "verify_npkg_v3_and_admit",
    "verify_option_b_export(",
];
pub const TOOLS_DIR_CEILING: usize = 14;
pub const TOOLS_CRATE_MANIFEST_CEILING: usize = 9;
pub const WORKFLOW_NCL_CEILING: usize = 12;
pub const WORKFLOW_NESTED_NCL_CEILING: usize = 1;
const MJS_CEILING: usize = 0;

const GATE1_ALLOW_PATHS: &[&str] = &[
    "crates/noble-pcc/src",
    "crates/noble-pcc/tests/mlkem1024_option_b_proof.rs",
    "crates/noble-pcc/tests/mlkem1024_poly_option_b_proof.rs",
    "crates/noble-pcc/tests/mldsa87_option_b_proof.rs",
    "crates/noble-pcc/tests/mldsa87_poly_option_b_proof.rs",
    "crates/noble-pcc/tests/keccak_f1600_option_b_proof.rs",
    "crates/noble-pcc/tests/poly1305_option_b_proof.rs",
    "crates/noble-pcc/tests/poly1305_fast_byte_proof.rs",
    "crates/noble-pcc/tests/option_b_facade.rs",
    "crates/noble-pcc/tests/option_b_linked_callee_proof.rs",
    "crates/noble-pcc/tests/ct_leakage_and_isa_conformance.rs",
    "crates/noble-pcc/tests/anneal_preflight_boundary.rs",
    "crates/noble-pcc/tests/kernel_arena_exploits.rs",
    "crates/noble-pcc/tests/mean_bean_polyglot_probe.rs",
    "crates/noble-pcc/tests/option_b_streaming_ndjson.rs",
    "crates/noble-pcc/tests/chacha20_poly1305_e2e_proof.rs",
    "crates/noble-pcc/tests/cnsa2_e2e_composed_proofs.rs",
    "crates/noble-pcc/tests/sha3_shake_e2e_proof.rs",
    "crates/noble-pcc/tests/cnsa2_channel_e2e_proof.rs",
    "crates/noble-pcc/tests/smp_tso_spsc_e2e_proof.rs",
    "crates/noble-pcc/tests/smp_crypto_pipeline_e2e_proof.rs",
    "tools/noble-iroh-store/src",
    "tools/noble-iroh-store/tests",
    "tools/noble-chaoscontrol-dst/src",
    "tools/noble-human-signer/src",
    "tools/noble-pack/src",
    "crates/noble-pcc-elf-core/src",
    "crates/noble-pcc-core/src",
    "crates/noble-verified-cores/src",
    "crates/noble-verify-core/src",
    "crates/noble-verify-ext/src",
    "crates/noble-ssa-ast/src",
    "crates/noble-witness-check/src",
    "crates/noble-os-port/src",
    "crates/noble-pcc/bin/main.rs",
    "crates/noble-witness-check/bin/main.rs",
    "crates/noble-ssa/src/block_params.rs",
    "crates/noble-ssa/src/sw_merkle_bridge.rs",
    "crates/noble-embed/src",
    "crates/noble-ci-gates/src",
    "crates/noble-spec-dossier/src",
    "crates/noble-spec-dossier/tests",
    "crates/noble-tools/src",
    "crates/noble-tools/tests",
    "crates/noble-store-core/src",
    "crates/noble-store-core/tests",
    "crates/noble-workflow-tools/src",
    "crates/noble-workflow-tools/tests",
    "crates/noble-lower/src/bp_o1_dispatch.rs",
    "crates/noble-lower/src/store_world_regalloc.rs",
    "crates/noble-lower/src/store_world_superopt.rs",
    "crates/noble-lower/src/store_world_emit.rs",
    "crates/noble-lower/src/nssa_call_emit.rs",
    "crates/noble-lower/src/avx2_emit.rs",
    "crates/noble-lower/src/literal_find_avx2.rs",
    "crates/noble-lower/src/x86_typed.rs",
    "crates/noble-lower/tests/x86_typed_differential.rs",
    "crates/noble-lower/src/bin/noble-multi-isa.rs",
    "xtask/src",
];

const GATE2_CRATE_ROOTS: &[&str] = &[
    "crates/noble-pcc/src/lib.rs",
    "crates/noble-pcc/bin/main.rs",
    "crates/noble-witness-check/src/lib.rs",
    "crates/noble-witness-check/bin/main.rs",
    "crates/noble-os-port/src/lib.rs",
    "crates/noble-ssa-ast/src/lib.rs",
    "crates/noble-ssa/src/lib.rs",
    "crates/noble-lower/src/lib.rs",
    "crates/noble-lower/src/main.rs",
    "crates/noble-isa-lap/src/lib.rs",
    "crates/noble-verify-core/src/lib.rs",
    "crates/noble-verify-ext/src/lib.rs",
    "crates/noble-pcc-elf-core/src/lib.rs",
    "crates/noble-pcc-core/src/lib.rs",
    "crates/noble-verified-cores/src/lib.rs",
    "crates/noble-embed/src/lib.rs",
    "crates/noble-ci-gates/src/lib.rs",
    "crates/noble-ci-gates/src/main.rs",
    "crates/noble-spec-dossier/src/lib.rs",
    "crates/noble-spec-dossier/src/main.rs",
    "crates/noble-tools/src/lib.rs",
    "crates/noble-tools/src/main.rs",
    "crates/noble-workflow-tools/src/lib.rs",
    "crates/noble-workflow-tools/src/main.rs",
    "crates/noble-store-core/src/lib.rs",
    "xtask/src/lib.rs",
    "xtask/src/main.rs",
];

const REQUIRED_LEAN_FILES: &[&str] = &[
    "verification/gpu-lower/proofs/X86_64MemSem.lean",
    "verification/gpu-lower/proofs/X86_64LoopInv.lean",
    "verification/gpu-lower/proofs/X86_64VirtioDmaSem.lean",
    "verification/gpu-lower/proofs/X86_64CallLinkSem.lean",
    "verification/gpu-lower/proofs/X86_64ContractSwapSem.lean",
    "verification/gpu-lower/proofs/X86_64StoreWorldSem.lean",
    "verification/gpu-lower/proofs/X86_64RegAllocSem.lean",
    "verification/gpu-lower/proofs/NobleOsNonInterferenceSem.lean",
    "verification/gpu-lower/proofs/X86_64PageTableTsoSem.lean",
    "verification/gpu-lower/proofs/X86_64HardeningSem.lean",
    "verification/gpu-lower/proofs/FpgaRtlPipelineSem.lean",
    "verification/gpu-lower/proofs/NobleNvmeTransitionSpec.lean",
    "verification/gpu-lower/proofs/NobleGpuIpcNapiSpec.lean",
    "verification/gpu-lower/proofs/NobleBlockParamBvSem.lean",
    "verification/gpu-lower/proofs/NobleSpecializerRelSem.lean",
    "verification/gpu-lower/proofs/NobleRtlRecurrenceEquivSem.lean",
    "verification/gpu-lower/proofs/NoblePddbAeadSpec.lean",
    "verification/gpu-lower/proofs/NoblePtBootInitBridge.lean",
    "verification/gpu-lower/proofs/NobleBaoStreamSpec.lean",
    "verification/gpu-lower/proofs/NobleNvmeSsaRefinement.lean",
    "verification/gpu-lower/proofs/NobleNvmeConnectedE2E.lean",
    "verification/gpu-lower/proofs/NobleAuthorityInterfaceSem.lean",
    "verification/gpu-lower/proofs/X86_64RegAllocLinkedSem.lean",
    "verification/gpu-lower/proofs/NobleRegAllocTraceSem.lean",
    "verification/gpu-lower/proofs/NobleComposedNvmeAuthE2E.lean",
    "verification/gpu-lower/proofs/NobleNvmeQueueReflectiveSem.lean",
    "verification/gpu-lower/proofs/NobleGpuConnectedE2E.lean",
    "verification/gpu-lower/proofs/NobleRfc8439Sem.lean",
    "verification/gpu-lower/proofs/NoblePqcLmsSem.lean",
    "verification/gpu-lower/proofs/NobleMlKem1024Sem.lean",
    "verification/gpu-lower/proofs/NobleMlDsa87Sem.lean",
    "verification/gpu-lower/proofs/NobleOptionBTactics.lean",
    "verification/gpu-lower/proofs/NobleRfc8439LoopByteProof.lean",
    "verification/gpu-lower/proofs/NobleRfc8439FullAlgByteProof.lean",
    "verification/gpu-lower/proofs/NobleMlKem1024FullByteProof.lean",
    "verification/gpu-lower/proofs/NobleMlKem1024PolyFullByteProof.lean",
    "verification/gpu-lower/proofs/NobleMlDsa87FullByteProof.lean",
    "verification/gpu-lower/proofs/NobleMlDsa87PolyFullByteProof.lean",
    "verification/gpu-lower/proofs/NobleKeccakF1600FullByteProof.lean",
    "verification/gpu-lower/proofs/NoblePoly1305FullByteProof.lean",
    "verification/gpu-lower/proofs/NobleReflectiveRingSem.lean",
    "verification/gpu-lower/proofs/NobleChaCha20Poly1305E2E.lean",
    "verification/gpu-lower/proofs/NobleMlKem1024E2E.lean",
    "verification/gpu-lower/proofs/NobleMlDsa87E2E.lean",
    "verification/gpu-lower/proofs/NobleSha3ShakeE2E.lean",
    "verification/gpu-lower/proofs/NobleCnsa2ChannelE2E.lean",
    "verification/gpu-lower/proofs/NobleSmpTsoSpscE2E.lean",
    "verification/gpu-lower/proofs/NobleSmpCryptoPipelineE2E.lean",
    "verification/gpu-lower/proofs/X86_64RegAllocSuperoptSem.lean",
    "verification/gpu-lower/proofs/NobleBaseDefs.lean",
    "verification/gpu-lower/proofs/NobleReflectiveExecCertSem.lean",
    "verification/gpu-lower/proofs/NobleReflectiveCertDemo.lean",
    "verification/gpu-lower/proofs/NobleFipsAcvpCodecSem.lean",
    "verification/gpu-lower/proofs/NobleParseFastByteProof.lean",
    "verification/gpu-lower/proofs/NobleReflectiveParseByteProof.lean",
    "verification/gpu-lower/proofs/NobleFullParserRefinement.lean",
    "verification/gpu-lower/proofs/NobleProtocolSuccess.lean",
    "verification/gpu-lower/proofs/NobleFullParserExecution.lean",
    "verification/gpu-lower/proofs/NobleProtocolExecution.lean",
    "verification/gpu-lower/proofs/NobleProtocolVectors.lean",
    "verification/gpu-lower/proofs/NobleCtCfgEdge.lean",
    "verification/gpu-lower/proofs/NobleCtNonCall.lean",
    "verification/gpu-lower/proofs/NobleCtCallReturn.lean",
    "verification/gpu-lower/proofs/NobleCtComposition.lean",
    "verification/gpu-lower/proofs/NobleWholeProtocolCryptoByteProof.lean",
    "verification/gpu-lower/proofs/Aarch64Blake3ByteProof.lean",
    "verification/gpu-lower/proofs/X86_64FlagSafety.lean",
    "verification/gpu-lower/proofs/NobleRegionBridge.lean",
    "verification/gpu-lower/proofs/X86_64InclusiveAccounting.lean",
    "verification/gpu-lower/proofs/NobleLeakageContract.lean",
    "verification/gpu-lower/proofs/NobleRewriteTrace.lean",
    "verification/gpu-lower/proofs/NobleNssaVcGen.lean",
    "verification/gpu-lower/proofs/NobleModelMigrations.lean",
    "verification/gpu-lower/proofs/NobleE2ESpecToBytes.lean",
    "verification/gpu-lower/proofs/NobleProofChainAlgebra.lean",
    "verification/gpu-lower/proofs/NobleZeroTrustAutoOpt.lean",
    "verification/gpu-lower/proofs/NobleSystemMasterE2E.lean",
    "verification/gpu-lower/proofs/NobleFullParserUniversal.lean",
    "verification/gpu-lower/proofs/NobleLitFindFirstMatch.lean",
    "verification/gpu-lower/proofs/NobleAeadUniversalE2E.lean",
    "verification/gpu-lower/proofs/NobleCnsa2UniversalChannelE2E.lean",
    "verification/gpu-lower/proofs/Aarch64EncodingDiff.lean",
    "verification/gpu-lower/proofs/Aarch64LowerRefinement.lean",
    "verification/gpu-lower/proofs/NobleNativeRefineExt.lean",
    "verification/gpu-lower/proofs/NobleRewriteTraceSem.lean",
    "verification/gpu-lower/proofs/NobleRewriteTraceExt.lean",
    "verification/gpu-lower/proofs/StoreLinkedBaseSem.lean",
    "verification/gpu-lower/proofs/NobleCompanionLinkSoundSem.lean",
    "verification/gpu-lower/proofs/NobleOsRolesLoopSoundSem.lean",
    "verification/gpu-lower/proofs/NobleAffineConservationSem.lean",
    "verification/gpu-lower/proofs/NobleAeadStreamingUniversal.lean",
    "verification/gpu-lower/proofs/NobleFullParserRelocatable.lean",
    "verification/gpu-lower/proofs/NobleRoPtImmutabilitySem.lean",
    "verification/gpu-lower/proofs/LeanExportCicSpec.lean",
    "verification/gpu-lower/proofs/NobleAeadStreamingNative.lean",
    "verification/gpu-lower/proofs/NobleCtCompositionClosed.lean",
    "verification/gpu-lower/proofs/NobleFullParserShippedReloc.lean",
    "verification/gpu-lower/proofs/Aarch64Wave50Refinement.lean",
    "verification/gpu-lower/proofs/NobleNativeRefineExt2.lean",
    "verification/gpu-lower/proofs/NobleScalarLevComplete.lean",
    "verification/gpu-lower/proofs/NobleRtlNetlistExtract.lean",
    "verification/gpu-lower/proofs/NobleCoreWasmModuleSem.lean",
    "verification/gpu-lower/proofs/NobleLapSymbolicRoundtrip.lean",
    "verification/gpu-lower/proofs/NobleProtocolUniversal.lean",
    "verification/gpu-lower/proofs/Aarch64CryptoParseUniversal.lean",
    "verification/gpu-lower/proofs/NobleCorpusModularBridge.lean",
    "verification/gpu-lower/proofs/NobleEvidenceMonotonicity.lean",
    "verification/gpu-lower/proofs/NobleKernelFuelMonotonicity.lean",
    "verification/gpu-lower/proofs/NobleRewriteCtMonotonicity.lean",
    "verification/gpu-lower/proofs/NobleLifecycleMonotonicity.lean",
    "verification/gpu-lower/proofs/NobleStandardsSpecLib.lean",
    "verification/gpu-lower/proofs/Aarch64NativeRefine.lean",
    "verification/gpu-lower/proofs/Riscv64EncodingDiff.lean",
    "verification/gpu-lower/proofs/Riscv64LowerRefinement.lean",
    "verification/gpu-lower/proofs/IsaSailAslCorrespondence.lean",
    "verification/gpu-lower/proofs/NobleFastVcSound.lean",
    "verification/gpu-lower/proofs/NobleNativeRefineExt3.lean",
    "verification/gpu-lower/proofs/NobleZkAirSem.lean",
    "verification/gpu-lower/proofs/NobleCfgRegAllocValid.lean",
    "verification/gpu-lower/proofs/NobleAdler32Avx512ByteProof.lean",
    "verification/gpu-lower/proofs/NobleBlake3SuperoptByteProof.lean",
    "verification/gpu-lower/proofs/NobleLevenshteinSuperoptByteProof.lean",
    "verification/gpu-lower/proofs/NobleLiteralFindAvx2ByteProof.lean",
    "verification/gpu-lower/proofs/NobleLiteralFindAvx512ByteProof.lean",
    "verification/gpu-lower/proofs/NobleSelfFixedpointPccProof.lean",
    "verification/gpu-lower/proofs/NobleSelfTvCheckersByteProof.lean",
    "verification/gpu-lower/proofs/NoblePureMicroVmFastpathProof.lean",
    "verification/gpu-lower/proofs/NobleSqliteCoreByteProof.lean",
    "verification/gpu-lower/proofs/NoblePureSqliteNssaByteProof.lean",
    "verification/gpu-lower/proofs/NobleSqliteComposedNpkgV3Proof.lean",
    "verification/gpu-lower/proofs/NobleSqliteBehavioralRefineProof.lean",
    "verification/gpu-lower/proofs/NobleDogfoodSelfScanProof.lean",
    "verification/gpu-lower/proofs/FleetAntiLockoutProof.lean",
    "verification/gpu-lower/proofs/FleetMantleSealProof.lean",
    "verification/gpu-lower/proofs/FleetOnixMeshFsmProof.lean",
    "verification/gpu-lower/proofs/FleetQuorumAuthProof.lean",
    "verification/gpu-lower/proofs/FleetRisingTideProof.lean",
    "verification/gpu-lower/proofs/NobleUnivalentTransportSem.lean",
    "verification/gpu-lower/proofs/NobleOptPathGroupoidSem.lean",
    "verification/gpu-lower/proofs/NobleTwoLevelSpecSem.lean",
    "verification/gpu-lower/proofs/NobleKernelCheckRulesSound.lean",
    "verification/gpu-lower/proofs/AffineNoAliasSound.lean",
    "verification/gpu-lower/proofs/AsyncGpuRaceFreedom.lean",
    "verification/gpu-lower/proofs/EbpfXdpSem.lean",
    "verification/gpu-lower/proofs/NobleAarch64FleetByteProof.lean",
    "verification/gpu-lower/proofs/NobleAccBoundsSem.lean",
    "verification/gpu-lower/proofs/NobleAsn1DerByteProof.lean",
    "verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean",
    "verification/gpu-lower/proofs/NobleBlake3NpkgV3Contract.lean",
    "verification/gpu-lower/proofs/NobleParserGatesNpkgV3Contract.lean",
    "verification/gpu-lower/proofs/NobleUtf8NpkgV3Contract.lean",
    "verification/gpu-lower/proofs/NobleLmsNpkgV3Contract.lean",
    "verification/gpu-lower/proofs/NobleRfc8439NpkgV3Contract.lean",
    "verification/gpu-lower/proofs/NobleFips202NpkgV3Contract.lean",
    "verification/gpu-lower/proofs/NobleFips203NpkgV3Contract.lean",
    "verification/gpu-lower/proofs/NobleFips204NpkgV3Contract.lean",
    "verification/gpu-lower/proofs/NobleStoreDagCompositionProof.lean",
    "verification/gpu-lower/proofs/NobleOuroborosDagFunctor.lean",
    "verification/gpu-lower/proofs/NobleBlocksComplete.lean",
    "verification/gpu-lower/proofs/NobleCaFabricSound.lean",
    "verification/gpu-lower/proofs/NobleCborCanonByteProof.lean",
    "verification/gpu-lower/proofs/NobleCheckFreeCsrBfsE2E.lean",
    "verification/gpu-lower/proofs/NobleHintCutSem.lean",
    "verification/gpu-lower/proofs/NobleJsonPortableSem.lean",
    "verification/gpu-lower/proofs/NobleLinksetSem.lean",
    "verification/gpu-lower/proofs/NobleMyersComplete.lean",
    "verification/gpu-lower/proofs/NobleNativeBlocksBridge.lean",
    "verification/gpu-lower/proofs/NobleNttFastRegAllocByteProof.lean",
    "verification/gpu-lower/proofs/NobleOmniActorsSem.lean",
    "verification/gpu-lower/proofs/NobleOptionBDeltaDemo.lean",
    "verification/gpu-lower/proofs/NobleOsAstRefinementSem.lean",
    "verification/gpu-lower/proofs/NoblePackedRelPtrE2E.lean",
    "verification/gpu-lower/proofs/NobleProdStackV1Proof.lean",
    "verification/gpu-lower/proofs/NobleProtocolComplete.lean",
    "verification/gpu-lower/proofs/NobleSha3KeccakFastByteProof.lean",
    "verification/gpu-lower/proofs/NobleStandardsE2eBridge.lean",
    "verification/gpu-lower/proofs/NobleTensorErrorBounds.lean",
    "verification/gpu-lower/proofs/X86_64CheckEnvSem.lean",
    "verification/gpu-lower/proofs/X86_64EncodingDiff.lean",
    "verification/gpu-lower/proofs/X86_64StoreWorldSafeDiag.lean",
    "verification/gpu-lower/proofs/X86_64VirtioTxSem.lean",
    "verification/gpu-lower/proofs/NobleSqliteMemSemBridgeProof.lean",
    "verification/gpu-lower/proofs/FleetStoreWorldRefineProof.lean",
    "verification/gpu-lower/proofs/NobleAdler32SwarProof.lean",
    "verification/gpu-lower/proofs/NobleFullParserUniversalRelocProof.lean",
    "verification/gpu-lower/proofs/FleetX86_64ByteProof.lean",
    "verification/gpu-lower/proofs/NobleSqliteX86MemSemSimProof.lean",
    "verification/gpu-lower/proofs/NobleAdler32ScalarSwarByteProof.lean",
    "verification/gpu-lower/proofs/NobleFullParserSymbolicStepProof.lean",
    "verification/gpu-lower/proofs/NobleNativeRefineExt4.lean",
    "verification/gpu-lower/proofs/NobleNativeRefineExt5.lean",
    "verification/gpu-lower/proofs/NobleNativeRefineExt6.lean",
    "verification/gpu-lower/proofs/NobleByteArrayReflectSem.lean",
    "verification/gpu-lower/proofs/NobleCanonicalX86Sem.lean",
    "verification/gpu-lower/proofs/NobleCanonicalIsaBase.lean",
    "verification/gpu-lower/proofs/NobleLexicalBorrowSound.lean",
    "verification/gpu-lower/proofs/NobleParSplitMutSound.lean",
    "verification/gpu-lower/proofs/NoblePvhV13ByteProof.lean",
    "verification/gpu-lower/proofs/NobleRelEquivMultiIsa.lean",
    "verification/gpu-lower/proofs/NobleCanonicalDropInPacks.lean",
    "verification/gpu-lower/proofs/NoblePvhV13FunctionalRefineProof.lean",
];

const ZERO_POSIX_RUST_DIRS: &[&str] = &[
    "crates/noble-pcc-elf-core/src",
    "crates/noble-pcc-core/src",
    "crates/noble-ssa-ast/src",
    "crates/noble-verify-core/src",
    "crates/noble-verify-ext/src",
];

const ZERO_POSIX_RUST_FILES: &[&str] = &[
    "crates/noble-store-core/src/core.rs",
    "crates/noble-store-core/src/storage_port.rs",
    "crates/noble-embed/src/baremetal_hotswap.rs",
    "tools/noble-pack/src/elf.rs",
    "tools/noble-pack/src/format.rs",
    "tools/noble-pack/src/isa.rs",
    "tools/noble-pack/src/ports.rs",
    "tools/noble-execd/src/error.rs",
    "tools/noble-execd/src/ports.rs",
    "tools/noble-execd/src/rpc/protocol.rs",
    "tools/noble-human-signer/src/ports.rs",
];

const ZERO_POSIX_C_HEADERS: &[&str] = &[
    "tools/noble-pack/include/noble_npkg_core.h",
    "tools/noble-pack/include/noble_npkg_port_baremetal.h",
];

const NIX_STORE_ALLOWLIST: &[(&str, usize)] = &[];

pub const APPROVED_SCRIPT_ALLOWLIST: &[&str] = &[];

pub(crate) fn rel_str(root: &Path, path: &Path) -> String {
    let rel = path.strip_prefix(root).unwrap_or(path);
    let cow = rel.to_string_lossy();
    if cow.contains('\\') {
        cow.replace('\\', "/")
    } else {
        cow.into_owned()
    }
}

fn read_dir_paths(dir: &Path, err_prefix: &str) -> Result<Vec<PathBuf>, String> {
    fs::read_dir(dir)
        .map_err(|e| format!("{err_prefix}read_dir {} failed: {e}", dir.display()))?
        .map(|res| {
            res.map(|entry| entry.path())
                .map_err(|e| format!("{err_prefix}read_dir {} entry failed: {e}", dir.display()))
        })
        .collect()
}

fn is_ascii_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn is_unicode_word_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

fn collect_rs_under(dir: &Path) -> Result<Vec<PathBuf>, String> {
    let mut all = Vec::new();
    walk_files(dir, &mut all)?;
    all.retain(|p| p.extension().and_then(|s| s.to_str()) == Some("rs"));
    all.sort();
    Ok(all)
}

fn collect_crate_src_rs(root: &Path) -> Result<Vec<PathBuf>, String> {
    let crates_dir = root.join("crates");
    let mut out = Vec::new();
    require_dir(&crates_dir, "required workspace crates directory missing")?;
    let mut crate_dirs: Vec<PathBuf> = read_dir_paths(&crates_dir, "")?
        .into_iter()
        .filter(|p| p.is_dir())
        .collect();
    crate_dirs.sort();
    for cdir in crate_dirs {
        let src_dir = cdir.join("src");
        if src_dir.is_dir() {
            let mut files = collect_rs_under(&src_dir)?;
            out.append(&mut files);
        }
    }
    out.sort();
    if out.is_empty() {
        return Err("no Rust source files matched under crates/*/src/".to_string());
    }
    Ok(out)
}

fn fail_on_hits(hits: &[String], line_prefix: &str, err_msg: &str) -> Result<(), String> {
    if !hits.is_empty() {
        for h in hits {
            eprintln!("{line_prefix}{h}");
        }
        return Err(err_msg.to_string());
    }
    Ok(())
}

// ============================================================================
// Gate 1: Zero #[allow(...)] in hardened TCB/compiler/tool/test + xtask modules
// ============================================================================

fn gate1_zero_allow(root: &Path) -> Result<String, String> {
    let forbidden_prefix = concat!("#[", "allow(");
    let mut hits = Vec::new();
    let mut scanned = 0usize;
    for rel in GATE1_ALLOW_PATHS {
        let p = root.join(rel);
        let meta = fs::symlink_metadata(&p)
            .map_err(|e| format!("gate1 required path `{rel}` missing/unreadable: {e}"))?;
        if meta.file_type().is_symlink() {
            return Err(format!("gate1 required path `{rel}` must not be a symlink"));
        }
        let mut files = Vec::new();
        if meta.is_dir() {
            walk_files(&p, &mut files)?;
        } else if meta.is_file() {
            files.push(p);
        } else {
            return Err(format!(
                "gate1 required path `{rel}` is neither file nor directory"
            ));
        }
        scanned += files.len();
        scan_files_for_matching_lines(
            root,
            &files,
            "gate1",
            |line| line.trim_start().starts_with(forbidden_prefix),
            &mut hits,
        )?;
    }
    if scanned == 0 {
        return Err("gate1 scanned zero files".to_string());
    }
    fail_on_hits(
        &hits,
        "",
        "Found forbidden #[allow(...)] attribute in hardened TCB/compiler Rust modules",
    )?;
    Ok(
        "1/23 Zero #[allow(...)] attributes in hardened TCB/compiler/xtask Rust modules"
            .to_string(),
    )
}

// ============================================================================
// Gate 2: Every Rust workspace crate root enforces #![forbid(unsafe_code)]
// ============================================================================

fn gate2_forbid_unsafe(root: &Path) -> Result<String, String> {
    let mut missing = Vec::new();
    for rel in GATE2_CRATE_ROOTS {
        let p = root.join(rel);
        if !p.is_file() {
            eprintln!("  missing required crate root {rel}");
            missing.push((*rel).to_string());
            continue;
        }
        let text =
            fs::read_to_string(&p).map_err(|e| format!("failed to read {}: {e}", p.display()))?;
        if !text.contains("#![forbid(unsafe_code)]") {
            eprintln!("  missing #![forbid(unsafe_code)] in {rel}");
            missing.push((*rel).to_string());
        }
    }
    if GATE2_CRATE_ROOTS.is_empty() {
        return Err("gate2 crate root list is empty".to_string());
    }
    if !missing.is_empty() {
        return Err("Missing #![forbid(unsafe_code)] in workspace crate root".to_string());
    }
    Ok("2/23 All workspace crate roots enforce #![forbid(unsafe_code)]".to_string())
}

// ============================================================================
// Gate 3: Zero Deserialize derives on in-memory proof witness types
// ============================================================================

const VERIFIED_WITNESS_PREFIXES: &[&str] = &[
    "ImageRange",
    "ExecutableImage",
    "OleanBytes",
    "StaticPvhElf",
    "R5BootAudit",
    "SpecProfileManifest",
    "LmsDossierApproval",
    "LmsReceiptSignature",
    "LmsSignature",
    "ContractBinding",
    "PccAdmission",
    "BoundaryLedger",
    "WitnessCheck",
    "ManifestWitness",
    "ReceiptWitness",
    "PackageSoWitness",
    "OptionBExportWitness",
];

const EXACT_WITNESS_PREFIXES: &[&str] = &[
    "ReleaseReceipt",
    "ReleaseEvidence",
    "FormatValidatedUnreplayed",
    "LoaderImage",
    "RxRange",
    "AdmittedEntry",
    "AdmittedDispatchEntry",
    "AdmittedOsImage",
    "AdmittedCalleeOlean",
    "ReplayedKernelClaim",
    "BridgeAuditWitness",
    "ComposedNvmeBridgeReceipt",
    "RatchetVerdict",
    "CertifiedRootGraph",
    "CheckedOsNode",
    "SwImportId",
    "BoundaryAuditLedger",
    "OfflineBoundaryAuditReport",
    "PreflightReport",
    "CertifiedNativeRefineReceipt",
    "DesugaredRefinementSpec",
    "RefinementUpgradeCertificate",
    "RefinementSubtypeEdge",
    "LocalVcCheckReceipt",
    "AdmissionCapability",
    "ConsumerAuthorityToken",
    "WorldRootSnapshot",
    "SubgraphIndexReceipt",
    "ParetoCandidate",
    "ParetoCandidateReceipt",
    "EquivEdgeRecord",
    "EquivEdgeReceipt",
    "ReconcileReceipt",
];

fn is_forbidden_witness_type(ident: &str) -> bool {
    if ["Validated", "Checked"]
        .iter()
        .any(|p| ident.strip_prefix(p).is_some_and(|rest| !rest.is_empty()))
    {
        return true;
    }
    if let Some(rest) = ident.strip_prefix("Verified") {
        if VERIFIED_WITNESS_PREFIXES
            .iter()
            .any(|p| rest.starts_with(p))
        {
            return true;
        }
    }
    EXACT_WITNESS_PREFIXES.iter().any(|p| ident.starts_with(p))
}

fn advance_while(bytes: &[u8], pos: usize, pred: fn(u8) -> bool) -> usize {
    bytes
        .get(pos..)
        .and_then(|tail| tail.iter().position(|b| !pred(*b)))
        .map_or(bytes.len(), |d| pos + d)
}

pub fn skip_ascii_ws(bytes: &[u8], pos: usize) -> usize {
    advance_while(bytes, pos, |b| b.is_ascii_whitespace())
}

fn match_ws_separated_tokens(s: &str, mut pos: usize, tokens: &[&str]) -> Option<usize> {
    let bytes = s.as_bytes();
    for tok in tokens {
        pos = skip_ascii_ws(bytes, pos);
        if !s[pos..].starts_with(tok) {
            return None;
        }
        pos += tok.len();
    }
    Some(pos)
}

fn require_non_empty<T>(items: &[T], msg: impl FnOnce() -> String) -> Result<(), String> {
    if items.is_empty() {
        Err(msg())
    } else {
        Ok(())
    }
}

fn scan_files_for_matching_lines(
    root: &Path,
    files: &[PathBuf],
    gate: &str,
    pred: impl Fn(&str) -> bool,
    hits: &mut Vec<String>,
) -> Result<(), String> {
    for f in files {
        let text = fs::read_to_string(f)
            .map_err(|e| format!("{gate} failed reading {}: {e}", f.display()))?;
        for (idx, line) in text.lines().enumerate() {
            if pred(line) {
                hits.push(format!("{}:{}: {}", rel_str(root, f), idx + 1, line.trim()));
            }
        }
    }
    Ok(())
}

fn count_workflow_ncl_files(root: &Path, err_prefix: &str) -> Result<usize, String> {
    let wf_dir = root.join("workflows");
    if !wf_dir.is_dir() {
        return Ok(0);
    }
    Ok(read_dir_paths(&wf_dir, err_prefix)?
        .into_iter()
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("ncl"))
        .count())
}

fn count_nested_workflow_ncl_files(root: &Path, err_prefix: &str) -> Result<usize, String> {
    let wf_dir = root.join("workflows");
    if !wf_dir.is_dir() {
        return Ok(0);
    }
    let mut all_files = Vec::new();
    walk_files(&wf_dir, &mut all_files)
        .map_err(|e| format!("{err_prefix}failed walking {}: {e}", wf_dir.display()))?;
    Ok(all_files
        .into_iter()
        .filter(|p| {
            p.extension().and_then(|s| s.to_str()) == Some("ncl")
                && p.parent().is_some_and(|parent| parent != wf_dir)
        })
        .count())
}

fn push_retired_symbol_hits(
    rel: &str,
    src: &str,
    symbols: &[&str],
    code: &str,
    desc: &str,
    violations: &mut Vec<String>,
) {
    for sym in symbols {
        if src.contains(sym) {
            violations.push(format!("{code}: `{rel}` references {desc} `{sym}`"));
        }
    }
}

fn lean_ident_str(kind: &LeanTokKind) -> Option<&str> {
    match kind {
        LeanTokKind::Ident(s) | LeanTokKind::GuillemetIdent(s) => Some(s.as_str()),
        LeanTokKind::AtLBracket
        | LeanTokKind::LBracket
        | LeanTokKind::RBracket
        | LeanTokKind::LParen
        | LeanTokKind::RParen
        | LeanTokKind::LBrace
        | LeanTokKind::RBrace
        | LeanTokKind::Comma
        | LeanTokKind::Dot
        | LeanTokKind::Newline
        | LeanTokKind::Literal
        | LeanTokKind::Other(_) => None,
    }
}

fn scan_witness_deserialize(src: &str) -> Vec<String> {
    let mut hits = Vec::new();
    let bytes = src.as_bytes();
    let mut search_from = 0usize;

    while let Some(rel) = src[search_from..].find("#[derive(") {
        let start = search_from + rel;
        let inner_start = start + "#[derive(".len();
        search_from = inner_start;

        let Some(close_paren_rel) = src[inner_start..].find(')') else {
            break;
        };
        let close_paren = inner_start + close_paren_rel;
        if close_paren + 1 >= bytes.len() || bytes[close_paren + 1] != b']' {
            continue;
        }
        let derive_body = &src[inner_start..close_paren];
        if !derive_body.contains("Deserialize") {
            continue;
        }

        let mut pos = skip_ascii_ws(bytes, close_paren + 2);

        // Skip zero or more intervening `#[...]` attributes.
        while pos + 1 < bytes.len() && bytes[pos] == b'#' && bytes[pos + 1] == b'[' {
            let Some(end_bracket_rel) = src[pos + 2..].find(']') else {
                pos = bytes.len();
                break;
            };
            pos = skip_ascii_ws(bytes, pos + 2 + end_bracket_rel + 1);
        }

        // Expect `pub` + whitespace + (`struct` | `enum`) + whitespace + `<Ident>`.
        if !src[pos..].starts_with("pub") {
            continue;
        }
        pos += 3;
        let ws1_start = pos;
        pos = skip_ascii_ws(bytes, pos);
        if pos == ws1_start {
            continue;
        }
        if src[pos..].starts_with("struct") {
            pos += 6;
        } else if src[pos..].starts_with("enum") {
            pos += 4;
        } else {
            continue;
        }
        let ws2_start = pos;
        pos = skip_ascii_ws(bytes, pos);
        if pos == ws2_start {
            continue;
        }
        let ident_start = pos;
        pos = advance_while(bytes, pos, is_ascii_ident_byte);
        let ident = &src[ident_start..pos];
        if !ident.is_empty() && is_forbidden_witness_type(ident) {
            hits.push(ident.to_string());
        }
    }

    hits
}

fn gate3_zero_witness_deserialize(root: &Path) -> Result<String, String> {
    let paths = collect_crate_src_rs(root)?;
    if paths.is_empty() {
        return Err("ERROR: no Rust source files matched under crates/*/src/".to_string());
    }
    let mut hits = Vec::new();
    for p in paths {
        let src =
            fs::read_to_string(&p).map_err(|e| format!("failed to read {}: {e}", p.display()))?;
        let rel = rel_str(root, &p);
        for ty in scan_witness_deserialize(&src) {
            hits.push(format!("{rel}: {ty} derives Deserialize"));
        }
    }
    fail_on_hits(&hits, "", "Proof-witness Deserialize scan failed")?;
    Ok("3/23 Zero Deserialize derives on proof-witness types".to_string())
}

// ============================================================================
// Gate 4: Zero innerHTML / outerHTML / insertAdjacentHTML in /join/ peer UI
// ============================================================================

fn line_has_forbidden_dom_html(line: &str) -> bool {
    for (needle, follower) in [
        (".innerHTML", '='),
        (".outerHTML", '='),
        ("insertAdjacentHTML", '('),
    ] {
        let mut from = 0usize;
        while let Some(rel) = line[from..].find(needle) {
            let after = &line[from + rel + needle.len()..];
            if after.trim_start().starts_with(follower) {
                return true;
            }
            from += rel + needle.len();
        }
    }
    false
}

fn gate4_zero_join_dom_html(root: &Path) -> Result<String, String> {
    let join_dir = root.join("tools/noble-wasm-unikernel/join");
    if !join_dir.exists() {
        return Ok(
            "4/23 Zero innerHTML/outerHTML/insertAdjacentHTML (browser /join/ UI retired)"
                .to_string(),
        );
    }
    let mut files = Vec::new();
    walk_files(&join_dir, &mut files)?;
    if files.is_empty() {
        return Err("gate4 scanned zero files under tools/noble-wasm-unikernel/join/".to_string());
    }
    let mut hits = Vec::new();
    scan_files_for_matching_lines(
        root,
        &files,
        "gate4",
        line_has_forbidden_dom_html,
        &mut hits,
    )?;
    fail_on_hits(
        &hits,
        "",
        "Found forbidden DOM HTML interpolation in tools/noble-wasm-unikernel/join/",
    )?;
    Ok("4/23 Zero innerHTML/outerHTML/insertAdjacentHTML in /join/ peer UI".to_string())
}

// ============================================================================
// Gate 5: Loopback-only WAN guard active + zero committed .olean files
// ============================================================================

fn gate5_loopback_and_zero_oleans(root: &Path) -> Result<String, String> {
    let proofs_dir = root.join("verification/gpu-lower/proofs");
    let mut files = Vec::new();
    walk_files(&proofs_dir, &mut files)?;
    let olean_count = files
        .iter()
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("olean"))
        .count();
    if olean_count != 0 {
        return Err(format!(
            "Found {olean_count} .olean files in verification/gpu-lower/proofs/"
        ));
    }
    let sandbox_rs = root.join("crates/noble-workflow-tools/src/sandbox.rs");
    let sandbox_src = fs::read_to_string(&sandbox_rs)
        .map_err(|e| format!("gate5 failed reading {}: {e}", sandbox_rs.display()))?;
    if !sandbox_src.contains("E_WAN_LOOPBACK_ONLY") {
        return Err(
            "Missing E_WAN_LOOPBACK_ONLY guard in crates/noble-workflow-tools/src/sandbox.rs"
                .to_string(),
        );
    }
    Ok("5/23 Loopback-only WAN guard active & 0 .olean files in proofs/".to_string())
}

// ============================================================================
// Gate 6: Zero non-comment sorry/admit/native_decide/bv_decide + flake.nix sync
// ============================================================================

pub fn strip_lean_comments(src: &str) -> String {
    noble_ci_gates::source_strip::strip_comments(
        src,
        noble_ci_gates::source_strip::CommentSyntax::Lean,
        noble_ci_gates::source_strip::StringMaskMode::Preserve,
    )
}

pub fn scan_lean_forbidden_tokens(src: &str) -> Vec<String> {
    const FORBIDDEN: [&str; 4] = ["sorry", "admit", "native_decide", "bv_decide"];
    let cleaned = crate::util::strip_lean_comments_and_strings(src);
    let mut hits = Vec::new();
    let mut idx = 0usize;
    let chars: Vec<(usize, char)> = cleaned.char_indices().collect();

    while idx < chars.len() {
        let (byte_start, ch) = chars[idx];
        if is_unicode_word_char(ch) {
            let mut end_idx = idx + 1;
            while end_idx < chars.len() && is_unicode_word_char(chars[end_idx].1) {
                end_idx += 1;
            }
            let byte_end = if end_idx < chars.len() {
                chars[end_idx].0
            } else {
                cleaned.len()
            };
            let word = &cleaned[byte_start..byte_end];
            if FORBIDDEN.contains(&word) {
                hits.push(word.to_string());
            }
            idx = end_idx;
        } else {
            idx += 1;
        }
    }

    hits
}

fn extract_flake_tk_modules(flake_src: &str) -> Vec<String> {
    let mut mods = BTreeSet::new();
    let bytes = flake_src.as_bytes();
    let mut from = 0usize;
    while let Some(rel) = flake_src[from..].find("name") {
        let idx = from + rel;
        from = idx + 4;
        if idx > 0 && (is_ascii_ident_byte(bytes[idx - 1]) || bytes[idx - 1] == b'-') {
            continue;
        }
        let mut pos = skip_ascii_ws(bytes, idx + 4);
        if pos >= bytes.len() || bytes[pos] != b'=' {
            continue;
        }
        pos = skip_ascii_ws(bytes, pos + 1);
        if pos >= bytes.len() || bytes[pos] != b'"' {
            continue;
        }
        pos += 1;
        let mod_start = pos;
        if pos >= bytes.len() || !bytes[pos].is_ascii_uppercase() {
            continue;
        }
        pos = advance_while(bytes, pos + 1, is_ascii_ident_byte);
        let mod_end = pos;
        if mod_end - mod_start < 2 || pos >= bytes.len() || bytes[pos] != b'"' {
            continue;
        }
        pos = skip_ascii_ws(bytes, pos + 1);
        if pos < bytes.len() && bytes[pos] == b';' {
            mods.insert(flake_src[mod_start..mod_end].to_string());
        }
    }
    mods.into_iter().collect()
}

fn extract_flake_tk_defs(flake_src: &str) -> Vec<String> {
    let mut defs = BTreeSet::new();
    for line in flake_src.lines() {
        let trimmed = line.trim_start();
        let Some((lhs, rhs)) = trimmed.split_once('=') else {
            continue;
        };
        let attr = lhs.trim_end();
        if attr.is_empty()
            || !attr
                .bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
        {
            continue;
        }
        let rhs_trim = rhs.trim_start();
        if let Some(after) = rhs_trim.strip_prefix("mkLeanTripleKernelCheck") {
            let boundary_ok = after
                .as_bytes()
                .first()
                .map_or(true, |b| !is_ascii_ident_byte(*b));
            if boundary_ok {
                defs.insert(attr.to_string());
            }
        }
    }
    defs.into_iter().collect()
}

pub fn check_flake_lean_sync(flake_src: &str, required_set: &BTreeSet<String>) -> Vec<String> {
    let mut hits = Vec::new();
    let flake_tk_mods = extract_flake_tk_modules(flake_src);
    if flake_tk_mods.is_empty() {
        hits.push(
            "E_FLAKE_SYNC: zero mkLeanTripleKernelCheck modules found in flake.nix".to_string(),
        );
    }
    hits.extend(flake_tk_mods.iter().filter_map(|mod_name| {
        let rel_path = format!("verification/gpu-lower/proofs/{mod_name}.lean");
        (!required_set.contains(&rel_path)).then(|| {
            format!(
                "E_FLAKE_HYGIENE_DRIFT: flake.nix mkLeanTripleKernelCheck module `{mod_name}` missing from required_files"
            )
        })
    }));
    let tk_defs = extract_flake_tk_defs(flake_src);
    match extract_flake_checks_body(flake_src) {
        None => {
            hits.push(
                "E_FLAKE_SYNC: could not locate checks.${system} block in flake.nix".to_string(),
            );
        }
        Some(checks_body) => {
            for tk_attr in &tk_defs {
                if !contains_nix_attr_word(checks_body, tk_attr) {
                    hits.push(format!(
                        "E_FLAKE_CHECK_UNEXPORTED: `{tk_attr}` defined via mkLeanTripleKernelCheck is missing from checks.${{system}}"
                    ));
                }
            }
        }
    }
    hits
}

fn gate6_lean_proofs_and_flake_sync(root: &Path) -> Result<String, String> {
    let mut hits = Vec::new();
    let required_set: BTreeSet<String> = REQUIRED_LEAN_FILES
        .iter()
        .map(|s| (*s).to_string())
        .collect();

    for lf in REQUIRED_LEAN_FILES {
        if !root.join(lf).exists() {
            hits.push(format!("MISSING required canonical Lean module: {lf}"));
        }
    }

    let flake_path = root.join("flake.nix");
    if !flake_path.exists() {
        hits.push("MISSING flake.nix for Lean triple-kernel sync check".to_string());
    } else {
        let flake_src = fs::read_to_string(&flake_path)
            .map_err(|e| format!("failed to read flake.nix: {e}"))?;
        hits.extend(check_flake_lean_sync(&flake_src, &required_set));
    }

    let mut all_proof_files: BTreeSet<String> = required_set.clone();
    let proofs_dir = root.join("verification/gpu-lower/proofs");
    require_dir(&proofs_dir, "required Lean proofs directory missing")?;
    for p in read_dir_paths(&proofs_dir, "")? {
        if p.is_file() && p.extension().and_then(|s| s.to_str()) == Some("lean") {
            all_proof_files.insert(rel_str(root, &p));
        }
    }

    if all_proof_files.len() < REQUIRED_LEAN_FILES.len() {
        hits.push(format!(
            "UNEXPECTEDLY FEW Lean proof files: {}",
            all_proof_files.len()
        ));
    }

    for lf in &all_proof_files {
        let full = root.join(lf);
        if !full.exists() {
            continue;
        }
        let src = fs::read_to_string(&full)
            .map_err(|e| format!("failed to read {}: {e}", full.display()))?;
        for tok in scan_lean_forbidden_tokens(&src) {
            hits.push(format!("{lf}: forbidden token `{tok}`"));
        }
    }

    fail_on_hits(
        &hits,
        "",
        "Canonical Lean sorry/admit/native_decide/bv_decide scan failed",
    )?;
    Ok(
        "6/23 Zero non-comment sorry/admit/native_decide/bv_decide across ALL Lean proofs in verification/gpu-lower/proofs/"
            .to_string(),
    )
}

// ============================================================================
// Gate 7: Mneme vault hygiene gate (in-process)
// ============================================================================

fn gate7_mneme_vault(root: &Path) -> Result<String, String> {
    if let Err(err) = mneme_vault::check_hygiene_only(root) {
        eprintln!("{err}");
        return Err("Mneme vault hygiene gate failed".to_string());
    }
    Ok("7/23 Mneme vault hygiene gate clean".to_string())
}

// ============================================================================
// Gate 8: Zero synthetic independent_kernel_verified: true in untrusted crates
// ============================================================================

fn line_has_synthetic_verified(line: &str) -> bool {
    let needle = "independent_kernel_verified";
    let code = line.split("//").next().unwrap_or(line);
    let mut from = 0usize;
    while let Some(rel) = code[from..].find(needle) {
        let idx = from + rel;
        let prev_ok = idx == 0 || !is_ascii_ident_byte(code.as_bytes()[idx - 1]);
        let after = &code[idx + needle.len()..];
        let next_ok = after
            .as_bytes()
            .first()
            .map_or(true, |b| !is_ascii_ident_byte(*b));
        if prev_ok && next_ok {
            let trimmed = after.trim_start();
            if !trimmed.starts_with("==")
                && !trimmed.starts_with("=>")
                && !trimmed.starts_with("!=")
            {
                if let Some(rest) = trimmed
                    .strip_prefix(':')
                    .or_else(|| trimmed.strip_prefix('='))
                {
                    let val = rest.trim_start();
                    let end = val
                        .find(|c: char| matches!(c, ',' | ';' | '}' | '\n'))
                        .unwrap_or(val.len());
                    let expr = val[..end].trim();
                    if expr != "false" && expr != "bool" {
                        return true;
                    }
                }
            }
        }
        from += rel + needle.len();
    }
    false
}

fn gate8_zero_synthetic_verified(root: &Path) -> Result<String, String> {
    let mut hits = Vec::new();
    for dir_rel in ["crates/noble-lower/src"] {
        let mut files = Vec::new();
        walk_files(&root.join(dir_rel), &mut files)?;
        if files.is_empty() {
            return Err(format!("gate8 scanned zero files under {dir_rel}"));
        }
        scan_files_for_matching_lines(
            root,
            &files,
            "gate8",
            line_has_synthetic_verified,
            &mut hits,
        )?;
    }
    fail_on_hits(
        &hits,
        "",
        "Untrusted noble-lower/noble-research must NEVER fabricate independent_kernel_verified: true",
    )?;
    Ok(
        "8/23 Zero synthetic independent_kernel_verified: true in untrusted crates/noble-lower/src/"
            .to_string(),
    )
}

// ============================================================================
// Gate 9: AGENTS.md rule-size ratchet <= 22,000 bytes
// ============================================================================

fn gate9_agents_md_size(root: &Path) -> Result<String, String> {
    let meta = fs::metadata(root.join("AGENTS.md"))
        .map_err(|e| format!("failed to stat AGENTS.md: {e}"))?;
    let bytes = meta.len();
    if bytes > AGENTS_MD_MAX_BYTES {
        return Err(format!(
            "AGENTS.md is {bytes} bytes (> 22,000-byte ratchet limit; trim or split long reference docs into docs/)"
        ));
    }
    Ok(format!(
        "9/23 AGENTS.md rule-size ratchet clean ({bytes} <= 22,000 bytes)"
    ))
}

// ============================================================================
// Gate 10: Downward production-LOC ceiling ratchet on crates/noble-pcc/src/
// ============================================================================

/// Rust-aware production-LOC counter (excludes `#[cfg(test)]` items via comment/string/raw-string
/// lexing, matching `scripts/check-tcb-hygiene.sh` bit-for-bit).
pub fn count_prod_loc(src: &str) -> (usize, usize) {
    let counts = noble_ci_gates::tcb_footprint::count_rust_loc(src);
    (counts.total_loc, counts.prod_loc)
}

fn measure_crate_src_prod_loc(root: &Path, rel_dir: &str) -> Result<(usize, usize, usize), String> {
    let paths = collect_rs_under(&root.join(rel_dir))?;
    if paths.is_empty() {
        return Err(format!(
            "ERROR: no Rust source files matched under {rel_dir}/"
        ));
    }
    let mut total_loc = 0usize;
    let mut prod_loc = 0usize;
    for p in &paths {
        let src =
            fs::read_to_string(p).map_err(|e| format!("failed to read {}: {e}", p.display()))?;
        let (t, pr) = count_prod_loc(&src);
        total_loc += t;
        prod_loc += pr;
    }
    Ok((prod_loc, total_loc, paths.len()))
}

pub fn check_unverified_tcb_prod_loc_ceiling(
    crate_prod_locs: &[(&str, usize)],
    ceiling: usize,
) -> Result<usize, String> {
    if crate_prod_locs.is_empty() {
        if ceiling == 0 {
            return Ok(0);
        }
        return Err(
            "E_UNVERIFIED_TCB_LOC_REGRESSION: zero unverified TCB crates supplied".to_string(),
        );
    }
    let mut total = 0usize;
    let mut parts = Vec::with_capacity(crate_prod_locs.len());
    for &(rel_dir, loc) in crate_prod_locs {
        if loc == 0 {
            return Err(format!(
                "E_UNVERIFIED_TCB_LOC_REGRESSION: required unverified TCB dir `{rel_dir}` measured 0 prod LOC"
            ));
        }
        total = total.saturating_add(loc);
        parts.push(format!("{rel_dir}={loc}"));
    }
    if total > ceiling {
        return Err(format!(
            "E_UNVERIFIED_TCB_LOC_REGRESSION: total unverified Rust TCB prod LOC {total} > ceiling {ceiling} ({})",
            parts.join(", ")
        ));
    }
    Ok(total)
}

pub(crate) fn measure_tcb_prod_loc_counts(root: &Path) -> Result<(usize, usize), String> {
    let mut pcc_prod_loc = 0usize;
    let mut unverified_total = 0usize;
    for &rel_dir in UNVERIFIED_TCB_CRATE_SRC_DIRS {
        let (pr, _t, _f) = measure_crate_src_prod_loc(root, rel_dir)?;
        if rel_dir == "crates/noble-pcc/src" {
            pcc_prod_loc = pr;
        }
        unverified_total = unverified_total
            .checked_add(pr)
            .ok_or_else(|| "unverified TCB prod LOC overflow".to_string())?;
    }
    Ok((pcc_prod_loc, unverified_total))
}

pub(crate) fn measure_audited_os_syscall_shell_prod_loc(root: &Path) -> Result<usize, String> {
    let mut total = 0usize;
    for &rel in AUDITED_OS_SYSCALL_SHELL_FILES {
        let full = root.join(rel);
        let src = fs::read_to_string(&full)
            .map_err(|e| format!("failed reading audited OS syscall shell {rel}: {e}"))?;
        let prod_code = strip_cfg_test_and_line_comments(&src);
        for &sym in OS_SYSCALL_SHELL_FORBIDDEN_SYMBOLS {
            if prod_code.contains(sym) {
                return Err(format!(
                    "E_OS_SHELL_LOGIC_LEAK: audited OS syscall shell `{rel}` must not contain verification/crypto/parsing logic `{sym}`"
                ));
            }
        }
        let (_tot, pr) = count_prod_loc(&src);
        total = total
            .checked_add(pr)
            .ok_or_else(|| "audited OS syscall shell prod LOC overflow".to_string())?;
    }
    Ok(total)
}

fn collect_tracked_first_lines(root: &Path) -> Result<Vec<(String, Option<String>)>, String> {
    let tracked = git_ls_files(root, &[])?;
    let mut entries = Vec::with_capacity(tracked.len());
    for rel in tracked {
        let full = root.join(&rel);
        let first_line = full.is_file().then(|| read_first_line(&full)).flatten();
        entries.push((rel, first_line));
    }
    Ok(entries)
}

pub(crate) fn measure_tracked_mjs_and_scripts(root: &Path) -> Result<(usize, usize), String> {
    let tracked_mjs = git_ls_files(root, &["*.mjs"])?;
    let entries = collect_tracked_first_lines(root)?;
    let script_count = match check_script_ratchet_entries(&entries) {
        Ok(n) => n,
        Err(v) => APPROVED_SCRIPT_ALLOWLIST.len().saturating_add(v.len()),
    };
    Ok((tracked_mjs.len(), script_count))
}

pub(crate) fn measure_tools_and_workflow_counts(
    root: &Path,
) -> Result<(usize, usize, usize, usize), String> {
    let tools_dir = root.join("tools");
    let mut top_dirs = 0usize;
    let mut crate_manifests = 0usize;
    for entry in fs::read_dir(&tools_dir)
        .map_err(|e| format!("read_dir {} failed: {e}", tools_dir.display()))?
    {
        let entry = entry.map_err(|e| format!("read_dir entry failed: {e}"))?;
        let name = entry.file_name().to_string_lossy().to_string();
        if name == "target" {
            continue;
        }
        let path = entry.path();
        let meta = fs::symlink_metadata(&path)
            .map_err(|e| format!("symlink_metadata {} failed: {e}", path.display()))?;
        if meta.is_dir() {
            top_dirs += 1;
            let manifest = path.join("Cargo.toml");
            if fs::symlink_metadata(&manifest).is_ok_and(|m| m.is_file()) {
                crate_manifests += 1;
            }
        }
    }
    let workflow_ncls = count_workflow_ncl_files(root, "")?;
    let workflow_nested_ncls = count_nested_workflow_ncl_files(root, "")?;
    Ok((
        top_dirs,
        crate_manifests,
        workflow_ncls,
        workflow_nested_ncls,
    ))
}

fn count_top_level_items_on_code_line(code_line: &str) -> usize {
    let trimmed = code_line.trim();
    if trimmed.is_empty() {
        return 0;
    }
    let bytes = trimmed.as_bytes();
    let mut count = 0usize;
    let mut i = 0usize;
    let mut prev_tok = "";
    while i < bytes.len() {
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let tok = &trimmed[start..i];
            let after = trimmed[i..].trim_start();
            let is_item = match tok {
                "struct" | "enum" | "trait" => true,
                "fn" => {
                    // Ignore `fn(` function-pointer types; require an identifier after `fn`.
                    after
                        .as_bytes()
                        .first()
                        .is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_')
                }
                "impl" => {
                    // Ignore `impl Trait` inside parameter/return/generic positions.
                    prev_tok.is_empty() || prev_tok == ";" || prev_tok == "}"
                }
                _ => false,
            };
            if is_item && prev_tok != "r#" {
                count += 1;
            }
            prev_tok = tok;
        } else if bytes[i] == b';' || bytes[i] == b'}' {
            prev_tok = if bytes[i] == b';' { ";" } else { "}" };
            i += 1;
        } else if bytes[i].is_ascii_whitespace() {
            i += 1;
        } else {
            prev_tok = "sym";
            i += 1;
        }
    }
    count
}

fn strip_leading_outer_attrs(mut s: &str) -> Option<&str> {
    loop {
        s = s.trim_start();
        if !s.starts_with("#[") {
            return Some(s);
        }
        let bytes = s.as_bytes();
        let mut depth = 0usize;
        let mut idx = 1usize;
        while idx < bytes.len() {
            match bytes[idx] {
                b'[' => depth = depth.saturating_add(1),
                b']' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        s = &s[idx + 1..];
                        break;
                    }
                }
                _ => {}
            }
            idx = idx.saturating_add(1);
        }
        if depth != 0 {
            return None;
        }
    }
}

fn is_single_line_mod_reexport(code_line: &str) -> bool {
    let Some(rest_after_attrs) = strip_leading_outer_attrs(code_line) else {
        return false;
    };
    let Some(after_mod) = rest_after_attrs.strip_prefix("pub mod ") else {
        return false;
    };
    let Some((mod_name, rest)) = after_mod.split_once(';') else {
        return false;
    };
    let mod_name = mod_name.trim();
    if mod_name.is_empty() || !mod_name.bytes().all(is_ascii_ident_byte) {
        return false;
    }
    let expected_reexport = format!("pub use {mod_name}::*;");
    rest.trim() == expected_reexport
}

fn doc_attr_starts_at(bytes: &[u8], classes: &[ByteClass], idx: usize) -> bool {
    if idx >= bytes.len() || classes[idx] != ByteClass::Code || bytes[idx] != b'#' {
        return false;
    }
    let mut p = idx.saturating_add(1);
    if p < bytes.len() && classes[p] == ByteClass::Code && bytes[p] == b'!' {
        p = p.saturating_add(1);
    }
    while p < bytes.len() && classes[p] == ByteClass::Code && bytes[p].is_ascii_whitespace() {
        p = p.saturating_add(1);
    }
    if p >= bytes.len() || classes[p] != ByteClass::Code || bytes[p] != b'[' {
        return false;
    }
    p = p.saturating_add(1);
    while p < bytes.len() && classes[p] == ByteClass::Code && bytes[p].is_ascii_whitespace() {
        p = p.saturating_add(1);
    }
    if p.saturating_add(3) > bytes.len() {
        return false;
    }
    if &bytes[p..p + 3] != b"doc"
        || classes[p] != ByteClass::Code
        || classes[p + 1] != ByteClass::Code
        || classes[p + 2] != ByteClass::Code
    {
        return false;
    }
    let after = p + 3;
    after == bytes.len() || !is_ascii_ident_byte(bytes[after])
}

struct DocAttrMaskState {
    in_doc_attr: bool,
    bracket_depth: usize,
    saw_open: bool,
}

impl DocAttrMaskState {
    fn step(&mut self, class: ByteClass, b: u8) {
        if class != ByteClass::Code {
            return;
        }
        match b {
            b'[' => {
                self.bracket_depth = self.bracket_depth.saturating_add(1);
                self.saw_open = true;
            }
            b']' => {
                self.bracket_depth = self.bracket_depth.saturating_sub(1);
                if self.saw_open && self.bracket_depth == 0 {
                    self.in_doc_attr = false;
                    self.saw_open = false;
                }
            }
            _ => {}
        }
    }
}

fn step_delim_stack(delim_stack: &mut Vec<u8>, b: u8, stmt_semicolons: &mut usize) {
    const MAX_DELIM_DEPTH: usize = 256;
    match b {
        b'[' | b'{' if delim_stack.len() < MAX_DELIM_DEPTH => delim_stack.push(b),
        b']' if delim_stack.last() == Some(&b'[') => {
            delim_stack.pop();
        }
        b'}' if delim_stack.last() == Some(&b'{') => {
            delim_stack.pop();
        }
        b';' if delim_stack.last() != Some(&b'[') => {
            *stmt_semicolons = stmt_semicolons.saturating_add(1);
        }
        _ => {}
    }
}

fn scan_integrity_line(
    src: &str,
    classes: &[ByteClass],
    line_start: usize,
    line_end: usize,
    max_stmt_semicolons: usize,
    doc_state: &mut DocAttrMaskState,
    delim_stack: &mut Vec<u8>,
) -> (usize, usize, usize) {
    let bytes = src.as_bytes();
    let mut non_ws_bytes = 0usize;
    let mut has_code = false;
    let mut has_literal = false;
    let mut has_doc_attr_on_line = doc_state.in_doc_attr;
    let mut in_lit_span = false;
    let mut stmt_semicolons = 0usize;
    let mut code_only = String::new();
    let mut collapsed_code = String::new();

    for idx in line_start..line_end {
        if !doc_state.in_doc_attr && doc_attr_starts_at(bytes, classes, idx) {
            doc_state.in_doc_attr = true;
            doc_state.bracket_depth = 0;
            doc_state.saw_open = false;
            has_doc_attr_on_line = true;
            in_lit_span = false;
            code_only.push(' ');
        }
        if doc_state.in_doc_attr {
            doc_state.step(classes[idx], bytes[idx]);
            continue;
        }
        let b = bytes[idx];
        match classes[idx] {
            ByteClass::Code => {
                in_lit_span = false;
                if !b.is_ascii_whitespace() {
                    non_ws_bytes = non_ws_bytes.saturating_add(1);
                    has_code = true;
                }
                step_delim_stack(delim_stack, b, &mut stmt_semicolons);
                code_only.push(b as char);
                collapsed_code.push(b as char);
            }
            ByteClass::Literal => {
                if !b.is_ascii_whitespace() {
                    non_ws_bytes = non_ws_bytes.saturating_add(1);
                }
                has_literal = true;
                code_only.push(' ');
                if !in_lit_span {
                    collapsed_code.push_str("\"\"");
                    in_lit_span = true;
                }
            }
            ByteClass::Comment => {
                in_lit_span = false;
                code_only.push(' ');
            }
        }
    }

    if !has_code {
        return (non_ws_bytes, 0, 0);
    }
    let eff_len = if !has_literal && !has_doc_attr_on_line {
        src[line_start..line_end].trim_end().chars().count()
    } else {
        collapsed_code.trim_end().chars().count()
    };
    let mut violations = usize::from(eff_len > TCB_MAX_CODE_LINE_LEN);
    let packed_stmts =
        stmt_semicolons > max_stmt_semicolons && !is_single_line_mod_reexport(&code_only);
    if count_top_level_items_on_code_line(&code_only) >= 2 || packed_stmts {
        violations = violations.saturating_add(1);
    }
    (non_ws_bytes, violations, eff_len)
}

fn measure_file_tcb_integrity_with_limit(
    src: &str,
    max_stmt_semicolons: usize,
) -> (usize, usize, usize) {
    let classes = rust_byte_classes(src);
    let bytes = src.as_bytes();
    let mut non_ws_bytes = 0usize;
    let mut violations = 0usize;
    let mut max_code_len = 0usize;
    let mut delim_stack: Vec<u8> = Vec::with_capacity(16);
    let mut doc_state = DocAttrMaskState {
        in_doc_attr: false,
        bracket_depth: 0,
        saw_open: false,
    };

    let mut line_start = 0usize;
    while line_start <= bytes.len() {
        let line_end = advance_while(bytes, line_start, |b| b != b'\n');
        let (nw, v, eff_len) = scan_integrity_line(
            src,
            &classes,
            line_start,
            line_end,
            max_stmt_semicolons,
            &mut doc_state,
            &mut delim_stack,
        );
        non_ws_bytes = non_ws_bytes.saturating_add(nw);
        violations = violations.saturating_add(v);
        max_code_len = max_code_len.max(eff_len);

        if line_end == bytes.len() {
            break;
        }
        line_start = line_end + 1;
    }

    (non_ws_bytes, violations, max_code_len)
}

pub fn measure_file_tcb_integrity(src: &str) -> (usize, usize, usize) {
    measure_file_tcb_integrity_with_limit(src, 1)
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum CodeTok<'a> {
    Ident(&'a str),
    Punct(u8),
}

fn tokenize_rust_code(src: &str) -> Vec<CodeTok<'_>> {
    let classes = rust_byte_classes(src);
    let bytes = src.as_bytes();
    let mut toks = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        if classes[i] != ByteClass::Code {
            i = i.saturating_add(1);
            continue;
        }
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i = i.saturating_add(1);
        } else if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < bytes.len() && classes[i] == ByteClass::Code && is_ascii_ident_byte(bytes[i])
            {
                i = i.saturating_add(1);
            }
            toks.push(CodeTok::Ident(&src[start..i]));
        } else {
            toks.push(CodeTok::Punct(b));
            i = i.saturating_add(1);
        }
    }
    toks
}

fn scan_outer_attr_tokens(toks: &[CodeTok<'_>], start: usize) -> (usize, bool) {
    let attr_start = start.saturating_add(2);
    let mut j = attr_start;
    let mut depth = 1usize;
    while j < toks.len() && depth > 0 {
        match toks[j] {
            CodeTok::Punct(b'[') => depth = depth.saturating_add(1),
            CodeTok::Punct(b']') => depth = depth.saturating_sub(1),
            _ => {}
        }
        j = j.saturating_add(1);
    }
    let inner = &toks[attr_start..j.saturating_sub(1)];
    let is_ghost = inner
        == [
            CodeTok::Ident("cfg"),
            CodeTok::Punct(b'('),
            CodeTok::Ident("verus_keep_ghost"),
            CodeTok::Punct(b')'),
        ];
    (j, is_ghost)
}

/// Returns `true` iff `lib_src` declares `mod <mod_stem>;` (or `pub mod <mod_stem>;`)
/// strictly under `#[cfg(verus_keep_ghost)]` at top level and contains no non-ghost-gated
/// module declaration for `<mod_stem>`.
fn lib_rs_declares_verus_keep_ghost_mod(lib_src: &str, mod_stem: &str) -> bool {
    let toks = tokenize_rust_code(lib_src);
    let mut i = 0usize;
    let mut brace_depth = 0usize;
    let mut saw_ghost_cfg = false;
    let mut found_ghost_mod = false;

    while i < toks.len() {
        if brace_depth == 0
            && toks.get(i) == Some(&CodeTok::Punct(b'#'))
            && toks.get(i + 1) == Some(&CodeTok::Punct(b'['))
        {
            let (next_i, is_ghost) = scan_outer_attr_tokens(&toks, i);
            saw_ghost_cfg |= is_ghost;
            i = next_i;
            continue;
        }

        if brace_depth == 0
            && toks[i] == CodeTok::Ident("mod")
            && toks.get(i + 1) == Some(&CodeTok::Ident(mod_stem))
            && toks.get(i + 2) == Some(&CodeTok::Punct(b';'))
        {
            if !saw_ghost_cfg {
                return false;
            }
            found_ghost_mod = true;
            saw_ghost_cfg = false;
            i = i.saturating_add(3);
            continue;
        }

        match toks[i] {
            CodeTok::Punct(b'{') => brace_depth = brace_depth.saturating_add(1),
            CodeTok::Punct(b'}') => {
                brace_depth = brace_depth.saturating_sub(1);
                if brace_depth == 0 {
                    saw_ghost_cfg = false;
                }
            }
            CodeTok::Punct(b';') if brace_depth == 0 => saw_ghost_cfg = false,
            _ => {}
        }
        i = i.saturating_add(1);
    }

    found_ghost_mod
}

/// Returns `true` iff `src` contains at least one `verus! { ... }` block and zero `fn <ident>`
/// declarations outside `verus! { ... }` blocks.
fn all_fns_inside_verus_macro(src: &str) -> bool {
    let toks = tokenize_rust_code(src);
    let mut brace_depth = 0usize;
    let mut verus_entry_depth: Option<usize> = None;
    let mut saw_verus_block = false;
    let mut i = 0usize;

    while i < toks.len() {
        if toks[i] == CodeTok::Ident("verus")
            && toks.get(i + 1) == Some(&CodeTok::Punct(b'!'))
            && toks.get(i + 2) == Some(&CodeTok::Punct(b'{'))
        {
            brace_depth = brace_depth.saturating_add(1);
            if verus_entry_depth.is_none() {
                verus_entry_depth = Some(brace_depth);
            }
            saw_verus_block = true;
            i = i.saturating_add(3);
            continue;
        }

        match toks[i] {
            CodeTok::Punct(b'{') => {
                brace_depth = brace_depth.saturating_add(1);
            }
            CodeTok::Punct(b'}') => {
                if verus_entry_depth == Some(brace_depth) {
                    verus_entry_depth = None;
                }
                brace_depth = brace_depth.saturating_sub(1);
            }
            CodeTok::Ident("fn") => {
                if let Some(CodeTok::Ident(_)) = toks.get(i + 1) {
                    if verus_entry_depth.is_none() {
                        return false;
                    }
                }
            }
            _ => {}
        }
        i = i.saturating_add(1);
    }

    saw_verus_block
}

/// Returns `true` iff `file` is a verified Verus ghost unit-proof module eligible for the
/// multi-byte setup-statement allowance (`max_stmt_semicolons = 5`):
/// 1. Enclosing directory `rel_dir` is strictly in `VERUS_VERIFIED_TCB_CRATE_SRC_DIRS`
///    (never `UNVERIFIED_TCB_CRATE_SRC_DIRS` or `LINE_PACKING_AUDITED_NON_VERUS_DIRS`).
/// 2. Direct child named `unit_proofs_*.rs`.
/// 3. Strictly `#[cfg(verus_keep_ghost)]`-gated in `<rel_dir>/lib.rs` (zero release `rustc`
///    compilation).
/// 4. Contains `verus! { ... }` and zero `fn` declarations outside `verus! { ... }`.
pub fn is_verus_ghost_unit_proof_file(root: &Path, rel_dir: &str, file: &Path, src: &str) -> bool {
    if !VERUS_VERIFIED_TCB_CRATE_SRC_DIRS.contains(&rel_dir) {
        return false;
    }
    let dir_path = root.join(rel_dir);
    if file.parent() != Some(dir_path.as_path()) {
        return false;
    }
    let Some(name) = file.file_name().and_then(|s| s.to_str()) else {
        return false;
    };
    if !(name.starts_with("unit_proofs_") && name.ends_with(".rs")) {
        return false;
    }
    let Some(stem) = file.file_stem().and_then(|s| s.to_str()) else {
        return false;
    };
    let Ok(lib_src) = fs::read_to_string(dir_path.join("lib.rs")) else {
        return false;
    };
    lib_rs_declares_verus_keep_ghost_mod(&lib_src, stem) && all_fns_inside_verus_macro(src)
}

pub(crate) fn measure_tcb_integrity_metrics(
    root: &Path,
) -> Result<(usize, usize, usize, usize), String> {
    let mut pcc_non_ws = 0usize;
    let mut total_non_ws = 0usize;
    let mut total_violations = 0usize;
    let mut max_code_line = 0usize;

    for (count_non_ws, allow_verus_ghost_unit_proofs, dirs) in [
        (true, false, UNVERIFIED_TCB_CRATE_SRC_DIRS),
        (false, true, VERUS_VERIFIED_TCB_CRATE_SRC_DIRS),
        (false, false, LINE_PACKING_AUDITED_NON_VERUS_DIRS),
    ] {
        for &rel_dir in dirs {
            for file in collect_rs_under(&root.join(rel_dir))? {
                let src = fs::read_to_string(&file)
                    .map_err(|e| format!("failed reading {}: {e}", file.display()))?;
                let max_semis = if allow_verus_ghost_unit_proofs
                    && is_verus_ghost_unit_proof_file(root, rel_dir, &file, &src)
                {
                    5
                } else {
                    1
                };
                let (nw, v, ml) = measure_file_tcb_integrity_with_limit(&src, max_semis);
                if count_non_ws {
                    if rel_dir == "crates/noble-pcc/src" {
                        pcc_non_ws = pcc_non_ws.saturating_add(nw);
                    }
                    total_non_ws = total_non_ws.saturating_add(nw);
                }
                total_violations = total_violations.saturating_add(v);
                max_code_line = max_code_line.max(ml);
            }
        }
    }

    for &rel_file in AUDITED_OS_SYSCALL_SHELL_FILES {
        let full = root.join(rel_file);
        let src = fs::read_to_string(&full)
            .map_err(|e| format!("failed reading audited OS syscall shell {rel_file}: {e}"))?;
        let (_nw, v, ml) = measure_file_tcb_integrity(&src);
        total_violations = total_violations.saturating_add(v);
        max_code_line = max_code_line.max(ml);
    }

    Ok((pcc_non_ws, total_non_ws, total_violations, max_code_line))
}

fn gate10_pcc_prod_loc(root: &Path) -> Result<String, String> {
    let (pcc_prod_loc, _) = measure_tcb_prod_loc_counts(root)?;
    let pcc_summary =
        format!("noble-pcc unverified_prod_loc={pcc_prod_loc} <= {PCC_PROD_LOC_CEILING}");
    if pcc_prod_loc > PCC_PROD_LOC_CEILING {
        eprintln!("  {pcc_summary}");
        return Err(format!(
            "noble-pcc production-LOC ceiling ratchet exceeded (ceiling={PCC_PROD_LOC_CEILING})"
        ));
    }

    let mut per_crate: Vec<(&str, usize)> = Vec::with_capacity(UNVERIFIED_TCB_CRATE_SRC_DIRS.len());
    for &rel_dir in UNVERIFIED_TCB_CRATE_SRC_DIRS {
        let (pr, _tot, _files) = measure_crate_src_prod_loc(root, rel_dir)?;
        per_crate.push((rel_dir, pr));
    }
    let unverified_total =
        check_unverified_tcb_prod_loc_ceiling(&per_crate, UNVERIFIED_TCB_PROD_LOC_CEILING)?;

    let os_shell_loc = measure_audited_os_syscall_shell_prod_loc(root)?;
    if os_shell_loc > AUDITED_OS_SYSCALL_SHELL_PROD_LOC_CEILING {
        return Err(format!(
            "E_OS_SHELL_LOC_REGRESSION: audited_os_syscall_shell_prod_loc={os_shell_loc} > ceiling={AUDITED_OS_SYSCALL_SHELL_PROD_LOC_CEILING}"
        ));
    }

    let (pcc_non_ws, unverified_non_ws, line_packing_violations, max_code_line) =
        measure_tcb_integrity_metrics(root)?;
    if line_packing_violations > 0 {
        return Err(format!(
            "E_TCB_LINE_PACKING_GAMING: detected {line_packing_violations} horizontally-packed or >{TCB_MAX_CODE_LINE_LEN}-char code line(s) in TCB crates (max_code_line={max_code_line}); run rustfmt — line-packing is forbidden"
        ));
    }
    if pcc_non_ws > PCC_NON_WS_BYTES_CEILING {
        return Err(format!(
            "E_TCB_NON_WS_BYTES_REGRESSION: noble-pcc non_ws_bytes={pcc_non_ws} > ceiling={PCC_NON_WS_BYTES_CEILING}"
        ));
    }
    if unverified_non_ws > UNVERIFIED_TCB_NON_WS_BYTES_CEILING {
        return Err(format!(
            "E_TCB_NON_WS_BYTES_REGRESSION: unverified_tcb_non_ws_bytes={unverified_non_ws} > ceiling={UNVERIFIED_TCB_NON_WS_BYTES_CEILING}"
        ));
    }

    Ok(format!(
        "10/23 Unverified Rust TCB production-LOC, non-ws-byte, audited OS syscall shell & anti-line-packing ratchets clean ({pcc_summary}; unverified_tcb_prod_loc={unverified_total} <= {UNVERIFIED_TCB_PROD_LOC_CEILING}; non_ws_bytes={unverified_non_ws} <= {UNVERIFIED_TCB_NON_WS_BYTES_CEILING}; audited_os_syscall_shell_prod_loc={os_shell_loc} <= {AUDITED_OS_SYSCALL_SHELL_PROD_LOC_CEILING}; line_packing=0, max_code_line={max_code_line} <= {TCB_MAX_CODE_LINE_LEN})"
    ))
}

// ============================================================================
// Gate 11: Zero-POSIX core source/header/tree ban & 3-target freestanding C99
// ============================================================================

/// What a byte of Rust source is, for gates that read Rust as text (audit F3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ByteClass {
    Code,
    /// `//` and nested `/* */` comments, doc comments included.
    Comment,
    /// String, raw string, byte string and char literals, quotes included.
    Literal,
}

fn ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Scans a nested 2-token block comment (`/* ... */` or `/- ... -/`) starting at
/// `after_open` (immediately after the opening delimiter), returning the index just past the
/// matching closing delimiter (or `tokens.len()` if unterminated) and the number of newline
/// tokens inside the comment.
pub(crate) fn scan_nested_block_comment_end<T: Copy + PartialEq>(
    tokens: &[T],
    after_open: usize,
    open: [T; 2],
    close: [T; 2],
    newline: T,
) -> (usize, usize) {
    let n = tokens.len();
    let mut depth = 1usize;
    let mut j = after_open;
    let mut newlines = 0usize;
    while j < n && depth > 0 {
        if j + 1 < n && tokens[j] == open[0] && tokens[j + 1] == open[1] {
            depth += 1;
            j += 2;
        } else if j + 1 < n && tokens[j] == close[0] && tokens[j + 1] == close[1] {
            depth -= 1;
            j += 2;
        } else {
            if tokens[j] == newline {
                newlines += 1;
            }
            j += 1;
        }
    }
    (j, newlines)
}

/// Classifies every byte of `src` as code, comment or literal. It understands `//` and nested
/// `/* */` comments, `"..."` with escapes, raw strings (`r#"..."#`, also `b`/`c`-prefixed),
/// and tells char literals (`'{'`, `'\''`, `'\u{7b}'`) from lifetimes and labels (`'a`), so a
/// `//` or a brace inside a literal is never read as code. Unterminated literals and comments
/// run to the end of the file.
pub(crate) fn rust_byte_classes(src: &str) -> Vec<ByteClass> {
    let b = src.as_bytes();
    let n = b.len();
    let mut out = vec![ByteClass::Code; n];
    let mut i = 0usize;
    let fill = |out: &mut [ByteClass], from: usize, to: usize, class: ByteClass| {
        for c in &mut out[from..to.min(n)] {
            *c = class;
        }
    };
    while i < n {
        let c = b[i];
        if c == b'/' && i + 1 < n && b[i + 1] == b'/' {
            let end = src[i..].find('\n').map_or(n, |p| i + p);
            fill(&mut out, i, end, ByteClass::Comment);
            i = end;
            continue;
        }
        if c == b'/' && i + 1 < n && b[i + 1] == b'*' {
            let (end, _) =
                scan_nested_block_comment_end(b, i + 2, [b'/', b'*'], [b'*', b'/'], b'\n');
            fill(&mut out, i, end, ByteClass::Comment);
            i = end;
            continue;
        }
        // Raw strings: `r"`, `r#"`, `br#"`, `cr#"` (the prefix must start a token).
        if c == b'r' {
            let prefix_start = if i > 0 && (b[i - 1] == b'b' || b[i - 1] == b'c') {
                i - 1
            } else {
                i
            };
            let starts_token = prefix_start == 0 || !ident_byte(b[prefix_start - 1]);
            let mut j = i + 1;
            while j < n && b[j] == b'#' {
                j += 1;
            }
            if starts_token && j < n && b[j] == b'"' {
                let hashes = j - i - 1;
                let mut close = None;
                let mut k = j + 1;
                while k < n {
                    if b[k] == b'"'
                        && b[k + 1..]
                            .iter()
                            .take(hashes)
                            .filter(|&&h| h == b'#')
                            .count()
                            == hashes
                    {
                        close = Some(k + 1 + hashes);
                        break;
                    }
                    k += 1;
                }
                let end = close.unwrap_or(n);
                fill(&mut out, i, end, ByteClass::Literal);
                i = end;
                continue;
            }
        }
        if c == b'"' {
            let mut j = i + 1;
            while j < n {
                match b[j] {
                    b'\\' => j += 2,
                    b'"' => {
                        j += 1;
                        break;
                    }
                    _ => j += 1,
                }
            }
            fill(&mut out, i, j, ByteClass::Literal);
            i = j;
            continue;
        }
        if c == b'\'' {
            // Char literal: `'\...'` or exactly one char then `'`; otherwise a lifetime/label.
            if i + 1 < n && b[i + 1] == b'\\' {
                let mut j = i + 2;
                if j < n {
                    j += 1; // the escaped byte (`'`, `\\`, `n`, `u`, `x`, ...)
                }
                while j < n && b[j] != b'\'' && b[j] != b'\n' {
                    j += 1;
                }
                let end = if j < n && b[j] == b'\'' { j + 1 } else { j };
                fill(&mut out, i, end, ByteClass::Literal);
                i = end;
                continue;
            }
            if let Some(ch) = src[i + 1..].chars().next() {
                let after = i + 1 + ch.len_utf8();
                if ch != '\'' && after < n && b[after] == b'\'' {
                    fill(&mut out, i, after + 1, ByteClass::Literal);
                    i = after + 1;
                    continue;
                }
            }
            i += 1;
            continue;
        }
        i += 1;
    }
    out
}

/// `src` with every byte of class `class` replaced by a space (newlines kept), so byte offsets
/// and line numbers are unchanged.
pub(crate) fn mask_rust_bytes(src: &str, classes: &[ByteClass], class: ByteClass) -> String {
    let bytes: Vec<u8> = src
        .bytes()
        .zip(classes)
        .map(|(b, &c)| if c == class && b != b'\n' { b' ' } else { b })
        .collect();
    // Only whole multi-byte chars are ever masked (literal and comment spans start and end on
    // ASCII), so the result stays UTF-8; fall back to the input if that ever fails.
    String::from_utf8(bytes).unwrap_or_else(|_| src.to_string())
}

/// Production Rust text: `#[cfg(test)]` / `#[cfg(all(test, ...))]` items removed and comments
/// blanked. Comment detection and the brace counting that finds the end of a test item ignore
/// string and char literals (audit F3: `"https://..."` no longer hides the rest of its line, and
/// `'{'` in a test item no longer hides the rest of the file). String contents stay visible.
pub(crate) fn strip_cfg_test_and_line_comments(src: &str) -> String {
    let classes = rust_byte_classes(src);
    let decommented = mask_rust_bytes(src, &classes, ByteClass::Comment);
    let mut lines = Vec::new();
    let mut in_test = false;
    let mut depth: isize = 0;
    let mut offset = 0usize;
    for raw in decommented.split('\n') {
        let line_start = offset;
        offset += raw.len() + 1;
        let line = raw.strip_suffix('\r').unwrap_or(raw);
        let code_braces = |from: usize, to: usize| -> (isize, isize) {
            let mut opens = 0isize;
            let mut closes = 0isize;
            for (k, byte) in line.bytes().enumerate().take(to).skip(from) {
                if classes[line_start + k] == ByteClass::Code {
                    match byte {
                        b'{' => opens += 1,
                        b'}' => closes += 1,
                        _ => {}
                    }
                }
            }
            (opens, closes)
        };
        let s = line.trim();
        let mut item_from = 0usize;
        let attr_start = line.len() - line.trim_start().len();
        let attr_is_code = classes
            .get(line_start + attr_start)
            .is_some_and(|c| *c == ByteClass::Code);
        if !in_test
            && attr_is_code
            && (s.starts_with("#[cfg(test)]") || s.starts_with("#[cfg(all(test,"))
        {
            in_test = true;
            depth = 0;
            // An item on the same line as its attribute starts right after the attribute.
            let attr_end = line[attr_start..]
                .find(']')
                .map_or(line.len(), |p| attr_start + p + 1);
            if line[attr_end..].trim().is_empty() {
                continue;
            }
            item_from = attr_end;
        }
        if in_test {
            let (opens, closes) = code_braces(item_from, line.len());
            depth += opens - closes;
            let rest = line[item_from..].trim();
            if depth <= 0 && (closes > 0 || rest.ends_with(';')) {
                in_test = false;
            }
            continue;
        }
        lines.push(line.trim_end());
    }
    lines.join("\n")
}

fn scan_rust_zero_posix_tokens(prod: &str) -> Vec<String> {
    const TOKENS: [(&str, bool); 6] = [
        ("std::os::unix", true),
        ("libc::", false),
        ("std::fs::", false),
        ("std::net::", false),
        ("std::process::", false),
        ("Command::new", true),
    ];
    let bytes = prod.as_bytes();
    let mut hits = Vec::new();

    for (tok, check_right_word_end) in TOKENS {
        let mut from = 0usize;
        while let Some(rel) = prod[from..].find(tok) {
            let idx = from + rel;
            let end = idx + tok.len();
            let prev_ok = idx == 0 || !is_ascii_ident_byte(bytes[idx - 1]);
            let next_ok = if check_right_word_end {
                end == bytes.len() || !is_ascii_ident_byte(bytes[end])
            } else {
                // `::` followed by an identifier character (matching Python `\b` after `:`).
                end < bytes.len() && is_ascii_ident_byte(bytes[end])
            };
            if prev_ok && next_ok {
                hits.push(tok.to_string());
            }
            from = idx + 1;
        }
    }

    // Match `#[\s*cfg\s*(\s*unix\s*)\s*]`
    let mut from = 0usize;
    while let Some(rel) = prod[from..].find("#[") {
        let start = from + rel;
        if let Some(end) =
            match_ws_separated_tokens(prod, start + 2, &["cfg", "(", "unix", ")", "]"])
        {
            hits.push(prod[start..end].to_string());
        }
        from = start + 2;
    }

    hits
}

fn scan_c_forbidden_headers(src: &str) -> Vec<String> {
    const FORBIDDEN_HDRS: [&str; 10] = [
        "unistd.h",
        "fcntl.h",
        "sys/mman.h",
        "sys/stat.h",
        "sys/auxv.h",
        "stdlib.h",
        "string.h",
        "errno.h",
        "cpuid.h",
        "immintrin.h",
    ];
    let mut hits = Vec::new();
    for line in src.lines() {
        let trimmed = line.trim_start();
        let Some(after_hash) = trimmed.strip_prefix('#') else {
            continue;
        };
        let after_hash = after_hash.trim_start();
        let Some(after_inc) = after_hash.strip_prefix("include") else {
            continue;
        };
        let after_inc = after_inc.trim_start();
        let Some(after_lt) = after_inc.strip_prefix('<') else {
            continue;
        };
        let Some(gt_pos) = after_lt.find('>') else {
            continue;
        };
        let hdr = &after_lt[..gt_pos];
        if FORBIDDEN_HDRS.contains(&hdr) {
            hits.push(trimmed.to_string());
        }
    }
    hits
}

fn gate11_zero_posix(root: &Path) -> Result<String, String> {
    let mut errors = Vec::new();
    let mut rust_files = Vec::new();
    for d in ZERO_POSIX_RUST_DIRS {
        let files = collect_rs_under(&root.join(d))?;
        if files.is_empty() {
            return Err(format!(
                "gate11 zero-POSIX directory {d} contains zero .rs files"
            ));
        }
        rust_files.extend(files);
    }
    for f in ZERO_POSIX_RUST_FILES {
        let p = root.join(f);
        if !p.is_file() {
            return Err(format!("gate11 required zero-POSIX file missing: {f}"));
        }
        rust_files.push(p);
    }
    for rf in rust_files {
        let src =
            fs::read_to_string(&rf).map_err(|e| format!("failed to read {}: {e}", rf.display()))?;
        let prod = strip_cfg_test_and_line_comments(&src);
        let rel = rel_str(root, &rf);
        for tok in scan_rust_zero_posix_tokens(&prod) {
            errors.push(format!(
                "{rel}: forbidden POSIX/OS token `{tok}` in zero-POSIX core"
            ));
        }
    }

    for hf in ZERO_POSIX_C_HEADERS {
        let p = root.join(hf);
        let src =
            fs::read_to_string(&p).map_err(|e| format!("failed to read {}: {e}", p.display()))?;
        for hit in scan_c_forbidden_headers(&src) {
            errors.push(format!("{hf}: forbidden hosted/POSIX header `{hit}`"));
        }
    }

    fail_on_hits(&errors, "", "Zero-POSIX core source/header scan failed")?;

    let lock_closure = crate::zero_posix::check_cargo_lock_zero_posix(
        &root.join("Cargo.lock"),
        &[
            "noble-pcc-elf-core",
            "noble-pcc-core",
            "noble-ssa-ast",
            "noble-verify-core",
            "noble-store-core",
        ],
    )?;
    crate::zero_posix::check_zero_posix_manifests(
        root,
        &[
            "crates/noble-pcc-elf-core",
            "crates/noble-pcc-core",
            "crates/noble-ssa-ast",
            "crates/noble-verify-core",
            "crates/noble-store-core",
        ],
    )?;

    let fs_clang = resolve_freestanding_clang();
    let test_c = root.join("examples/ff-consumer-demo/test_freestanding_npkg.c");
    ensure(is_executable_file(&fs_clang), || {
        format!(
            "gate11 freestanding clang is missing/not executable: {} (set NOBLE_FREESTANDING_CLANG)",
            fs_clang.display()
        )
    })?;
    require_file(&test_c, "gate11 freestanding C test source missing")?;
    let clang_prog = fs_clang.to_string_lossy().to_string();
    for tgt in [
        "x86_64-unknown-none",
        "aarch64-unknown-none",
        "wasm32-unknown-unknown",
    ] {
        let out = run_capture(
            &clang_prog,
            &[
                "-ffreestanding",
                "-nostdlib",
                "-std=c99",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-DNOBLE_FREESTANDING_TEST",
                "-Itools/noble-pack/include",
                "-target",
                tgt,
                "-c",
                "examples/ff-consumer-demo/test_freestanding_npkg.c",
                "-o",
                "/dev/null",
            ],
            Some(root),
            &BTreeMap::new(),
        )?;
        if !out.status.success() {
            eprintln!("{}", String::from_utf8_lossy(&out.stderr));
            return Err(
                "Freestanding C99 zero-POSIX compile failed on x86_64/aarch64/wasm32".to_string(),
            );
        }
    }
    Ok(format!(
        "11/23 Zero-POSIX core source/header/tree ban & 3-target freestanding C99 compile clean ({lock_closure} lock closure crates)"
    ))
}

// ============================================================================
// Gate 12: JavaScript stop-adding & website-closure ratchet
// ============================================================================

fn gate12_js_website_closure(root: &Path) -> Result<String, String> {
    let closure_path = root.join("docs/website-js-closure.json");
    let closure_text = fs::read_to_string(&closure_path)
        .map_err(|e| format!("failed to read {}: {e}", closure_path.display()))?;
    let closure: Value = serde_json::from_str(&closure_text)
        .map_err(|e| format!("invalid JSON in docs/website-js-closure.json: {e}"))?;
    if closure.get("schema").and_then(Value::as_str) != Some("noble-website-js-closure/v1") {
        return Err("ERROR: unexpected docs/website-js-closure.json schema".to_string());
    }
    let allowed: BTreeSet<String> = closure
        .get("files")
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .filter_map(|item| item.get("path").and_then(Value::as_str).map(String::from))
                .collect()
        })
        .unwrap_or_default();

    let mut tracked = git_ls_files(root, &["*.mjs"])?;
    tracked.sort();
    let outside: Vec<String> = tracked
        .iter()
        .filter(|p| !allowed.contains(*p))
        .cloned()
        .collect();
    if tracked.len() > MJS_CEILING {
        return Err(format!(
            "E_MJS_RATCHET_EXCEEDED: tracked .mjs file count is {} (> {MJS_CEILING})",
            tracked.len()
        ));
    }
    ensure(outside.is_empty(), || {
        format!(
            "E_MJS_OUTSIDE_WEBSITE_CLOSURE: {} tracked .mjs file(s) outside docs/website-js-closure.json: {}",
            outside.len(),
            outside.join(", ")
        )
    })?;
    Ok(format!(
        "12/23 JavaScript stop-adding & website-closure ratchet clean ({} <= {MJS_CEILING} tracked .mjs files; 100% inside docs/website-js-closure.json ({} entries))",
        tracked.len(),
        allowed.len()
    ))
}

// ============================================================================
// Gate 13: Hardcoded /nix/store/<hash>-... pure-sandbox ratchet
// ============================================================================

fn strip_rust_comments_keep_strings(src: &str) -> String {
    noble_ci_gates::source_strip::strip_comments(
        src,
        noble_ci_gates::source_strip::CommentSyntax::Rust,
        noble_ci_gates::source_strip::StringMaskMode::Preserve,
    )
}

fn is_nix_drv_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'+' | b'-')
}

fn is_nix_subpath_char(b: u8) -> bool {
    is_nix_drv_char(b) || matches!(b, b'/' | b'=')
}

fn find_nix_store_paths(code: &str) -> Vec<String> {
    let prefix = "/nix/store/";
    let bytes = code.as_bytes();
    let mut matches = Vec::new();
    let mut from = 0usize;

    while let Some(rel) = code[from..].find(prefix) {
        let start = from + rel;
        let hash_start = start + prefix.len();
        if hash_start + 33 >= bytes.len() {
            break;
        }
        let hash_ok = bytes[hash_start..hash_start + 32]
            .iter()
            .all(|b| b.is_ascii_digit() || b.is_ascii_lowercase());
        if !hash_ok || bytes[hash_start + 32] != b'-' {
            from = hash_start;
            continue;
        }
        let drv_start = hash_start + 33;
        let mut pos = advance_while(bytes, drv_start, is_nix_drv_char);
        if pos == drv_start {
            from = hash_start;
            continue;
        }
        if pos < bytes.len() && bytes[pos] == b'/' {
            pos = advance_while(bytes, pos + 1, is_nix_subpath_char);
        }
        matches.push(code[start..pos].to_string());
        from = pos;
    }
    matches
}

fn is_forbidden_posix_nix_path(hit: &str) -> bool {
    if hit.contains("coreutils") {
        return true;
    }
    const FORBIDDEN_BINS: [&str; 13] = [
        "sleep", "sh", "bash", "env", "cat", "true", "false", "ls", "rm", "cp", "mv", "mkdir",
        "chmod",
    ];
    let bytes = hit.as_bytes();
    let mut from = 0usize;
    while let Some(rel) = hit[from..].find("/bin/") {
        let cmd_start = from + rel + "/bin/".len();
        let rest = &hit[cmd_start..];
        for bin in FORBIDDEN_BINS {
            if rest.starts_with(bin) {
                let end = cmd_start + bin.len();
                if end == bytes.len() || !is_ascii_ident_byte(bytes[end]) {
                    return true;
                }
            }
        }
        from = cmd_start;
    }
    false
}

fn gate13_hardcoded_nix_store(root: &Path) -> Result<String, String> {
    let allowlist: BTreeMap<&str, usize> = NIX_STORE_ALLOWLIST.iter().copied().collect();
    let allowlist_total: usize = allowlist.values().sum();
    let paths = collect_rs_under(&root.join("crates"))?;
    if paths.is_empty() {
        return Err("ERROR: no Rust source files matched under crates/".to_string());
    }

    let mut errors = Vec::new();
    let mut total_hits = 0usize;
    let mut matched_files = 0usize;

    for p in paths {
        let rel = rel_str(root, &p);
        let src =
            fs::read_to_string(&p).map_err(|e| format!("failed to read {}: {e}", p.display()))?;
        let code = strip_rust_comments_keep_strings(&src);
        let matches = find_nix_store_paths(&code);
        if matches.is_empty() {
            continue;
        }
        matched_files += 1;
        total_hits += matches.len();
        for hit in &matches {
            if is_forbidden_posix_nix_path(hit) {
                errors.push(format!(
                    "{rel}: forbidden hardcoded POSIX/coreutils Nix store path `{hit}` (use PATH instead)"
                ));
            }
        }
        if rel.starts_with("crates/noble-pcc/src/") {
            errors.push(format!(
                "{rel}: forbidden hardcoded /nix/store/<hash>-... in TCB crates/noble-pcc/src/ (read pins/verifier-toolchain.json via build.rs)"
            ));
        } else if let Some(&max_count) = allowlist.get(rel.as_str()) {
            if matches.len() > max_count {
                errors.push(format!(
                    "{rel}: hardcoded /nix/store/<hash>-... count increased ({} > ceiling {max_count}); use env vars or PATH",
                    matches.len()
                ));
            }
        } else {
            errors.push(format!(
                "{rel}: {} new hardcoded /nix/store/<hash>-... literal(s) outside allowlist (first: `{}`); use env vars or PATH",
                matches.len(),
                matches[0]
            ));
        }
    }

    fail_on_hits(
        &errors,
        "E_HARDCODED_NIX_STORE: ",
        "Hardcoded /nix/store/ pure-sandbox ratchet failed",
    )?;

    Ok(format!(
        "13/23 Hardcoded /nix/store/ pure-sandbox ratchet clean (0 unallowlisted /nix/store/<hash> paths, 0 in crates/noble-pcc/src/, 0 POSIX/coreutils store paths ({total_hits} <= {allowlist_total} legacy/pinned hits across {matched_files}/{} allowlisted files))",
        allowlist.len()
    ))
}

// ============================================================================
// Gate 14: Zero Bash/Python Scripts Ratchet (8-file approved allowlist)
// ============================================================================

pub fn has_bash_or_python_shebang(first_line: &str) -> bool {
    let trimmed = first_line.trim_end_matches(['\r', '\n']);
    if !trimmed.starts_with("#!") || trimmed.starts_with("#![") {
        return false;
    }
    let body = trimmed[2..].trim();
    for token in body.split_whitespace() {
        let base = token.rsplit('/').next().unwrap_or(token);
        if base == "bash" || base == "sh" || base.starts_with("python") {
            return true;
        }
    }
    false
}

fn read_first_line(path: &Path) -> Option<String> {
    let mut file = fs::File::open(path).ok()?;
    let mut buf = [0u8; 256];
    let n = file.read(&mut buf).ok()?;
    let slice = &buf[..n];
    let line_end = slice
        .iter()
        .position(|&b| b == b'\n' || b == b'\r')
        .unwrap_or(n);
    std::str::from_utf8(&slice[..line_end])
        .ok()
        .map(String::from)
}

/// Evaluate Gate 14 against `(repo_relative_path, optional_first_line)` entries.
pub fn check_script_ratchet_entries(
    entries: &[(String, Option<String>)],
) -> Result<usize, Vec<String>> {
    let allowlist: BTreeSet<&str> = APPROVED_SCRIPT_ALLOWLIST.iter().copied().collect();
    let mut violations = Vec::new();
    let mut allowed_found = 0usize;

    for (path, first_line) in entries {
        let by_ext = path.ends_with(".sh") || path.ends_with(".py");
        let by_shebang = first_line
            .as_deref()
            .is_some_and(has_bash_or_python_shebang);
        let reason = match (by_ext, by_shebang) {
            (true, true) => "extension+shebang",
            (true, false) => "extension",
            (false, true) => "shebang",
            (false, false) => continue,
        };
        if allowlist.contains(path.as_str()) {
            allowed_found += 1;
        } else {
            violations.push(format!(
                "E_UNALLOWLISTED_SCRIPT: {path} ({reason}; port to pure-Rust `cargo xtask`)"
            ));
        }
    }

    if violations.is_empty() {
        Ok(allowed_found)
    } else {
        Err(violations)
    }
}

fn gate14_zero_bash_python_scripts(root: &Path) -> Result<String, String> {
    let entries = collect_tracked_first_lines(root)?;
    match check_script_ratchet_entries(&entries) {
        Ok(allowed_found) => Ok(format!(
            "14/23 Zero Bash/Python scripts ratchet clean ({allowed_found} <= {} approved allowlist scripts, 0 unallowlisted)",
            APPROVED_SCRIPT_ALLOWLIST.len()
        )),
        Err(violations) => fail_with_violations(
            &violations,
            "",
            format!(
                "Zero Bash/Python scripts ratchet violated ({} unallowlisted script(s))",
                violations.len()
            ),
        ),
    }
}

// ============================================================================
// Gate 15: Whole-Library Lean Anti-Bypass & Import-Graph Lint
//          (Inspired by X86/Proofs/Proved.lean; strictly supplementary CI
//           defense-in-depth — NEVER a replacement for triple-kernel Lean 4.35
//           replay via nanoda_bin 8 MiB + con-ron + leanchecker-paranoid --fresh)
// ============================================================================

/// Grandfathered meta-level tactic/elaborator `partial def` allowlist (strict downward ratchet).
/// Every semantic spec and proof module outside these tactic helpers MUST have zero `partial` decls.
const PARTIAL_DECL_TACTIC_ALLOWLIST: &[(&str, usize)] = &[];

/// Built-in Lean 4 library root namespaces resolved outside `verification/gpu-lower/proofs/`.
const LEAN_BUILTIN_IMPORT_ROOTS: &[&str] = &["Init", "Lean", "Std", "Lake"];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LeanBypassAttrKind {
    ImplementedBy,
    Extern,
    Export,
    Init,
    BuiltinInit,
}

impl LeanBypassAttrKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::ImplementedBy => "implemented_by",
            Self::Extern => "extern",
            Self::Export => "export",
            Self::Init => "init",
            Self::BuiltinInit => "builtin_init",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LeanBypassKind {
    BypassAttribute(LeanBypassAttrKind),
    InitializeCommand,
    UnsafeModifier,
    PartialDecl,
}

impl LeanBypassKind {
    pub fn error_code(self) -> &'static str {
        match self {
            Self::BypassAttribute(LeanBypassAttrKind::ImplementedBy) => {
                "E_LEAN_BYPASS_IMPLEMENTED_BY"
            }
            Self::BypassAttribute(LeanBypassAttrKind::Extern) => "E_LEAN_BYPASS_EXTERN",
            Self::BypassAttribute(LeanBypassAttrKind::Export) => "E_LEAN_BYPASS_EXPORT",
            Self::BypassAttribute(LeanBypassAttrKind::Init) => "E_LEAN_BYPASS_INIT",
            Self::BypassAttribute(LeanBypassAttrKind::BuiltinInit) => "E_LEAN_BYPASS_BUILTIN_INIT",
            Self::InitializeCommand => "E_LEAN_BYPASS_INITIALIZE",
            Self::UnsafeModifier => "E_LEAN_BYPASS_UNSAFE",
            Self::PartialDecl => "E_LEAN_BYPASS_PARTIAL_DECL",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanBypassFinding {
    pub line: usize,
    pub kind: LeanBypassKind,
    pub detail: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum LeanTokKind {
    AtLBracket,
    LBracket,
    RBracket,
    LParen,
    RParen,
    LBrace,
    RBrace,
    Comma,
    Dot,
    Newline,
    Ident(String),
    GuillemetIdent(String),
    Literal,
    Other(char),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct LeanCodeToken {
    line: usize,
    kind: LeanTokKind,
}

fn is_lean_tok_ident_char(c: char) -> bool {
    c.is_alphanumeric() || "_'?!".contains(c)
}

fn tokenize_lean_segment(
    chars: &[char],
    mut i: usize,
    line: &mut usize,
    out: &mut Vec<LeanCodeToken>,
    stop_at_rbrace: bool,
    depth: usize,
) -> usize {
    if depth > 256 {
        return chars.len();
    }
    let mut brace_depth = 0usize;
    let n = chars.len();
    while i < n {
        let c = chars[i];
        if stop_at_rbrace && c == '}' {
            if brace_depth == 0 {
                return i;
            }
            brace_depth -= 1;
            out.push(LeanCodeToken {
                line: *line,
                kind: LeanTokKind::RBrace,
            });
            i += 1;
            continue;
        }
        if stop_at_rbrace && c == '{' {
            brace_depth += 1;
            out.push(LeanCodeToken {
                line: *line,
                kind: LeanTokKind::LBrace,
            });
            i += 1;
            continue;
        }
        if c == '\n' {
            out.push(LeanCodeToken {
                line: *line,
                kind: LeanTokKind::Newline,
            });
            *line += 1;
            i += 1;
            continue;
        }
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        // Raw string literal: r"..." or r#"..."# (not preceded by ident char).
        if c == 'r' && (i == 0 || !is_lean_tok_ident_char(chars[i - 1])) {
            let mut j = i + 1;
            let hashes = chars[j..].iter().take_while(|&&ch| ch == '#').count();
            j += hashes;
            if j < n && chars[j] == '"' {
                let start_line = *line;
                j += 1;
                while j < n {
                    let ch = chars[j];
                    if ch == '\n' {
                        *line += 1;
                    }
                    if ch == '"'
                        && j + 1 + hashes <= n
                        && chars[j + 1..j + 1 + hashes].iter().all(|&h| h == '#')
                    {
                        j += hashes + 1;
                        break;
                    }
                    j += 1;
                }
                out.push(LeanCodeToken {
                    line: start_line,
                    kind: LeanTokKind::Literal,
                });
                i = j;
                continue;
            }
        }
        // Ordinary or interpolated string literal (`ident!"...{expr}..."`).
        if c == '"' {
            let start_line = *line;
            let interpolated =
                i >= 2 && chars[i - 1] == '!' && is_lean_tok_ident_char(chars[i - 2]);
            out.push(LeanCodeToken {
                line: start_line,
                kind: LeanTokKind::Literal,
            });
            i += 1;
            while i < n {
                let ch = chars[i];
                if ch == '\\' {
                    i += 1;
                    if i < n {
                        if chars[i] == '\n' {
                            *line += 1;
                        }
                        i += 1;
                    }
                    continue;
                }
                if ch == '\n' {
                    *line += 1;
                    i += 1;
                    continue;
                }
                if ch == '"' {
                    i += 1;
                    break;
                }
                if interpolated && ch == '{' {
                    i += 1;
                    i = tokenize_lean_segment(chars, i, line, out, true, depth + 1);
                    if i < n && chars[i] == '}' {
                        i += 1;
                    }
                    continue;
                }
                i += 1;
            }
            continue;
        }
        // Character literal (avoiding trailing apostrophes on identifiers like `hlim'`).
        if c == '\'' && (i == 0 || !is_lean_tok_ident_char(chars[i - 1])) {
            let mut j = i + 1;
            if j < n && chars[j] == '\\' {
                j += 1;
                j += chars[j..n.min(j + 8)]
                    .iter()
                    .take_while(|&&ch| ch != '\n' && ch != '\'')
                    .count();
                if j < n && chars[j] == '\'' {
                    out.push(LeanCodeToken {
                        line: *line,
                        kind: LeanTokKind::Literal,
                    });
                    i = j + 1;
                    continue;
                }
            } else if j + 1 < n && chars[j] != '\n' && chars[j] != '\'' && chars[j + 1] == '\'' {
                out.push(LeanCodeToken {
                    line: *line,
                    kind: LeanTokKind::Literal,
                });
                i += 3;
                continue;
            }
        }
        // Guillemet identifier `«...»`.
        if c == '«' {
            let start_line = *line;
            let mut inner = String::new();
            i += 1;
            while i < n {
                if chars[i] == '»' {
                    i += 1;
                    break;
                }
                if chars[i] == '\n' {
                    *line += 1;
                }
                inner.push(chars[i]);
                i += 1;
            }
            out.push(LeanCodeToken {
                line: start_line,
                kind: LeanTokKind::GuillemetIdent(inner),
            });
            continue;
        }
        if c == '@' && chars.get(i + 1) == Some(&'[') {
            out.push(LeanCodeToken {
                line: *line,
                kind: LeanTokKind::AtLBracket,
            });
            i += 2;
            continue;
        }
        if is_unicode_word_char(c) {
            let start_line = *line;
            let mut word = String::new();
            word.push(c);
            i += 1;
            while i < n && is_lean_tok_ident_char(chars[i]) {
                word.push(chars[i]);
                i += 1;
            }
            out.push(LeanCodeToken {
                line: start_line,
                kind: LeanTokKind::Ident(word),
            });
            continue;
        }
        let kind = match c {
            '[' => LeanTokKind::LBracket,
            ']' => LeanTokKind::RBracket,
            '(' => LeanTokKind::LParen,
            ')' => LeanTokKind::RParen,
            '{' => LeanTokKind::LBrace,
            '}' => LeanTokKind::RBrace,
            ',' => LeanTokKind::Comma,
            '.' => LeanTokKind::Dot,
            other => LeanTokKind::Other(other),
        };
        out.push(LeanCodeToken { line: *line, kind });
        i += 1;
    }
    i
}

fn tokenize_lean_code(src: &str) -> Vec<LeanCodeToken> {
    let cleaned = strip_lean_comments(src);
    let chars: Vec<char> = cleaned.chars().collect();
    let mut tokens = Vec::new();
    let mut line = 1usize;
    let _ = tokenize_lean_segment(&chars, 0, &mut line, &mut tokens, false, 0);
    tokens
}

fn classify_bypass_attr_segment(seg: &str) -> Option<LeanBypassAttrKind> {
    match seg {
        "implemented_by" => Some(LeanBypassAttrKind::ImplementedBy),
        "extern" => Some(LeanBypassAttrKind::Extern),
        "export" => Some(LeanBypassAttrKind::Export),
        "init" => Some(LeanBypassAttrKind::Init),
        "builtin_init" => Some(LeanBypassAttrKind::BuiltinInit),
        _ => None,
    }
}

fn check_attribute_item(item: &[LeanCodeToken], findings: &mut Vec<LeanBypassFinding>) {
    let mut k = 0usize;
    while k < item.len() {
        match &item[k].kind {
            LeanTokKind::Newline => {
                k += 1;
            }
            LeanTokKind::Ident(s) if s == "local" || s == "scoped" => {
                k += 1;
            }
            LeanTokKind::AtLBracket
            | LeanTokKind::LBracket
            | LeanTokKind::RBracket
            | LeanTokKind::LParen
            | LeanTokKind::RParen
            | LeanTokKind::LBrace
            | LeanTokKind::RBrace
            | LeanTokKind::Comma
            | LeanTokKind::Dot
            | LeanTokKind::Ident(_)
            | LeanTokKind::GuillemetIdent(_)
            | LeanTokKind::Literal
            | LeanTokKind::Other(_) => break,
        }
    }
    if k >= item.len() {
        return;
    }
    let first_line = item[k].line;
    let mut segments: Vec<&str> = Vec::new();
    let Some(first_seg) = lean_ident_str(&item[k].kind) else {
        return;
    };
    segments.push(first_seg);
    k += 1;
    while k + 1 < item.len() && matches!(item[k].kind, LeanTokKind::Dot) {
        let Some(next_seg) = lean_ident_str(&item[k + 1].kind) else {
            break;
        };
        segments.push(next_seg);
        k += 2;
    }
    if let Some(&last_seg) = segments.last() {
        if let Some(attr_kind) = classify_bypass_attr_segment(last_seg) {
            findings.push(LeanBypassFinding {
                line: first_line,
                kind: LeanBypassKind::BypassAttribute(attr_kind),
                detail: format!("@[{}]", segments.join(".")),
            });
        }
    }
}

fn scan_attribute_bracket_list(
    tokens: &[LeanCodeToken],
    start_idx: usize,
    findings: &mut Vec<LeanBypassFinding>,
) -> usize {
    let mut i = start_idx;
    let mut depth = 0usize;
    let mut item_start = start_idx;
    while i < tokens.len() {
        match tokens[i].kind {
            LeanTokKind::AtLBracket
            | LeanTokKind::LBracket
            | LeanTokKind::LParen
            | LeanTokKind::LBrace => {
                depth += 1;
            }
            LeanTokKind::RBracket => {
                if depth == 0 {
                    check_attribute_item(&tokens[item_start..i], findings);
                    return i + 1;
                }
                depth -= 1;
            }
            LeanTokKind::RParen | LeanTokKind::RBrace => {
                depth = depth.saturating_sub(1);
            }
            LeanTokKind::Comma if depth == 0 => {
                check_attribute_item(&tokens[item_start..i], findings);
                item_start = i + 1;
            }
            LeanTokKind::Comma
            | LeanTokKind::Dot
            | LeanTokKind::Newline
            | LeanTokKind::Ident(_)
            | LeanTokKind::GuillemetIdent(_)
            | LeanTokKind::Literal
            | LeanTokKind::Other(_) => {}
        }
        i += 1;
    }
    // Fail closed on unclosed `[`: inspect trailing attribute item through EOF.
    check_attribute_item(&tokens[item_start..tokens.len()], findings);
    tokens.len()
}

fn next_non_newline_index(tokens: &[LeanCodeToken], mut idx: usize) -> Option<usize> {
    while idx < tokens.len() {
        if !matches!(tokens[idx].kind, LeanTokKind::Newline) {
            return Some(idx);
        }
        idx += 1;
    }
    None
}

/// Scan a Lean 4 source file (after lexer-aware comment stripping) for compiler-bypass
/// attributes (`@[implemented_by]`, `@[extern]`, `@[export]`, `@[init]`, `@[builtin_init]`,
/// and `attribute [...]` equivalents), `initialize`/`builtin_initialize` commands,
/// `unsafe` modifiers/declarations, and `partial` declarations.
///
/// NOTE: Lean's namespace command `export Foo (bar)` is explicitly permitted (only `@[export]`
/// / `attribute [export]` C-ABI attributes are flagged), and variables/fields named `init` are
/// explicitly permitted (only `@[init]` / `attribute [init]` / `initialize` are flagged).
pub fn scan_lean_anti_bypass(src: &str) -> Vec<LeanBypassFinding> {
    let tokens = tokenize_lean_code(src);
    let mut findings = Vec::new();
    let mut i = 0usize;
    let mut at_stmt_start = true;

    while i < tokens.len() {
        let tok = &tokens[i];
        match &tok.kind {
            LeanTokKind::Newline => {
                at_stmt_start = true;
                i += 1;
            }
            LeanTokKind::Other(';') => {
                at_stmt_start = true;
                i += 1;
            }
            LeanTokKind::AtLBracket => {
                i = scan_attribute_bracket_list(&tokens, i + 1, &mut findings);
                at_stmt_start = false;
            }
            LeanTokKind::Ident(word) if word == "attribute" => {
                if let Some(next_idx) = next_non_newline_index(&tokens, i + 1) {
                    if matches!(tokens[next_idx].kind, LeanTokKind::LBracket) {
                        i = scan_attribute_bracket_list(&tokens, next_idx + 1, &mut findings);
                        at_stmt_start = false;
                        continue;
                    }
                }
                at_stmt_start = false;
                i += 1;
            }
            LeanTokKind::Ident(word) if word == "implemented_by" || word == "builtin_init" => {
                let attr = if word == "implemented_by" {
                    LeanBypassAttrKind::ImplementedBy
                } else {
                    LeanBypassAttrKind::BuiltinInit
                };
                findings.push(LeanBypassFinding {
                    line: tok.line,
                    kind: LeanBypassKind::BypassAttribute(attr),
                    detail: word.clone(),
                });
                at_stmt_start = false;
                i += 1;
            }
            LeanTokKind::Ident(word)
                if at_stmt_start && (word == "initialize" || word == "builtin_initialize") =>
            {
                findings.push(LeanBypassFinding {
                    line: tok.line,
                    kind: LeanBypassKind::InitializeCommand,
                    detail: word.clone(),
                });
                at_stmt_start = false;
                i += 1;
            }
            LeanTokKind::Ident(word) if word == "unsafe" => {
                let mut detail = "unsafe".to_string();
                let mut next_i = i + 1;
                if let Some(next_idx) = next_non_newline_index(&tokens, i + 1) {
                    if let LeanTokKind::Ident(kw) = &tokens[next_idx].kind {
                        detail = format!("unsafe {kw}");
                        // Claim `unsafe partial` as an unallowlistable UnsafeModifier
                        // rather than also counting it as a benign `partial def`.
                        if kw == "partial" {
                            next_i = next_idx + 1;
                        }
                    }
                }
                findings.push(LeanBypassFinding {
                    line: tok.line,
                    kind: LeanBypassKind::UnsafeModifier,
                    detail,
                });
                at_stmt_start = false;
                i = next_i;
            }
            LeanTokKind::Ident(word) if word == "partial" => {
                let mut probe = i + 1;
                while let Some(next_idx) = next_non_newline_index(&tokens, probe) {
                    match &tokens[next_idx].kind {
                        LeanTokKind::Ident(kw)
                            if matches!(
                                kw.as_str(),
                                "noncomputable" | "private" | "protected" | "nonrec"
                            ) =>
                        {
                            probe = next_idx + 1;
                        }
                        LeanTokKind::Ident(kw)
                            if matches!(kw.as_str(), "def" | "instance" | "abbrev") =>
                        {
                            findings.push(LeanBypassFinding {
                                line: tok.line,
                                kind: LeanBypassKind::PartialDecl,
                                detail: format!("partial {kw}"),
                            });
                            break;
                        }
                        LeanTokKind::AtLBracket
                        | LeanTokKind::LBracket
                        | LeanTokKind::RBracket
                        | LeanTokKind::LParen
                        | LeanTokKind::RParen
                        | LeanTokKind::LBrace
                        | LeanTokKind::RBrace
                        | LeanTokKind::Comma
                        | LeanTokKind::Dot
                        | LeanTokKind::Newline
                        | LeanTokKind::Ident(_)
                        | LeanTokKind::GuillemetIdent(_)
                        | LeanTokKind::Literal
                        | LeanTokKind::Other(_) => break,
                    }
                }
                at_stmt_start = false;
                i += 1;
            }
            LeanTokKind::Ident(word)
                if at_stmt_start
                    && matches!(word.as_str(), "private" | "protected" | "local" | "scoped") =>
            {
                // Preserve statement-start state across leading visibility modifiers so
                // `private initialize ...` is caught identically to `initialize ...`.
                i += 1;
            }
            LeanTokKind::LBracket
            | LeanTokKind::RBracket
            | LeanTokKind::LParen
            | LeanTokKind::RParen
            | LeanTokKind::LBrace
            | LeanTokKind::RBrace
            | LeanTokKind::Comma
            | LeanTokKind::Dot
            | LeanTokKind::Ident(_)
            | LeanTokKind::GuillemetIdent(_)
            | LeanTokKind::Literal
            | LeanTokKind::Other(_) => {
                at_stmt_start = false;
                i += 1;
            }
        }
    }

    findings
}

/// Extract Lean 4 header `import` module names from a source file (after comment stripping).
pub fn extract_lean_header_imports(src: &str) -> Vec<String> {
    let cleaned = strip_lean_comments(src);
    let mut imports = Vec::new();
    for raw_line in cleaned.lines() {
        let mut line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        if line == "module" || line == "prelude" {
            continue;
        }
        loop {
            if let Some(rest) = line.strip_prefix("public ") {
                line = rest.trim_start();
            } else if let Some(rest) = line.strip_prefix("private ") {
                line = rest.trim_start();
            } else if let Some(rest) = line.strip_prefix("meta ") {
                line = rest.trim_start();
            } else {
                break;
            }
        }
        let Some(after_import) = line.strip_prefix("import") else {
            break;
        };
        if !after_import.chars().next().is_some_and(char::is_whitespace) {
            break;
        }
        let mut iter = after_import.split_whitespace().peekable();
        if iter.peek() == Some(&"all") {
            let _ = iter.next();
        }
        for tok in iter {
            if tok
                .chars()
                .all(|c| c.is_alphanumeric() || matches!(c, '_' | '.'))
                && !tok.starts_with('.')
                && !tok.ends_with('.')
            {
                imports.push(tok.to_string());
            }
        }
    }
    imports
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanImportGraphReport {
    pub total_modules: usize,
    pub local_import_edges: usize,
    pub broken_local_imports: Vec<(String, String)>,
    pub cycles: Vec<Vec<String>>,
    pub unimported_modules: Vec<String>,
    pub unregistered_unimported_modules: Vec<String>,
    pub isolated_modules: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DfsColor {
    White,
    Gray,
    Black,
}

fn dfs_find_import_cycles(
    node: &str,
    adj: &BTreeMap<String, Vec<String>>,
    colors: &mut BTreeMap<String, DfsColor>,
    stack: &mut Vec<String>,
    cycles: &mut Vec<Vec<String>>,
) {
    colors.insert(node.to_string(), DfsColor::Gray);
    stack.push(node.to_string());
    if let Some(neighbors) = adj.get(node) {
        for next in neighbors {
            let color = colors.get(next).copied().unwrap_or(DfsColor::White);
            match color {
                DfsColor::Gray => {
                    if let Some(pos) = stack.iter().position(|m| m == next) {
                        let mut cycle = stack[pos..].to_vec();
                        cycle.push(next.clone());
                        cycles.push(cycle);
                    }
                }
                DfsColor::White => {
                    dfs_find_import_cycles(next, adj, colors, stack, cycles);
                }
                DfsColor::Black => {}
            }
        }
    }
    let _ = stack.pop();
    colors.insert(node.to_string(), DfsColor::Black);
}

/// Compute the deterministic local Lean import graph across a set of `module_name -> source`
/// entries, checking local import resolution, acyclicity, and reporting unimported/orphan modules.
pub fn analyze_lean_import_graph(
    module_sources: &BTreeMap<String, String>,
    required_modules: &BTreeSet<String>,
) -> LeanImportGraphReport {
    let mut adj: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut in_degree: BTreeMap<String, usize> = BTreeMap::new();
    let mut broken_local_imports = Vec::new();
    let mut local_import_edges = 0usize;

    for module in module_sources.keys() {
        adj.insert(module.clone(), Vec::new());
        in_degree.insert(module.clone(), 0);
    }

    for (module, src) in module_sources {
        let mut seen_targets = BTreeSet::new();
        for imp in extract_lean_header_imports(src) {
            if module_sources.contains_key(&imp) {
                if seen_targets.insert(imp.clone()) {
                    if let Some(list) = adj.get_mut(module) {
                        list.push(imp.clone());
                    }
                    if let Some(deg) = in_degree.get_mut(&imp) {
                        *deg += 1;
                    }
                    local_import_edges += 1;
                }
            } else {
                let root_ns = imp.split('.').next().unwrap_or("");
                if !LEAN_BUILTIN_IMPORT_ROOTS.contains(&root_ns) {
                    broken_local_imports.push((module.clone(), imp));
                }
            }
        }
    }

    let mut colors: BTreeMap<String, DfsColor> = module_sources
        .keys()
        .map(|m| (m.clone(), DfsColor::White))
        .collect();
    let mut stack = Vec::new();
    let mut cycles = Vec::new();
    for module in module_sources.keys() {
        if colors.get(module).copied().unwrap_or(DfsColor::White) == DfsColor::White {
            dfs_find_import_cycles(module, &adj, &mut colors, &mut stack, &mut cycles);
        }
    }

    let mut unimported_modules = Vec::new();
    let mut unregistered_unimported_modules = Vec::new();
    let mut isolated_modules = Vec::new();
    for (module, &deg) in &in_degree {
        if deg == 0 {
            unimported_modules.push(module.clone());
            if !required_modules.contains(module) {
                unregistered_unimported_modules.push(module.clone());
            }
            let out_deg = adj.get(module).map_or(0, Vec::len);
            if out_deg == 0 {
                isolated_modules.push(module.clone());
            }
        }
    }

    LeanImportGraphReport {
        total_modules: module_sources.len(),
        local_import_edges,
        broken_local_imports,
        cycles,
        unimported_modules,
        unregistered_unimported_modules,
        isolated_modules,
    }
}

fn lean_module_name_from_proofs_path(proofs_dir: &Path, path: &Path) -> Result<String, String> {
    let rel = path.strip_prefix(proofs_dir).map_err(|e| {
        format!(
            "failed to strip {} from {}: {e}",
            proofs_dir.display(),
            path.display()
        )
    })?;
    let without_ext = rel.with_extension("");
    let mut parts = Vec::new();
    for comp in without_ext.components() {
        let s = comp.as_os_str().to_str().ok_or_else(|| {
            format!(
                "non-UTF8 path component in Lean proof path: {}",
                path.display()
            )
        })?;
        parts.push(s);
    }
    require_non_empty(&parts, || {
        format!("empty Lean module name for {}", path.display())
    })?;
    Ok(parts.join("."))
}

fn check_partial_decl_ratchet(
    rel: &str,
    partial_hits: &[LeanBypassFinding],
    partial_allowlist: &BTreeMap<&str, usize>,
) -> Result<usize, Vec<String>> {
    if partial_hits.is_empty() {
        return Ok(0);
    }
    if let Some(&ceiling) = partial_allowlist.get(rel) {
        if partial_hits.len() > ceiling {
            return Err(vec![format!(
                "{}: {}: allowlisted tactic `partial` decl count increased ({} > ceiling {ceiling})",
                LeanBypassKind::PartialDecl.error_code(),
                rel,
                partial_hits.len()
            )]);
        }
        return Ok(partial_hits.len());
    }
    let errs = partial_hits
        .iter()
        .map(|f| {
            format!(
                "{}: {}:{}: unallowlisted `{}` in non-tactic Lean module",
                f.kind.error_code(),
                rel,
                f.line,
                f.detail
            )
        })
        .collect();
    Err(errs)
}

fn gate15_lean_anti_bypass_and_import_graph(root: &Path) -> Result<String, String> {
    let proofs_dir = root.join("verification/gpu-lower/proofs");
    let mut all_files = Vec::new();
    walk_files(&proofs_dir, &mut all_files)?;
    all_files.retain(|p| p.extension().and_then(|s| s.to_str()) == Some("lean"));
    all_files.sort();
    require_non_empty(&all_files, || {
        format!(
            "gate15 scanned zero .lean files under {}",
            proofs_dir.display()
        )
    })?;

    let partial_allowlist: BTreeMap<&str, usize> =
        PARTIAL_DECL_TACTIC_ALLOWLIST.iter().copied().collect();
    let partial_allowlist_total: usize = partial_allowlist.values().sum();

    let mut module_sources: BTreeMap<String, String> = BTreeMap::new();
    let mut errors = Vec::new();
    let mut allowlisted_partial_total = 0usize;

    for path in &all_files {
        let rel = rel_str(root, path);
        let mod_name = lean_module_name_from_proofs_path(&proofs_dir, path)?;
        let src = fs::read_to_string(path)
            .map_err(|e| format!("gate15 failed reading {}: {e}", path.display()))?;
        let findings = scan_lean_anti_bypass(&src);
        let mut partial_hits: Vec<LeanBypassFinding> = Vec::new();
        for f in findings {
            match f.kind {
                LeanBypassKind::BypassAttribute(_)
                | LeanBypassKind::InitializeCommand
                | LeanBypassKind::UnsafeModifier => {
                    errors.push(format!(
                        "{}: {}:{}: forbidden Lean anti-bypass construct `{}`",
                        f.kind.error_code(),
                        rel,
                        f.line,
                        f.detail
                    ));
                }
                LeanBypassKind::PartialDecl => {
                    partial_hits.push(f);
                }
            }
        }
        match check_partial_decl_ratchet(&rel, &partial_hits, &partial_allowlist) {
            Ok(n) => allowlisted_partial_total += n,
            Err(mut errs) => errors.append(&mut errs),
        }
        module_sources.insert(mod_name, src);
    }

    let mut required_modules = BTreeSet::new();
    for rel in REQUIRED_LEAN_FILES {
        if let Some(stem) = rel
            .strip_prefix("verification/gpu-lower/proofs/")
            .and_then(|s| s.strip_suffix(".lean"))
        {
            required_modules.insert(stem.replace('/', "."));
        }
    }
    let graph = analyze_lean_import_graph(&module_sources, &required_modules);
    for (importer, missing) in &graph.broken_local_imports {
        errors.push(format!(
            "E_LEAN_BROKEN_IMPORT: `{importer}` imports missing local module `{missing}`"
        ));
    }
    for cycle in &graph.cycles {
        errors.push(format!(
            "E_LEAN_IMPORT_CYCLE: cyclic Lean import detected: {}",
            cycle.join(" -> ")
        ));
    }
    for unreg in &graph.unregistered_unimported_modules {
        errors.push(format!(
            "E_LEAN_UNREGISTERED_ROOT: unimported Lean module `{unreg}` is not registered in REQUIRED_LEAN_FILES (register after Lean 4.35 verification or remove orphan proof)"
        ));
    }

    fail_on_hits(
        &errors,
        "",
        "Whole-library Lean anti-bypass & import-graph lint failed (supplementary CI defense-in-depth alongside triple-kernel Lean 4.35 replay)",
    )?;

    Ok(format!(
        "15/23 Whole-library Lean anti-bypass & import-graph lint clean ({} .lean files, 0 bypass attrs/unsafe/init, {allowlisted_partial_total} <= {partial_allowlist_total} allowlisted tactic partial decls, {} local import edges, 0 broken imports, 0 cycles, import-graph roots={}, unregistered-unimported={}, isolated={}; supplementary CI defense-in-depth alongside triple-kernel Lean 4.35 + nanoda_bin 8 MiB + con-ron + leanchecker-paranoid)",
        graph.total_modules,
        graph.local_import_edges,
        graph.unimported_modules.len(),
        graph.unregistered_unimported_modules.len(),
        graph.isolated_modules.len(),
    ))
}

// ============================================================================
// Gate 16: Docs Metric Synchronization & Zero Private-Leak Hygiene
// ============================================================================

fn gate16_docs_sync(root: &Path) -> Result<String, String> {
    match crate::public_release::check_docs_sync_at(root, PCC_PROD_LOC_CEILING) {
        Ok((metrics, checked_docs)) => Ok(format!(
            "16/23 Docs sync & zero private-leak hygiene clean ({checked_docs} docs checked, Verus {}/{} obligations / {} spec_fns / {} consts, {} .lean files, noble-pcc ceiling {})",
            metrics.verus_obligations,
            metrics.verus_obligations,
            metrics.verus_spec_fns,
            metrics.verus_consts,
            metrics.lean_file_count,
            crate::public_release::format_with_commas(metrics.pcc_prod_loc_ceiling),
        )),
        Err(errs) => fail_with_violations(
            &errs,
            "",
            format!(
                "Docs sync & private-leak hygiene gate failed ({} violation(s))",
                errs.len()
            ),
        ),
    }
}

// ============================================================================
// Gate 17: Typed `.npkg` v3 admission keeps code + meaning binding required
// ============================================================================

fn gate17_admission_binding(root: &Path) -> Result<String, String> {
    let summary = crate::admission_gate::check_repo(root).or_else(|errs| {
        fail_with_violations(
            &errs,
            "",
            format!(
                ".npkg v3 admission binding gate failed ({} violation(s))",
                errs.len()
            ),
        )
    })?;
    Ok(format!(
        "17/23 .npkg v3 admission binding clean ({summary})"
    ))
}

// ============================================================================
// Gate 18: Proof-attachment & unit-test-to-proof migration ratchet
// ============================================================================

fn gate18_proof_attachment_and_ratchet(root: &Path) -> Result<String, String> {
    let report = noble_ci_gates::proof_attachment_gate::check_proof_attachment(root)?;
    if !report.is_clean() {
        for f in &report.findings {
            eprintln!("[{}] {}: {}", f.code, f.path, f.detail);
        }
        return Err(format!(
            "Proof-attachment & unit-test-to-proof migration ratchet failed ({} finding(s))",
            report.findings.len()
        ));
    }
    Ok(format!(
        "18/23 Proof-attachment & unit-test-to-proof migration ratchet clean (src_unit_tests={}/{}, {} verus crates / {} files clean, {} ledger entries verified)",
        report.actual_src_unit_tests,
        report.max_src_unit_tests,
        report.verus_crates_audited,
        report.verus_files_audited,
        report.ledger_entries_verified,
    ))
}

// ============================================================================
// Gate 19: `tools/` Sprawl Downward Ceiling Ratchet
// ============================================================================

/// Evaluate the `tools/` sprawl downward ceiling against measured directory and crate manifest counts.
pub fn check_tools_sprawl_ceiling(
    tools_dir_count: usize,
    tools_crate_manifest_count: usize,
    dir_ceiling: usize,
    crate_manifest_ceiling: usize,
) -> Result<(), String> {
    if tools_dir_count == 0 || tools_crate_manifest_count == 0 {
        return Err(format!(
            "E_TOOLS_SPRAWL_REGRESSION: vacuous tools/ scan (tools_dirs={tools_dir_count}, tools_crate_manifests={tools_crate_manifest_count})"
        ));
    }
    let mut violations = Vec::new();
    if tools_dir_count > dir_ceiling {
        violations.push(format!(
            "tools/ top-level directory count {tools_dir_count} > ceiling {dir_ceiling}"
        ));
    }
    if tools_crate_manifest_count > crate_manifest_ceiling {
        violations.push(format!(
            "tools/*/Cargo.toml crate manifest count {tools_crate_manifest_count} > ceiling {crate_manifest_ceiling}"
        ));
    }
    ensure(violations.is_empty(), || {
        format!("E_TOOLS_SPRAWL_REGRESSION: {}", violations.join("; "))
    })
}

fn reject_tools_symlink(
    root: &Path,
    path: &Path,
    meta: &fs::Metadata,
    label: &str,
) -> Result<(), String> {
    ensure(!meta.file_type().is_symlink(), || {
        format!(
            "E_TOOLS_SPRAWL_REGRESSION: {label}: {}",
            rel_str(root, path)
        )
    })
}

fn gate19_tools_sprawl_ratchet(root: &Path) -> Result<String, String> {
    let tools_dir = root.join("tools");
    let tools_meta = fs::symlink_metadata(&tools_dir).map_err(|e| {
        format!(
            "E_TOOLS_SPRAWL_REGRESSION: required directory {} missing/unreadable: {e}",
            tools_dir.display()
        )
    })?;
    ensure(
        !tools_meta.file_type().is_symlink() && tools_meta.is_dir(),
        || {
            format!(
                "E_TOOLS_SPRAWL_REGRESSION: {} must be a real non-symlink directory",
                tools_dir.display()
            )
        },
    )?;

    let mut top_dirs: BTreeSet<String> = BTreeSet::new();
    let mut crate_manifests: BTreeSet<String> = BTreeSet::new();
    for entry in fs::read_dir(&tools_dir).map_err(|e| {
        format!(
            "E_TOOLS_SPRAWL_REGRESSION: read_dir {} failed: {e}",
            tools_dir.display()
        )
    })? {
        let entry = entry.map_err(|e| {
            format!(
                "E_TOOLS_SPRAWL_REGRESSION: read_dir {} entry failed: {e}",
                tools_dir.display()
            )
        })?;
        let name = entry.file_name().to_string_lossy().to_string();
        if name == "target" {
            continue;
        }
        let path = entry.path();
        let meta = fs::symlink_metadata(&path).map_err(|e| {
            format!(
                "E_TOOLS_SPRAWL_REGRESSION: symlink_metadata {} failed: {e}",
                path.display()
            )
        })?;
        reject_tools_symlink(root, &path, &meta, "symlink encountered under tools/")?;
        if meta.is_dir() {
            top_dirs.insert(name.clone());
            let manifest = path.join("Cargo.toml");
            if let Ok(m_meta) = fs::symlink_metadata(&manifest) {
                reject_tools_symlink(root, &manifest, &m_meta, "symlink Cargo.toml under tools/")?;
                if m_meta.is_file() {
                    crate_manifests.insert(name);
                }
            }
        }
    }

    check_tools_sprawl_ceiling(
        top_dirs.len(),
        crate_manifests.len(),
        TOOLS_DIR_CEILING,
        TOOLS_CRATE_MANIFEST_CEILING,
    )?;

    let workflow_ncls = count_workflow_ncl_files(root, "E_WORKFLOW_SPRAWL_REGRESSION: ")?;
    if workflow_ncls > WORKFLOW_NCL_CEILING {
        return Err(format!(
            "E_WORKFLOW_SPRAWL_REGRESSION: workflows/*.ncl count {workflow_ncls} exceeds downward ceiling {WORKFLOW_NCL_CEILING}"
        ));
    }
    let workflow_nested_ncls =
        count_nested_workflow_ncl_files(root, "E_WORKFLOW_SPRAWL_REGRESSION: ")?;
    if workflow_nested_ncls > WORKFLOW_NESTED_NCL_CEILING {
        return Err(format!(
            "E_WORKFLOW_SPRAWL_REGRESSION: workflows/*/*.ncl count {workflow_nested_ncls} exceeds downward ceiling {WORKFLOW_NESTED_NCL_CEILING}"
        ));
    }

    Ok(format!(
        "19/23 tools/ & workflows/ sprawl downward ceiling ratchet clean (tools_dirs={} <= {TOOLS_DIR_CEILING}, tools_crate_manifests={} <= {TOOLS_CRATE_MANIFEST_CEILING}, workflows={workflow_ncls} <= {WORKFLOW_NCL_CEILING}, workflows_nested={workflow_nested_ncls} <= {WORKFLOW_NESTED_NCL_CEILING})",
        top_dirs.len(),
        crate_manifests.len(),
    ))
}

fn gate20_proof_sync_drift(root: &Path) -> Result<String, String> {
    let summary = crate::proof_sync::check_proof_sync_gate(root)?;
    Ok(format!(
        "20/23 Cryptographic proof-sync drift gate clean ({} invariants verified: http1={} B, dns={} B, r5_composed={} B)",
        summary.checked_invariants,
        summary.http1_len,
        summary.dns_len,
        summary.composed_root_len,
    ))
}

// ============================================================================
// Gate 21: Single-Executable-Container (`.npkg` v3 Only) & Zero-Secondary-Format Ratchet
// ============================================================================

const RETIRED_SECONDARY_CONTAINER_SYMBOLS: &[&str] = &[
    "parse_and_verify_nsto",
    "build_nsto_bytes",
    "NstoArtifact",
    "NstoIsa",
    "noble_verify_nsto_v1_abi",
];

const RETIRED_STANDALONE_SO_FILES: &[&str] = &["package_so.rs", "noble_package.rs"];

const RETIRED_STANDALONE_SO_SRC_SYMBOLS: &[&str] = &[
    "verify-package-so",
    "SubprocessPackageSoVerifier",
    "noble_bind_contract!",
    "run_verify_package_so_cli",
    "verify_package_so_bytes",
    "pub fn load_admitted_boundary_package_pinned",
];

fn gate21_single_executable_container_ratchet(root: &Path) -> Result<String, String> {
    let mut violations = Vec::new();

    // 1. ZERO `.nsto` files anywhere in the repository!
    let mut all_files = Vec::new();
    for dir in [
        "crates",
        "tools",
        "tests",
        "examples",
        "workflows",
        "docs",
        "verification",
    ] {
        let p = root.join(dir);
        if p.is_dir() {
            let mut stack = vec![p];
            while let Some(cur) = stack.pop() {
                if let Ok(rd) = fs::read_dir(&cur) {
                    for ent in rd.flatten() {
                        let ep = ent.path();
                        let name = ent.file_name().to_string_lossy().to_string();
                        if name == "target" || name == ".git" || name == "node_modules" {
                            continue;
                        }
                        if ep.is_dir() {
                            stack.push(ep);
                        } else if ep.is_file() {
                            all_files.push(ep);
                        }
                    }
                }
            }
        }
    }

    let mut nsto_files = 0usize;
    let mut checked_code_files = 0usize;
    for path in &all_files {
        let rel = rel_str(root, path);
        if path.extension().and_then(|s| s.to_str()) == Some("nsto") {
            nsto_files += 1;
            violations.push(format!(
                "E_SECONDARY_CONTAINER_FILE_FORBIDDEN: retired `.nsto` binary container present at `{rel}`"
            ));
        }

        let file_name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if (rel.starts_with("crates/") || rel.starts_with("tools/"))
            && RETIRED_STANDALONE_SO_FILES.contains(&file_name)
        {
            violations.push(format!(
                "E_STANDALONE_SO_FILE_FORBIDDEN: retired standalone `.so` module present at `{rel}` (use `.npkg` v3 only)"
            ));
        }

        // 2. Scan production Rust/C/H/TS/JS/Py/Go sources under crates/, tools/, examples/ for
        //    retired `.nsto` parser/builder/ABI symbols and retired standalone `.so` entrypoints.
        let is_code_dir =
            rel.starts_with("crates/") || rel.starts_with("tools/") || rel.starts_with("examples/");
        let ext = path.extension().and_then(|s| s.to_str()).unwrap_or("");
        let is_code_ext = matches!(ext, "rs" | "c" | "h" | "ts" | "js" | "mjs" | "py" | "go");
        if is_code_dir && is_code_ext {
            checked_code_files += 1;
            if let Ok(src) = fs::read_to_string(path) {
                push_retired_symbol_hits(
                    &rel,
                    &src,
                    RETIRED_SECONDARY_CONTAINER_SYMBOLS,
                    "E_SECONDARY_CONTAINER_SYMBOL_FORBIDDEN",
                    "retired symbol",
                    &mut violations,
                );
                let is_prod_rust_src = ext == "rs" && rel.contains("/src/");
                if is_prod_rust_src {
                    push_retired_symbol_hits(
                        &rel,
                        &src,
                        RETIRED_STANDALONE_SO_SRC_SYMBOLS,
                        "E_STANDALONE_SO_SYMBOL_FORBIDDEN",
                        "retired standalone `.so` symbol (use `.npkg` v3 only):",
                        &mut violations,
                    );
                }
            }
        }
    }

    // 3. Enforce ZERO unwitnessed TLB flushes, ZERO `PIN-ONLY` W^X seal bypasses,
    //    SINGLE-SITE linear `SealPermit` W^X funnel (`WX_SEAL_SITES.len() == 1`),
    //    ZERO legacy `.npkg` v1/v2 sites in `noble-embed`, and ZERO `unadmitted-raw-images` features!
    if !crate::admission_gate::WX_UNWITNESSED_FLUSH_SITES.is_empty() {
        violations.push(format!(
            "E_UNWITNESSED_TLB_FLUSH_FORBIDDEN: WX_UNWITNESSED_FLUSH_SITES must stay empty (0 sites), found {}",
            crate::admission_gate::WX_UNWITNESSED_FLUSH_SITES.len()
        ));
    }
    if crate::admission_gate::WX_SEAL_SITES.len() != 1 {
        violations.push(format!(
            "E_WX_SEAL_MULTI_SITE_FORBIDDEN: WX_SEAL_SITES must stay ratcheted to 1 single linear SealPermit funnel, found {}",
            crate::admission_gate::WX_SEAL_SITES.len()
        ));
    }
    if !crate::admission_gate::EMBED_LEGACY_NPKG_SITES.is_empty() {
        violations.push(format!(
            "E_EMBED_LEGACY_NPKG_FORBIDDEN: EMBED_LEGACY_NPKG_SITES must stay empty (0 sites), found {}",
            crate::admission_gate::EMBED_LEGACY_NPKG_SITES.len()
        ));
    }
    for site in crate::admission_gate::WX_SEAL_SITES {
        if site.reason.contains("PIN-ONLY") {
            violations.push(format!(
                "E_PIN_ONLY_WX_SEAL_FORBIDDEN: `{}` (`{}`) retains retired PIN-ONLY W^X seal bypass",
                site.file, site.function
            ));
        }
    }
    for manifest_rel in [
        "Cargo.toml",
        "crates/noble-embed/Cargo.toml",
        "tools/Cargo.toml",
    ] {
        if let Ok(m) = fs::read_to_string(root.join(manifest_rel)) {
            if m.contains("unadmitted-raw-images") {
                violations.push(format!(
                    "E_UNADMITTED_RAW_IMAGES_FORBIDDEN: retired feature `unadmitted-raw-images` present in `{manifest_rel}`"
                ));
            }
        }
    }

    // 4. Enforce formal Verus + Lean 4.35 triple-kernel proof attachment for single-container uniqueness.
    let proof_anchors: &[(&str, &[&str])] = &[
        (
            "crates/noble-pcc-elf-core/src/npkg_header_core/v3.rs",
            &[
                "pub fn validate_single_executable_container_magic",
                "proof fn lemma_secondary_container_magics_refuted",
                "pub fn parse_npkg_v3_dep_table_header",
            ],
        ),
        (
            "crates/noble-verified-cores/src/store_core.rs",
            &[
                "pub fn check_single_container_cas_node_admitted",
                "SecondaryContainerForbidden",
            ],
        ),
        (
            "verification/gpu-lower/proofs/NobleStoreDagCompositionProof.lean",
            &[
                "theorem npkg_v3_magic_unique",
                "theorem retired_nsto_magic_refuted",
                "theorem store_native_cas_zero_repack_bytes_eq",
                "theorem store_native_npkg_v3_cas_dag_hotswap_exact",
            ],
        ),
        (
            "flake.nix",
            &[
                "NobleStoreDagCompositionProof.npkg_v3_magic_unique",
                "NobleStoreDagCompositionProof.retired_nsto_magic_refuted",
                "NobleStoreDagCompositionProof.store_native_npkg_v3_cas_dag_hotswap_exact",
            ],
        ),
    ];
    for (rel, needles) in proof_anchors {
        let src = match fs::read_to_string(root.join(rel)) {
            Ok(s) => s,
            Err(e) => {
                violations.push(format!("E_SINGLE_CONTAINER_IO: read `{rel}` failed: {e}"));
                continue;
            }
        };
        violations.extend(needles.iter().filter(|n| !src.contains(*n)).map(|n| {
            format!(
                "E_SINGLE_CONTAINER_PROOF_UNATTACHED: `{rel}` missing required proof symbol `{n}`"
            )
        }));
    }

    if !violations.is_empty() {
        for v in &violations {
            eprintln!("{v}");
        }
        return Err(format!(
            "Single-executable-container & zero-secondary-format ratchet failed ({} violation(s))",
            violations.len()
        ));
    }

    Ok(format!(
        "21/23 Single-executable-container (.npkg v3 only) & zero-secondary-format ratchet clean (0 .nsto files, {checked_code_files} code files scanned, 0 unwitnessed TLB flushes, 0 PIN-ONLY W^X seals, Verus + Lean 4.35 proofs attached; nsto_files={nsto_files})"
    ))
}

// ============================================================================
// Public Entrypoints
// ============================================================================

pub fn run_check_tcb_hygiene(args: &[String]) -> Result<(), String> {
    if parse_no_args_help(
        args,
        "check-tcb-hygiene",
        "Usage: cargo xtask check-tcb-hygiene\n\nRuns all 23 permanent static TCB hygiene, anti-regression, admission-binding, docs-sync, proof-attachment, tools-sprawl, proof-sync, single-executable-container, monotonic ratchet & Ouroboros self-host gates (supplementary CI defense-in-depth alongside triple-kernel Lean 4.35 replay).",
    )? {
        return Ok(());
    }

    type HygieneGateFn = fn(&Path) -> Result<String, String>;
    let root = repo_root()?;
    let gates: [HygieneGateFn; 23] = [
        gate1_zero_allow,
        gate2_forbid_unsafe,
        gate3_zero_witness_deserialize,
        gate4_zero_join_dom_html,
        gate5_loopback_and_zero_oleans,
        gate6_lean_proofs_and_flake_sync,
        gate7_mneme_vault,
        gate8_zero_synthetic_verified,
        gate9_agents_md_size,
        gate10_pcc_prod_loc,
        gate11_zero_posix,
        gate12_js_website_closure,
        gate13_hardcoded_nix_store,
        gate14_zero_bash_python_scripts,
        gate15_lean_anti_bypass_and_import_graph,
        gate16_docs_sync,
        gate17_admission_binding,
        gate18_proof_attachment_and_ratchet,
        gate19_tools_sprawl_ratchet,
        gate20_proof_sync_drift,
        gate21_single_executable_container_ratchet,
        crate::ratchet::gate22_monotonic_ratchet_tightness,
        crate::ouroboros_gate::gate23_ouroboros_self_host_ratchet,
    ];

    let mut failed = 0usize;
    for gate in gates {
        match gate(&root) {
            Ok(msg) => println!("[TCB-HYGIENE PASS] {msg}"),
            Err(msg) => {
                eprintln!("[TCB-HYGIENE FAIL] {msg}");
                failed += 1;
            }
        }
    }

    let total_u32 = u32::try_from(gates.len()).unwrap_or(u32::MAX);
    let failed_u32 = u32::try_from(failed).unwrap_or(u32::MAX);
    let passed_u32 = total_u32.saturating_sub(failed_u32);
    if noble_verified_cores::workflow_xtask_core::check_xtask_hygiene_and_admission_gate(
        passed_u32, total_u32, failed_u32, 0,
    )
    .is_err()
    {
        return Err(format!("{failed} TCB hygiene gate(s) failed"));
    }

    println!("ALL_TCB_HYGIENE_GATES_PASSED");
    Ok(())
}

pub fn run_test_gate_coverage_controls(args: &[String]) -> Result<(), String> {
    if args
        .first()
        .is_some_and(|first| matches!(first.as_str(), "-h" | "--help"))
    {
        println!(
            "\
Usage: cargo xtask test-gate-coverage-controls [extra-libtest-args...]

Runs the pure-Rust data-control regression suites for the two coverage gates:
  - xtask::vermilion::*   (roster completeness, per-module coverage, solver provenance)
  - xtask::verus_pins::*  (reviewed-property drift, roster gaps, unextractable sources)"
        );
        return Ok(());
    }

    let root = repo_root()?;
    let mut cargo_args = vec![
        "test",
        "--offline",
        "--package",
        "xtask",
        "--lib",
        "--",
        "vermilion::",
        "verus_pins::",
    ];
    for a in args {
        cargo_args.push(a.as_str());
    }
    run_status("cargo", &cargo_args, Some(&root), &BTreeMap::new())
}
