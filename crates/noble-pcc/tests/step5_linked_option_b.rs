#![forbid(unsafe_code)]
//! Comprehensive Step 5 Gate Suite (`crates/noble-pcc/tests/step5_linked_option_b.rs`).
//!
//! Verifies ALL Step 5B Consumer-Owned Linked Option B Admission requirements end-to-end:
//! 1. Non-FNV callers (`rfc1071_cksum_u8` AND `bytes_eq_avx512`) pass standalone consumer-owned
//!    linked Option B admission with real canonical placed callee bytes, non-empty `linkTable` +
//!    `calleeTable`, leading `validateStoreWorldLinked ... = Bool.true`, `ExecStoreWorldLinkedWithRes`,
//!    exact `call rel32` target offsets, transitive ISA (`AVX512` check!), and certified inclusive
//!    native-instruction bounds bound into `AdmissionCapability`.
//! 2. Nested 2-level caller (`outer -> mid -> rfc1071_cksum_u8`) passes standalone linked Option B
//!    admission: consumer derives the full 3-node transitive dependency graph, binds all 6
//!    hostile-store properties at every edge, and proves the nested caller's bound is an exact
//!    instance of `outer_non_call + 1 + (mid_non_call + 1 + leaf_inclusive_bound)`.
//! 3. Every substitution, leakage, ISA, cycle, stack, and model negative control FAILS CLOSED:
//!    - Callee byte substitution (`E_LINKED_CALLEE_SUBSTITUTION`)
//!    - Contract / `SwImportId` substitution (`E_LINKED_CONTRACT_MISMATCH`)
//!    - Placement / `callRel32` target offset substitution (`E_LINKED_PLACEMENT_MISMATCH`)
//!    - Model substitution: `NobleRegionMachine` (`E_ADMISSION_MODEL_ONLY_NOT_ADMITTED`) &
//!      mismatched admitted model (`E_LINKED_MODEL_MISMATCH`)
//!    - Leakage downgrade: `Secret` caller arg -> `Public` callee param
//!      (`E_LINKED_LEAKAGE_SECRET_TO_PUBLIC`), observer mismatch
//!      (`E_LINKED_LEAKAGE_OBSERVER_MISMATCH`), weakened policy (`E_LINKED_LEAKAGE_POLICY_WEAKENED`)
//!    - Fake zero `peakStackFn` (`E_LINKED_ZERO_PEAK_STACK`)
//!    - Incompatible transitive dependency (`E_LINKED_TRANSITIVE_INCOMPATIBLE` &
//!      `E_LINKED_ISA_INELIGIBLE`), dependency cycle (`E_LINKED_DEPENDENCY_CYCLE`),
//!      missing callee (`E_LINKED_MISSING_CALLEE`), checker mismatch (`E_LINKED_CHECKER_MISMATCH`),
//!      stack budget exceeded (`E_LINKED_STACK_BUDGET_EXCEEDED`), and `RegAllocLinked` quarantine.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use noble_pcc::pcc_elf::{LeanTrustOptions, DEFAULT_LEAN_BIN};
use noble_pcc::pqc_lms::{
    canonical_spec_manifest_signing_message, encode_hex, shake256_32, LmsPublicKey, LmsSignature,
    LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, LMS_MAX_LEAVES,
    LMS_SHAKE_M32_H5,
};
use noble_pcc::release::option_b_sandbox::{
    elaborate_and_export_in_sandbox, verify_option_b_export, OptionBExpectedDefValue,
    OptionBExprAst, OptionBPinnedBaseClosure, OptionBSandboxPolicy, OptionBStatementAuthority,
    OPTB_BINDING_DEF_ABI_ID, OPTB_BINDING_DEF_ARTIFACT, OPTB_BINDING_DEF_CANDIDATE_SSA,
    OPTB_BINDING_DEF_CONTRACT_ID, OPTB_BINDING_DEF_SPEC_ID,
};
use noble_pcc::release::spec_manifest::{
    compute_spec_profile_manifest_blake3, HardeningPolicy, SpecProfileIdentityInput,
    UntrustedSpecProfileManifest, SPEC_PROFILE_MANIFEST_SCHEMA,
};
use noble_pcc::release::option_b_stmt_builder::{
    build_store_world_linked_pcc_sound_stmt_ast, E_OPTB_STORE_WORLD_CALLEE_METADATA_REQUIRED,
    E_OPTB_UNSUPPORTED_CALLEE_KIND,
};
use noble_pcc::release::{
    build_consumer_linked_store_world_obligation, build_regalloc_linked_stmt_ast,
    certify_linked_option_b_export_from_ssa, certify_linked_option_b_from_ssa,
    evidence::{
        AdapterSoundnessMeta, CallableCalleeWitness, CallerVisibleMemoryObligations,
        ConsumerAdmissionPolicy, EntryPreconditionWitness, EstablishedProperties,
        EvidenceIdentities, ExecutionModel, LeakagePolicyEvidence, LeakagePolicyKind, ProofScope,
        PropertyStatus, ReleaseProfile, ResearchEvidence, ResourceObserverKind,
        SpecAgreementEvidence, StackInitialStateAssumption, TheoremRef,
        E_ADMISSION_MODEL_ONLY_NOT_ADMITTED,
    },
    linked_admission::{
        check_call_site_leakage_compatibility, decode_call_rel32_at, encode_call_rel32,
        BuiltinCalleeKind, CalleeLeakageContract, CallerLeakageContext, CallerLinkedSpec,
        ConsumerLinkedAdmissionBundle, ConsumerLinkedGraph, DeclaredCallSite,
        EntryPreconditionBinding, ExecFnBinding, LinkedCalleeBindingSpec, LinkedMemoryEffect,
        NestedCalleeLayout, ObserverModel, PeakStackFnBinding, ResolvedLinkedCallee, SecrecyLabel,
        ALL_BUILTIN_CALLEE_KINDS, E_LINKED_CALLEE_SUBSTITUTION, E_LINKED_CHECKER_MISMATCH,
        E_LINKED_CONTRACT_MISMATCH, E_LINKED_DEPENDENCY_CYCLE, E_LINKED_ISA_INELIGIBLE,
        E_LINKED_LEAKAGE_MISSING_CALLEE_CONTRACT, E_LINKED_LEAKAGE_MISSING_CALLER_ARG_LABELS,
        E_LINKED_LEAKAGE_OBSERVER_MISMATCH, E_LINKED_LEAKAGE_POLICY_WEAKENED,
        E_LINKED_LEAKAGE_SECRET_TO_PUBLIC, E_LINKED_LEAKAGE_UNPROVEN, E_LINKED_MISSING_CALLEE,
        E_LINKED_MODEL_MISMATCH, E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW,
        E_LINKED_PLACEMENT_MISMATCH, E_LINKED_STACK_BUDGET_EXCEEDED,
        E_LINKED_TRANSITIVE_INCOMPATIBLE, E_LINKED_ZERO_PEAK_STACK, ISA_MASK_AVX512BW,
        ISA_MASK_AVX512F, ISA_MASK_BASELINE_X86_64, ISA_PROFILE_AVX2, ISA_PROFILE_AVX512,
        ISA_PROFILE_BASELINE_X86_64,
    },
    resource_bound::{
        AccountingRule, BoundExpr, InputDomain, InputParamRange, ProvenBound, ResourceEvidence,
        ResourceUnit, E_BOUND_OVERFLOW,
    },
    ArtifactByteListLayout, BaseOleanCachePolicy, BaseOleanClosure, ConsumerStoreWorldSpec,
    OptionBConsumerSsaCertifyRequest, OptionBExportConsumerSsaCertifyRequest,
    OptionBProgBindingMode, PinnedToolchain, ReleasePolicy, UntrustedReceipt,
    VerificationDepth, VerifiedBaseOleanStage, ENV_NOBLE_PCC_BASE_OLEANS_DIR,
    E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED, E_OPTB_EXPECTED_DEF_VALUE_MISMATCH,
    E_OPTB_UNBOUND_NONBASE_CONST, RELEASE_NANODA_STACK_BYTES, RELEASE_RECEIPT_SCHEMA,
    RELEASE_TRUST_MODEL,
};
use noble_ssa_ast::{
    parse_store_world_ssa_with_resolver, AstError, Blake3Hex, BuiltinCalleeResolver, CalleeLookup,
    ResolvedBuiltinCallee, ResolvedSwCallee, ResolvedSwTarget, StoreWorldEntryPre,
    StoreWorldSsaProgram, StoreWorldStmt,
};

/// Exact 215-byte canonical PIC `rfc1071_cksum_u8` x86-64 machine code (`X86_64CksumSem.rfc1071CksumBytes`).
const RFC1071_CKSUM_TEXT_HEX: &str = "31c04531c04989f14983e1e04d39c873204a0304074a134407084a134407104a134407184883d0004983c0204d39c872e04989f14983e1f84d39c873114a0304074883d0004983c0084d39c872ef4989f14983e1fe4d39c87315420fb70c074801c84883d0004983c0024d39c872eb4939f0730c420fb60c074801c84883d0004889c148c1e92001c883d00089c1c1e91025ffff000001c889c1c1e91025ffff000001c889c1c1e908c1e00809c825ffff00004801d04889c148c1e91025ffff00004801c889c1c1e91025ffff000001c835ffff0000c3";

/// Exact 134-byte canonical PIC `bytes_eq_avx512` x86-64 machine code (`X86_64MemEqSem.bytesEqAvx512Bytes`).
const BYTES_EQ_AVX512_TEXT_HEX: &str = "4885d27e754531c04989d24983e2c0742862b17f486f040762b17f486f0c0662f17d4874c9c461fb93c94983f9ff75504983c0404d39d072d84989d24d29c2743649c7c1ffffffffb9400000004c29d149d3e9c4c1fb92d162b17fca6f040762b17fca6f0c0662f17d4874c9c461fb93c94983f9ff7509c5f877b801000000c3c5f87731c0c3";

const RFC1071_SSA_HEX: &str = "765be172e566484bb9d833e10a2145e70d2aa4ff32e9375d2e78b7dc397660e0";
const BYTES_EQ_SSA_HEX: &str = "b5048a4b7185e806de500d9d063831b38520c495114d5f4e056c3fa243befd7d";

const RFC1071_CALLER_NSSA: &str = "\
@pre readable_slice 0 1 1024
@pre arg_bound 2 0 65535
fn ipv4_cksum_caller(buf.u8 %pkt, %n: i64, %init_sum: i64) -> i64 {
  %sum = call @rfc1071_cksum_u8#765be172e566484bb9d833e10a2145e70d2aa4ff32e9375d2e78b7dc397660e0(%pkt, %n, %init_sum)
  ret %sum
}
";

const BYTES_EQ_CALLER_NSSA: &str = "\
@pre readable_slice 0 2 1024
@pre readable_slice 1 2 1024
fn token_eq_caller(buf.u8 %lhs, buf.u8 %rhs, %n: i64) -> i64 {
  %eq = call @bytes_eq_avx512#b5048a4b7185e806de500d9d063831b38520c495114d5f4e056c3fa243befd7d(%lhs, %rhs, %n)
  ret %eq
}
";

fn decode_hex_bytes(hex: &str) -> Vec<u8> {
    noble_verify_core::decode_hex(hex).expect("valid canonical hex")
}

fn decode_hex_32(hex: &str) -> [u8; 32] {
    decode_hex_bytes(hex)
        .try_into()
        .expect("expected 32-byte BLAKE3 digest")
}

fn thm(name: &str, tag: u8) -> TheoremRef {
    TheoremRef::new("NobleStep5Gate", name, [tag; 32]).expect("valid TheoremRef")
}

fn sound_meta() -> AdapterSoundnessMeta {
    AdapterSoundnessMeta {
        stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
        entry_precondition: EntryPreconditionWitness::Inhabited(thm("entry_inhabited", 0x10)),
        resource_observer: ResourceObserverKind::ConcreteComputable,
    }
}

fn len_n_domain(max_n: u64) -> InputDomain {
    let mut params = BTreeMap::new();
    params.insert(
        "n".to_string(),
        InputParamRange {
            min: 0,
            max: Some(max_n),
        },
    );
    InputDomain::new("packet_len_n", params).expect("valid domain")
}

fn eval_at_n(bound: &ProvenBound, n: u64) -> u64 {
    let mut env = BTreeMap::new();
    env.insert("n".to_string(), n);
    bound.eval_u64(&env).expect("bound evaluation succeeds")
}

fn build_caller_code_with_call(call_insn_offset: usize, target_offset: u64, total_caller_len: usize) -> Vec<u8> {
    assert!(call_insn_offset + 5 < total_caller_len);
    let mut code = vec![0x90u8; total_caller_len];
    // Canonical StoreWorld prologue prefix: `push rbx; sub rsp, 48`
    code[0] = 0x53;
    code[1..8].copy_from_slice(&[0x48, 0x81, 0xec, 0x30, 0x00, 0x00, 0x00]);
    let call_bytes = encode_call_rel32(call_insn_offset as u64, target_offset).expect("encode call rel32");
    code[call_insn_offset..call_insn_offset + 5].copy_from_slice(&call_bytes);
    // Epilogue `pop rbx; ret`
    code[total_caller_len - 2] = 0x5b;
    code[total_caller_len - 1] = 0xc3;
    code
}

fn assemble_linked_image(caller_code: &[u8], target_offset: usize, callee_bytes: &[u8]) -> Vec<u8> {
    assert!(target_offset >= caller_code.len());
    let mut img = Vec::with_capacity(target_offset + callee_bytes.len());
    img.extend_from_slice(caller_code);
    img.resize(target_offset, 0x90);
    img.extend_from_slice(callee_bytes);
    img
}

struct CalleeWitnessSpec<'a> {
    policy: &'a ConsumerAdmissionPolicy,
    name: &'a str,
    model: ExecutionModel,
    bytes: &'a [u8],
    ssa_b3: [u8; 32],
    spec_id: [u8; 32],
    bound: ProvenBound,
    stack_bytes: u64,
    leakage: Option<LeakagePolicyEvidence>,
    profile: ReleaseProfile,
}

fn mint_callee_witness(spec: CalleeWitnessSpec<'_>) -> CallableCalleeWitness {
    let CalleeWitnessSpec {
        policy,
        name,
        model,
        bytes,
        ssa_b3,
        spec_id,
        bound,
        stack_bytes,
        leakage,
        profile,
    } = spec;
    let auth = policy
        .mint_verified_authority(*blake3::hash(format!("stmt:{name}").as_bytes()).as_bytes())
        .expect("mint consumer authority");
    let stack_bound = ProvenBound::new(
        ResourceUnit::StackBytes,
        InputDomain::new("static_stack", BTreeMap::new()).expect("stack dom"),
        BoundExpr::Const(stack_bytes),
        model.clone(),
        AccountingRule::StaticPeakStackBytes,
        format!("NobleStep5.{name}_stack"),
    )
    .expect("stack bound");
    let props = EstablishedProperties {
        return_value: PropertyStatus::Established(thm("ret_eq", 0x21)),
        final_memory: CallerVisibleMemoryObligations {
            output_bytes_match_source: PropertyStatus::Established(thm("out_eq", 0x22)),
            preservation_outside_write_footprint: PropertyStatus::Established(thm("preserve", 0x23)),
            private_frame_extent: PropertyStatus::Established(thm("frame", 0x24)),
            stack_safety: PropertyStatus::Established(thm("stack_safe", 0x25)),
            return_slot_integrity: PropertyStatus::Established(thm("ret_slot", 0x26)),
            region_frame_disjointness: PropertyStatus::Established(thm("disjoint", 0x27)),
            stack_bound: PropertyStatus::Established(stack_bound),
        },
        spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
            spec_id,
            behavioral_spec_ref: thm("spec_eq", 0x28),
        }),
        termination: PropertyStatus::Established(thm("term", 0x29)),
        execution_bound: ResourceEvidence::proven(bound),
        access_safety: PropertyStatus::Established(thm("access", 0x2A)),
        abi_restoration: PropertyStatus::Established(thm("abi", 0x2B)),
        leakage,
    };
    let ev = ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: name.to_string(),
            artifact_blake3: *blake3::hash(bytes).as_bytes(),
            source_ssa_blake3: ssa_b3,
            spec_id: Some(spec_id),
            checker_digest: policy.required_checker_digest,
            statement_authority: auth,
        },
        model,
        ProofScope::UnboundedSymbolic,
        sound_meta(),
        props,
    )
    .expect("valid callee research evidence");
    let cap = policy.authorize(&ev, profile).expect("authorize callee");
    CallableCalleeWitness::from_capability(&cap).expect("callable callee witness")
}

fn authorize_linked_caller(
    policy: &ConsumerAdmissionPolicy,
    graph: &noble_pcc::release::linked_admission::ValidatedLinkedGraph,
    spec_id: [u8; 32],
    leakage: Option<LeakagePolicyEvidence>,
    profile: ReleaseProfile,
) -> ConsumerLinkedAdmissionBundle {
    let auth = policy
        .mint_verified_authority(graph.graph_blake3())
        .expect("mint caller authority");
    let props = EstablishedProperties {
        return_value: PropertyStatus::Established(thm("caller_ret", 0x31)),
        final_memory: CallerVisibleMemoryObligations {
            output_bytes_match_source: PropertyStatus::Established(thm("caller_out", 0x32)),
            preservation_outside_write_footprint: PropertyStatus::Established(thm("caller_pres", 0x33)),
            private_frame_extent: PropertyStatus::Established(thm("caller_frame", 0x34)),
            stack_safety: PropertyStatus::Established(thm("caller_ss", 0x35)),
            return_slot_integrity: PropertyStatus::Established(thm("caller_rsi", 0x36)),
            region_frame_disjointness: PropertyStatus::Established(thm("caller_disj", 0x37)),
            stack_bound: PropertyStatus::Established(graph.composed_stack_bound().clone()),
        },
        spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
            spec_id,
            behavioral_spec_ref: thm("caller_spec", 0x38),
        }),
        termination: PropertyStatus::Established(thm("caller_term", 0x39)),
        execution_bound: ResourceEvidence::proven(graph.composed_inclusive_bound().clone()),
        access_safety: PropertyStatus::Established(thm("caller_acc", 0x3A)),
        abi_restoration: PropertyStatus::Established(thm("caller_abi", 0x3B)),
        leakage,
    };
    let ev = ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: graph.caller_name().to_string(),
            artifact_blake3: graph.linked_image_blake3(),
            source_ssa_blake3: graph.caller_ssa_blake3(),
            spec_id: Some(spec_id),
            checker_digest: graph.checker_digest(),
            statement_authority: auth,
        },
        graph.execution_model().clone(),
        ProofScope::UnboundedSymbolic,
        sound_meta(),
        props,
    )
    .expect("valid linked caller evidence");
    let cap = policy
        .authorize(&ev, profile)
        .expect("authorize linked caller capability");
    ConsumerLinkedAdmissionBundle::bind(&cap, graph.clone()).expect("bind linked admission bundle")
}

/// Recursively checks whether an [`OptionBExprAst`] contains a specific `Const(name)`.
fn ast_contains_const(ast: &OptionBExprAst, needle: &str) -> bool {
    match ast {
        OptionBExprAst::Const(name) | OptionBExprAst::ConstLevels(name, _) => name == needle,
        OptionBExprAst::BVar(_)
        | OptionBExprAst::Sort(_)
        | OptionBExprAst::NatVal(_)
        | OptionBExprAst::StrVal(_) => false,
        OptionBExprAst::App(f, a) => ast_contains_const(f, needle) || ast_contains_const(a, needle),
        OptionBExprAst::Lam { ty, body } | OptionBExprAst::ForallE { ty, body } => {
            ast_contains_const(ty, needle) || ast_contains_const(body, needle)
        }
        OptionBExprAst::LetE { ty, val, body } => {
            ast_contains_const(ty, needle)
                || ast_contains_const(val, needle)
                || ast_contains_const(body, needle)
        }
        OptionBExprAst::Proj {
            type_name,
            idx: _,
            struct_expr,
        } => type_name == needle || ast_contains_const(struct_expr, needle),
    }
}

/// Custom `CalleeLookup` enabling `call_sw @mid#<hash>(...)` alongside all 7 built-in leaves.
struct MidSwCalleeResolver {
    mid_ssa_hex: Blake3Hex,
    mid_stack_bytes: usize,
    mid_entry_pre: StoreWorldEntryPre,
}

impl CalleeLookup for MidSwCalleeResolver {
    fn resolve_builtin(
        &self,
        hash_selector: &str,
        expected_arity: usize,
        callee_idx: usize,
    ) -> Result<ResolvedBuiltinCallee, AstError> {
        BuiltinCalleeResolver::with_builtin_proved_kernels().resolve_builtin(
            hash_selector,
            expected_arity,
            callee_idx,
        )
    }

    fn resolve_sw(
        &self,
        hash_selector: &str,
        expected_arity: usize,
        callee_idx: usize,
    ) -> Result<ResolvedSwTarget, AstError> {
        if self.mid_ssa_hex.as_str().starts_with(hash_selector) && expected_arity == 3 {
            Ok(ResolvedSwTarget::V1Callee(ResolvedSwCallee {
                callee_idx,
                canonical_name: "mid_cksum_wrapper".to_string(),
                depth: 2,
                arity: 3,
                static_stack_bytes: self.mid_stack_bytes,
                ssa_blake3: self.mid_ssa_hex.clone(),
                raw_text_blake3: self.mid_ssa_hex.clone(),
                entry_pre: self.mid_entry_pre.clone(),
            }))
        } else {
            Err(AstError::new(
                "E_SW_CALLEE_UNKNOWN_HASH",
                format!("unknown sw callee `{hash_selector}`"),
            ))
        }
    }
}

#[test]
fn gate1_non_fnv_callers_rfc1071_and_bytes_eq_avx512_pass_linked_option_b_admission() {
    assert_eq!(ALL_BUILTIN_CALLEE_KINDS.len(), 7);
    let checker = [0xC5u8; 32];
    let policy = ConsumerAdmissionPolicy::strict(checker).expect("strict policy");
    let model = ExecutionModel::X86_64StoreWorld;

    // ------------------------------------------------------------------------
    // 1A. Non-FNV caller #1: `ipv4_cksum_caller` -> `rfc1071_cksum_u8` (215 B)
    // ------------------------------------------------------------------------
    let parsed_cksum = parse_store_world_ssa_with_resolver(
        RFC1071_CALLER_NSSA,
        &BuiltinCalleeResolver::with_builtin_proved_kernels(),
    )
    .expect("parse rfc1071 caller .nssa");
    let caller_ssa = decode_hex_32(parsed_cksum.ssa_blake3());
    let rfc_bytes = decode_hex_bytes(RFC1071_CKSUM_TEXT_HEX);
    assert_eq!(rfc_bytes.len(), 215);
    let rfc_ssa = decode_hex_32(RFC1071_SSA_HEX);
    let rfc_spec_id = *blake3::hash(b"noble-spec/v1:rfc1071_cksum_u8").as_bytes();
    let rfc_contract_id = *blake3::hash(b"noble-contract/v1:rfc1071_cksum_u8").as_bytes();
    let rfc_import_id = *blake3::hash(b"noble-sw-import/v1:rfc1071_cksum_u8").as_bytes();
    let rfc_abi_id = *blake3::hash(b"noble-abi/v1:rfc1071_cksum_u8").as_bytes();

    // Leaf bound: 10*n + 24 native instructions
    let rfc_bound = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        len_n_domain(1024),
        BoundExpr::Linear {
            coeff: 10,
            var: "n".to_string(),
            offset: 24,
        },
        model.clone(),
        AccountingRule::InclusiveNativeInsnCount,
        "X86_64CksumSem.rfc1071_inclusive_bound",
    )
    .expect("rfc1071 bound");
    let rfc_witness = mint_callee_witness(CalleeWitnessSpec {
        policy: &policy,
        name: "rfc1071_cksum_u8",
        model: model.clone(),
        bytes: &rfc_bytes,
        ssa_b3: rfc_ssa,
        spec_id: rfc_spec_id,
        bound: rfc_bound,
        stack_bytes: 0,
        leakage: None,
        profile: ReleaseProfile::CallableCallee,
    });
    let rfc_target_off = 64u64;
    let rfc_resolved = ResolvedLinkedCallee::from_callee_witness(
        &rfc_witness,
        LinkedCalleeBindingSpec {
            kind: BuiltinCalleeKind::Rfc1071CksumU8,
            arity: 3,
            lean_contract_ident: BuiltinCalleeKind::Rfc1071CksumU8
                .lean_contract_ident()
                .to_string(),
            lean_linked_callee_ident: "OptBRfc1071.rfc1071LinkedCallee".to_string(),
            entry_precondition: EntryPreconditionBinding {
                lean_def_name: "OptBRfc1071.rfc1071EntryPre".to_string(),
                nonvacuous_theorem: thm("rfc1071_pre_nv", 0x41),
                pre_digest_blake3: [0x42u8; 32],
            },
            target_offset: rfc_target_off,
            placed_bytes: rfc_bytes.clone(),
            placed_bytes_blake3: *blake3::hash(&rfc_bytes).as_bytes(),
            contract_id: rfc_contract_id,
            sw_import_id: rfc_import_id,
            ssa_blake3: rfc_ssa,
            memory_effect: LinkedMemoryEffect::ReadOnly,
            abi_id: rfc_abi_id,
            exec_fn: ExecFnBinding {
                fn_name: "X86_64CallLinkSem.execCksumCallee".to_string(),
                soundness_theorem: thm("rfc1071_exec_sound", 0x43),
            },
            peak_stack_fn: PeakStackFnBinding::Concrete {
                fn_name: "X86_64CallLinkSem.execCksumPeakStack".to_string(),
                soundness_theorem: thm("rfc1071_peak_stack_sound", 0x44),
                static_peak_stack_bytes: 0,
            },
            required_isa_mask: ISA_MASK_BASELINE_X86_64,
            leakage_contract: None,
            nested_layout: None,
        },
    )
    .expect("resolve rfc1071 callee");

    let caller_code = build_caller_code_with_call(24, rfc_target_off, 48);
    assert_eq!(decode_call_rel32_at(&caller_code, 24).expect("decode call"), rfc_target_off);
    let linked_img = assemble_linked_image(&caller_code, rfc_target_off as usize, &rfc_bytes);

    let mut catalog = BTreeMap::new();
    catalog.insert(rfc_import_id, rfc_resolved);

    let caller_spec_id = *blake3::hash(b"noble-spec/v1:ipv4_cksum_caller").as_bytes();
    let caller_contract_id = *blake3::hash(b"noble-contract/v1:ipv4_cksum_caller").as_bytes();
    let caller_abi_id = *blake3::hash(b"noble-abi/v1:ipv4_cksum_caller").as_bytes();
    let graph = ConsumerLinkedGraph::derive_and_bind(
        &CallerLinkedSpec {
            caller_name: "ipv4_cksum_caller".to_string(),
            caller_ssa_blake3: caller_ssa,
            caller_contract_id,
            caller_abi_id,
            caller_spec_id: Some(caller_spec_id),
            execution_model: model.clone(),
            checker_digest: checker,
            caller_frame_bytes: 56,
            max_stack_bytes: 64,
            caller_non_call_insns: BoundExpr::Const(18),
            input_domain: len_n_domain(1024),
            bound_theorem_ref: "OptBRfc1071.ipv4_cksum_inclusive_bound".to_string(),
            caller_isa_mask: ISA_MASK_BASELINE_X86_64,
            target_isa_mask: ISA_PROFILE_BASELINE_X86_64,
            caller_code_len: caller_code.len(),
            linked_image_bytes: linked_img.clone(),
            call_sites: vec![DeclaredCallSite {
                call_insn_offset: 24,
                callee_import_id: rfc_import_id,
                expected_contract_id: rfc_contract_id,
                expected_abi_id: rfc_abi_id,
                expected_target_offset: rfc_target_off,
                caller_arg_labels: None,
                invocation_count: BoundExpr::Const(1),
            }],
            leakage_context: None,
            statement_authority: policy.mint_verified_authority([0xA1u8; 32]).expect("auth"),
        },
        &catalog,
    )
    .expect("rfc1071 caller linked graph derivation succeeds");

    // Verify inclusive bound: 18 + (1 + (10*n + 24)) = 10*n + 43
    assert_eq!(eval_at_n(graph.composed_inclusive_bound(), 0), 43);
    assert_eq!(eval_at_n(graph.composed_inclusive_bound(), 100), 1043);
    assert_eq!(graph.composed_stack_bytes(), 56 + 8);
    assert_eq!(graph.direct_callees().len(), 1);
    assert_eq!(graph.direct_callees()[0].kind(), BuiltinCalleeKind::Rfc1071CksumU8);

    // Build consumer-owned linked Option B obligation & verify AST structure!
    let ob_spec = ConsumerStoreWorldSpec {
        parsed_ssa: &parsed_cksum,
        spec_id: caller_spec_id,
        contract_id: caller_contract_id,
        abi_id: caller_abi_id,
        artifact_blake3: graph.linked_image_blake3(),
        artifact_len: linked_img.len(),
        artifact_layout: ArtifactByteListLayout::ChunkedListOfLists,
        theorem_name: "OptBRfc1071.ipv4_cksum_sound",
        artifact_def_name: "OptBRfc1071.linkedChunks",
        prog_def_name: "OptBRfc1071.prog",
        entry_pre_def_name: "OptBRfc1071.entryPre",
        max_stack_bytes: 64,
        prog_binding_mode: OptionBProgBindingMode::DirectExactDef,
        nonvacuous_theorem_name: "OptBRfc1071.nonvacuous",
        behavioral_spec: None,
    };
    let obligation = build_consumer_linked_store_world_obligation(
        &ob_spec,
        "OptBRfc1071.callerChunks",
        &graph,
    )
    .expect("build linked Option B obligation for rfc1071 caller");

    // Audit P0-2 & P3-4 negative controls: linked CompanionProgEq and caller_def_name == artifact_def_name fail closed!
    let companion_spec = ConsumerStoreWorldSpec {
        parsed_ssa: ob_spec.parsed_ssa,
        spec_id: ob_spec.spec_id,
        contract_id: ob_spec.contract_id,
        abi_id: ob_spec.abi_id,
        artifact_blake3: ob_spec.artifact_blake3,
        artifact_len: ob_spec.artifact_len,
        artifact_layout: ob_spec.artifact_layout,
        theorem_name: ob_spec.theorem_name,
        artifact_def_name: ob_spec.artifact_def_name,
        prog_def_name: ob_spec.prog_def_name,
        entry_pre_def_name: ob_spec.entry_pre_def_name,
        max_stack_bytes: ob_spec.max_stack_bytes,
        prog_binding_mode: OptionBProgBindingMode::CompanionProgEq {
            theorem_name: "OptBRfc1071.prog_eq".to_string(),
        },
        nonvacuous_theorem_name: ob_spec.nonvacuous_theorem_name,
        behavioral_spec: ob_spec.behavioral_spec,
    };
    assert_eq!(
        build_consumer_linked_store_world_obligation(&companion_spec, "OptBRfc1071.callerChunks", &graph)
            .expect_err("linked CompanionProgEq MUST fail closed")
            .code,
        "E_OPTB_LINKED_COMPANION_FORBIDDEN"
    );
    assert_eq!(
        build_consumer_linked_store_world_obligation(&ob_spec, ob_spec.artifact_def_name, &graph)
            .expect_err("linked caller_def_name == artifact_def_name with callees MUST fail closed")
            .code,
        "E_OPTB_INVALID_IDENTIFIER"
    );
    assert_eq!(obligation.authority(), OptionBStatementAuthority::ConsumerGenerated);
    // linked, entry_pre, prog, nonvacuous, caller, callee.bytes, callee (LinkedCallee.mk ExactDefValueAst)
    assert_eq!(obligation.binding().expected_defs.len(), 7);
    assert!(obligation.binding().expected_defs.iter().any(|d| {
        d.name == "OptBRfc1071.rfc1071LinkedCallee.bytes"
            && matches!(
                d.expected,
                OptionBExpectedDefValue::ByteListMatchingBlake3 {
                    expected_len: 215,
                    ..
                }
            )
    }));
    assert!(obligation.binding().expected_defs.iter().any(|d| {
        d.name == "OptBRfc1071.rfc1071LinkedCallee"
            && matches!(d.expected, OptionBExpectedDefValue::ExactDefValueAst(_))
    }));
    let stmt_ast = obligation.expected_theorem_ast();
    assert!(ast_contains_const(stmt_ast, "X86_64StoreWorldSem.validateStoreWorldLinked"));
    assert!(ast_contains_const(stmt_ast, "X86_64StoreWorldSem.ExecStoreWorldLinkedWithRes"));
    assert!(ast_contains_const(stmt_ast, "X86_64StoreWorldSem.swInclusiveStepBound"));
    assert!(ast_contains_const(stmt_ast, "OptBRfc1071.rfc1071LinkedCallee"));
    assert!(ast_contains_const(stmt_ast, "X86_64CallLinkSem.LinkedCallee.toLinkEntry"));
    assert!(ast_contains_const(stmt_ast, "List.cons"));

    let bundle = authorize_linked_caller(
        &policy,
        &graph,
        caller_spec_id,
        None,
        ReleaseProfile::CallableCallee,
    );
    assert_eq!(bundle.capability().profile(), ReleaseProfile::CallableCallee);
    let slot = bundle.to_slot_binding().expect("slot binding");
    assert_eq!(slot.identities().artifact_blake3, graph.linked_image_blake3());

    // ------------------------------------------------------------------------
    // 1B. Non-FNV caller #2: `token_eq_caller` -> `bytes_eq_avx512` (134 B, AVX-512 ISA!)
    // ------------------------------------------------------------------------
    let parsed_beq = parse_store_world_ssa_with_resolver(
        BYTES_EQ_CALLER_NSSA,
        &BuiltinCalleeResolver::with_builtin_proved_kernels(),
    )
    .expect("parse bytes_eq_avx512 caller .nssa");
    let beq_caller_ssa = decode_hex_32(parsed_beq.ssa_blake3());
    let beq_bytes = decode_hex_bytes(BYTES_EQ_AVX512_TEXT_HEX);
    assert_eq!(beq_bytes.len(), 134);
    let beq_ssa = decode_hex_32(BYTES_EQ_SSA_HEX);
    let beq_spec_id = *blake3::hash(b"noble-spec/v1:bytes_eq_avx512").as_bytes();
    let beq_contract_id = *blake3::hash(b"noble-contract/v1:bytes_eq_avx512").as_bytes();
    let beq_import_id = *blake3::hash(b"noble-sw-import/v1:bytes_eq_avx512").as_bytes();
    let beq_abi_id = *blake3::hash(b"noble-abi/v1:bytes_eq_avx512").as_bytes();

    let beq_bound = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        len_n_domain(1024),
        BoundExpr::Linear {
            coeff: 6,
            var: "n".to_string(),
            offset: 30,
        },
        model.clone(),
        AccountingRule::InclusiveNativeInsnCount,
        "X86_64MemEqSem.bytes_eq_avx512_inclusive_bound",
    )
    .expect("bytes_eq bound");
    let beq_witness = mint_callee_witness(CalleeWitnessSpec {
        policy: &policy,
        name: "bytes_eq_avx512",
        model: model.clone(),
        bytes: &beq_bytes,
        ssa_b3: beq_ssa,
        spec_id: beq_spec_id,
        bound: beq_bound,
        stack_bytes: 0,
        leakage: Some(LeakagePolicyEvidence {
            policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
            theorem_ref: thm("beq_ct", 0x45),
        }),
        profile: ReleaseProfile::SecretHandlingExecution,
    });
    let beq_target_off = 64u64;
    let beq_resolved = ResolvedLinkedCallee::from_callee_witness(
        &beq_witness,
        LinkedCalleeBindingSpec {
            kind: BuiltinCalleeKind::BytesEqAvx512,
            arity: 3,
            lean_contract_ident: BuiltinCalleeKind::BytesEqAvx512
                .lean_contract_ident()
                .to_string(),
            lean_linked_callee_ident: "OptBBytesEq.bytesEqAvx512Callee".to_string(),
            entry_precondition: EntryPreconditionBinding {
                lean_def_name: "OptBBytesEq.bytesEqEntryPre".to_string(),
                nonvacuous_theorem: thm("beq_pre_nv", 0x46),
                pre_digest_blake3: [0x47u8; 32],
            },
            target_offset: beq_target_off,
            placed_bytes: beq_bytes.clone(),
            placed_bytes_blake3: *blake3::hash(&beq_bytes).as_bytes(),
            contract_id: beq_contract_id,
            sw_import_id: beq_import_id,
            ssa_blake3: beq_ssa,
            memory_effect: LinkedMemoryEffect::ReadOnly,
            abi_id: beq_abi_id,
            exec_fn: ExecFnBinding {
                fn_name: "X86_64CallLinkSem.execBytesEqCallee".to_string(),
                soundness_theorem: thm("beq_exec_sound", 0x48),
            },
            peak_stack_fn: PeakStackFnBinding::Concrete {
                fn_name: "X86_64CallLinkSem.execBytesEqPeakStack".to_string(),
                soundness_theorem: thm("beq_peak_stack_sound", 0x49),
                static_peak_stack_bytes: 0,
            },
            required_isa_mask: ISA_MASK_BASELINE_X86_64 | ISA_MASK_AVX512F | ISA_MASK_AVX512BW,
            leakage_contract: Some(CalleeLeakageContract {
                arg_labels: vec![
                    SecrecyLabel::Secret,
                    SecrecyLabel::Secret,
                    SecrecyLabel::Public,
                ],
                output_label: SecrecyLabel::Secret,
                permitted_declassification: false,
                observer_model: ObserverModel::ControlFlowAndAddress,
                policy_kind: LeakagePolicyKind::ConstantTimeControlAndAddress,
                non_evasion_theorem: thm("beq_non_evasion", 0x4A),
            }),
            nested_layout: None,
        },
    )
    .expect("resolve bytes_eq_avx512 callee");

    let beq_caller_code = build_caller_code_with_call(20, beq_target_off, 48);
    let beq_linked_img =
        assemble_linked_image(&beq_caller_code, beq_target_off as usize, &beq_bytes);
    let mut beq_catalog = BTreeMap::new();
    beq_catalog.insert(beq_import_id, beq_resolved);

    let beq_caller_spec_id = *blake3::hash(b"noble-spec/v1:token_eq_caller").as_bytes();
    let beq_caller_contract_id = *blake3::hash(b"noble-contract/v1:token_eq_caller").as_bytes();
    let beq_caller_abi_id = *blake3::hash(b"noble-abi/v1:token_eq_caller").as_bytes();

    // First verify AVX2-only target REJECTS bytes_eq_avx512 caller with E_LINKED_ISA_INELIGIBLE!
    let mut beq_caller_spec = CallerLinkedSpec {
        caller_name: "token_eq_caller".to_string(),
        caller_ssa_blake3: beq_caller_ssa,
        caller_contract_id: beq_caller_contract_id,
        caller_abi_id: beq_caller_abi_id,
        caller_spec_id: Some(beq_caller_spec_id),
        execution_model: model,
        checker_digest: checker,
        caller_frame_bytes: 56,
        max_stack_bytes: 64,
        caller_non_call_insns: BoundExpr::Const(16),
        input_domain: len_n_domain(1024),
        bound_theorem_ref: "OptBBytesEq.token_eq_inclusive_bound".to_string(),
        caller_isa_mask: ISA_MASK_BASELINE_X86_64,
        target_isa_mask: ISA_PROFILE_AVX2,
        caller_code_len: beq_caller_code.len(),
        linked_image_bytes: beq_linked_img.clone(),
        call_sites: vec![DeclaredCallSite {
            call_insn_offset: 20,
            callee_import_id: beq_import_id,
            expected_contract_id: beq_contract_id,
            expected_abi_id: beq_abi_id,
            expected_target_offset: beq_target_off,
            caller_arg_labels: Some(vec![
                SecrecyLabel::Secret,
                SecrecyLabel::Secret,
                SecrecyLabel::Public,
            ]),
            invocation_count: BoundExpr::Const(1),
        }],
        leakage_context: Some(CallerLeakageContext {
            observer_model: ObserverModel::ControlFlowAndAddress,
            required_policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
            allow_callee_declassification: false,
        }),
        statement_authority: policy.mint_verified_authority([0xA2u8; 32]).expect("auth"),
    };
    let isa_err = ConsumerLinkedGraph::derive_and_bind(&beq_caller_spec, &beq_catalog)
        .expect_err("AVX2 target must reject bytes_eq_avx512 caller");
    assert_eq!(isa_err.code, E_LINKED_ISA_INELIGIBLE);

    // Upgrade target_isa_mask to AVX-512 -> PASSES with SecretHandlingExecution!
    beq_caller_spec.target_isa_mask = ISA_PROFILE_AVX512;
    let beq_graph = ConsumerLinkedGraph::derive_and_bind(&beq_caller_spec, &beq_catalog)
        .expect("bytes_eq_avx512 caller passes on AVX-512 target");
    assert_eq!(
        beq_graph.effective_isa_mask() & (ISA_MASK_AVX512F | ISA_MASK_AVX512BW),
        ISA_MASK_AVX512F | ISA_MASK_AVX512BW
    );
    assert!(beq_graph.leakage_checked());
    // 16 + (1 + (6*n + 30)) = 6*n + 47
    assert_eq!(eval_at_n(beq_graph.composed_inclusive_bound(), 64), 6 * 64 + 47);

    let beq_bundle = authorize_linked_caller(
        &policy,
        &beq_graph,
        beq_caller_spec_id,
        Some(LeakagePolicyEvidence {
            policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
            theorem_ref: thm("caller_ct", 0x4B),
        }),
        ReleaseProfile::SecretHandlingExecution,
    );
    assert_eq!(
        beq_bundle.capability().profile(),
        ReleaseProfile::SecretHandlingExecution
    );
    let beq_ob = build_consumer_linked_store_world_obligation(
        &ConsumerStoreWorldSpec {
            parsed_ssa: &parsed_beq,
            spec_id: beq_caller_spec_id,
            contract_id: beq_caller_contract_id,
            abi_id: beq_caller_abi_id,
            artifact_blake3: beq_graph.linked_image_blake3(),
            artifact_len: beq_linked_img.len(),
            artifact_layout: ArtifactByteListLayout::FlatListUInt8,
            theorem_name: "OptBBytesEq.token_eq_sound",
            artifact_def_name: "OptBBytesEq.linkedBytes",
            prog_def_name: "OptBBytesEq.prog",
            entry_pre_def_name: "OptBBytesEq.entryPre",
            max_stack_bytes: 64,
            prog_binding_mode: OptionBProgBindingMode::DirectExactDef,
            nonvacuous_theorem_name: "OptBBytesEq.nonvacuous",
            behavioral_spec: None,
        },
        "OptBBytesEq.callerBytes",
        &beq_graph,
    )
    .expect("build linked Option B obligation for bytes_eq_avx512 caller");
    assert!(ast_contains_const(
        beq_ob.expected_theorem_ast(),
        "OptBBytesEq.bytesEqAvx512Callee"
    ));
    assert!(ast_contains_const(
        beq_ob.expected_theorem_ast(),
        "X86_64StoreWorldSem.swInclusiveStepBound"
    ));
}

#[test]
fn gate2_nested_two_level_caller_outer_mid_rfc1071_proves_exact_inclusive_accounting() {
    let checker = [0xD7u8; 32];
    let policy = ConsumerAdmissionPolicy::strict(checker).expect("strict policy");
    let model = ExecutionModel::X86_64StoreWorld;

    // Level 0 (Leaf): `rfc1071_cksum_u8` (215 B), bound = 10*n + 20, stack = 0
    let leaf_bytes = decode_hex_bytes(RFC1071_CKSUM_TEXT_HEX);
    let leaf_ssa = decode_hex_32(RFC1071_SSA_HEX);
    let leaf_spec_id = *blake3::hash(b"nested:leaf_spec").as_bytes();
    let leaf_contract_id = *blake3::hash(b"nested:leaf_contract").as_bytes();
    let leaf_import_id = *blake3::hash(b"nested:leaf_import").as_bytes();
    let leaf_abi_id = *blake3::hash(b"nested:leaf_abi").as_bytes();
    let leaf_bound = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        len_n_domain(2048),
        BoundExpr::Linear {
            coeff: 10,
            var: "n".to_string(),
            offset: 20,
        },
        model.clone(),
        AccountingRule::InclusiveNativeInsnCount,
        "Nested.leaf_rfc1071_bound",
    )
    .expect("leaf bound");
    let leaf_witness = mint_callee_witness(CalleeWitnessSpec {
        policy: &policy,
        name: "rfc1071_cksum_u8",
        model: model.clone(),
        bytes: &leaf_bytes,
        ssa_b3: leaf_ssa,
        spec_id: leaf_spec_id,
        bound: leaf_bound,
        stack_bytes: 0,
        leakage: None,
        profile: ReleaseProfile::CallableCallee,
    });
    let leaf_local_off = 64u64;
    let leaf_resolved = ResolvedLinkedCallee::from_callee_witness(
        &leaf_witness,
        LinkedCalleeBindingSpec {
            kind: BuiltinCalleeKind::Rfc1071CksumU8,
            arity: 3,
            lean_contract_ident: BuiltinCalleeKind::Rfc1071CksumU8
                .lean_contract_ident()
                .to_string(),
            lean_linked_callee_ident: "Nested.rfc1071LeafCallee".to_string(),
            entry_precondition: EntryPreconditionBinding {
                lean_def_name: "Nested.rfc1071EntryPre".to_string(),
                nonvacuous_theorem: thm("leaf_nv", 0x51),
                pre_digest_blake3: [0x51u8; 32],
            },
            target_offset: leaf_local_off,
            placed_bytes: leaf_bytes.clone(),
            placed_bytes_blake3: *blake3::hash(&leaf_bytes).as_bytes(),
            contract_id: leaf_contract_id,
            sw_import_id: leaf_import_id,
            ssa_blake3: leaf_ssa,
            memory_effect: LinkedMemoryEffect::ReadOnly,
            abi_id: leaf_abi_id,
            exec_fn: ExecFnBinding {
                fn_name: "X86_64CallLinkSem.execRfc1071Callee".to_string(),
                soundness_theorem: thm("leaf_exec", 0x52),
            },
            peak_stack_fn: PeakStackFnBinding::Concrete {
                fn_name: "X86_64CallLinkSem.execRfc1071PeakStack".to_string(),
                soundness_theorem: thm("leaf_peak", 0x53),
                static_peak_stack_bytes: 0,
            },
            required_isa_mask: ISA_MASK_BASELINE_X86_64,
            leakage_contract: None,
            nested_layout: None,
        },
    )
    .expect("resolve leaf");

    // Level 1 (Mid): `mid_cksum_wrapper` -> calls `rfc1071_cksum_u8`
    let parsed_mid = parse_store_world_ssa_with_resolver(
        RFC1071_CALLER_NSSA,
        &BuiltinCalleeResolver::with_builtin_proved_kernels(),
    )
    .expect("parse mid .nssa");
    let mid_ssa = decode_hex_32(parsed_mid.ssa_blake3());
    let mid_spec_id = *blake3::hash(b"nested:mid_spec").as_bytes();
    let mid_contract_id = *blake3::hash(b"nested:mid_contract").as_bytes();
    let mid_import_id = *blake3::hash(b"nested:mid_import").as_bytes();
    let mid_abi_id = *blake3::hash(b"nested:mid_abi").as_bytes();

    let mid_caller_code = build_caller_code_with_call(24, leaf_local_off, 48);
    let mid_linked_img =
        assemble_linked_image(&mid_caller_code, leaf_local_off as usize, &leaf_bytes);
    let mid_call_site = DeclaredCallSite {
        call_insn_offset: 24,
        callee_import_id: leaf_import_id,
        expected_contract_id: leaf_contract_id,
        expected_abi_id: leaf_abi_id,
        expected_target_offset: leaf_local_off,
        caller_arg_labels: None,
        invocation_count: BoundExpr::Const(1),
    };
    let mut catalog = BTreeMap::new();
    catalog.insert(leaf_import_id, leaf_resolved);

    // Derive & admit `mid` first so its witness comes strictly from Step 3 + Step 5 admission!
    let mid_graph = ConsumerLinkedGraph::derive_and_bind(
        &CallerLinkedSpec {
            caller_name: "mid_cksum_wrapper".to_string(),
            caller_ssa_blake3: mid_ssa,
            caller_contract_id: mid_contract_id,
            caller_abi_id: mid_abi_id,
            caller_spec_id: Some(mid_spec_id),
            execution_model: model.clone(),
            checker_digest: checker,
            caller_frame_bytes: 56,
            max_stack_bytes: 64,
            caller_non_call_insns: BoundExpr::Const(12),
            input_domain: len_n_domain(2048),
            bound_theorem_ref: "Nested.mid_inclusive_bound".to_string(),
            caller_isa_mask: ISA_MASK_BASELINE_X86_64,
            target_isa_mask: ISA_PROFILE_BASELINE_X86_64,
            caller_code_len: mid_caller_code.len(),
            linked_image_bytes: mid_linked_img.clone(),
            call_sites: vec![mid_call_site.clone()],
            leakage_context: None,
            statement_authority: policy.mint_verified_authority([0xB1u8; 32]).expect("auth"),
        },
        &catalog,
    )
    .expect("mid linked graph derivation succeeds");
    // Mid inclusive bound: 12 + (1 + (10*n + 20)) = 10*n + 33
    assert_eq!(eval_at_n(mid_graph.composed_inclusive_bound(), 100), 1033);
    assert_eq!(mid_graph.composed_stack_bytes(), 64);

    let mid_bundle = authorize_linked_caller(
        &policy,
        &mid_graph,
        mid_spec_id,
        None,
        ReleaseProfile::CallableCallee,
    );
    let mid_witness = mid_bundle
        .to_callable_callee_witness()
        .expect("mid lifts to CallableCalleeWitness");

    let mid_target_off = 80u64;
    let mid_resolved = ResolvedLinkedCallee::from_callee_witness(
        &mid_witness,
        LinkedCalleeBindingSpec {
            kind: BuiltinCalleeKind::StoreWorldCallee,
            arity: 3,
            lean_contract_ident: BuiltinCalleeKind::StoreWorldCallee
                .lean_contract_ident()
                .to_string(),
            lean_linked_callee_ident: "Nested.midCksumLinkedCallee".to_string(),
            entry_precondition: EntryPreconditionBinding {
                lean_def_name: "Nested.midEntryPre".to_string(),
                nonvacuous_theorem: thm("mid_nv", 0x54),
                pre_digest_blake3: [0x54u8; 32],
            },
            target_offset: mid_target_off,
            placed_bytes: mid_linked_img.clone(),
            placed_bytes_blake3: *blake3::hash(&mid_linked_img).as_bytes(),
            contract_id: mid_contract_id,
            sw_import_id: mid_import_id,
            ssa_blake3: mid_ssa,
            memory_effect: LinkedMemoryEffect::ReadOnly,
            abi_id: mid_abi_id,
            exec_fn: ExecFnBinding {
                fn_name: "X86_64StoreWorldSem.execSWLinkedCalleeInclusiveFn".to_string(),
                soundness_theorem: thm("mid_exec_sound", 0x55),
            },
            peak_stack_fn: PeakStackFnBinding::Concrete {
                fn_name: "X86_64StoreWorldSem.peakStackSWLinkedCalleeInclusiveFn".to_string(),
                soundness_theorem: thm("mid_peak_sound", 0x56),
                static_peak_stack_bytes: 64,
            },
            required_isa_mask: ISA_MASK_BASELINE_X86_64,
            leakage_contract: None,
            nested_layout: Some(NestedCalleeLayout {
                caller_code_len: mid_caller_code.len(),
                local_frame_bytes: 56,
                local_non_call_insns: BoundExpr::Const(12),
                call_sites: vec![mid_call_site],
                leakage_context: None,
            }),
        },
    )
    .expect("resolve mid nested callee");
    catalog.insert(mid_import_id, mid_resolved);

    // Level 2 (Outer): `outer_pkt_cksum` -> `call_sw @mid_cksum_wrapper` -> `rfc1071_cksum_u8`
    let outer_nssa = format!(
        "@pre readable_slice 0 1 2048\n\
         @pre arg_bound 2 0 65535\n\
         fn outer_pkt_cksum(buf.u8 %pkt, %n: i64, %init_sum: i64) -> i64 {{\n\
           %res = call_sw @mid_cksum_wrapper#{}(%pkt, %n, %init_sum)\n\
           ret %res\n\
         }}\n",
        parsed_mid.ssa_blake3()
    );
    let resolver = MidSwCalleeResolver {
        mid_ssa_hex: Blake3Hex::parse(parsed_mid.ssa_blake3()).expect("valid mid hex"),
        mid_stack_bytes: 64,
        mid_entry_pre: parsed_mid.entry_pre().clone(),
    };
    let parsed_outer =
        parse_store_world_ssa_with_resolver(&outer_nssa, &resolver).expect("parse outer .nssa");
    let outer_ssa = decode_hex_32(parsed_outer.ssa_blake3());
    let outer_spec_id = *blake3::hash(b"nested:outer_spec").as_bytes();
    let outer_contract_id = *blake3::hash(b"nested:outer_contract").as_bytes();
    let outer_abi_id = *blake3::hash(b"nested:outer_abi").as_bytes();

    let outer_caller_code = build_caller_code_with_call(32, mid_target_off, 64);
    let outer_linked_img =
        assemble_linked_image(&outer_caller_code, mid_target_off as usize, &mid_linked_img);

    let outer_graph = ConsumerLinkedGraph::derive_and_bind(
        &CallerLinkedSpec {
            caller_name: "outer_pkt_cksum".to_string(),
            caller_ssa_blake3: outer_ssa,
            caller_contract_id: outer_contract_id,
            caller_abi_id: outer_abi_id,
            caller_spec_id: Some(outer_spec_id),
            execution_model: model,
            checker_digest: checker,
            caller_frame_bytes: 72,
            max_stack_bytes: 160,
            caller_non_call_insns: BoundExpr::Const(15),
            input_domain: len_n_domain(2048),
            bound_theorem_ref: "Nested.outer_inclusive_bound".to_string(),
            caller_isa_mask: ISA_MASK_BASELINE_X86_64,
            target_isa_mask: ISA_PROFILE_BASELINE_X86_64,
            caller_code_len: outer_caller_code.len(),
            linked_image_bytes: outer_linked_img.clone(),
            call_sites: vec![DeclaredCallSite {
                call_insn_offset: 32,
                callee_import_id: mid_import_id,
                expected_contract_id: mid_contract_id,
                expected_abi_id: mid_abi_id,
                expected_target_offset: mid_target_off,
                caller_arg_labels: None,
                invocation_count: BoundExpr::Const(1),
            }],
            leakage_context: None,
            statement_authority: policy.mint_verified_authority([0xB2u8; 32]).expect("auth"),
        },
        &catalog,
    )
    .expect("2-level nested outer->mid->rfc1071 linked graph derivation succeeds");

    // Verify full 3-node transitive graph (outer -> mid -> leaf):
    // topo_order is post-order: [leaf, mid] (2 callee nodes + 1 root = 3-node graph)
    assert_eq!(outer_graph.transitive_topo_order(), &[leaf_import_id, mid_import_id]);
    assert_eq!(outer_graph.verified_edges().len(), 2);
    assert_eq!(outer_graph.verified_edges()[0].depth, 1);
    assert_eq!(outer_graph.verified_edges()[0].resolved_global_target, mid_target_off);
    assert_eq!(outer_graph.verified_edges()[1].depth, 2);
    assert_eq!(
        outer_graph.verified_edges()[1].resolved_global_target,
        mid_target_off + leaf_local_off
    );

    // Exact inclusive-accounting theorem check: outer + 1 + (mid + 1 + leaf)
    // = 15 + 1 + (12 + 1 + (10*n + 20)) = 10*n + 49
    for n in [0u64, 1, 17, 100, 2048] {
        let leaf_cost = 10 * n + 20;
        let mid_cost = 12 + 1 + leaf_cost;
        let expected_outer = 15 + 1 + mid_cost;
        assert_eq!(eval_at_n(outer_graph.composed_inclusive_bound(), n), expected_outer);
    }

    // Exact transitive stack bound: 72 + (8 + 64) = 144 <= 160
    assert_eq!(outer_graph.composed_stack_bytes(), 144);

    // Consumer-owned linked Option B obligation must fail closed for StoreWorldCallee
    // when child StoreWorldProg/EntryPre AST metadata is absent (zero silent `None`!).
    let outer_err = build_consumer_linked_store_world_obligation(
        &ConsumerStoreWorldSpec {
            parsed_ssa: &parsed_outer,
            spec_id: outer_spec_id,
            contract_id: outer_contract_id,
            abi_id: outer_abi_id,
            artifact_blake3: outer_graph.linked_image_blake3(),
            artifact_len: outer_linked_img.len(),
            artifact_layout: ArtifactByteListLayout::ChunkedListOfLists,
            theorem_name: "Nested.outer_pkt_cksum_sound",
            artifact_def_name: "Nested.outerLinkedChunks",
            prog_def_name: "Nested.outerProg",
            entry_pre_def_name: "Nested.outerEntryPre",
            max_stack_bytes: 160,
            prog_binding_mode: OptionBProgBindingMode::DirectExactDef,
            nonvacuous_theorem_name: "Nested.outerNonvacuous",
            behavioral_spec: None,
        },
        "Nested.outerCallerChunks",
        &outer_graph,
    )
    .expect_err("StoreWorldCallee without child AST metadata must fail closed");
    assert_eq!(outer_err.code, E_OPTB_STORE_WORLD_CALLEE_METADATA_REQUIRED);

    // Statement AST builder itself still derives exact linked AST for Nested.midCksumLinkedCallee
    let outer_stmt_ast = build_store_world_linked_pcc_sound_stmt_ast(
        "Nested.outerProg",
        "Nested.outerEntryPre",
        "Nested.outerCallerChunks",
        "Nested.outerLinkedChunks",
        ArtifactByteListLayout::ChunkedListOfLists,
        160,
        &outer_graph,
    );
    assert!(ast_contains_const(&outer_stmt_ast, "Nested.midCksumLinkedCallee"));
    assert!(ast_contains_const(&outer_stmt_ast, "X86_64StoreWorldSem.validateStoreWorldLinked"));
    assert!(ast_contains_const(&outer_stmt_ast, "X86_64StoreWorldSem.swInclusiveStepBound"));

    let outer_bundle = authorize_linked_caller(
        &policy,
        &outer_graph,
        outer_spec_id,
        None,
        ReleaseProfile::CallableCallee,
    );
    assert_eq!(
        outer_bundle.linked_graph().graph_blake3(),
        outer_graph.graph_blake3()
    );
}

#[test]
fn gate3_all_substitution_leakage_model_stack_cycle_and_transitive_controls_fail_closed() {
    let checker = [0xE9u8; 32];
    let policy = ConsumerAdmissionPolicy::strict(checker).expect("strict policy");
    let model = ExecutionModel::X86_64StoreWorld;

    let rfc_bytes = decode_hex_bytes(RFC1071_CKSUM_TEXT_HEX);
    let rfc_ssa = decode_hex_32(RFC1071_SSA_HEX);
    let rfc_spec_id = *blake3::hash(b"neg:rfc_spec").as_bytes();
    let rfc_contract_id = *blake3::hash(b"neg:rfc_contract").as_bytes();
    let rfc_import_id = *blake3::hash(b"neg:rfc_import").as_bytes();
    let rfc_abi_id = *blake3::hash(b"neg:rfc_abi").as_bytes();
    let rfc_bound = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        len_n_domain(1024),
        BoundExpr::Linear {
            coeff: 10,
            var: "n".to_string(),
            offset: 24,
        },
        model.clone(),
        AccountingRule::InclusiveNativeInsnCount,
        "Neg.rfc_bound",
    )
    .expect("rfc bound");
    let rfc_witness = mint_callee_witness(CalleeWitnessSpec {
        policy: &policy,
        name: "rfc1071_cksum_u8",
        model: model.clone(),
        bytes: &rfc_bytes,
        ssa_b3: rfc_ssa,
        spec_id: rfc_spec_id,
        bound: rfc_bound.clone(),
        stack_bytes: 0,
        leakage: Some(LeakagePolicyEvidence {
            policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
            theorem_ref: thm("rfc_ct", 0x61),
        }),
        profile: ReleaseProfile::SecretHandlingExecution,
    });

    let target_off = 64u64;
    let base_binding = || LinkedCalleeBindingSpec {
        kind: BuiltinCalleeKind::Rfc1071CksumU8,
        arity: 3,
        lean_contract_ident: BuiltinCalleeKind::Rfc1071CksumU8
            .lean_contract_ident()
            .to_string(),
        lean_linked_callee_ident: "Neg.rfcCallee".to_string(),
        entry_precondition: EntryPreconditionBinding {
            lean_def_name: "Neg.rfcPre".to_string(),
            nonvacuous_theorem: thm("neg_nv", 0x62),
            pre_digest_blake3: [0x62u8; 32],
        },
        target_offset: target_off,
        placed_bytes: rfc_bytes.clone(),
        placed_bytes_blake3: *blake3::hash(&rfc_bytes).as_bytes(),
        contract_id: rfc_contract_id,
        sw_import_id: rfc_import_id,
        ssa_blake3: rfc_ssa,
        memory_effect: LinkedMemoryEffect::ReadOnly,
        abi_id: rfc_abi_id,
        exec_fn: ExecFnBinding {
            fn_name: "X86_64CallLinkSem.execRfc1071Callee".to_string(),
            soundness_theorem: thm("neg_exec", 0x63),
        },
        peak_stack_fn: PeakStackFnBinding::Concrete {
            fn_name: "X86_64CallLinkSem.execRfc1071PeakStack".to_string(),
            soundness_theorem: thm("neg_peak", 0x64),
            static_peak_stack_bytes: 0,
        },
        required_isa_mask: ISA_MASK_BASELINE_X86_64,
        leakage_contract: Some(CalleeLeakageContract {
            arg_labels: vec![
                SecrecyLabel::Public,
                SecrecyLabel::Public,
                SecrecyLabel::Public,
            ],
            output_label: SecrecyLabel::Public,
            permitted_declassification: false,
            observer_model: ObserverModel::ControlFlowAndAddress,
            policy_kind: LeakagePolicyKind::ConstantTimeControlAndAddress,
            non_evasion_theorem: thm("neg_no_evade", 0x65),
        }),
        nested_layout: None,
    };
    let rfc_resolved = ResolvedLinkedCallee::from_callee_witness(&rfc_witness, base_binding())
        .expect("valid rfc resolved callee");

    let caller_code = build_caller_code_with_call(24, target_off, 48);
    let linked_img = assemble_linked_image(&caller_code, target_off as usize, &rfc_bytes);
    let mut catalog = BTreeMap::new();
    catalog.insert(rfc_import_id, rfc_resolved);

    let base_caller = || CallerLinkedSpec {
        caller_name: "neg_caller".to_string(),
        caller_ssa_blake3: [0x12u8; 32],
        caller_contract_id: [0x13u8; 32],
        caller_abi_id: [0x14u8; 32],
        caller_spec_id: Some([0x15u8; 32]),
        execution_model: model.clone(),
        checker_digest: checker,
        caller_frame_bytes: 56,
        max_stack_bytes: 64,
        caller_non_call_insns: BoundExpr::Const(18),
        input_domain: len_n_domain(1024),
        bound_theorem_ref: "Neg.caller_bound".to_string(),
        caller_isa_mask: ISA_MASK_BASELINE_X86_64,
        target_isa_mask: ISA_PROFILE_BASELINE_X86_64,
        caller_code_len: caller_code.len(),
        linked_image_bytes: linked_img.clone(),
        call_sites: vec![DeclaredCallSite {
            call_insn_offset: 24,
            callee_import_id: rfc_import_id,
            expected_contract_id: rfc_contract_id,
            expected_abi_id: rfc_abi_id,
            expected_target_offset: target_off,
            caller_arg_labels: Some(vec![
                SecrecyLabel::Public,
                SecrecyLabel::Public,
                SecrecyLabel::Public,
            ]),
            invocation_count: BoundExpr::Const(1),
        }],
        leakage_context: Some(CallerLeakageContext {
            observer_model: ObserverModel::ControlFlowAndAddress,
            required_policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
            allow_callee_declassification: false,
        }),
        statement_authority: policy.mint_verified_authority([0xC1u8; 32]).expect("auth"),
    };

    // Baseline sanity check passes
    assert!(ConsumerLinkedGraph::derive_and_bind(&base_caller(), &catalog).is_ok());

    // 1. Substituting a callee's bytes in the linked image -> E_LINKED_CALLEE_SUBSTITUTION
    let mut tampered_bytes_caller = base_caller();
    tampered_bytes_caller.linked_image_bytes[target_off as usize] ^= 0x01;
    assert_eq!(
        ConsumerLinkedGraph::derive_and_bind(&tampered_bytes_caller, &catalog)
            .expect_err("substituted callee bytes must fail")
            .code,
        E_LINKED_CALLEE_SUBSTITUTION
    );

    // 2. Substituting a callee's contract / SwImportId -> E_LINKED_CONTRACT_MISMATCH
    let mut bad_contract_caller = base_caller();
    bad_contract_caller.call_sites[0].expected_contract_id[0] ^= 0xff;
    assert_eq!(
        ConsumerLinkedGraph::derive_and_bind(&bad_contract_caller, &catalog)
            .expect_err("substituted contract_id must fail")
            .code,
        E_LINKED_CONTRACT_MISMATCH
    );
    let mut bad_import_caller = base_caller();
    bad_import_caller.call_sites[0].callee_import_id[0] ^= 0xff;
    assert_eq!(
        ConsumerLinkedGraph::derive_and_bind(&bad_import_caller, &catalog)
            .expect_err("unknown sw_import_id must fail")
            .code,
        E_LINKED_MISSING_CALLEE
    );

    // 3. Substituting placement / callRel32 target offset -> E_LINKED_PLACEMENT_MISMATCH
    let mut bad_call_target = base_caller();
    let wrong_call = encode_call_rel32(24, target_off + 16).expect("encode shifted call");
    bad_call_target.linked_image_bytes[24..29].copy_from_slice(&wrong_call);
    assert_eq!(
        ConsumerLinkedGraph::derive_and_bind(&bad_call_target, &catalog)
            .expect_err("substituted callRel32 target must fail")
            .code,
        E_LINKED_PLACEMENT_MISMATCH
    );

    // 4a. Substituting a model: NobleRegionMachine model-only callee -> E_ADMISSION_MODEL_ONLY_NOT_ADMITTED
    let mut model_only_caller = base_caller();
    model_only_caller.execution_model = ExecutionModel::NobleRegionMachine;
    assert_eq!(
        ConsumerLinkedGraph::derive_and_bind(&model_only_caller, &catalog)
            .expect_err("model-only caller must fail")
            .code,
        E_ADMISSION_MODEL_ONLY_NOT_ADMITTED
    );
    let model_only_bound = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        len_n_domain(1024),
        BoundExpr::Const(100),
        ExecutionModel::NobleRegionMachine,
        AccountingRule::InclusiveNativeInsnCount,
        "Neg.model_only_bound",
    )
    .expect("model-only bound");
    let model_only_stack = ProvenBound::new(
        ResourceUnit::StackBytes,
        InputDomain::new("s", BTreeMap::new()).expect("s"),
        BoundExpr::Const(0),
        ExecutionModel::NobleRegionMachine,
        AccountingRule::StaticPeakStackBytes,
        "Neg.model_only_stack",
    )
    .expect("model-only stack");
    let model_only_ev = ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: "model_only_callee".to_string(),
            artifact_blake3: *blake3::hash(&rfc_bytes).as_bytes(),
            source_ssa_blake3: rfc_ssa,
            spec_id: Some(rfc_spec_id),
            checker_digest: checker,
            statement_authority: policy.mint_verified_authority([0xC2u8; 32]).expect("auth"),
        },
        ExecutionModel::NobleRegionMachine,
        ProofScope::UnboundedSymbolic,
        sound_meta(),
        EstablishedProperties {
            return_value: PropertyStatus::Established(thm("r", 0x71)),
            final_memory: CallerVisibleMemoryObligations {
                output_bytes_match_source: PropertyStatus::Established(thm("o", 0x72)),
                preservation_outside_write_footprint: PropertyStatus::Established(thm("p", 0x73)),
                private_frame_extent: PropertyStatus::Established(thm("f", 0x74)),
                stack_safety: PropertyStatus::Established(thm("s", 0x75)),
                return_slot_integrity: PropertyStatus::Established(thm("rs", 0x76)),
                region_frame_disjointness: PropertyStatus::Established(thm("d", 0x77)),
                stack_bound: PropertyStatus::Established(model_only_stack),
            },
            spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
                spec_id: rfc_spec_id,
                behavioral_spec_ref: thm("sp", 0x78),
            }),
            termination: PropertyStatus::Established(thm("t", 0x79)),
            execution_bound: ResourceEvidence::proven(model_only_bound),
            access_safety: PropertyStatus::Established(thm("a", 0x7A)),
            abi_restoration: PropertyStatus::Established(thm("ab", 0x7B)),
            leakage: None,
        },
    )
    .expect("research evidence");
    assert_eq!(
        policy
            .authorize(&model_only_ev, ReleaseProfile::CallableCallee)
            .expect_err("model-only callee cannot mint CallableCalleeWitness")
            .code,
        E_ADMISSION_MODEL_ONLY_NOT_ADMITTED
    );

    // 4b. Mismatched admitted execution model (X86_64NativeAdmitted caller vs X86_64StoreWorld callee)
    let mut mismatched_model_caller = base_caller();
    mismatched_model_caller.execution_model = ExecutionModel::X86_64NativeAdmitted;
    assert_eq!(
        ConsumerLinkedGraph::derive_and_bind(&mismatched_model_caller, &catalog)
            .expect_err("mismatched execution model must fail")
            .code,
        E_LINKED_MODEL_MISMATCH
    );

    // 5. Passing a Secret caller argument into a callee param declared Public -> E_LINKED_LEAKAGE_SECRET_TO_PUBLIC
    let mut secret_to_pub_caller = base_caller();
    secret_to_pub_caller.call_sites[0].caller_arg_labels = Some(vec![
        SecrecyLabel::Secret,
        SecrecyLabel::Public,
        SecrecyLabel::Public,
    ]);
    assert_eq!(
        ConsumerLinkedGraph::derive_and_bind(&secret_to_pub_caller, &catalog)
            .expect_err("Secret -> Public call-site downgrade must fail")
            .code,
        E_LINKED_LEAKAGE_SECRET_TO_PUBLIC
    );

    // Observer mismatch & policy weakened controls
    let mut obs_mismatch_caller = base_caller();
    obs_mismatch_caller.leakage_context = Some(CallerLeakageContext {
        observer_model: ObserverModel::FullMicroarchFence,
        required_policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
        allow_callee_declassification: false,
    });
    assert_eq!(
        ConsumerLinkedGraph::derive_and_bind(&obs_mismatch_caller, &catalog)
            .expect_err("observer mismatch must fail")
            .code,
        E_LINKED_LEAKAGE_OBSERVER_MISMATCH
    );
    let mut weakened_policy_caller = base_caller();
    weakened_policy_caller.leakage_context = Some(CallerLeakageContext {
        observer_model: ObserverModel::ControlFlowAndAddress,
        required_policy: LeakagePolicyKind::ConstantTimeFullMicroarchFence,
        allow_callee_declassification: false,
    });
    assert_eq!(
        ConsumerLinkedGraph::derive_and_bind(&weakened_policy_caller, &catalog)
            .expect_err("weakened callee leakage policy must fail")
            .code,
        E_LINKED_LEAKAGE_POLICY_WEAKENED
    );
    // Direct check_call_site_leakage_compatibility rejects implicit Secret -> Public declassification
    let evasive_contract = CalleeLeakageContract {
        arg_labels: vec![SecrecyLabel::Secret],
        output_label: SecrecyLabel::Public,
        permitted_declassification: false,
        observer_model: ObserverModel::ControlFlowAndAddress,
        policy_kind: LeakagePolicyKind::ConstantTimeControlAndAddress,
        non_evasion_theorem: thm("evade", 0x7C),
    };
    assert_eq!(
        check_call_site_leakage_compatibility(
            &CallerLeakageContext {
                observer_model: ObserverModel::ControlFlowAndAddress,
                required_policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
                allow_callee_declassification: false,
            },
            &[SecrecyLabel::Secret],
            &evasive_contract,
            Some(&LeakagePolicyEvidence {
                policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
                theorem_ref: thm("ct_ev", 0x7D),
            }),
        )
        .expect_err("implicit secret->public declassification must fail")
        .code,
        E_LINKED_LEAKAGE_POLICY_WEAKENED
    );

    // 6. Fake zero peakStackFn -> E_LINKED_ZERO_PEAK_STACK
    let mut fake_peak_spec = base_binding();
    fake_peak_spec.peak_stack_fn = PeakStackFnBinding::FakeZeroStub;
    assert_eq!(
        ResolvedLinkedCallee::from_callee_witness(&rfc_witness, fake_peak_spec)
            .expect_err("fake zero peakStackFn must fail")
            .code,
        E_LINKED_ZERO_PEAK_STACK
    );

    // 7. Checker digest mismatch & stack budget exceeded & dependency cycle
    let mut bad_checker = base_caller();
    bad_checker.checker_digest[0] ^= 0x01;
    assert_eq!(
        ConsumerLinkedGraph::derive_and_bind(&bad_checker, &catalog)
            .expect_err("checker digest mismatch must fail")
            .code,
        E_LINKED_CHECKER_MISMATCH
    );

    let mut tight_stack = base_caller();
    tight_stack.max_stack_bytes = 60; // needs 56 + 8 = 64
    assert_eq!(
        ConsumerLinkedGraph::derive_and_bind(&tight_stack, &catalog)
            .expect_err("stack budget exceeded must fail")
            .code,
        E_LINKED_STACK_BUDGET_EXCEEDED
    );

    let mut self_cycle_caller = base_caller();
    self_cycle_caller.caller_ssa_blake3 = rfc_ssa; // root ssa == callee ssa => cycle!
    assert_eq!(
        ConsumerLinkedGraph::derive_and_bind(&self_cycle_caller, &catalog)
            .expect_err("cyclic dependency must fail")
            .code,
        E_LINKED_DEPENDENCY_CYCLE
    );

    // 8. Incompatible transitive dependency (`E_LINKED_TRANSITIVE_INCOMPATIBLE` + `E_LINKED_ISA_INELIGIBLE`)
    // Build a mid callee claiming an under-reported inclusive bound (smaller than local + 1 + leaf!)
    let mid_code = build_caller_code_with_call(24, target_off, 48);
    let mid_img = assemble_linked_image(&mid_code, target_off as usize, &rfc_bytes);
    let mid_ssa = [0x88u8; 32];
    let mid_spec_id = [0x89u8; 32];
    let mid_contract_id = [0x8Au8; 32];
    let mid_import_id = [0x8Bu8; 32];
    let mid_abi_id = [0x8Cu8; 32];
    let under_reported_mid_bound = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        len_n_domain(1024),
        BoundExpr::Const(5), // strictly smaller than local(12) + 1 + rfc(10*n + 24)!
        model.clone(),
        AccountingRule::InclusiveNativeInsnCount,
        "Neg.under_reported_mid_bound",
    )
    .expect("bound");
    let mid_witness = mint_callee_witness(CalleeWitnessSpec {
        policy: &policy,
        name: "mid_under_reported",
        model: model.clone(),
        bytes: &mid_img,
        ssa_b3: mid_ssa,
        spec_id: mid_spec_id,
        bound: under_reported_mid_bound,
        stack_bytes: 64,
        leakage: None,
        profile: ReleaseProfile::CallableCallee,
    });
    let mid_off = 80u64;
    let mid_resolved = ResolvedLinkedCallee::from_callee_witness(
        &mid_witness,
        LinkedCalleeBindingSpec {
            kind: BuiltinCalleeKind::StoreWorldCallee,
            arity: 3,
            lean_contract_ident: BuiltinCalleeKind::StoreWorldCallee
                .lean_contract_ident()
                .to_string(),
            lean_linked_callee_ident: "Neg.midBadBoundCallee".to_string(),
            entry_precondition: EntryPreconditionBinding {
                lean_def_name: "Neg.midPre".to_string(),
                nonvacuous_theorem: thm("mid_nv_neg", 0x81),
                pre_digest_blake3: [0x81u8; 32],
            },
            target_offset: mid_off,
            placed_bytes: mid_img.clone(),
            placed_bytes_blake3: *blake3::hash(&mid_img).as_bytes(),
            contract_id: mid_contract_id,
            sw_import_id: mid_import_id,
            ssa_blake3: mid_ssa,
            memory_effect: LinkedMemoryEffect::ReadOnly,
            abi_id: mid_abi_id,
            exec_fn: ExecFnBinding {
                fn_name: "X86_64StoreWorldSem.execSWLinkedCalleeInclusiveFn".to_string(),
                soundness_theorem: thm("mid_exec_neg", 0x82),
            },
            peak_stack_fn: PeakStackFnBinding::Concrete {
                fn_name: "X86_64StoreWorldSem.peakStackSWLinkedCalleeInclusiveFn".to_string(),
                soundness_theorem: thm("mid_peak_neg", 0x83),
                static_peak_stack_bytes: 64,
            },
            required_isa_mask: ISA_MASK_BASELINE_X86_64,
            leakage_contract: None,
            nested_layout: Some(NestedCalleeLayout {
                caller_code_len: mid_code.len(),
                local_frame_bytes: 56,
                local_non_call_insns: BoundExpr::Const(12),
                call_sites: vec![DeclaredCallSite {
                    call_insn_offset: 24,
                    callee_import_id: rfc_import_id,
                    expected_contract_id: rfc_contract_id,
                    expected_abi_id: rfc_abi_id,
                    expected_target_offset: target_off,
                    caller_arg_labels: None,
                    invocation_count: BoundExpr::Const(1),
                }],
                leakage_context: None,
            }),
        },
    )
    .expect("resolve mid");
    catalog.insert(mid_import_id, mid_resolved);

    let outer_code = build_caller_code_with_call(32, mid_off, 64);
    let outer_img = assemble_linked_image(&outer_code, mid_off as usize, &mid_img);
    let outer_spec = CallerLinkedSpec {
        caller_name: "outer_bad_transitive".to_string(),
        caller_ssa_blake3: [0x91u8; 32],
        caller_contract_id: [0x92u8; 32],
        caller_abi_id: [0x93u8; 32],
        caller_spec_id: Some([0x94u8; 32]),
        execution_model: model.clone(),
        checker_digest: checker,
        caller_frame_bytes: 72,
        max_stack_bytes: 160,
        caller_non_call_insns: BoundExpr::Const(15),
        input_domain: len_n_domain(1024),
        bound_theorem_ref: "Neg.outer_bad_bound".to_string(),
        caller_isa_mask: ISA_MASK_BASELINE_X86_64,
        target_isa_mask: ISA_PROFILE_BASELINE_X86_64,
        caller_code_len: outer_code.len(),
        linked_image_bytes: outer_img,
        call_sites: vec![DeclaredCallSite {
            call_insn_offset: 32,
            callee_import_id: mid_import_id,
            expected_contract_id: mid_contract_id,
            expected_abi_id: mid_abi_id,
            expected_target_offset: mid_off,
            caller_arg_labels: None,
            invocation_count: BoundExpr::Const(1),
        }],
        leakage_context: None,
        statement_authority: policy.mint_verified_authority([0xC3u8; 32]).expect("auth"),
    };
    assert_eq!(
        ConsumerLinkedGraph::derive_and_bind(&outer_spec, &catalog)
            .expect_err("under-reported transitive inclusive bound must fail closed")
            .code,
        E_LINKED_TRANSITIVE_INCOMPATIBLE
    );

    // 9. Overflowing inclusive bound -> E_BOUND_OVERFLOW
    let mut ov_caller = base_caller();
    ov_caller.caller_non_call_insns = BoundExpr::Const(u64::MAX - 5);
    assert_eq!(
        ConsumerLinkedGraph::derive_and_bind(&ov_caller, &catalog)
            .expect_err("u64 overflow in inclusive bound must fail")
            .code,
        E_BOUND_OVERFLOW
    );

    // 10. Wave 0 P0 quarantine preserved: RegAllocLinked stays quarantined!
    assert_eq!(
        build_regalloc_linked_stmt_ast(
            "Neg.prog",
            "Neg.plan",
            "Neg.code",
            ArtifactByteListLayout::FlatListUInt8
        )
        .expect_err("RegAllocLinked must stay quarantined")
        .code,
        E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED
    );

    // 11. P0 #2 regressions: secret-handling caller MUST fail closed on missing caller_arg_labels,
    //     missing callee leakage_contract, unproven callee leakage, and nested placement escape!
    let mut missing_labels_caller = base_caller();
    missing_labels_caller.call_sites[0].caller_arg_labels = None;
    assert_eq!(
        ConsumerLinkedGraph::derive_and_bind(&missing_labels_caller, &catalog)
            .expect_err("secret-handling caller with caller_arg_labels: None must fail closed")
            .code,
        E_LINKED_LEAKAGE_MISSING_CALLER_ARG_LABELS
    );

    let rfc_unproven_witness = mint_callee_witness(CalleeWitnessSpec {
        policy: &policy,
        name: "rfc1071_cksum_u8",
        model: model.clone(),
        bytes: &rfc_bytes,
        ssa_b3: rfc_ssa,
        spec_id: rfc_spec_id,
        bound: rfc_bound.clone(),
        stack_bytes: 0,
        leakage: None,
        profile: ReleaseProfile::CallableCallee,
    });
    let mut no_contract_binding = base_binding();
    no_contract_binding.leakage_contract = None;
    let mut cat_no_contract = BTreeMap::new();
    cat_no_contract.insert(
        rfc_import_id,
        ResolvedLinkedCallee::from_callee_witness(&rfc_unproven_witness, no_contract_binding)
            .expect("resolve no-contract callee"),
    );
    assert_eq!(
        ConsumerLinkedGraph::derive_and_bind(&base_caller(), &cat_no_contract)
            .expect_err("secret-handling caller invoking callee without leakage_contract must fail")
            .code,
        E_LINKED_LEAKAGE_MISSING_CALLEE_CONTRACT
    );

    let mut cat_unproven = BTreeMap::new();
    cat_unproven.insert(
        rfc_import_id,
        ResolvedLinkedCallee::from_callee_witness(&rfc_unproven_witness, base_binding())
            .expect("resolve unproven callee"),
    );
    assert_eq!(
        ConsumerLinkedGraph::derive_and_bind(&base_caller(), &cat_unproven)
            .expect_err("secret-handling caller invoking callee without proven leakage must fail")
            .code,
        E_LINKED_LEAKAGE_UNPROVEN
    );

    // Nested placement window escape (`depth == 2`): mid's call rel32 jumps outside mid.placed_bytes!
    let escaped_leaf_off = 96u64;
    let esc_mid_code = build_caller_code_with_call(24, escaped_leaf_off, 48);
    // `esc_mid_placed` is only 64 B, NOT covering [96..96+215)!
    let mut esc_mid_placed = esc_mid_code.clone();
    esc_mid_placed.resize(64, 0x90);
    let esc_mid_ssa = [0xD1u8; 32];
    let esc_mid_spec_id = [0xD2u8; 32];
    let esc_mid_contract_id = [0xD3u8; 32];
    let esc_mid_import_id = [0xD4u8; 32];
    let esc_mid_abi_id = [0xD5u8; 32];
    let esc_mid_bound = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        len_n_domain(1024),
        BoundExpr::Linear {
            coeff: 10,
            var: "n".to_string(),
            offset: 40,
        },
        model.clone(),
        AccountingRule::InclusiveNativeInsnCount,
        "Neg.esc_mid_bound",
    )
    .expect("esc mid bound");
    let esc_mid_witness = mint_callee_witness(CalleeWitnessSpec {
        policy: &policy,
        name: "esc_mid",
        model: model.clone(),
        bytes: &esc_mid_placed,
        ssa_b3: esc_mid_ssa,
        spec_id: esc_mid_spec_id,
        bound: esc_mid_bound,
        stack_bytes: 64,
        leakage: None,
        profile: ReleaseProfile::CallableCallee,
    });
    let esc_mid_off = 80u64;
    let esc_mid_resolved = ResolvedLinkedCallee::from_callee_witness(
        &esc_mid_witness,
        LinkedCalleeBindingSpec {
            kind: BuiltinCalleeKind::StoreWorldCallee,
            arity: 3,
            lean_contract_ident: BuiltinCalleeKind::StoreWorldCallee
                .lean_contract_ident()
                .to_string(),
            lean_linked_callee_ident: "Neg.escMidCallee".to_string(),
            entry_precondition: EntryPreconditionBinding {
                lean_def_name: "Neg.escMidPre".to_string(),
                nonvacuous_theorem: thm("esc_nv", 0xD6),
                pre_digest_blake3: [0xD6u8; 32],
            },
            target_offset: esc_mid_off,
            placed_bytes: esc_mid_placed.clone(),
            placed_bytes_blake3: *blake3::hash(&esc_mid_placed).as_bytes(),
            contract_id: esc_mid_contract_id,
            sw_import_id: esc_mid_import_id,
            ssa_blake3: esc_mid_ssa,
            memory_effect: LinkedMemoryEffect::ReadOnly,
            abi_id: esc_mid_abi_id,
            exec_fn: ExecFnBinding {
                fn_name: "X86_64StoreWorldSem.execSWLinkedCalleeInclusiveFn".to_string(),
                soundness_theorem: thm("esc_exec", 0xD7),
            },
            peak_stack_fn: PeakStackFnBinding::Concrete {
                fn_name: "X86_64StoreWorldSem.peakStackSWLinkedCalleeInclusiveFn".to_string(),
                soundness_theorem: thm("esc_peak", 0xD8),
                static_peak_stack_bytes: 64,
            },
            required_isa_mask: ISA_MASK_BASELINE_X86_64,
            leakage_contract: None,
            nested_layout: Some(NestedCalleeLayout {
                caller_code_len: esc_mid_code.len(),
                local_frame_bytes: 56,
                local_non_call_insns: BoundExpr::Const(12),
                call_sites: vec![DeclaredCallSite {
                    call_insn_offset: 24,
                    callee_import_id: rfc_import_id,
                    expected_contract_id: rfc_contract_id,
                    expected_abi_id: rfc_abi_id,
                    expected_target_offset: escaped_leaf_off,
                    caller_arg_labels: None,
                    invocation_count: BoundExpr::Const(1),
                }],
                leakage_context: None,
            }),
        },
    )
    .expect("resolve escaped mid");
    let mut esc_cat = BTreeMap::new();
    esc_cat.insert(
        rfc_import_id,
        ResolvedLinkedCallee::from_callee_witness(&rfc_witness, base_binding())
            .expect("leaf for escape"),
    );
    esc_cat.insert(esc_mid_import_id, esc_mid_resolved);

    let esc_outer_code = build_caller_code_with_call(32, esc_mid_off, 64);
    let mut esc_outer_img =
        assemble_linked_image(&esc_outer_code, esc_mid_off as usize, &esc_mid_placed);
    esc_outer_img.resize((esc_mid_off + escaped_leaf_off) as usize, 0x90);
    esc_outer_img.extend_from_slice(&rfc_bytes);
    let esc_outer_spec = CallerLinkedSpec {
        caller_name: "outer_escape".to_string(),
        caller_ssa_blake3: [0xE1u8; 32],
        caller_contract_id: [0xE2u8; 32],
        caller_abi_id: [0xE3u8; 32],
        caller_spec_id: Some([0xE4u8; 32]),
        execution_model: model,
        checker_digest: checker,
        caller_frame_bytes: 72,
        max_stack_bytes: 160,
        caller_non_call_insns: BoundExpr::Const(15),
        input_domain: len_n_domain(1024),
        bound_theorem_ref: "Neg.outer_esc_bound".to_string(),
        caller_isa_mask: ISA_MASK_BASELINE_X86_64,
        target_isa_mask: ISA_PROFILE_BASELINE_X86_64,
        caller_code_len: esc_outer_code.len(),
        linked_image_bytes: esc_outer_img,
        call_sites: vec![DeclaredCallSite {
            call_insn_offset: 32,
            callee_import_id: esc_mid_import_id,
            expected_contract_id: esc_mid_contract_id,
            expected_abi_id: esc_mid_abi_id,
            expected_target_offset: esc_mid_off,
            caller_arg_labels: None,
            invocation_count: BoundExpr::Const(1),
        }],
        leakage_context: None,
        statement_authority: policy.mint_verified_authority([0xC4u8; 32]).expect("auth"),
    };
    assert_eq!(
        ConsumerLinkedGraph::derive_and_bind(&esc_outer_spec, &esc_cat)
            .expect_err("nested callee placed outside enclosing window must fail closed")
            .code,
        E_LINKED_NESTED_PLACEMENT_OUT_OF_WINDOW
    );

    assert_eq!(
        VerificationDepth::CompilationVerified,
        VerificationDepth::CompilationVerified
    );
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn load_store_world_stage(toolchain: &PinnedToolchain) -> VerifiedBaseOleanStage {
    let proof_dir = repo_root().join("verification/gpu-lower/proofs");
    let prebuilt_root = std::env::var_os(ENV_NOBLE_PCC_BASE_OLEANS_DIR)
        .filter(|v| !v.is_empty())
        .map(PathBuf::from);
    let cache_root = std::env::var_os("XDG_CACHE_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            PathBuf::from(std::env::var_os("HOME").expect("HOME set")).join(".cache")
        })
        .join("noble-pcc")
        .join("base-oleans");
    VerifiedBaseOleanStage::load_or_build(&noble_os_port::StdHostIoPort::new(), 
        toolchain,
        proof_dir.to_str().unwrap(),
        BaseOleanClosure::StoreWorldRfc8439,
        BaseOleanCachePolicy::PrebuiltOrCacheRoot {
            prebuilt_root: prebuilt_root.map(|p| p.to_string_lossy().into_owned()), cache_root: cache_root.to_string_lossy().into_owned(),
        },
    )
    .expect("load or build StoreWorldRfc8439 base olean stage")
}

const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];
const LMS_TREE_H: usize = 5;

struct TestLmsSigner {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: [[u8; 32]; 64],
}

impl TestLmsSigner {
    fn derive_ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 16 + 4 + 2 + 1 + 32];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(seed);
        shake256_32(&buf)
    }

    fn chain_step(tree_i: &[u8; 16], q_be: &[u8; 4], i: u16, j: u8, tmp: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 16 + 4 + 2 + 1 + 32];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(q_be);
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = j;
        buf[23..55].copy_from_slice(tmp);
        shake256_32(&buf)
    }

    fn q_with_cksm(q_hash: &[u8; 32]) -> [u8; LMOTS_P] {
        let mut sum: u16 = 0;
        for &b in q_hash {
            sum += 255 - u16::from(b);
        }
        let mut out = [0u8; LMOTS_P];
        out[0..32].copy_from_slice(q_hash);
        out[32..34].copy_from_slice(&sum.to_be_bytes());
        out
    }

    fn derive_kc(tree_i: &[u8; 16], q_be: &[u8; 4], zs: &[[u8; 32]; LMOTS_P]) -> [u8; 32] {
        let mut buf = [0u8; 16 + 4 + 2 + LMOTS_P * 32];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(q_be);
        buf[20..22].copy_from_slice(&LMS_D_PBLC);
        for (idx, z) in zs.iter().enumerate() {
            let start = 22 + idx * 32;
            buf[start..start + 32].copy_from_slice(z);
        }
        shake256_32(&buf)
    }

    fn leaf_hash(tree_i: &[u8; 16], q: u32, kc: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 16 + 4 + 2 + 32];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&(LMS_MAX_LEAVES + q).to_be_bytes());
        buf[20..22].copy_from_slice(&LMS_D_LEAF);
        buf[22..54].copy_from_slice(kc);
        shake256_32(&buf)
    }

    fn internal_hash(tree_i: &[u8; 16], r: u32, left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 16 + 4 + 2 + 32 + 32];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&r.to_be_bytes());
        buf[20..22].copy_from_slice(&LMS_D_INTR);
        buf[22..54].copy_from_slice(left);
        buf[54..86].copy_from_slice(right);
        shake256_32(&buf)
    }

    fn from_seed(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
        let mut nodes = [[0u8; 32]; 64];
        for q in 0..LMS_MAX_LEAVES {
            let q_be = q.to_be_bytes();
            let mut zs = [[0u8; 32]; LMOTS_P];
            for (i, z_slot) in zs.iter_mut().enumerate() {
                let i_u16 = u16::try_from(i).expect("LMOTS_P fits in u16");
                let mut tmp = Self::derive_ots_secret(&seed, &tree_i, q, i_u16);
                for j in 0..255u8 {
                    tmp = Self::chain_step(&tree_i, &q_be, i_u16, j, &tmp);
                }
                *z_slot = tmp;
            }
            let kc = Self::derive_kc(&tree_i, &q_be, &zs);
            let leaf_idx = usize::try_from(LMS_MAX_LEAVES + q).expect("leaf index fits");
            nodes[leaf_idx] = Self::leaf_hash(&tree_i, q, &kc);
        }
        let max_leaves_usize = usize::try_from(LMS_MAX_LEAVES).expect("LMS_MAX_LEAVES fits");
        for r in (1..max_leaves_usize).rev() {
            let r_u32 = u32::try_from(r).expect("tree node index fits");
            nodes[r] = Self::internal_hash(&tree_i, r_u32, &nodes[2 * r], &nodes[2 * r + 1]);
        }
        Self { tree_i, seed, nodes }
    }

    fn public_key(&self) -> LmsPublicKey {
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        LmsPublicKey::from_bytes(&raw).expect("valid LMS public key")
    }

    fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> LmsSignature {
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(16 + 4 + 2 + 32 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&LMS_D_MESG);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);
        let q_cksm = Self::q_with_cksm(&q_hash);

        let mut sig_bytes = Vec::with_capacity(4 + 4 + 32 + LMOTS_P * 32 + 4 + LMS_TREE_H * 32);
        sig_bytes.extend_from_slice(&q_be);
        sig_bytes.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig_bytes.extend_from_slice(&c);
        for (i, &a) in q_cksm.iter().enumerate() {
            let i_u16 = u16::try_from(i).expect("LMOTS_P fits in u16");
            let mut tmp = Self::derive_ots_secret(&self.seed, &self.tree_i, q, i_u16);
            for j in 0..a {
                tmp = Self::chain_step(&self.tree_i, &q_be, i_u16, j, &tmp);
            }
            sig_bytes.extend_from_slice(&tmp);
        }
        sig_bytes.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut node_num = usize::try_from(LMS_MAX_LEAVES + q).expect("node_num fits");
        for _ in 0..LMS_TREE_H {
            sig_bytes.extend_from_slice(&self.nodes[node_num ^ 1]);
            node_num >>= 1;
        }
        LmsSignature::from_bytes(&sig_bytes).expect("valid LMS signature")
    }
}

fn sign_manifest(
    signer: &TestLmsSigner,
    q: u32,
    (spec_id, contract_id, abi_id): ([u8; 32], [u8; 32], [u8; 32]),
    semantics_closure_blake3: [u8; 32],
    target_theorem_ast_blake3: [u8; 32],
    max_stack_bytes: u64,
) -> UntrustedSpecProfileManifest {
    let id_in = SpecProfileIdentityInput {
        spec_id,
        contract_id,
        abi_id,
        semantics_closure_blake3,
        target_theorem_ast_blake3,
        allowed_sw_imports: Vec::new(),
        max_stack_bytes,
        max_unverified_rx_bytes: 0,
        hardening_policy: HardeningPolicy::strict_all(),
    };
    let manifest_blake3 = compute_spec_profile_manifest_blake3(&id_in);
    let msg = canonical_spec_manifest_signing_message(&manifest_blake3, &spec_id, &contract_id, &abi_id);
    let sig = signer.sign(q, [0x77u8; 32], &msg);
    UntrustedSpecProfileManifest {
        schema: SPEC_PROFILE_MANIFEST_SCHEMA.to_string(),
        spec_id: encode_hex(&spec_id),
        contract_id: encode_hex(&contract_id),
        abi_id: encode_hex(&abi_id),
        semantics_closure_blake3: encode_hex(&semantics_closure_blake3),
        target_theorem_ast_blake3: encode_hex(&target_theorem_ast_blake3),
        allowed_sw_imports: Vec::new(),
        max_stack_bytes,
        max_unverified_rx_bytes: 0,
        hardening_policy: HardeningPolicy::strict_all(),
        manifest_blake3: encode_hex(&manifest_blake3),
        signature_kind: LMS_DOSSIER_APPROVAL_SIGNATURE_KIND.to_string(),
        lms_signature_hex: sig.to_hex(),
        display_metadata: None,
    }
}

#[derive(Clone, Copy)]
enum SwSlotReg {
    Rax,
    Rcx,
    Rdx,
    Rsi,
    Rdi,
}

impl SwSlotReg {
    const fn modrm(self) -> u8 {
        match self {
            Self::Rax => 0x84,
            Self::Rcx => 0x8c,
            Self::Rdx => 0x94,
            Self::Rsi => 0xb4,
            Self::Rdi => 0xbc,
        }
    }
}

fn emit_sw_load_slot(r: SwSlotReg, slot: usize, out: &mut Vec<u8>) {
    let disp = u32::try_from(slot * 8).expect("slot disp fits");
    out.extend_from_slice(&[0x48, 0x8b, r.modrm(), 0x24]);
    out.extend_from_slice(&disp.to_le_bytes());
}

fn emit_sw_store_slot(r: SwSlotReg, slot: usize, out: &mut Vec<u8>) {
    let disp = u32::try_from(slot * 8).expect("slot disp fits");
    out.extend_from_slice(&[0x48, 0x89, r.modrm(), 0x24]);
    out.extend_from_slice(&disp.to_le_bytes());
}

/// Exact StoreWorld x86-64 emitter matching `X86_64StoreWorldSem.validateStoreWorldLinked`.
/// Returns `(caller_bytes, first_call_insn_offset)`.
fn emit_real_sw_call_caller_bytes(prog: &StoreWorldSsaProgram, target_off: usize) -> (Vec<u8>, u64) {
    let fb = u32::try_from(prog.frame_bytes()).expect("frame_bytes fits");
    let mut out = Vec::with_capacity(128);
    // Prologue: push rbx; sub rsp, frame_bytes; spill rdi/rsi/rdx/rcx to slots 0..3
    out.extend_from_slice(&[0x53, 0x48, 0x81, 0xec]);
    out.extend_from_slice(&fb.to_le_bytes());
    emit_sw_store_slot(SwSlotReg::Rdi, 0, &mut out);
    emit_sw_store_slot(SwSlotReg::Rsi, 1, &mut out);
    emit_sw_store_slot(SwSlotReg::Rdx, 2, &mut out);
    emit_sw_store_slot(SwSlotReg::Rcx, 3, &mut out);

    let StoreWorldStmt::Call { dst, callee_idx: 0, callee_hash: _, args } = prog.body() else {
        panic!("expected single StoreWorldStmt::Call body, got {:?}", prog.body());
    };
    let arg_regs = [SwSlotReg::Rdi, SwSlotReg::Rsi, SwSlotReg::Rdx, SwSlotReg::Rcx];
    for (&reg, &slot) in arg_regs.iter().zip(args.iter()) {
        emit_sw_load_slot(reg, slot, &mut out);
    }
    let call_off = out.len() as u64;
    let call_bytes = encode_call_rel32(call_off, target_off as u64).expect("encode call rel32");
    out.extend_from_slice(&call_bytes);
    emit_sw_store_slot(SwSlotReg::Rax, *dst, &mut out);

    // Epilogue: load ret_slot into rax; add rsp, frame_bytes; pop rbx; ret
    emit_sw_load_slot(SwSlotReg::Rax, prog.ret_slot(), &mut out);
    out.extend_from_slice(&[0x48, 0x81, 0xc4]);
    out.extend_from_slice(&fb.to_le_bytes());
    out.extend_from_slice(&[0x5b, 0xc3]);
    (out, call_off)
}

fn format_lean_u8_list(bytes: &[u8]) -> String {
    let mut s = String::from("[");
    for (i, b) in bytes.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        let _ = write!(s, "0x{b:02x}");
    }
    s.push(']');
    s
}

fn format_lean_chunks_64(bytes: &[u8]) -> String {
    let mut s = String::from("[\n");
    let chunks: Vec<&[u8]> = bytes.chunks(64).collect();
    for (ci, chunk) in chunks.iter().enumerate() {
        s.push_str("  ");
        s.push_str(&format_lean_u8_list(chunk));
        if ci + 1 < chunks.len() {
            s.push(',');
        }
        s.push('\n');
    }
    s.push(']');
    s
}

#[test]
fn gate4_live_sandboxed_certify_linked_option_b_rfc1071_and_tamper_controls() {
    const MAX_STACK: u64 = 64;
    let checker_digest = [0xF5u8; 32];
    let adm_policy = ConsumerAdmissionPolicy::strict(checker_digest).expect("strict policy");
    let model = ExecutionModel::X86_64StoreWorld;

    let parsed = parse_store_world_ssa_with_resolver(
        RFC1071_CALLER_NSSA,
        &BuiltinCalleeResolver::with_builtin_proved_kernels(),
    )
    .expect("parse rfc1071 caller .nssa");
    let caller_ssa = decode_hex_32(parsed.ssa_blake3());
    let rfc_bytes = decode_hex_bytes(RFC1071_CKSUM_TEXT_HEX);
    assert_eq!(rfc_bytes.len(), 215);
    let rfc_ssa = decode_hex_32(RFC1071_SSA_HEX);
    let rfc_spec_id = *blake3::hash(b"noble-spec/v1:live-rfc1071").as_bytes();
    let rfc_contract_id = *blake3::hash(b"noble-contract/v1:live-rfc1071").as_bytes();
    let rfc_import_id = *blake3::hash(b"noble-sw-import/v1:live-rfc1071").as_bytes();
    let rfc_abi_id = *blake3::hash(b"noble-abi/v1:live-rfc1071").as_bytes();

    // Emit real StoreWorld x86-64 bytes matching `validateStoreWorldLinked`
    let (probe_caller, _) = emit_real_sw_call_caller_bytes(&parsed, 0);
    let target_off = (probe_caller.len() + 15) & !15;
    let (caller_bytes, call_insn_offset) = emit_real_sw_call_caller_bytes(&parsed, target_off);
    assert_eq!(caller_bytes.len(), probe_caller.len());
    assert_eq!(
        decode_call_rel32_at(&caller_bytes, call_insn_offset).expect("decode real call rel32"),
        target_off as u64
    );
    let linked_img = assemble_linked_image(&caller_bytes, target_off, &rfc_bytes);

    let rfc_bound = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        len_n_domain(1024),
        BoundExpr::Linear { coeff: 4, var: "n".to_string(), offset: 128 },
        model.clone(),
        AccountingRule::InclusiveNativeInsnCount,
        "X86_64CksumSem.rfc1071LinearFuel",
    )
    .expect("rfc bound");
    let rfc_witness = mint_callee_witness(CalleeWitnessSpec {
        policy: &adm_policy,
        name: "rfc1071_cksum_u8",
        model: model.clone(),
        bytes: &rfc_bytes,
        ssa_b3: rfc_ssa,
        spec_id: rfc_spec_id,
        bound: rfc_bound,
        stack_bytes: 0,
        leakage: None,
        profile: ReleaseProfile::CallableCallee,
    });
    let rfc_resolved = ResolvedLinkedCallee::from_callee_witness(
        &rfc_witness,
        LinkedCalleeBindingSpec {
            kind: BuiltinCalleeKind::Rfc1071CksumU8,
            arity: 3,
            lean_contract_ident: BuiltinCalleeKind::Rfc1071CksumU8
                .lean_contract_ident()
                .to_string(),
            lean_linked_callee_ident: "OptBRfc1071.rfc1071LinkedCallee".to_string(),
            entry_precondition: EntryPreconditionBinding {
                lean_def_name: "OptBRfc1071.rfc1071EntryPre".to_string(),
                nonvacuous_theorem: thm("live_rfc_nv", 0x91),
                pre_digest_blake3: [0x91u8; 32],
            },
            target_offset: target_off as u64,
            placed_bytes: rfc_bytes.clone(),
            placed_bytes_blake3: *blake3::hash(&rfc_bytes).as_bytes(),
            contract_id: rfc_contract_id,
            sw_import_id: rfc_import_id,
            ssa_blake3: rfc_ssa,
            memory_effect: LinkedMemoryEffect::ReadOnly,
            abi_id: rfc_abi_id,
            exec_fn: ExecFnBinding {
                fn_name: "X86_64CallLinkSem.execCksumCallee".to_string(),
                soundness_theorem: thm("live_rfc_exec", 0x92),
            },
            peak_stack_fn: PeakStackFnBinding::Concrete {
                fn_name: "X86_64CallLinkSem.execCksumPeakStack".to_string(),
                soundness_theorem: thm("live_rfc_peak", 0x93),
                static_peak_stack_bytes: 0,
            },
            required_isa_mask: ISA_MASK_BASELINE_X86_64,
            leakage_contract: None,
            nested_layout: None,
        },
    )
    .expect("resolve rfc1071 callee");

    let mut catalog = BTreeMap::new();
    catalog.insert(rfc_import_id, rfc_resolved);

    let caller_spec_id = *blake3::hash(b"noble-spec/v1:live-ipv4-cksum-caller").as_bytes();
    let caller_contract_id = *blake3::hash(b"noble-contract/v1:live-ipv4-cksum-caller").as_bytes();
    let caller_abi_id = *blake3::hash(b"noble-abi/v1:live-ipv4-cksum-caller").as_bytes();
    let graph = ConsumerLinkedGraph::derive_and_bind(
        &CallerLinkedSpec {
            caller_name: "ipv4_cksum_caller".to_string(),
            caller_ssa_blake3: caller_ssa,
            caller_contract_id,
            caller_abi_id,
            caller_spec_id: Some(caller_spec_id),
            execution_model: model,
            checker_digest,
            caller_frame_bytes: (parsed.frame_bytes() + 8) as u64,
            max_stack_bytes: MAX_STACK,
            caller_non_call_insns: BoundExpr::Const(18),
            input_domain: len_n_domain(1024),
            bound_theorem_ref: "OptBRfc1071.ipv4_cksum_inclusive_bound".to_string(),
            caller_isa_mask: ISA_MASK_BASELINE_X86_64,
            target_isa_mask: ISA_PROFILE_BASELINE_X86_64,
            caller_code_len: caller_bytes.len(),
            linked_image_bytes: linked_img.clone(),
            call_sites: vec![DeclaredCallSite {
                call_insn_offset,
                callee_import_id: rfc_import_id,
                expected_contract_id: rfc_contract_id,
                expected_abi_id: rfc_abi_id,
                expected_target_offset: target_off as u64,
                caller_arg_labels: None,
                invocation_count: BoundExpr::Const(1),
            }],
            leakage_context: None,
            statement_authority: adm_policy.mint_verified_authority([0xA9u8; 32]).expect("auth"),
        },
        &catalog,
    )
    .expect("derive real linked graph for ipv4_cksum_caller -> rfc1071_cksum_u8");

    let sandbox_policy = OptionBSandboxPolicy::default_hardened(&noble_os_port::StdHostIoPort::new())
        .expect("default hardened sandbox policy")
        .with_quotas(180, 8 * 1024 * 1024 * 1024, 180_000, 128 * 1024 * 1024)
        .expect("quotas");
    let toolchain = PinnedToolchain::verify(&noble_os_port::StdHostIoPort::new(), 
        DEFAULT_LEAN_BIN,
        &LeanTrustOptions::default(),
    )
    .expect("verify pinned Lean 4.35 triple-kernel toolchain");
    let staged_base = load_store_world_stage(&toolchain);
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();

    let render_linked_lean = |callee_bytes_arg: &[u8],
                              linked_bytes_arg: &[u8],
                              callee_off_override: usize|
     -> String {
        let art_b3 = *blake3::hash(linked_bytes_arg).as_bytes();
        let has_world = parsed.entry_pre().has_world_token;
        format!(
            "import X86_64StoreWorldSem\n\
             open NobleMemSem X86_64MemSem X86_64CallLinkSem X86_64StoreWorldSem\n\n\
             def {OPTB_BINDING_DEF_SPEC_ID} : String := \"{spec_hex}\"\n\
             def {OPTB_BINDING_DEF_CONTRACT_ID} : String := \"{contract_hex}\"\n\
             def {OPTB_BINDING_DEF_ABI_ID} : String := \"{abi_hex}\"\n\
             def {OPTB_BINDING_DEF_CANDIDATE_SSA} : String := \"{ssa_hex}\"\n\
             def {OPTB_BINDING_DEF_ARTIFACT} : String := \"{art_hex}\"\n\n\
             namespace OptBRfc1071\n\n\
             set_option maxRecDepth 4096\n\n\
             def prog : StoreWorldProg := {{\n\
             \x20\x20numSlots := {num_slots}, frameBytes := {frame_bytes},\n\
             \x20\x20body := .call 4 0 \"{rfc_hash}\" [0, 1, 2],\n\
             \x20\x20retSlot := {ret_slot}, requiresWorld := {has_world}\n\
             }}\n\n\
             def entryPre : StoreWorldEntryPre := {{\n\
             \x20\x20readableConst := [], writableConst := [],\n\
             \x20\x20readableSlices := [(0, 1, 1024)],\n\
             \x20\x20writableTables := [],\n\
             \x20\x20argBounds := [(2, 0, 65535)],\n\
             \x20\x20hasWorldToken := {has_world}\n\
             }}\n\n\
             def rfc1071LinkedCallee.bytes : List UInt8 := {callee_list}\n\n\
             def rfc1071LinkedCallee : LinkedCallee :=\n\
             \x20\x20LinkedCallee.mk {callee_off_override} (rfc1071CksumU8Contract \"{rfc_hash}\")\n\
             \x20\x20\x20\x20rfc1071LinkedCallee.bytes execCksumCallee execCksumPeakStack\n\
             \x20\x20\x20\x20(rfc1071_cksum_u8_callee_sound \"{rfc_hash}\")\n\n\
             def callerChunks : List (List UInt8) := {caller_chunks}\n\
             def linkedChunks : List (List UInt8) := {linked_chunks}\n\n\
             theorem nonvacuous :\n\
             \x20\x20∃ (init : MemAbiInitState) (writable : List MemRange),\n\
             \x20\x20\x20\x20init.rsp0.toNat % 16 = 8 ∧\n\
             \x20\x20\x20\x20StackMemDisjoint init.rsp0 {MAX_STACK} init.readable writable ∧\n\
             \x20\x20\x20\x20SWEntryPreSat entryPre init writable :=\n\
             \x20\x20checkSWEntryPreSat_sound_full entryPre {MAX_STACK} (by decide) rfl\n\n\
             theorem ipv4_cksum_sound :\n\
             \x20\x20validateStoreWorldLinked prog [rfc1071LinkedCallee] callerChunks linkedChunks = true ∧\n\
             \x20\x20(∀ (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)\n\
             \x20\x20\x20\x20(stackMem0 : Mem)\n\
             \x20\x20\x20\x20(halign : init.rsp0.toNat % 16 = 8)\n\
             \x20\x20\x20\x20(hstack : {MAX_STACK} ≤ stackLimit)\n\
             \x20\x20\x20\x20(hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)\n\
             \x20\x20\x20\x20(hpre : SWEntryPreSat entryPre init writable),\n\
             \x20\x20\x20\x20let spec := evalStoreWorldProg prog [rfc1071LinkedCallee.toLinkEntry] init.rdi init.rsi init.rdx init.rcx init.mem0\n\
             \x20\x20\x20\x20∀ (havoc : Nat → CallerSavedHavoc),\n\
             \x20\x20\x20\x20\x20\x20∃ (steps totalSteps : Nat) (post : CallLinkState),\n\
             \x20\x20\x20\x20\x20\x20\x20\x20ExecStoreWorldLinkedWithRes linkedChunks.flatten [rfc1071LinkedCallee] havoc steps totalSteps\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20(initCallLinkState init writable stackLimit stackMem0) post ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20steps ≤ swStepBound prog [rfc1071LinkedCallee.toLinkEntry] init ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20totalSteps ≤ swInclusiveStepBound prog [rfc1071LinkedCallee.toLinkEntry] init ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.rax = spec.1 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20memFramePreserved init.mem0 post.mem writable ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.maxStackUsed ≤ {MAX_STACK}) := by\n\
             \x20\x20refine ⟨rfl, fun init writable stackLimit stackMem0 halign hstack hdisj hpre => ?_⟩\n\
             \x20\x20have hs := hpre.2.2.1 (0, 1, 1024) (List.mem_cons_self ..)\n\
             \x20\x20have hb := hpre.2.2.2.2 (2, 0, 65535) (List.mem_cons_self ..)\n\
             \x20\x20simp only [argAt4] at hs hb\n\
             \x20\x20have hsafe : SWProgSafe prog [rfc1071LinkedCallee.toLinkEntry] init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable :=\n\
             \x20\x20\x20\x20⟨rfl, ⟨rfc1071LinkedCallee.toLinkEntry, rfl, Nat.lt_of_le_of_lt hs.2.1 (by decide), Nat.lt_of_le_of_lt hb.2 (by decide), spanInRanges_to_spanAuthorized hs.2.2⟩⟩\n\
             \x20\x20have hframes : ∀ lc ∈ [rfc1071LinkedCallee], CalleeFramePreserving lc.contract := by\n\
             \x20\x20\x20\x20intro lc hlc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hlc; subst hlc\n\
             \x20\x20\x20\x20exact rfc1071_frame_preserving \"{rfc_hash}\"\n\
             \x20\x20have hres : ∀ lc ∈ [rfc1071LinkedCallee], CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract := by\n\
             \x20\x20\x20\x20intro lc hlc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hlc; subst hlc\n\
             \x20\x20\x20\x20exact rfc1071_cksum_u8_resource_sound \"{rfc_hash}\"\n\
             \x20\x20exact validateStoreWorldLinked_inclusive_sound prog [rfc1071LinkedCallee] callerChunks linkedChunks\n\
             \x20\x20\x20\x20rfl hframes hres init writable stackLimit stackMem0 halign hstack hdisj hsafe\n\n\
             end OptBRfc1071\n",
            spec_hex = encode_hex(&caller_spec_id),
            contract_hex = encode_hex(&caller_contract_id),
            abi_hex = encode_hex(&caller_abi_id),
            ssa_hex = parsed.ssa_blake3(),
            art_hex = encode_hex(&art_b3),
            num_slots = parsed.num_slots(),
            frame_bytes = parsed.frame_bytes(),
            ret_slot = parsed.ret_slot(),
            rfc_hash = encode_hex(&graph.direct_callees()[0].placed_bytes_blake3()),
            callee_list = format_lean_u8_list(callee_bytes_arg),
            caller_chunks = format_lean_chunks_64(&caller_bytes),
            linked_chunks = format_lean_chunks_64(linked_bytes_arg),
        )
    };

    let roots = [
        "OptBRfc1071.ipv4_cksum_sound",
        "OptBRfc1071.linkedChunks",
        "OptBRfc1071.callerChunks",
        "OptBRfc1071.prog",
        "OptBRfc1071.entryPre",
        "OptBRfc1071.rfc1071LinkedCallee",
        "OptBRfc1071.rfc1071LinkedCallee.bytes",
        "OptBRfc1071.nonvacuous",
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ];

    let mk_consumer_spec = || ConsumerStoreWorldSpec {
        parsed_ssa: &parsed,
        spec_id: caller_spec_id,
        contract_id: caller_contract_id,
        abi_id: caller_abi_id,
        artifact_blake3: graph.linked_image_blake3(),
        artifact_len: linked_img.len(),
        artifact_layout: ArtifactByteListLayout::ChunkedListOfLists,
        theorem_name: "OptBRfc1071.ipv4_cksum_sound",
        artifact_def_name: "OptBRfc1071.linkedChunks",
        prog_def_name: "OptBRfc1071.prog",
        entry_pre_def_name: "OptBRfc1071.entryPre",
        max_stack_bytes: MAX_STACK,
        prog_binding_mode: OptionBProgBindingMode::DirectExactDef,
        nonvacuous_theorem_name: "OptBRfc1071.nonvacuous",
        behavioral_spec: None,
    };

    let clean_src = render_linked_lean(&rfc_bytes, &linked_img, target_off);
    let built = build_consumer_linked_store_world_obligation(
        &mk_consumer_spec(),
        "OptBRfc1071.callerChunks",
        &graph,
    )
    .expect("build linked obligation");

    // Probe exact consumer theorem AST digest inside sandbox and sign real LMS manifest
    let probe_export = elaborate_and_export_in_sandbox(&noble_os_port::StdHostIoPort::new(), 
        &sandbox_policy,
        &toolchain,
        "OptBStep5Rfc1071Live",
        &clean_src,
        &roots,
        Some(staged_base.path()),
    )
    .expect("linked Option B RFC1071 proof MUST elaborate inside sandbox");
    let probe_verified = verify_option_b_export(&noble_os_port::StdHostIoPort::new(), 
        probe_export.raw_ndjson(),
        built.binding(),
        built.expected_theorem_ast(),
        &pinned_base,
    )
    .expect("linked Option B RFC1071 export MUST pass audit_parsed_dag with ZERO unbound consts");

    let signer = TestLmsSigner::from_seed([0x55u8; 16], [0xAAu8; 32]);
    let pubkey = signer.public_key();
    let manifest = sign_manifest(
        &signer,
        0,
        (caller_spec_id, caller_contract_id, caller_abi_id),
        pinned_base.closure_blake3(),
        probe_verified.target_theorem_ast_blake3(),
        MAX_STACK,
    );

    // 1. LIVE end-to-end `certify_linked_option_b_from_ssa`:
    //    build_consumer_linked_store_world_obligation -> bwrap+prlimit+seccomp Lean 4.35
    //    -> leanexport -> audit_parsed_dag -> nanoda_bin 8 MiB -> con-ron --verified --jobs=1
    //    -> leanchecker-paranoid --fresh -> ReleaseReceipt!
    let receipt = certify_linked_option_b_from_ssa(&noble_os_port::StdHostIoPort::new(), 
        toolchain.clone(),
        180_000,
        OptionBConsumerSsaCertifyRequest {
            sandbox_policy: &sandbox_policy,
            module_name: "OptBStep5Rfc1071Live",
            untrusted_lean_source: &clean_src,
            export_roots: &roots,
            staged_base_olean_dir: Some(staged_base.path()),
            consumer_spec: mk_consumer_spec(),
            pinned_base: &pinned_base,
            untrusted_manifest: &manifest,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        },
        "OptBRfc1071.callerChunks",
        &graph,
    )
    .expect("live sandboxed certify_linked_option_b_from_ssa MUST PASS on rfc1071 caller");

    assert_eq!(receipt.schema(), RELEASE_RECEIPT_SCHEMA);
    assert_eq!(receipt.subject_kind(), "option_b_verified_export");
    assert_eq!(receipt.trust_model(), RELEASE_TRUST_MODEL);
    assert_eq!(receipt.verification_depth(), VerificationDepth::CompilationVerified);
    assert_eq!(receipt.statement_authority(), Some(OptionBStatementAuthority::ConsumerGenerated));
    assert_eq!(receipt.artifact_blake3(), encode_hex(&graph.linked_image_blake3()));
    assert_eq!(receipt.nanoda_stack_size_bytes(), RELEASE_NANODA_STACK_BYTES);
    assert!(receipt.con_ron_declarations_checked() > 1000);

    // Revalidate minted ReleaseReceipt via UntrustedReceipt::revalidate_against(&ReleasePolicy::pinned_435_legacy_compat())
    let receipt_json = receipt.to_json_string();
    let untrusted: UntrustedReceipt = UntrustedReceipt::from_json_str(&receipt_json).expect("deserialize UntrustedReceipt");
    let claim_id = decode_hex_32(receipt.claim_id());
    let revalidated = untrusted
        .revalidate_against(&ReleasePolicy::pinned_435_legacy_compat(), graph.linked_image_blake3(), claim_id)
        .expect("revalidating minted linked Option B ReleaseReceipt MUST pass");
    assert_eq!(revalidated.receipt_blake3(), receipt.receipt_blake3());

    println!(
        "[STEP5-LINKED-OPTB LIVE PASS] caller={}B target_off={} rfc1071={}B linked={}B \
         receipt_blake3={} con_ron_decls={} nanoda_stack={} axioms={:?}",
        caller_bytes.len(),
        target_off,
        rfc_bytes.len(),
        linked_img.len(),
        receipt.receipt_blake3(),
        receipt.con_ron_declarations_checked(),
        receipt.nanoda_stack_size_bytes(),
        receipt.axioms(),
    );

    // 2. Negative Control A: Tampering 1 byte of embedded rfc1071 callee bytes in linked image
    //    MUST fail closed inside Lean 4.35 (`validateStoreWorldLinked`)!
    let mut tampered_linked = linked_img.clone();
    tampered_linked[target_off + 4] ^= 0x01;
    let tampered_src = render_linked_lean(&rfc_bytes, &tampered_linked, target_off);
    let err_tampered_bytes = certify_linked_option_b_from_ssa(&noble_os_port::StdHostIoPort::new(), 
        toolchain.clone(),
        180_000,
        OptionBConsumerSsaCertifyRequest {
            sandbox_policy: &sandbox_policy,
            module_name: "OptBStep5Rfc1071TamperedBytes",
            untrusted_lean_source: &tampered_src,
            export_roots: &roots,
            staged_base_olean_dir: Some(staged_base.path()),
            consumer_spec: mk_consumer_spec(),
            pinned_base: &pinned_base,
            untrusted_manifest: &manifest,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        },
        "OptBRfc1071.callerChunks",
        &graph,
    )
    .expect_err("tampered callee bytes in linked image MUST fail closed");
    assert_eq!(err_tampered_bytes.code, "E_OPTB_SANDBOX_ESCAPE_OR_FAILED");

    // 3. Negative Control B: Exporting a valid Lean module with a forged `rfc1071LinkedCallee`
    //    (wrong targetOff) OR omitting callee binding MUST fail closed inside `audit_parsed_dag`!
    //    (Reuse the clean NDJSON export against an altered binding or forged targetOff export!)
    let mut forged_binding = built.binding().clone();
    // Drop `OptBRfc1071.rfc1071LinkedCallee` from expected_defs to prove audit_parsed_dag
    // enforces C1 closure and rejects any unbound callee with `E_OPTB_UNBOUND_NONBASE_CONST`!
    forged_binding
        .expected_defs
        .retain(|d| d.name != "OptBRfc1071.rfc1071LinkedCallee");
    let err_unbound = verify_option_b_export(&noble_os_port::StdHostIoPort::new(), 
        probe_export.raw_ndjson(),
        &forged_binding,
        built.expected_theorem_ast(),
        &pinned_base,
    )
    .expect_err("omitting callee value binding MUST fail closed in audit_parsed_dag");
    assert_eq!(err_unbound.code, E_OPTB_UNBOUND_NONBASE_CONST);

    // 4. Negative Control C: Real adversarial Lean export whose `OptBRfc1071.rfc1071LinkedCallee`
    //    declares a forged `targetOff` (`target_off + 16`) MUST fail closed with
    //    `E_OPTB_EXPECTED_DEF_VALUE_MISMATCH` inside `audit_parsed_dag` / `verify_option_b_export`!
    let forged_off_src = clean_src
        .replace(
            &format!("LinkedCallee.mk {target_off} (rfc1071CksumU8Contract"),
            &format!("LinkedCallee.mk {} (rfc1071CksumU8Contract", target_off + 16),
        )
        .split("theorem ipv4_cksum_sound :")
        .next()
        .expect("split clean_src before ipv4_cksum_sound")
        .to_string()
        + "theorem forged_target_off_probe :\n\
           \x20\x20validateStoreWorldLinked prog [rfc1071LinkedCallee] callerChunks linkedChunks = false :=\n\
           \x20\x20rfl\n\
           end OptBRfc1071\n";
    let forged_roots: &[&str] = &[
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
        "OptBRfc1071.forged_target_off_probe",
        "OptBRfc1071.nonvacuous",
        "OptBRfc1071.prog",
        "OptBRfc1071.entryPre",
        "OptBRfc1071.rfc1071LinkedCallee",
        "OptBRfc1071.rfc1071LinkedCallee.bytes",
        "OptBRfc1071.callerChunks",
        "OptBRfc1071.linkedChunks",
        "X86_64StoreWorldSem.StoreWorldProg",
        "X86_64StoreWorldSem.StoreWorldStmt",
        "X86_64StoreWorldSem.StoreWorldEntryPre",
        "X86_64StoreWorldSem.SWEntryPreSat",
        "X86_64StoreWorldSem.evalStoreWorldProg",
        "X86_64StoreWorldSem.swStepBound",
        "X86_64CallLinkSem.CallLinkState",
        "X86_64CallLinkSem.LinkedCallee",
        "X86_64CallLinkSem.initCallLinkState",
        "X86_64CallLinkSem.CallerSavedHavoc",
        "X86_64CallLinkSem.StackMemDisjoint",
        "X86_64MemSem.MemAbiInitState",
        "NobleMemSem.memFramePreserved",
        "NobleMemSem.MemRange",
        "NobleMemSem.Mem",
    ];
    let forged_off_export = elaborate_and_export_in_sandbox(&noble_os_port::StdHostIoPort::new(), 
        &sandbox_policy,
        &toolchain,
        "OptBStep5Rfc1071ForgedOff",
        &forged_off_src,
        forged_roots,
        Some(staged_base.path()),
    )
    .expect("forged targetOff adversarial Lean module MUST elaborate & export");
    let mut forged_off_binding = built.binding().clone();
    forged_off_binding.theorem_name = "OptBRfc1071.forged_target_off_probe".to_string();
    let forged_probe_stmt = OptionBExprAst::app_chain(
        OptionBExprAst::Const("Eq".to_string()),
        vec![
            OptionBExprAst::Const("Bool".to_string()),
            OptionBExprAst::app_chain(
                OptionBExprAst::Const("X86_64StoreWorldSem.validateStoreWorldLinked".to_string()),
                vec![
                    OptionBExprAst::Const("OptBRfc1071.prog".to_string()),
                    OptionBExprAst::app_chain(
                        OptionBExprAst::Const("List.cons".to_string()),
                        vec![
                            OptionBExprAst::Const("X86_64CallLinkSem.LinkedCallee".to_string()),
                            OptionBExprAst::Const("OptBRfc1071.rfc1071LinkedCallee".to_string()),
                            OptionBExprAst::app(
                                OptionBExprAst::Const("List.nil".to_string()),
                                OptionBExprAst::Const("X86_64CallLinkSem.LinkedCallee".to_string()),
                            ),
                        ],
                    ),
                    OptionBExprAst::Const("OptBRfc1071.callerChunks".to_string()),
                    OptionBExprAst::Const("OptBRfc1071.linkedChunks".to_string()),
                ],
            ),
            OptionBExprAst::Const("Bool.false".to_string()),
        ],
    );
    let err_forged_callee = verify_option_b_export(&noble_os_port::StdHostIoPort::new(), 
        forged_off_export.raw_ndjson(),
        &forged_off_binding,
        &forged_probe_stmt,
        &pinned_base,
    )
    .expect_err("real adversarial export with forged targetOff in LinkedCallee MUST fail closed");
    assert_eq!(err_forged_callee.code, E_OPTB_EXPECTED_DEF_VALUE_MISMATCH);

    // 5. Also verify `certify_linked_option_b_export_from_ssa` end-to-end on the live NDJSON export!
    let export_receipt = certify_linked_option_b_export_from_ssa(&noble_os_port::StdHostIoPort::new(), 
        toolchain,
        180_000,
        OptionBExportConsumerSsaCertifyRequest {
            raw_ndjson: probe_export.raw_ndjson(),
            consumer_spec: mk_consumer_spec(),
            pinned_base: &pinned_base,
            untrusted_manifest: &manifest,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        },
        "OptBRfc1071.callerChunks",
        &graph,
    )
    .expect("certify_linked_option_b_export_from_ssa MUST pass on valid linked export");
    assert_eq!(export_receipt.receipt_blake3(), receipt.receipt_blake3());
}

/// Exact 231-byte canonical PIC `k1_avx2_lut` (`RespCtrlScanAvx2`, `X86_64Avx2Sem.k1Avx2Bytes`).
const K1_AVX2_TEXT_HEX: &str = "31c04885d20f8ed80000004531c04883fa200f829d000000b90f000000c5f96ec1c4e27d78c048b90000000002000000c4e1f96ec948b90000070200030000c4e1f96ed1c5f16ccac4e37538c901b901000204c5f96ed1c4e36d38d201c5e1efdb4889d14883e1e00f1f840000000000c4a17e6f2407c5d571d404c5dddbe0c4e27500e4c5d5dbe8c4e26d00edc5d5dbe4c5dd74e3c57dd7cc41f7d1f3450fb8c94c01c84983c0204939c872c3c5f8774939d0732e49b900240000102c000490420fb60c074531d280f940410f92c24d89cb49d3eb4521da4c01d049ffc04939d072dd488906c3";
const K1_AVX2_SSA_HEX: &str = "80616f9b2cd540fd0fddf6177104cc887bad797f0a7a9d3a550f37c47f52ac23";

const RESP_CTRL_SCAN_CALLER_NSSA: &str = "\
@pre readable_slice 0 2 1024
@pre writable_const 1 8
fn resp_ctrl_scan_caller(buf.u8 %in_buf, buf.u8 %out_stats, %n: i64) -> i64 {
  %cnt = call @k1_avx2_lut#80616f9b2cd540fd0fddf6177104cc887bad797f0a7a9d3a550f37c47f52ac23(%in_buf, %out_stats, %n)
  ret %cnt
}
";

#[test]
fn gate5_p2_2_resp_ctrl_scan_avx2_live_export_and_mem_eq_u8_fail_closed() {
    const MAX_STACK: u64 = 64;
    let checker_digest = [0xA7u8; 32];
    let adm_policy = ConsumerAdmissionPolicy::strict(checker_digest).expect("strict policy");
    let model = ExecutionModel::X86_64StoreWorld;

    let parsed = parse_store_world_ssa_with_resolver(
        RESP_CTRL_SCAN_CALLER_NSSA,
        &BuiltinCalleeResolver::with_builtin_proved_kernels(),
    )
    .expect("parse resp_ctrl_scan_caller .nssa");
    let caller_ssa = decode_hex_32(parsed.ssa_blake3());
    let k1_bytes = decode_hex_bytes(K1_AVX2_TEXT_HEX);
    assert_eq!(k1_bytes.len(), 231);
    assert_eq!(
        encode_hex(blake3::hash(&k1_bytes).as_bytes()),
        "679bf300c16de684fec0af4e39823668b6b264f2422dec880bc37b3552680d50"
    );
    let k1_ssa = decode_hex_32(K1_AVX2_SSA_HEX);
    let k1_spec_id = *blake3::hash(b"noble-spec/v1:k1-avx2").as_bytes();
    let k1_contract_id = *blake3::hash(b"noble-contract/v1:k1-avx2").as_bytes();
    let k1_import_id = *blake3::hash(b"noble-sw-import/v1:k1-avx2").as_bytes();
    let k1_abi_id = *blake3::hash(b"noble-abi/v1:k1-avx2").as_bytes();

    let (probe_caller, _) = emit_real_sw_call_caller_bytes(&parsed, 0);
    let target_off = (probe_caller.len() + 15) & !15;
    let (caller_bytes, call_insn_offset) = emit_real_sw_call_caller_bytes(&parsed, target_off);
    let linked_img = assemble_linked_image(&caller_bytes, target_off, &k1_bytes);

    let k1_bound = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        len_n_domain(1024),
        BoundExpr::Linear { coeff: 32, var: "n".to_string(), offset: 64 },
        model.clone(),
        AccountingRule::InclusiveNativeInsnCount,
        "X86_64ContractSwapSem.k1_avx2_resource_sound",
    )
    .expect("k1 bound");
    let k1_witness = mint_callee_witness(CalleeWitnessSpec {
        policy: &adm_policy,
        name: "k1_avx2_lut",
        model: model.clone(),
        bytes: &k1_bytes,
        ssa_b3: k1_ssa,
        spec_id: k1_spec_id,
        bound: k1_bound,
        stack_bytes: 8,
        leakage: None,
        profile: ReleaseProfile::CallableCallee,
    });
    let k1_resolved = ResolvedLinkedCallee::from_callee_witness(
        &k1_witness,
        LinkedCalleeBindingSpec {
            kind: BuiltinCalleeKind::RespCtrlScanAvx2,
            arity: 3,
            lean_contract_ident: BuiltinCalleeKind::RespCtrlScanAvx2
                .lean_contract_ident()
                .to_string(),
            lean_linked_callee_ident: "OptBRespAvx2.k1Avx2Callee".to_string(),
            entry_precondition: EntryPreconditionBinding {
                lean_def_name: "OptBRespAvx2.k1EntryPre".to_string(),
                nonvacuous_theorem: thm("k1_nv", 0xA1),
                pre_digest_blake3: [0xA1u8; 32],
            },
            target_offset: target_off as u64,
            placed_bytes: k1_bytes.clone(),
            placed_bytes_blake3: *blake3::hash(&k1_bytes).as_bytes(),
            contract_id: k1_contract_id,
            sw_import_id: k1_import_id,
            ssa_blake3: k1_ssa,
            memory_effect: LinkedMemoryEffect::WritesOutStatsU64,
            abi_id: k1_abi_id,
            exec_fn: ExecFnBinding {
                fn_name: "X86_64ContractSwapSem.execK1Avx2Callee".to_string(),
                soundness_theorem: thm("k1_exec", 0xA3),
            },
            peak_stack_fn: PeakStackFnBinding::Concrete {
                fn_name: "X86_64ContractSwapSem.execK1Avx2PeakStack".to_string(),
                soundness_theorem: thm("k1_peak", 0xA4),
                static_peak_stack_bytes: 8,
            },
            required_isa_mask: ISA_PROFILE_AVX2,
            leakage_contract: None,
            nested_layout: None,
        },
    )
    .expect("resolve RespCtrlScanAvx2 callee");

    let mut catalog = BTreeMap::new();
    catalog.insert(k1_import_id, k1_resolved);
    let caller_spec_id = *blake3::hash(b"noble-spec/v1:resp-ctrl-caller").as_bytes();
    let caller_contract_id = *blake3::hash(b"noble-contract/v1:resp-ctrl-caller").as_bytes();
    let caller_abi_id = *blake3::hash(b"noble-abi/v1:resp-ctrl-caller").as_bytes();
    let graph = ConsumerLinkedGraph::derive_and_bind(
        &CallerLinkedSpec {
            caller_name: "resp_ctrl_scan_caller".to_string(),
            caller_ssa_blake3: caller_ssa,
            caller_contract_id,
            caller_abi_id,
            caller_spec_id: Some(caller_spec_id),
            execution_model: model.clone(),
            checker_digest,
            caller_frame_bytes: (parsed.frame_bytes() + 8) as u64,
            max_stack_bytes: MAX_STACK + 8,
            caller_non_call_insns: BoundExpr::Const(18),
            input_domain: len_n_domain(1024),
            bound_theorem_ref: "OptBRespAvx2.resp_ctrl_bound".to_string(),
            caller_isa_mask: ISA_MASK_BASELINE_X86_64,
            target_isa_mask: ISA_PROFILE_AVX2,
            caller_code_len: caller_bytes.len(),
            linked_image_bytes: linked_img.clone(),
            call_sites: vec![DeclaredCallSite {
                call_insn_offset,
                callee_import_id: k1_import_id,
                expected_contract_id: k1_contract_id,
                expected_abi_id: k1_abi_id,
                expected_target_offset: target_off as u64,
                caller_arg_labels: None,
                invocation_count: BoundExpr::Const(1),
            }],
            leakage_context: None,
            statement_authority: adm_policy.mint_verified_authority([0xA8u8; 32]).expect("auth"),
        },
        &catalog,
    )
    .expect("derive linked graph for RespCtrlScanAvx2");

    let ob_spec = ConsumerStoreWorldSpec {
        parsed_ssa: &parsed,
        spec_id: caller_spec_id,
        contract_id: caller_contract_id,
        abi_id: caller_abi_id,
        artifact_blake3: graph.linked_image_blake3(),
        artifact_len: linked_img.len(),
        artifact_layout: ArtifactByteListLayout::ChunkedListOfLists,
        theorem_name: "OptBRespAvx2.resp_ctrl_sound",
        artifact_def_name: "OptBRespAvx2.linkedChunks",
        prog_def_name: "OptBRespAvx2.prog",
        entry_pre_def_name: "OptBRespAvx2.entryPre",
        max_stack_bytes: MAX_STACK + 8,
        prog_binding_mode: OptionBProgBindingMode::DirectExactDef,
        nonvacuous_theorem_name: "OptBRespAvx2.nonvacuous",
        behavioral_spec: None,
    };
    let built = build_consumer_linked_store_world_obligation(
        &ob_spec,
        "OptBRespAvx2.callerChunks",
        &graph,
    )
    .expect("RespCtrlScanAvx2 consumer linked Option B obligation MUST succeed");
    // linked, entry_pre, prog, nonvacuous, caller, callee.bytes, callee.sound, callee
    assert_eq!(built.binding().expected_defs.len(), 8);
    assert!(built.binding().expected_defs.iter().any(|d| {
        d.name == "OptBRespAvx2.k1Avx2Callee.sound"
            && matches!(d.expected, OptionBExpectedDefValue::CompanionTheoremAst(_))
    }));
    assert!(built.binding().expected_defs.iter().any(|d| {
        d.name == "OptBRespAvx2.k1Avx2Callee"
            && matches!(d.expected, OptionBExpectedDefValue::ExactDefValueAst(_))
    }));

    // Verify LIVE Lean 4.35 elaboration + leanexport + verify_option_b_export against
    // compiled_in_store_world() (proving all 6 pinned X86_64ContractSwapSem hashes match Lean 4.35!)
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();
    assert!(pinned_base
        .protected_namespace_prefixes()
        .iter()
        .any(|p| p == "X86_64ContractSwapSem"));

    let toolchain = PinnedToolchain::verify(&noble_os_port::StdHostIoPort::new(), 
        DEFAULT_LEAN_BIN,
        &LeanTrustOptions::default(),
    )
    .expect("verify pinned Lean 4.35 toolchain");
    let staged_base = load_store_world_stage(&toolchain);
    let cswap_dir = std::env::temp_dir().join(format!(
        "noble-optb-cswap-stage-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&cswap_dir);
    std::fs::create_dir_all(&cswap_dir).expect("create cswap stage dir");
    for entry in std::fs::read_dir(staged_base.path()).expect("read staged base") {
        let entry = entry.expect("dir entry");
        let name = entry.file_name();
        if name.to_string_lossy().ends_with(".olean") {
            let dst = cswap_dir.join(&name);
            if std::fs::hard_link(entry.path(), &dst).is_err() {
                std::fs::copy(entry.path(), &dst).expect("copy base olean");
            }
        }
    }
    let cswap_lean = repo_root().join("verification/gpu-lower/proofs/X86_64ContractSwapSem.lean");
    let status = std::process::Command::new(toolchain.lean_bin())
        .current_dir(repo_root().join("verification/gpu-lower/proofs"))
        .env("LEAN_PATH", &cswap_dir)
        .arg("-o")
        .arg(cswap_dir.join("X86_64ContractSwapSem.olean"))
        .arg(&cswap_lean)
        .status()
        .expect("compile X86_64ContractSwapSem.lean");
    assert!(status.success(), "X86_64ContractSwapSem.lean must compile");

    let k1_hash = encode_hex(&graph.direct_callees()[0].placed_bytes_blake3());
    let has_world = parsed.entry_pre().has_world_token;
    let resp_lean_src = format!(
        "import X86_64StoreWorldSem\n\
         import X86_64ContractSwapSem\n\
         open NobleMemSem X86_64MemSem X86_64CallLinkSem X86_64StoreWorldSem X86_64ContractSwapSem\n\n\
         def {OPTB_BINDING_DEF_SPEC_ID} : String := \"{spec_hex}\"\n\
         def {OPTB_BINDING_DEF_CONTRACT_ID} : String := \"{contract_hex}\"\n\
         def {OPTB_BINDING_DEF_ABI_ID} : String := \"{abi_hex}\"\n\
         def {OPTB_BINDING_DEF_CANDIDATE_SSA} : String := \"{ssa_hex}\"\n\
         def {OPTB_BINDING_DEF_ARTIFACT} : String := \"{art_hex}\"\n\n\
         namespace OptBRespAvx2\n\n\
         set_option maxRecDepth 4096\n\n\
         def prog : StoreWorldProg := {{\n\
         \x20\x20numSlots := {num_slots}, frameBytes := {frame_bytes},\n\
         \x20\x20body := .call 4 0 \"{k1_hash}\" [0, 1, 2],\n\
         \x20\x20retSlot := {ret_slot}, requiresWorld := {has_world}\n\
         }}\n\n\
         def entryPre : StoreWorldEntryPre := {{\n\
         \x20\x20readableConst := [], writableConst := [(1, 8)],\n\
         \x20\x20readableSlices := [(0, 2, 1024)],\n\
         \x20\x20writableTables := [], argBounds := [],\n\
         \x20\x20hasWorldToken := {has_world}\n\
         }}\n\n\
         def k1Avx2Callee.bytes : List UInt8 := {callee_list}\n\n\
         theorem k1Avx2Callee.sound :\n\
         \x20\x20CalleeSound execK1Avx2Callee k1Avx2Callee.bytes (byteClassScannerContract \"{k1_hash}\") :=\n\
         \x20\x20k1_avx2_callee_sound \"{k1_hash}\"\n\n\
         def k1Avx2Callee : LinkedCallee :=\n\
         \x20\x20LinkedCallee.mk {target_off} (byteClassScannerContract \"{k1_hash}\")\n\
         \x20\x20\x20\x20k1Avx2Callee.bytes execK1Avx2Callee execK1Avx2PeakStack k1Avx2Callee.sound\n\n\
         def callerChunks : List (List UInt8) := {caller_chunks}\n\
         def linkedChunks : List (List UInt8) := {linked_chunks}\n\n\
         theorem nonvacuous :\n\
         \x20\x20∃ (init : MemAbiInitState) (writable : List MemRange),\n\
         \x20\x20\x20\x20init.rsp0.toNat % 16 = 8 ∧\n\
         \x20\x20\x20\x20StackMemDisjoint init.rsp0 {max_s} init.readable writable ∧\n\
         \x20\x20\x20\x20SWEntryPreSat entryPre init writable :=\n\
         \x20\x20checkSWEntryPreSat_sound_full entryPre {max_s} (by decide) rfl\n\n\
         theorem resp_ctrl_sound :\n\
         \x20\x20validateStoreWorldLinked prog [k1Avx2Callee] callerChunks linkedChunks = true ∧\n\
         \x20\x20CalleeFramePreserving (byteClassScannerContract \"{k1_hash}\") ∧\n\
         \x20\x20CalleeResourceSound execK1Avx2Callee execK1Avx2PeakStack k1Avx2Callee.bytes (byteClassScannerContract \"{k1_hash}\") :=\n\
         \x20\x20⟨rfl, byteClassScanner_frame_preserving \"{k1_hash}\", k1_avx2_resource_sound \"{k1_hash}\"⟩\n\n\
         end OptBRespAvx2\n",
        spec_hex = encode_hex(&caller_spec_id),
        contract_hex = encode_hex(&caller_contract_id),
        abi_hex = encode_hex(&caller_abi_id),
        ssa_hex = parsed.ssa_blake3(),
        art_hex = encode_hex(&graph.linked_image_blake3()),
        num_slots = parsed.num_slots(),
        frame_bytes = parsed.frame_bytes(),
        ret_slot = parsed.ret_slot(),
        max_s = MAX_STACK + 8,
        callee_list = format_lean_u8_list(&k1_bytes),
        caller_chunks = format_lean_chunks_64(&caller_bytes),
        linked_chunks = format_lean_chunks_64(&linked_img),
    );
    let resp_roots = [
        "OptBRespAvx2.resp_ctrl_sound",
        "OptBRespAvx2.linkedChunks",
        "OptBRespAvx2.callerChunks",
        "OptBRespAvx2.prog",
        "OptBRespAvx2.entryPre",
        "OptBRespAvx2.k1Avx2Callee",
        "OptBRespAvx2.k1Avx2Callee.bytes",
        "OptBRespAvx2.k1Avx2Callee.sound",
        "OptBRespAvx2.nonvacuous",
        "X86_64StoreWorldSem.StoreWorldProg",
        "X86_64StoreWorldSem.StoreWorldStmt",
        "X86_64StoreWorldSem.StoreWorldEntryPre",
        "X86_64StoreWorldSem.SWEntryPreSat",
        "X86_64StoreWorldSem.evalStoreWorldProg",
        "X86_64StoreWorldSem.swStepBound",
        "X86_64CallLinkSem.CallLinkState",
        "X86_64CallLinkSem.LinkedCallee",
        "X86_64CallLinkSem.initCallLinkState",
        "X86_64CallLinkSem.CallerSavedHavoc",
        "X86_64CallLinkSem.StackMemDisjoint",
        "X86_64MemSem.MemAbiInitState",
        "NobleMemSem.memFramePreserved",
        "NobleMemSem.MemRange",
        "NobleMemSem.Mem",
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ];
    let sandbox_policy = OptionBSandboxPolicy::default_hardened(&noble_os_port::StdHostIoPort::new())
        .expect("default hardened sandbox policy")
        .with_quotas(180, 8 * 1024 * 1024 * 1024, 180_000, 128 * 1024 * 1024)
        .expect("quotas");
    let resp_export = elaborate_and_export_in_sandbox(&noble_os_port::StdHostIoPort::new(), 
        &sandbox_policy,
        &toolchain,
        "OptBStep5RespAvx2Live",
        &resp_lean_src,
        &resp_roots,
        Some(cswap_dir.to_str().unwrap()),
    )
    .expect("RespCtrlScanAvx2 linked proof MUST elaborate inside sandbox");
    let _ = std::fs::remove_dir_all(&cswap_dir);
    let resp_expected_stmt = OptionBExprAst::app_chain(
        OptionBExprAst::Const("And".to_string()),
        vec![
            OptionBExprAst::app_chain(
                OptionBExprAst::Const("Eq".to_string()),
                vec![
                    OptionBExprAst::Const("Bool".to_string()),
                    OptionBExprAst::app_chain(
                        OptionBExprAst::Const("X86_64StoreWorldSem.validateStoreWorldLinked".to_string()),
                        vec![
                            OptionBExprAst::Const("OptBRespAvx2.prog".to_string()),
                            OptionBExprAst::app_chain(
                                OptionBExprAst::Const("List.cons".to_string()),
                                vec![
                                    OptionBExprAst::Const("X86_64CallLinkSem.LinkedCallee".to_string()),
                                    OptionBExprAst::Const("OptBRespAvx2.k1Avx2Callee".to_string()),
                                    OptionBExprAst::app(
                                        OptionBExprAst::Const("List.nil".to_string()),
                                        OptionBExprAst::Const("X86_64CallLinkSem.LinkedCallee".to_string()),
                                    ),
                                ],
                            ),
                            OptionBExprAst::Const("OptBRespAvx2.callerChunks".to_string()),
                            OptionBExprAst::Const("OptBRespAvx2.linkedChunks".to_string()),
                        ],
                    ),
                    OptionBExprAst::Const("Bool.true".to_string()),
                ],
            ),
            OptionBExprAst::app_chain(
                OptionBExprAst::Const("And".to_string()),
                vec![
                    OptionBExprAst::app(
                        OptionBExprAst::Const("X86_64CallLinkSem.CalleeFramePreserving".to_string()),
                        OptionBExprAst::app(
                            OptionBExprAst::Const("X86_64ContractSwapSem.byteClassScannerContract".to_string()),
                            OptionBExprAst::StrVal(k1_hash.clone()),
                        ),
                    ),
                    OptionBExprAst::app_chain(
                        OptionBExprAst::Const("X86_64CallLinkSem.CalleeResourceSound".to_string()),
                        vec![
                            OptionBExprAst::Const("X86_64ContractSwapSem.execK1Avx2Callee".to_string()),
                            OptionBExprAst::Const("X86_64ContractSwapSem.execK1Avx2PeakStack".to_string()),
                            OptionBExprAst::Const("OptBRespAvx2.k1Avx2Callee.bytes".to_string()),
                            OptionBExprAst::app(
                                OptionBExprAst::Const("X86_64ContractSwapSem.byteClassScannerContract".to_string()),
                                OptionBExprAst::StrVal(k1_hash),
                            ),
                        ],
                    ),
                ],
            ),
        ],
    );
    let verified = verify_option_b_export(&noble_os_port::StdHostIoPort::new(), 
        resp_export.raw_ndjson(),
        built.binding(),
        &resp_expected_stmt,
        &pinned_base,
    )
    .expect("RespCtrlScanAvx2 linked export MUST pass verify_option_b_export with pinned X86_64ContractSwapSem digests");
    assert_eq!(verified.axioms(), &["propext", "Classical.choice", "Quot.sound"]);

    // Negative control: MemEqU8 has no pinned Lean CalleeContract -> MUST fail closed with
    // E_OPTB_UNSUPPORTED_CALLEE_KIND (never silent None!).
    let mem_eq_bytes = vec![0x31u8, 0xc0, 0xc3];
    let mem_eq_ssa = *blake3::hash(b"scalar:mem_eq_u8:ssa").as_bytes();
    let mem_eq_spec_id = *blake3::hash(b"scalar:mem_eq_u8:spec").as_bytes();
    let mem_eq_contract_id = *blake3::hash(b"scalar:mem_eq_u8:contract").as_bytes();
    let mem_eq_import_id = *blake3::hash(b"scalar:mem_eq_u8:import").as_bytes();
    let mem_eq_abi_id = *blake3::hash(b"scalar:mem_eq_u8:abi").as_bytes();
    let mem_eq_bound = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        len_n_domain(1024),
        BoundExpr::Linear { coeff: 8, var: "n".to_string(), offset: 16 },
        model.clone(),
        AccountingRule::InclusiveNativeInsnCount,
        "ScalarMemEq.bound",
    )
    .expect("mem_eq bound");
    let mem_eq_witness = mint_callee_witness(CalleeWitnessSpec {
        policy: &adm_policy,
        name: "mem_eq_u8",
        model: model.clone(),
        bytes: &mem_eq_bytes,
        ssa_b3: mem_eq_ssa,
        spec_id: mem_eq_spec_id,
        bound: mem_eq_bound,
        stack_bytes: 0,
        leakage: None,
        profile: ReleaseProfile::CallableCallee,
    });
    let mem_eq_off = 64u64;
    let mem_eq_resolved = ResolvedLinkedCallee::from_callee_witness(
        &mem_eq_witness,
        LinkedCalleeBindingSpec {
            kind: BuiltinCalleeKind::MemEqU8,
            arity: 3,
            lean_contract_ident: BuiltinCalleeKind::MemEqU8.lean_contract_ident().to_string(),
            lean_linked_callee_ident: "OptBMemEq.memEqCallee".to_string(),
            entry_precondition: EntryPreconditionBinding {
                lean_def_name: "OptBMemEq.entryPre".to_string(),
                nonvacuous_theorem: thm("meq_nv", 0xB1),
                pre_digest_blake3: [0xB1u8; 32],
            },
            target_offset: mem_eq_off,
            placed_bytes: mem_eq_bytes.clone(),
            placed_bytes_blake3: *blake3::hash(&mem_eq_bytes).as_bytes(),
            contract_id: mem_eq_contract_id,
            sw_import_id: mem_eq_import_id,
            ssa_blake3: mem_eq_ssa,
            memory_effect: LinkedMemoryEffect::ReadOnly,
            abi_id: mem_eq_abi_id,
            exec_fn: ExecFnBinding {
                fn_name: "X86_64MemEqSem.execMemEqCallee".to_string(),
                soundness_theorem: thm("meq_exec", 0xB2),
            },
            peak_stack_fn: PeakStackFnBinding::Concrete {
                fn_name: "X86_64MemEqSem.execMemEqPeakStack".to_string(),
                soundness_theorem: thm("meq_peak", 0xB3),
                static_peak_stack_bytes: 0,
            },
            required_isa_mask: ISA_MASK_BASELINE_X86_64,
            leakage_contract: None,
            nested_layout: None,
        },
    )
    .expect("resolve MemEqU8 callee");
    let meq_caller_code = build_caller_code_with_call(20, mem_eq_off, 48);
    let meq_linked_img = assemble_linked_image(&meq_caller_code, mem_eq_off as usize, &mem_eq_bytes);
    let mut meq_cat = BTreeMap::new();
    meq_cat.insert(mem_eq_import_id, mem_eq_resolved);
    let parsed_beq = parse_store_world_ssa_with_resolver(
        BYTES_EQ_CALLER_NSSA,
        &BuiltinCalleeResolver::with_builtin_proved_kernels(),
    )
    .expect("parse caller .nssa");
    let meq_graph = ConsumerLinkedGraph::derive_and_bind(
        &CallerLinkedSpec {
            caller_name: "token_eq_caller".to_string(),
            caller_ssa_blake3: decode_hex_32(parsed_beq.ssa_blake3()),
            caller_contract_id: *blake3::hash(b"meq:caller:contract").as_bytes(),
            caller_abi_id: *blake3::hash(b"meq:caller:abi").as_bytes(),
            caller_spec_id: Some(*blake3::hash(b"meq:caller:spec").as_bytes()),
            execution_model: model,
            checker_digest,
            caller_frame_bytes: 56,
            max_stack_bytes: 64,
            caller_non_call_insns: BoundExpr::Const(16),
            input_domain: len_n_domain(1024),
            bound_theorem_ref: "OptBMemEq.bound".to_string(),
            caller_isa_mask: ISA_MASK_BASELINE_X86_64,
            target_isa_mask: ISA_PROFILE_BASELINE_X86_64,
            caller_code_len: meq_caller_code.len(),
            linked_image_bytes: meq_linked_img.clone(),
            call_sites: vec![DeclaredCallSite {
                call_insn_offset: 20,
                callee_import_id: mem_eq_import_id,
                expected_contract_id: mem_eq_contract_id,
                expected_abi_id: mem_eq_abi_id,
                expected_target_offset: mem_eq_off,
                caller_arg_labels: None,
                invocation_count: BoundExpr::Const(1),
            }],
            leakage_context: None,
            statement_authority: adm_policy.mint_verified_authority([0xB4u8; 32]).expect("auth"),
        },
        &meq_cat,
    )
    .expect("derive MemEqU8 graph");
    let meq_err = build_consumer_linked_store_world_obligation(
        &ConsumerStoreWorldSpec {
            parsed_ssa: &parsed_beq,
            spec_id: *blake3::hash(b"meq:caller:spec").as_bytes(),
            contract_id: *blake3::hash(b"meq:caller:contract").as_bytes(),
            abi_id: *blake3::hash(b"meq:caller:abi").as_bytes(),
            artifact_blake3: meq_graph.linked_image_blake3(),
            artifact_len: meq_linked_img.len(),
            artifact_layout: ArtifactByteListLayout::FlatListUInt8,
            theorem_name: "OptBMemEq.sound",
            artifact_def_name: "OptBMemEq.linkedBytes",
            prog_def_name: "OptBMemEq.prog",
            entry_pre_def_name: "OptBMemEq.entryPre",
            max_stack_bytes: 64,
            prog_binding_mode: OptionBProgBindingMode::DirectExactDef,
            nonvacuous_theorem_name: "OptBMemEq.nonvacuous",
            behavioral_spec: None,
        },
        "OptBMemEq.callerBytes",
        &meq_graph,
    )
    .expect_err("MemEqU8 MUST fail closed with E_OPTB_UNSUPPORTED_CALLEE_KIND");
    assert_eq!(meq_err.code, E_OPTB_UNSUPPORTED_CALLEE_KIND);
}
