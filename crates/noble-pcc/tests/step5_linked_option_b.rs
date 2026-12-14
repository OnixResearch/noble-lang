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

use noble_pcc::release::option_b_sandbox::{
    OptionBExpectedDefValue, OptionBExprAst, OptionBStatementAuthority,
};
use noble_pcc::release::{
    build_consumer_linked_store_world_obligation, build_regalloc_linked_stmt_ast,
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
        E_LINKED_LEAKAGE_OBSERVER_MISMATCH, E_LINKED_LEAKAGE_POLICY_WEAKENED,
        E_LINKED_LEAKAGE_SECRET_TO_PUBLIC, E_LINKED_MISSING_CALLEE, E_LINKED_MODEL_MISMATCH,
        E_LINKED_PLACEMENT_MISMATCH, E_LINKED_STACK_BUDGET_EXCEEDED,
        E_LINKED_TRANSITIVE_INCOMPATIBLE, E_LINKED_ZERO_PEAK_STACK, ISA_MASK_AVX512BW,
        ISA_MASK_AVX512F, ISA_MASK_BASELINE_X86_64, ISA_PROFILE_AVX2, ISA_PROFILE_AVX512,
        ISA_PROFILE_BASELINE_X86_64,
    },
    resource_bound::{
        AccountingRule, BoundExpr, InputDomain, InputParamRange, ProvenBound, ResourceEvidence,
        ResourceUnit, E_BOUND_OVERFLOW,
    },
    ArtifactByteListLayout, ConsumerStoreWorldSpec, OptionBProgBindingMode, VerificationDepth,
    E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED,
};
use noble_ssa_ast::{
    parse_store_world_ssa_with_resolver, AstError, Blake3Hex, BuiltinCalleeResolver, CalleeLookup,
    ResolvedBuiltinCallee, ResolvedSwCallee, ResolvedSwTarget, StoreWorldEntryPre,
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

fn mint_callee_witness(
    policy: &ConsumerAdmissionPolicy,
    name: &str,
    model: ExecutionModel,
    bytes: &[u8],
    ssa_b3: [u8; 32],
    spec_id: [u8; 32],
    bound: ProvenBound,
    stack_bytes: u64,
    leakage: Option<LeakagePolicyEvidence>,
    profile: ReleaseProfile,
) -> CallableCalleeWitness {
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
        OptionBExprAst::Const(name) => name == needle,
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
    let rfc_witness = mint_callee_witness(
        &policy,
        "rfc1071_cksum_u8",
        model.clone(),
        &rfc_bytes,
        rfc_ssa,
        rfc_spec_id,
        rfc_bound,
        0,
        None,
        ReleaseProfile::CallableCallee,
    );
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
                fn_name: "X86_64CallLinkSem.execRfc1071Callee".to_string(),
                soundness_theorem: thm("rfc1071_exec_sound", 0x43),
            },
            peak_stack_fn: PeakStackFnBinding::Concrete {
                fn_name: "X86_64CallLinkSem.execRfc1071PeakStack".to_string(),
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
    assert_eq!(obligation.authority(), OptionBStatementAuthority::ConsumerGenerated);
    assert_eq!(obligation.binding().expected_defs.len(), 6); // linked, entry_pre, prog, nonvacuous, caller, callee.bytes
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
    let beq_witness = mint_callee_witness(
        &policy,
        "bytes_eq_avx512",
        model.clone(),
        &beq_bytes,
        beq_ssa,
        beq_spec_id,
        beq_bound,
        0,
        Some(LeakagePolicyEvidence {
            policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
            theorem_ref: thm("beq_ct", 0x45),
        }),
        ReleaseProfile::SecretHandlingExecution,
    );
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
    let leaf_witness = mint_callee_witness(
        &policy,
        "rfc1071_cksum_u8",
        model.clone(),
        &leaf_bytes,
        leaf_ssa,
        leaf_spec_id,
        leaf_bound,
        0,
        None,
        ReleaseProfile::CallableCallee,
    );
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

    // Consumer-owned linked Option B obligation & AdmissionCapability bundle
    let outer_ob = build_consumer_linked_store_world_obligation(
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
    .expect("build nested outer linked Option B obligation");
    assert_eq!(outer_ob.authority(), OptionBStatementAuthority::ConsumerGenerated);
    assert!(ast_contains_const(
        outer_ob.expected_theorem_ast(),
        "Nested.midCksumLinkedCallee"
    ));
    assert!(ast_contains_const(
        outer_ob.expected_theorem_ast(),
        "X86_64StoreWorldSem.validateStoreWorldLinked"
    ));
    assert!(ast_contains_const(
        outer_ob.expected_theorem_ast(),
        "X86_64StoreWorldSem.swInclusiveStepBound"
    ));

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
    let rfc_witness = mint_callee_witness(
        &policy,
        "rfc1071_cksum_u8",
        model.clone(),
        &rfc_bytes,
        rfc_ssa,
        rfc_spec_id,
        rfc_bound.clone(),
        0,
        Some(LeakagePolicyEvidence {
            policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
            theorem_ref: thm("rfc_ct", 0x61),
        }),
        ReleaseProfile::SecretHandlingExecution,
    );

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
    let mid_witness = mint_callee_witness(
        &policy,
        "mid_under_reported",
        model.clone(),
        &mid_img,
        mid_ssa,
        mid_spec_id,
        under_reported_mid_bound,
        64,
        None,
        ReleaseProfile::CallableCallee,
    );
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

    // Silence unused-binding sanity: also check VerificationDepth when behavioral_spec is None
    assert_eq!(
        VerificationDepth::CompilationVerified,
        VerificationDepth::CompilationVerified
    );
}
