#![forbid(unsafe_code)]
//! Full 78-kernel corpus coverage test for `native_refine_bridge`:
//! measures exact leaf/linked regalloc, superopt, `locations/v2`, bidirectional LAP decode,
//! `NobleNativeRefineExt` eligibility, blocking-op breakdown, `rewrite_opt` byte/instruction
//! savings, consumer `ValidatedImageBinding::check` readiness, and AArch64 lowering coverage.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use noble_lower::aarch64_lower::{lower_nssa_to_aarch64, lower_nssa_to_aarch64_optimized};
use noble_lower::native_refine_bridge::{
    analyze_program_for_native_refine_ext, build_untrusted_location_hints,
    COMPILER_TRUST_ROLE_UNTRUSTED, NATIVE_REFINE_BRIDGE_SCHEMA,
};
use noble_lower::store_world_regalloc::{
    compile_store_world_regalloc_ssa_with_store, compile_store_world_ssa_regalloc,
    validate_regalloc_linked_alloc_map_invariants, RegallocEmitMode,
};
use noble_lower::store_world_superopt::compile_store_world_ssa_superopt;
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;
use noble_verify_core::pilot_binding::ValidatedImageBinding;

fn repo_root() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .parent()
        .and_then(Path::parent)
        .expect("crates/noble-lower -> repo root")
        .to_path_buf()
}

fn collect_nssa_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("read_dir {}: {e}", dir.display()))
        .map(|res| res.expect("dir entry").path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect_nssa_files(&path, out);
        } else if path.extension().and_then(|s| s.to_str()) == Some("nssa") {
            out.push(path);
        }
    }
}

#[derive(Default)]
struct RouteStats {
    compiled: usize,
    compile_failed: usize,
    compile_errors: BTreeMap<String, usize>,
    locations_v2_present: usize,
    locations_v2_valid: usize,
    locations_v2_invalid_kernels: Vec<(String, Vec<String>)>,
    alloc_map_checked: usize,
    alloc_map_invalid: usize,
    lap_decoded: usize,
    lap_roundtrip: usize,
    ext_eligible: usize,
    image_binding_ok: usize,
    blocking_op_counts: BTreeMap<String, usize>,
    blocking_kernels: Vec<(String, String)>,
    ext_op_kernel_counts: BTreeMap<String, usize>,
    rewrite_opt_ok: usize,
    rewrite_opt_bytes_before: usize,
    rewrite_opt_bytes_after: usize,
    rewrite_opt_bytes_saved: usize,
    rewrite_opt_insts_before: usize,
    rewrite_opt_insts_after: usize,
    rewrite_opt_insts_saved: usize,
    rewrite_opt_rules_applied: usize,
}

#[test]
fn full_corpus_locations_v2_native_refine_ext_and_aarch64_coverage() {
    let root = repo_root();
    let kernels_dir = root.join("kernels");
    let mut files = Vec::new();
    collect_nssa_files(&kernels_dir, &mut files);
    assert!(
        files.len() >= 154,
        "expected at least 154 .nssa kernels in kernels/, found {}",
        files.len()
    );

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut leaf_stats = RouteStats::default();
    let mut linked_stats = RouteStats::default();
    let mut superopt_stats = RouteStats::default();

    let mut a64_compiled = 0usize;
    let mut a64_lap_ok = 0usize;
    let mut a64_abi_ok = 0usize;
    let mut a64_pure_sem = 0usize;
    let mut a64_rw_bytes_before = 0usize;
    let mut a64_rw_bytes_after = 0usize;
    let mut a64_rw_bytes_saved = 0usize;
    let mut a64_rw_insts_before = 0usize;
    let mut a64_rw_insts_after = 0usize;
    let mut a64_rw_insts_saved = 0usize;
    let mut a64_rw_rules_applied = 0usize;
    let mut a64_errors: BTreeMap<String, usize> = BTreeMap::new();

    let mut seen_unsafe_oob_control = false;

    for abs_path in &files {
        let rel = abs_path
            .strip_prefix(&root)
            .expect("strip repo root")
            .to_string_lossy()
            .replace('\\', "/");
        let src =
            fs::read_to_string(abs_path).unwrap_or_else(|e| panic!("failed reading {rel}: {e}"));
        let parsed = parse_store_world_ssa(&src, &reg);

        // 1. Leaf regalloc route
        match compile_store_world_ssa_regalloc(&src, None) {
            Ok(art) => {
                leaf_stats.compiled += 1;
                leaf_stats.locations_v2_present += 1;
                let prog = parsed.as_ref().expect("compiled leaf must parse");
                let rep =
                    analyze_program_for_native_refine_ext(prog, &art.locations, &art.text_bytes);
                assert_eq!(rep.schema, NATIVE_REFINE_BRIDGE_SCHEMA);
                assert_eq!(rep.compiler_trust_role, COMPILER_TRUST_ROLE_UNTRUSTED);
                assert!(!rep.execution_admitted);

                if rep.locations_v2_check.all_passed {
                    leaf_stats.locations_v2_valid += 1;
                } else {
                    leaf_stats
                        .locations_v2_invalid_kernels
                        .push((rel.clone(), rep.locations_v2_check.issues.clone()));
                }
                if rep.lap_decode_ok {
                    leaf_stats.lap_decoded += 1;
                }
                if rep.lap_roundtrip_ok {
                    leaf_stats.lap_roundtrip += 1;
                }
                for op in &rep.ext_ops_used {
                    *leaf_stats
                        .ext_op_kernel_counts
                        .entry((*op).to_string())
                        .or_insert(0) += 1;
                }
                if rep.ext_eligible {
                    leaf_stats.ext_eligible += 1;
                } else if let Some(ref first) = rep.first_blocking_op {
                    *leaf_stats
                        .blocking_op_counts
                        .entry(first.opcode_tag.to_string())
                        .or_insert(0) += 1;
                    leaf_stats
                        .blocking_kernels
                        .push((rel.clone(), first.opcode_tag.to_string()));
                }
                if let Ok(hints) = build_untrusted_location_hints(&art.locations, &art.text_bytes) {
                    if ValidatedImageBinding::check(
                        &art.text_bytes,
                        hints.claimed_text_bytes,
                        &hints.fragments,
                        hints.epilogue_offset,
                    )
                    .is_ok()
                    {
                        leaf_stats.image_binding_ok += 1;
                    }
                }
                if rep.rewrite_opt.ok {
                    leaf_stats.rewrite_opt_ok += 1;
                    leaf_stats.rewrite_opt_bytes_before += rep.rewrite_opt.byte_len_before;
                    leaf_stats.rewrite_opt_bytes_after += rep.rewrite_opt.byte_len_after;
                    leaf_stats.rewrite_opt_bytes_saved += rep.rewrite_opt_byte_savings;
                    leaf_stats.rewrite_opt_insts_before += rep.rewrite_opt.inst_count_before;
                    leaf_stats.rewrite_opt_insts_after += rep.rewrite_opt.inst_count_after;
                    leaf_stats.rewrite_opt_insts_saved += rep.rewrite_opt_inst_savings;
                    leaf_stats.rewrite_opt_rules_applied += rep.rewrite_opt.rules_applied;
                }
            }
            Err(err) => {
                leaf_stats.compile_failed += 1;
                *leaf_stats
                    .compile_errors
                    .entry(err.code.clone())
                    .or_insert(0) += 1;
                if rel == "kernels/nssa1/unsafe_oob_caller.nssa" {
                    assert_eq!(err.code, "E_REGALLOC_NON_LEAF");
                }
            }
        }

        // 2. Canonical linked regalloc route
        match compile_store_world_regalloc_ssa_with_store(
            &src,
            None,
            None,
            RegallocEmitMode::CanonicalLinkedPcc,
        ) {
            Ok(art) => {
                linked_stats.compiled += 1;
                let prog = parsed.as_ref().expect("compiled linked must parse");
                if let Some(ref linked_map) = art.linked_alloc_map {
                    linked_stats.alloc_map_checked += 1;
                    if validate_regalloc_linked_alloc_map_invariants(prog, linked_map).is_err() {
                        linked_stats.alloc_map_invalid += 1;
                    }
                }
                if let Some(ref locs) = art.locations {
                    linked_stats.locations_v2_present += 1;
                    let rep = analyze_program_for_native_refine_ext(prog, locs, &art.caller_bytes);
                    assert_eq!(rep.schema, NATIVE_REFINE_BRIDGE_SCHEMA);
                    assert_eq!(rep.compiler_trust_role, COMPILER_TRUST_ROLE_UNTRUSTED);
                    assert!(!rep.execution_admitted);

                    if rel == "kernels/nssa1/unsafe_oob_caller.nssa" {
                        seen_unsafe_oob_control = true;
                        assert!(
                            rep.safety_preflight_error
                                .as_deref()
                                .is_some_and(|e| e.starts_with("E_PCC_PROG_SAFETY_FAILED")),
                            "unsafe_oob_caller MUST be flagged with E_PCC_PROG_SAFETY_FAILED, got {:?}",
                            rep.safety_preflight_error
                        );
                        assert!(
                            !rep.ext_eligible,
                            "unsafe_oob_caller MUST NOT be marked ext_eligible"
                        );
                        assert!(
                            !rep.execution_admitted,
                            "unsafe_oob_caller MUST NEVER be marked execution_admitted"
                        );
                    }

                    if rep.locations_v2_check.all_passed {
                        linked_stats.locations_v2_valid += 1;
                    } else {
                        linked_stats
                            .locations_v2_invalid_kernels
                            .push((rel.clone(), rep.locations_v2_check.issues.clone()));
                    }
                    if rep.lap_decode_ok {
                        linked_stats.lap_decoded += 1;
                    }
                    if rep.lap_roundtrip_ok {
                        linked_stats.lap_roundtrip += 1;
                    }
                    for op in &rep.ext_ops_used {
                        *linked_stats
                            .ext_op_kernel_counts
                            .entry((*op).to_string())
                            .or_insert(0) += 1;
                    }
                    if rep.ext_eligible {
                        linked_stats.ext_eligible += 1;
                    } else if let Some(ref first) = rep.first_blocking_op {
                        *linked_stats
                            .blocking_op_counts
                            .entry(first.opcode_tag.to_string())
                            .or_insert(0) += 1;
                        linked_stats
                            .blocking_kernels
                            .push((rel.clone(), first.opcode_tag.to_string()));
                    } else if let Some(ref preflight) = rep.safety_preflight_error {
                        let code = preflight
                            .split(':')
                            .next()
                            .unwrap_or("E_SAFETY")
                            .to_string();
                        *linked_stats
                            .blocking_op_counts
                            .entry(code.clone())
                            .or_insert(0) += 1;
                        linked_stats.blocking_kernels.push((rel.clone(), code));
                    }
                    if let Ok(hints) = build_untrusted_location_hints(locs, &art.caller_bytes) {
                        if ValidatedImageBinding::check(
                            &art.caller_bytes,
                            hints.claimed_text_bytes,
                            &hints.fragments,
                            hints.epilogue_offset,
                        )
                        .is_ok()
                        {
                            linked_stats.image_binding_ok += 1;
                        }
                    }
                    if rep.rewrite_opt.ok {
                        linked_stats.rewrite_opt_ok += 1;
                        linked_stats.rewrite_opt_bytes_before += rep.rewrite_opt.byte_len_before;
                        linked_stats.rewrite_opt_bytes_after += rep.rewrite_opt.byte_len_after;
                        linked_stats.rewrite_opt_bytes_saved += rep.rewrite_opt_byte_savings;
                        linked_stats.rewrite_opt_insts_before += rep.rewrite_opt.inst_count_before;
                        linked_stats.rewrite_opt_insts_after += rep.rewrite_opt.inst_count_after;
                        linked_stats.rewrite_opt_insts_saved += rep.rewrite_opt_inst_savings;
                        linked_stats.rewrite_opt_rules_applied += rep.rewrite_opt.rules_applied;
                    }
                }
            }
            Err(err) => {
                linked_stats.compile_failed += 1;
                *linked_stats.compile_errors.entry(err.code).or_insert(0) += 1;
            }
        }

        // 3. Superopt leaf route (diagnostic coverage of rol/imulImm32/alu32/simd)
        match compile_store_world_ssa_superopt(&src, None) {
            Ok(sup) => {
                superopt_stats.compiled += 1;
                superopt_stats.locations_v2_present += 1;
                let prog = parsed.as_ref().expect("compiled superopt must parse");
                let rep =
                    analyze_program_for_native_refine_ext(prog, &sup.locations, &sup.text_bytes);
                if rep.locations_v2_check.all_passed {
                    superopt_stats.locations_v2_valid += 1;
                } else {
                    superopt_stats
                        .locations_v2_invalid_kernels
                        .push((rel.clone(), rep.locations_v2_check.issues.clone()));
                }
                if rep.lap_decode_ok {
                    superopt_stats.lap_decoded += 1;
                }
                if rep.lap_roundtrip_ok {
                    superopt_stats.lap_roundtrip += 1;
                }
                for op in &rep.ext_ops_used {
                    *superopt_stats
                        .ext_op_kernel_counts
                        .entry((*op).to_string())
                        .or_insert(0) += 1;
                }
                if rep.ext_eligible {
                    superopt_stats.ext_eligible += 1;
                } else if let Some(ref first) = rep.first_blocking_op {
                    *superopt_stats
                        .blocking_op_counts
                        .entry(first.opcode_tag.to_string())
                        .or_insert(0) += 1;
                    let mut all_tags: Vec<&'static str> =
                        rep.blocking_ops.iter().map(|b| b.opcode_tag).collect();
                    all_tags.sort_unstable();
                    all_tags.dedup();
                    superopt_stats
                        .blocking_kernels
                        .push((rel.clone(), all_tags.join(",")));
                }
            }
            Err(err) => {
                superopt_stats.compile_failed += 1;
                *superopt_stats.compile_errors.entry(err.code).or_insert(0) += 1;
            }
        }

        // 4. AArch64 lowering + proof-carrying rewrite_opt route
        if let Ok(ref prog) = parsed {
            match lower_nssa_to_aarch64(prog) {
                Ok(a64) => {
                    a64_compiled += 1;
                    if a64.lap_roundtrip_verified {
                        a64_lap_ok += 1;
                    }
                    if a64.aapcs64_callee_saved_audit_passed {
                        a64_abi_ok += 1;
                    }
                    if a64.pure_sem_subset_only {
                        a64_pure_sem += 1;
                    }
                    let (_opt_k, trace) = lower_nssa_to_aarch64_optimized(prog, None)
                        .unwrap_or_else(|e| panic!("a64 rewrite_opt failed on {rel}: {e}"));
                    a64_rw_bytes_before += trace.byte_len_before;
                    a64_rw_bytes_after += trace.byte_len_after;
                    a64_rw_bytes_saved += trace.bytes_saved();
                    a64_rw_insts_before += trace.inst_count_before;
                    a64_rw_insts_after += trace.inst_count_after;
                    a64_rw_insts_saved += trace.insts_saved();
                    a64_rw_rules_applied += trace.entries.len();
                }
                Err(err) => {
                    *a64_errors.entry(err.code().to_string()).or_insert(0) += 1;
                }
            }
        } else {
            *a64_errors
                .entry("E_PARSE_UNSUPPORTED".to_string())
                .or_insert(0) += 1;
        }
    }

    println!("=== Noble 78-Kernel Corpus Bridge Report ===");
    println!("total_kernels={}", files.len());
    println!(
        "[regalloc_leaf] compiled={}/{} compile_failed={} locations_v2_valid={}/{} lap_decoded={}/{} lap_roundtrip={}/{} ext_eligible={}/{} image_binding_ok={}/{}",
        leaf_stats.compiled,
        files.len(),
        leaf_stats.compile_failed,
        leaf_stats.locations_v2_valid,
        leaf_stats.locations_v2_present,
        leaf_stats.lap_decoded,
        leaf_stats.compiled,
        leaf_stats.lap_roundtrip,
        leaf_stats.compiled,
        leaf_stats.ext_eligible,
        leaf_stats.compiled,
        leaf_stats.image_binding_ok,
        leaf_stats.compiled,
    );
    println!(
        "[regalloc_leaf] ext_ops_used={:?} blocking_ops={:?} blocking_kernels={:?}",
        leaf_stats.ext_op_kernel_counts, leaf_stats.blocking_op_counts, leaf_stats.blocking_kernels
    );
    println!(
        "[regalloc_leaf] rewrite_opt ok={}/{} bytes={}->{} saved={} insts={}->{} saved={} rules={}",
        leaf_stats.rewrite_opt_ok,
        leaf_stats.compiled,
        leaf_stats.rewrite_opt_bytes_before,
        leaf_stats.rewrite_opt_bytes_after,
        leaf_stats.rewrite_opt_bytes_saved,
        leaf_stats.rewrite_opt_insts_before,
        leaf_stats.rewrite_opt_insts_after,
        leaf_stats.rewrite_opt_insts_saved,
        leaf_stats.rewrite_opt_rules_applied
    );
    println!(
        "[regalloc_linked] compiled={}/{} compile_failed={} alloc_map_invalid={}/{} locations_v2_valid={}/{} lap_decoded={}/{} lap_roundtrip={}/{} ext_eligible={}/{} image_binding_ok={}/{}",
        linked_stats.compiled,
        files.len(),
        linked_stats.compile_failed,
        linked_stats.alloc_map_invalid,
        linked_stats.alloc_map_checked,
        linked_stats.locations_v2_valid,
        linked_stats.locations_v2_present,
        linked_stats.lap_decoded,
        linked_stats.compiled,
        linked_stats.lap_roundtrip,
        linked_stats.compiled,
        linked_stats.ext_eligible,
        linked_stats.compiled,
        linked_stats.image_binding_ok,
        linked_stats.compiled,
    );
    println!(
        "[regalloc_linked] ext_ops_used={:?} blocking_ops={:?} blocking_kernels={:?}",
        linked_stats.ext_op_kernel_counts,
        linked_stats.blocking_op_counts,
        linked_stats.blocking_kernels
    );
    println!(
        "[regalloc_linked] rewrite_opt ok={}/{} bytes={}->{} saved={} insts={}->{} saved={} rules={}",
        linked_stats.rewrite_opt_ok,
        linked_stats.compiled,
        linked_stats.rewrite_opt_bytes_before,
        linked_stats.rewrite_opt_bytes_after,
        linked_stats.rewrite_opt_bytes_saved,
        linked_stats.rewrite_opt_insts_before,
        linked_stats.rewrite_opt_insts_after,
        linked_stats.rewrite_opt_insts_saved,
        linked_stats.rewrite_opt_rules_applied
    );
    println!(
        "[superopt_leaf] compiled={}/{} locations_v2_valid={}/{} lap_decoded={}/{} ext_eligible={}/{} ext_ops_used={:?} blocking_ops={:?} blocking_kernels={:?}",
        superopt_stats.compiled,
        files.len(),
        superopt_stats.locations_v2_valid,
        superopt_stats.locations_v2_present,
        superopt_stats.lap_decoded,
        superopt_stats.compiled,
        superopt_stats.ext_eligible,
        superopt_stats.compiled,
        superopt_stats.ext_op_kernel_counts,
        superopt_stats.blocking_op_counts,
        superopt_stats.blocking_kernels,
    );
    println!(
        "[aarch64] compiled={}/{} lap_roundtrip={} aapcs64_abi_ok={} pure_sem_subset={} rewrite_opt_bytes={}->{} saved={} rewrite_opt_insts={}->{} saved={} rules={} errors={:?}",
        a64_compiled,
        files.len(),
        a64_lap_ok,
        a64_abi_ok,
        a64_pure_sem,
        a64_rw_bytes_before,
        a64_rw_bytes_after,
        a64_rw_bytes_saved,
        a64_rw_insts_before,
        a64_rw_insts_after,
        a64_rw_insts_saved,
        a64_rw_rules_applied,
        a64_errors
    );

    // Hard structural invariants across the corpus:
    assert!(
        seen_unsafe_oob_control,
        "negative control kernels/nssa1/unsafe_oob_caller.nssa must be audited"
    );
    assert_eq!(
        linked_stats.alloc_map_invalid, 0,
        "linked regalloc must have 0 E_PCC_REGALLOC_ALLOC_MAP_INVALID failures"
    );
    assert_eq!(
        leaf_stats.lap_decoded, leaf_stats.compiled,
        "100% of compiled leaf regalloc kernels must decode cleanly via bidirectional LAP"
    );
    assert_eq!(
        leaf_stats.lap_roundtrip, leaf_stats.compiled,
        "100% of compiled leaf regalloc kernels must roundtrip bit-identically via LAP"
    );
    assert_eq!(
        linked_stats.lap_decoded, linked_stats.compiled,
        "100% of compiled linked regalloc kernels must decode cleanly via bidirectional LAP"
    );
    assert_eq!(
        linked_stats.lap_roundtrip, linked_stats.compiled,
        "100% of compiled linked regalloc kernels must roundtrip bit-identically via LAP"
    );
    assert!(
        leaf_stats.locations_v2_invalid_kernels.is_empty(),
        "leaf regalloc locations/v2 structural issues: {:?}",
        leaf_stats.locations_v2_invalid_kernels
    );
    assert!(
        linked_stats.locations_v2_invalid_kernels.is_empty(),
        "linked regalloc locations/v2 structural issues: {:?}",
        linked_stats.locations_v2_invalid_kernels
    );
    // Monotonic corpus coverage invariants across the grown 154+ kernel corpus:
    //   - regalloc_leaf:   >= 124 compiled, 100.0% NobleNativeRefineExt-eligible (0 blocking ops)
    //   - regalloc_linked: >= 131 compiled, 100.0% of safe compiled kernels NobleNativeRefineExt-eligible
    //     (only `unsafe_oob_caller` rejected fail-closed with `E_PCC_PROG_SAFETY_FAILED`)
    //   - superopt_leaf:   == compiled leaf regalloc kernels, >= 122 NobleNativeRefineExt-eligible
    //     (only known un-extended `alu32_ri8`/`alu32_ri32` ops may block)
    assert!(
        leaf_stats.compiled >= 124,
        "expected >= 124 compiled leaf regalloc kernels, got {}",
        leaf_stats.compiled
    );
    assert_eq!(
        leaf_stats.locations_v2_valid, leaf_stats.compiled,
        "100.0% of compiled leaf regalloc kernels must pass locations/v2 validation"
    );
    assert_eq!(
        leaf_stats.ext_eligible, leaf_stats.compiled,
        "100.0% ({}/{}) of compiled leaf regalloc kernels must be NobleNativeRefineExt-eligible; blocking={:?}",
        leaf_stats.ext_eligible,
        leaf_stats.compiled,
        leaf_stats.blocking_kernels
    );
    assert!(
        leaf_stats.blocking_op_counts.is_empty(),
        "leaf regalloc must have zero blocking ops, got {:?}",
        leaf_stats.blocking_op_counts
    );
    assert!(
        linked_stats.compiled >= 131,
        "expected >= 131 compiled linked regalloc kernels (safe + 1 unsafe_oob_caller control), got {}",
        linked_stats.compiled
    );
    assert_eq!(
        linked_stats.locations_v2_valid, linked_stats.compiled,
        "100.0% of compiled linked regalloc kernels must pass locations/v2 validation"
    );
    assert_eq!(
        linked_stats.ext_eligible,
        linked_stats.compiled - 1,
        "100.0% ({}/{}) of safe compiled linked regalloc kernels must be NobleNativeRefineExt-eligible; blocking={:?}",
        linked_stats.ext_eligible,
        linked_stats.compiled - 1,
        linked_stats.blocking_kernels
    );
    assert_eq!(
        linked_stats.blocking_kernels,
        vec![(
            "kernels/nssa1/unsafe_oob_caller.nssa".to_string(),
            "E_PCC_PROG_SAFETY_FAILED".to_string()
        )],
        "only unsafe_oob_caller negative control may be rejected in linked regalloc"
    );
    assert_eq!(
        superopt_stats.compiled, leaf_stats.compiled,
        "superopt leaf must compile all {} leaf regalloc kernels, got {}",
        leaf_stats.compiled, superopt_stats.compiled
    );
    assert_eq!(
        superopt_stats.locations_v2_valid, superopt_stats.compiled,
        "100.0% of compiled superopt leaf kernels must pass locations/v2 validation"
    );
    assert_eq!(
        superopt_stats.lap_decoded, superopt_stats.compiled,
        "100.0% of compiled superopt leaf kernels must decode cleanly via bidirectional LAP"
    );
    assert!(
        superopt_stats.ext_eligible >= 122 && superopt_stats.ext_eligible <= superopt_stats.compiled,
        "expected >= 122 superopt leaf kernels NobleNativeRefineExt-eligible, got {}/{}; blocking={:?}",
        superopt_stats.ext_eligible,
        superopt_stats.compiled,
        superopt_stats.blocking_kernels
    );
    assert!(
        superopt_stats
            .blocking_op_counts
            .keys()
            .all(|k| matches!(k.as_str(), "alu32_ri8" | "alu32_ri32")),
        "superopt_leaf encountered unexpected blocking ops: {:?}",
        superopt_stats.blocking_op_counts
    );
    assert!(
        superopt_stats.blocking_kernels.len() <= 2,
        "superopt_leaf blocking kernel count regressed: {:?}",
        superopt_stats.blocking_kernels
    );
    assert!(
        superopt_stats
            .ext_op_kernel_counts
            .get("vmovdqu_load")
            .copied()
            .unwrap_or(0)
            >= 2,
        "expected >= 2 AVX2 kernels to classify vmovdqu_load as ExtOp, got {:?}",
        superopt_stats.ext_op_kernel_counts.get("vmovdqu_load")
    );
    assert!(
        superopt_stats
            .ext_op_kernel_counts
            .get("vmovdqu_store")
            .copied()
            .unwrap_or(0)
            >= 2,
        "expected >= 2 AVX2 kernels to classify vmovdqu_store as ExtOp, got {:?}",
        superopt_stats.ext_op_kernel_counts.get("vmovdqu_store")
    );
    assert!(
        superopt_stats
            .ext_op_kernel_counts
            .get("vpaddd")
            .copied()
            .unwrap_or(0)
            >= 2,
        "expected >= 2 AVX2 kernels to classify vpaddd as ExtOp, got {:?}",
        superopt_stats.ext_op_kernel_counts.get("vpaddd")
    );
    assert!(
        superopt_stats
            .ext_op_kernel_counts
            .get("vzeroupper")
            .copied()
            .unwrap_or(0)
            >= 2,
        "expected >= 2 AVX2 kernels to classify vzeroupper as ExtOp, got {:?}",
        superopt_stats.ext_op_kernel_counts.get("vzeroupper")
    );

    let leaf_bswap16_kernels = leaf_stats
        .ext_op_kernel_counts
        .get("bswap16")
        .copied()
        .unwrap_or(0);
    assert_eq!(
        leaf_stats.image_binding_ok + leaf_bswap16_kernels,
        leaf_stats.compiled,
        "100% of non-bswap16 leaf kernels must pass base consumer ValidatedImageBinding::check"
    );
    assert!(
        linked_stats.image_binding_ok >= leaf_stats.image_binding_ok,
        "linked kernels without call_sw/bswap16 must pass base ValidatedImageBinding::check"
    );
    assert_eq!(
        a64_lap_ok, a64_compiled,
        "100% of compiled AArch64 kernels must pass bidirectional LAP roundtrip"
    );
    assert_eq!(
        a64_abi_ok, a64_compiled,
        "100% of compiled AArch64 kernels must pass AAPCS64 callee-saved audit"
    );
}
