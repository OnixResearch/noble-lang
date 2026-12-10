#![forbid(unsafe_code)]

use noble_pcc_legacy::pcc_leaf::LeafKernel;
use noble_pcc_legacy::release::custody::{ApprovedSourceClosure, SourceSnapshot};
use std::fs;
use std::path::Path;

fn proofs_dir() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../verification/gpu-lower/proofs")
}

/// Strip `-- ...` line comments and nested `/- ... -/` block comments from Lean source.
fn strip_lean_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut block_depth = 0usize;
    while i < bytes.len() {
        if block_depth == 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth += 1;
            i += 2;
            continue;
        }
        if block_depth > 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
            block_depth -= 1;
            i += 2;
            continue;
        }
        if block_depth == 0 {
            out.push(bytes[i] as char);
        }
        i += 1;
    }
    out
}

#[test]
fn virtio_dma_3tier_ownership_theorems_and_negative_controls_present_and_clean() {
    let lean_path = proofs_dir().join("X86_64VirtioDmaSem.lean");
    let src = fs::read_to_string(&lean_path).expect("read X86_64VirtioDmaSem.lean");
    let code_only = strip_lean_comments(&src);

    // Zero forbidden proof shortcuts or native axioms in non-comment code.
    for forbidden in ["sorry", "admit", "bv_decide", "native_decide"] {
        assert!(
            !code_only.contains(forbidden),
            "forbidden token `{forbidden}` found in X86_64VirtioDmaSem.lean"
        );
    }

    // All 3 memory-ownership tiers + instruction-derived logged semantics + all 3 negative
    // counterexamples (functional + real x86_64 machine code) must be present.
    let required_decls = [
        "def tier1WriteIsolated",
        "def tier2ReadIndependent",
        "def tier3AccessesInCpuBuf",
        "structure VerifiedPktProcessor3Tier",
        "inductive execX86MemLogged",
        "theorem execX86MemLogged_iff_execX86Mem",
        "theorem stepX86MemLogged_mem_change_logged",
        "structure VerifiedX86PktProcessor3Tier",
        "theorem virtio_rx_full_cycle_3tier_device_mem_isolated",
        "theorem virtio_rx_full_cycle_x86_3tier_device_mem_isolated",
        "theorem virtio_rx_full_cycle_x86_all_3tiers_device_mem_isolated",
        "theorem neg_forbidden_read_and_discard_refuted",
        "theorem neg_x86_forbidden_load_and_discard_refuted",
        "theorem neg_forbidden_read_depend_refuted",
        "theorem neg_x86_forbidden_read_depend_refuted",
        "theorem neg_forbidden_write_outside_refuted",
        "theorem neg_x86_forbidden_write_outside_refuted",
    ];
    for decl in required_decls {
        assert!(
            code_only.contains(decl),
            "missing required 3-tier DMA declaration `{decl}` in X86_64VirtioDmaSem.lean"
        );
    }
}

#[test]
fn virtio_rx_and_tx_approved_source_closures_match_pinned_blake3() {
    let dir = proofs_dir();
    let scratch = std::env::temp_dir().join(format!(
        "noble-virtio-3tier-closure-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&scratch);
    fs::create_dir_all(&scratch).expect("create temp snapshot dir");

    for leaf in [
        LeafKernel::VirtioRxConsumeValidate,
        LeafKernel::VirtioRxRecycleAvail,
        LeafKernel::VirtioTxReclaimUsed,
        LeafKernel::VirtioTxSubmitAvail,
    ] {
        let closure = ApprovedSourceClosure::Leaf(leaf);
        let dest = scratch.join(leaf.canonical_name());
        fs::create_dir_all(&dest).expect("create leaf snapshot subdir");
        let snap = SourceSnapshot::materialize_approved_closure(&dest, closure, &dir)
            .expect("materialize_approved_closure must match pinned BLAKE3");
        let snap_hex: String = snap
            .source_closure_blake3()
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        assert_eq!(
            snap_hex,
            closure.pinned_source_closure_blake3(),
            "source closure BLAKE3 pin mismatch for {leaf:?}"
        );
    }

    let _ = fs::remove_dir_all(&scratch);
}
