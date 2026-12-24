#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use xtask::ratchet::{
    LocCeilingEntry, RATCHET_LEDGER_SCHEMA, RatchetLedger, check_ledger_monotonic,
};

fn sample_ledger() -> RatchetLedger {
    let mut discrete_ceilings = BTreeMap::new();
    discrete_ceilings.insert("wx_seal_sites".to_string(), 1);
    discrete_ceilings.insert("raw_mprotect_exec_sites".to_string(), 5);
    let mut loc_ceilings = BTreeMap::new();
    loc_ceilings.insert(
        "noble_pcc_prod_loc".to_string(),
        LocCeilingEntry {
            ceiling: 16_250,
            max_unclaimed_headroom: 50,
        },
    );
    let mut proof_floors = BTreeMap::new();
    proof_floors.insert("compile_fail_proofs_min".to_string(), 25);
    RatchetLedger {
        schema: RATCHET_LEDGER_SCHEMA.to_string(),
        description: "test".to_string(),
        discrete_ceilings,
        loc_ceilings,
        proof_floors,
    }
}

#[test]
fn monotonic_accepts_tightening_and_rejects_loosening_or_removal() {
    let base = sample_ledger();
    let mut tighter = base.clone();
    tighter
        .discrete_ceilings
        .insert("raw_mprotect_exec_sites".to_string(), 4);
    tighter
        .proof_floors
        .insert("compile_fail_proofs_min".to_string(), 26);
    assert!(check_ledger_monotonic(&base, &tighter).is_ok());

    let mut looser = base.clone();
    looser
        .discrete_ceilings
        .insert("wx_seal_sites".to_string(), 2);
    let errs = check_ledger_monotonic(&base, &looser).expect_err("loosening must fail");
    assert!(errs.iter().any(|e| e.contains("E_RATCHET_LOOSENED")));

    let mut dropped_floor = base.clone();
    dropped_floor
        .proof_floors
        .insert("compile_fail_proofs_min".to_string(), 24);
    let errs2 =
        check_ledger_monotonic(&base, &dropped_floor).expect_err("floor drop must fail");
    assert!(errs2.iter().any(|e| e.contains("E_RATCHET_LOOSENED")));

    let mut removed_key = base.clone();
    removed_key.discrete_ceilings.remove("wx_seal_sites");
    let errs3 =
        check_ledger_monotonic(&base, &removed_key).expect_err("key removal must fail");
    assert!(
        errs3
            .iter()
            .any(|e| e.contains("E_RATCHET_LOOSENED") && e.contains("was removed"))
    );
}
