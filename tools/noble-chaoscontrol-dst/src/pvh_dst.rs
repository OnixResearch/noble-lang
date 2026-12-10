#![forbid(unsafe_code)]
//! Pure Noble OS Static-PVH bare-metal deterministic KVM campaign helpers:
//! - Verus-verified Static-PVH ELF64 + 4-level page-table + unmapped guard-page audit
//!   via `noble_pcc_core::pvh_pt_audit::audit_static_pvh_boot_image`.
//! - Deterministic 1-bit RX tamper, W+X `PT_LOAD` tamper, and guard-page tamper
//!   generators for fail-closed negative controls.
//! - Interactive COM1 serial session validation (`NOBLE_PURE_OS_READY`, `ps`, `mem`,
//!   `set`/`get`, `spawn`/`step`/`hotswap`, fail-closed `ERR_HOTSWAP_ESCALATION`,
//!   `ERR_CAP_DENIED`, `ERR_SIP_TRANSFERRED`, clean `NOBLE_PURE_OS_SHUTDOWN`).
//! - Paired same-seed deterministic replay & fail-closed verdict evaluation.
//!
//! Strictly outside Noble's Trusted Computing Base (TCB).

use noble_pcc_core::elf64_loader::PAGE_SIZE;
use noble_pcc_core::pvh_pt_audit::{
    audit_static_pvh_boot_image, ExecInterval, R5BootFacts, StaticPvhBootLayout,
    EMPTY_EXEC_INTERVAL,
};
use serde_json::{json, Value};

/// Exact emitted ELF64 file size of default zero-C11 Pure Noble OS (`build-pure-noble-os`).
pub const PURE_NOBLE_OS_ELF_BYTES: usize = 73_728;
/// Static-PVH 32-bit physical entry (`XEN_ELFNOTE_PHYS32_ENTRY` & `e_entry`).
pub const PURE_NOBLE_OS_ENTRY_VADDR: u64 = 0x0020_0000;
/// Entry virtual address of the 8-kernel Lean-proved Pure Noble OS text (`PT_LOAD[0]` page 1).
pub const PURE_NOBLE_OS_KERNEL_VADDR: u64 = 0x0020_1000;
/// Exact byte length of the linked Lean-proved 8-kernel Pure Noble OS text.
pub const PURE_NOBLE_OS_KERNEL_LEN: u64 = 41_219;
/// File offset of `PT_LOAD[0]` (`R E`) in the 72 KiB Static-PVH ELF64.
pub const PURE_NOBLE_OS_RX_FILE_OFFSET: usize = 0x1000;
/// File offset of `PURE_NOBLE_OS_KERNEL_VADDR` (`0x201000`) inside the ELF64.
pub const PURE_NOBLE_OS_KERNEL_FILE_OFFSET: usize = 0x2000;
/// Static 4-level page-table root (`PML4`) virtual/physical address.
pub const PURE_NOBLE_OS_PML4_VADDR: u64 = 0x0020_C000;
/// File offset of the embedded `PT` page (`0x0020_F000`) inside `PT_LOAD[1]`.
pub const PURE_NOBLE_OS_PT_FILE_OFFSET: usize = 0xD000 + 3 * (PAGE_SIZE as usize);
/// Unmapped (`P=0`) hardware stack guard page virtual address.
pub const PURE_NOBLE_OS_GUARD_VADDR: u64 = 0x0021_B000;
/// Index of `PURE_NOBLE_OS_GUARD_VADDR` (`0x0021_B000`) inside the 2 MiB-base `PT` page.
pub const PURE_NOBLE_OS_GUARD_PT_INDEX: usize =
    ((PURE_NOBLE_OS_GUARD_VADDR - PURE_NOBLE_OS_ENTRY_VADDR) / PAGE_SIZE) as usize;
/// Expected COM1 boot banner emitted by Pure Noble OS in 64-bit long mode.
pub const PURE_NOBLE_OS_BOOT_BANNER: &str =
    "NOBLE_PURE_OS_READY c_lines=0 clang=0 verified_kernels=8";
/// Expected COM1 interactive prompt emitted by Pure Noble OS.
pub const PURE_NOBLE_OS_PROMPT: &str = "noble> ";

/// Verus-verified `StaticPvhBootLayout` pinning the 72 KiB zero-C11 Pure Noble OS ELF64.
pub const PURE_NOBLE_OS_BOOT_LAYOUT: StaticPvhBootLayout = StaticPvhBootLayout {
    entry_vaddr: PURE_NOBLE_OS_ENTRY_VADDR,
    pml4_vaddr: PURE_NOBLE_OS_PML4_VADDR,
    guard_vaddr: PURE_NOBLE_OS_GUARD_VADDR,
    active_exec_count: 2,
    exec_intervals: [
        ExecInterval {
            start_vaddr: PURE_NOBLE_OS_ENTRY_VADDR,
            end_vaddr: PURE_NOBLE_OS_ENTRY_VADDR + PAGE_SIZE,
        },
        ExecInterval {
            start_vaddr: PURE_NOBLE_OS_KERNEL_VADDR,
            end_vaddr: PURE_NOBLE_OS_KERNEL_VADDR + PURE_NOBLE_OS_KERNEL_LEN,
        },
        EMPTY_EXEC_INTERVAL,
        EMPTY_EXEC_INTERVAL,
        EMPTY_EXEC_INTERVAL,
        EMPTY_EXEC_INTERVAL,
        EMPTY_EXEC_INTERVAL,
        EMPTY_EXEC_INTERVAL,
    ],
};

/// Canonical deterministic interactive serial session covering Pure Noble OS kernel subsystems
/// and in-guest fail-closed negative controls (`ERR_HOTSWAP_ESCALATION`, `ERR_CAP_DENIED`,
/// `ERR_SIP_TRANSFERRED`) through clean `shutdown` (`cli; hlt`).
pub const PURE_NOBLE_OS_SESSION_STEPS: &[(&str, &str)] = &[
    ("ps", "PS OK a=1 h=0 m=0 s=1 w=0"),
    ("mem", "MEM: PURE_NOBLE_WX c_lines=0 clang=0 world=16384B"),
    ("set k1 pure_noble", "KV_OK"),
    ("get k1", "KV_OK pure_noble"),
    ("spawn", "SPAWN_OK"),
    ("step", "STEP_OK"),
    ("hotswap", "HOTSWAP_OK"),
    ("hotswap escalate", "ERR_HOTSWAP_ESCALATION"),
    ("mesh", "MESH_OK"),
    ("mesh deny", "ERR_CAP_DENIED"),
    ("mesh migrate", "MESH_OK"),
    ("step", "ERR_SIP_TRANSFERRED"),
    ("shutdown", "NOBLE_PURE_OS_SHUTDOWN"),
];

/// Audit a 72 KiB Pure Noble OS Static-PVH ELF64 using Verus-verified `noble-pcc-core`.
pub fn audit_pure_noble_os_pvh_elf(elf: &[u8]) -> Result<R5BootFacts, String> {
    audit_static_pvh_boot_image(elf, &PURE_NOBLE_OS_BOOT_LAYOUT)
        .map_err(|e| format!("Verus static PVH audit rejected ELF: {e:?}"))
}

/// Flip a single bit at `file_offset` (strictly inside the verified kernel RX range).
pub fn flip_rx_bit(elf: &[u8], file_offset: usize, bit_index: u8) -> Result<Vec<u8>, String> {
    if bit_index >= 8 {
        return Err(format!("invalid bit_index {bit_index} (must be < 8)"));
    }
    let rx_end = PURE_NOBLE_OS_KERNEL_FILE_OFFSET
        .checked_add(PURE_NOBLE_OS_KERNEL_LEN as usize)
        .ok_or_else(|| "RX end overflow".to_string())?;
    if file_offset < PURE_NOBLE_OS_KERNEL_FILE_OFFSET || file_offset >= rx_end {
        return Err(format!(
            "file_offset {file_offset:#x} outside verified RX kernel range [{:#x}..{:#x})",
            PURE_NOBLE_OS_KERNEL_FILE_OFFSET, rx_end
        ));
    }
    if file_offset >= elf.len() {
        return Err(format!(
            "file_offset {file_offset:#x} out of bounds for ELF len {}",
            elf.len()
        ));
    }
    let mut tampered = elf.to_vec();
    tampered[file_offset] ^= 1u8 << bit_index;
    Ok(tampered)
}

/// Set `PF_W` (`0x2`) on `PT_LOAD[0]` (`PHDR[0].p_flags` at offset `64 + 4`), creating a W+X violation.
pub fn tamper_pt_load_wx(elf: &[u8]) -> Result<Vec<u8>, String> {
    const PH0_FLAGS_OFF: usize = 64 + 4;
    if elf.len() < PH0_FLAGS_OFF + 4 {
        return Err("ELF too small for PHDR[0].p_flags".to_string());
    }
    let mut tampered = elf.to_vec();
    let flags = u32::from_le_bytes([
        tampered[PH0_FLAGS_OFF],
        tampered[PH0_FLAGS_OFF + 1],
        tampered[PH0_FLAGS_OFF + 2],
        tampered[PH0_FLAGS_OFF + 3],
    ]);
    let wx_flags = flags | 0x2; // PF_W
    if wx_flags == flags {
        return Err("PHDR[0] already has PF_W set".to_string());
    }
    tampered[PH0_FLAGS_OFF..PH0_FLAGS_OFF + 4].copy_from_slice(&wx_flags.to_le_bytes());
    Ok(tampered)
}

/// Map the unmapped stack guard page (`0x0021_B000`) by setting `P=1` + `RW=1` + `NX=1` in its PTE.
pub fn tamper_guard_page_present(elf: &[u8]) -> Result<Vec<u8>, String> {
    let pte_off = PURE_NOBLE_OS_PT_FILE_OFFSET
        .checked_add(PURE_NOBLE_OS_GUARD_PT_INDEX * 8)
        .ok_or_else(|| "guard PTE offset overflow".to_string())?;
    if pte_off + 8 > elf.len() {
        return Err(format!(
            "guard PTE offset {pte_off:#x} out of bounds for ELF len {}",
            elf.len()
        ));
    }
    let mut tampered = elf.to_vec();
    let orig = u64::from_le_bytes([
        tampered[pte_off],
        tampered[pte_off + 1],
        tampered[pte_off + 2],
        tampered[pte_off + 3],
        tampered[pte_off + 4],
        tampered[pte_off + 5],
        tampered[pte_off + 6],
        tampered[pte_off + 7],
    ]);
    if (orig & 1) != 0 {
        return Err(format!("guard PTE already has Present bit set: {orig:#x}"));
    }
    // Map identity physical page with P=1, RW=1, NX=1.
    let mapped_pte = PURE_NOBLE_OS_GUARD_VADDR | 0x8000_0000_0000_0003u64;
    tampered[pte_off..pte_off + 8].copy_from_slice(&mapped_pte.to_le_bytes());
    Ok(tampered)
}

/// Validate that `serial_output` contains the Pure Noble OS boot banner, initial prompt,
/// and every expected command response in strict chronological order.
pub fn validate_pvh_session_serial(serial_output: &str) -> Result<usize, String> {
    let banner_pos = serial_output
        .find(PURE_NOBLE_OS_BOOT_BANNER)
        .ok_or_else(|| {
            format!(
                "missing Pure Noble OS boot banner `{PURE_NOBLE_OS_BOOT_BANNER}` in serial output"
            )
        })?;
    let mut cursor = banner_pos + PURE_NOBLE_OS_BOOT_BANNER.len();
    let prompt_rel = serial_output[cursor..]
        .find(PURE_NOBLE_OS_PROMPT)
        .ok_or_else(|| {
            format!("missing initial prompt `{PURE_NOBLE_OS_PROMPT}` after boot banner")
        })?;
    cursor += prompt_rel + PURE_NOBLE_OS_PROMPT.len();

    let mut matched = 0usize;
    for &(cmd, expected_token) in PURE_NOBLE_OS_SESSION_STEPS {
        let rel = serial_output[cursor..].find(expected_token).ok_or_else(|| {
            format!(
                "missing expected response `{expected_token}` for command `{cmd}` after byte offset {cursor}"
            )
        })?;
        cursor += rel + expected_token.len();
        matched += 1;
    }
    Ok(matched)
}

/// Structured observation parsed explicitly (zero `Deserialize` derives) from
/// `chaoscontrol-pvh-run --json` output.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PvhRunObservation {
    pub status: String,
    pub seed: u64,
    pub elf_blake3: String,
    pub serial_output: String,
    pub serial_blake3: String,
    pub exit_count: u64,
    pub io_exit_count: u64,
    pub virtual_tsc: u64,
    pub halted: bool,
    pub panic_detected: bool,
    pub cr0: u64,
    pub cr3: u64,
    pub cr4: u64,
    pub final_regs: Value,
    pub ram_blake3: String,
    pub execution_digest: String,
    pub snapshot_replay_enabled: bool,
    pub snapshot_replay_matched: bool,
    pub snapshot_replay_execution_digest: Option<String>,
    pub snapshot_replay_serial_blake3: Option<String>,
}

fn req_str<'a>(val: &'a Value, field: &str) -> Result<&'a str, String> {
    val.get(field)
        .and_then(Value::as_str)
        .ok_or_else(|| format!("missing string field `{field}`"))
}

fn req_u64(val: &Value, field: &str) -> Result<u64, String> {
    val.get(field)
        .and_then(Value::as_u64)
        .ok_or_else(|| format!("missing u64 field `{field}`"))
}

fn req_bool(val: &Value, field: &str) -> Result<bool, String> {
    val.get(field)
        .and_then(Value::as_bool)
        .ok_or_else(|| format!("missing bool field `{field}`"))
}

/// Parse a `chaoscontrol-pvh-run --json` stdout object without `serde::Deserialize`.
pub fn parse_pvh_run_observation(val: &Value) -> Result<PvhRunObservation, String> {
    let status = req_str(val, "status")?.to_string();
    let seed = req_u64(val, "seed")?;
    let elf_blake3 = req_str(val, "elf_blake3")?.to_string();
    let serial_output = req_str(val, "serial_output")?.to_string();
    let serial_blake3 = req_str(val, "serial_blake3")?.to_string();
    let exit_count = req_u64(val, "exit_count")?;
    let io_exit_count = req_u64(val, "io_exit_count")?;
    let virtual_tsc = req_u64(val, "virtual_tsc")?;
    let halted = req_bool(val, "halted")?;
    let panic_detected = req_bool(val, "panic_detected")?;
    let final_regs = val
        .get("final_regs")
        .filter(|v| v.is_object())
        .cloned()
        .ok_or_else(|| "missing object field `final_regs`".to_string())?;
    let cr0 = req_u64(&final_regs, "cr0")?;
    let cr3 = req_u64(&final_regs, "cr3")?;
    let cr4 = req_u64(&final_regs, "cr4")?;
    let ram_blake3 = req_str(val, "ram_blake3")?.to_string();
    let execution_digest = req_str(val, "execution_digest")?.to_string();

    let (
        snapshot_replay_enabled,
        snapshot_replay_matched,
        snapshot_replay_execution_digest,
        snapshot_replay_serial_blake3,
    ) = match val.get("snapshot_replay") {
        Some(sr) if sr.is_object() => {
            let enabled = req_bool(sr, "enabled")?;
            let matched = sr
                .get("matched")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            let dig = sr
                .get("replay_execution_digest")
                .and_then(Value::as_str)
                .map(str::to_string);
            let sdig = sr
                .get("replay_serial_blake3")
                .and_then(Value::as_str)
                .map(str::to_string);
            (enabled, matched, dig, sdig)
        }
        _ => (false, false, None, None),
    };

    // Independently verify `serial_blake3` matches actual `serial_output` bytes.
    let computed_serial_b3 = blake3::hash(serial_output.as_bytes()).to_hex().to_string();
    if computed_serial_b3 != serial_blake3 {
        return Err(format!(
            "serial_blake3 mismatch: reported `{serial_blake3}` vs computed `{computed_serial_b3}`"
        ));
    }

    Ok(PvhRunObservation {
        status,
        seed,
        elf_blake3,
        serial_output,
        serial_blake3,
        exit_count,
        io_exit_count,
        virtual_tsc,
        halted,
        panic_detected,
        cr0,
        cr3,
        cr4,
        final_regs,
        ram_blake3,
        execution_digest,
        snapshot_replay_enabled,
        snapshot_replay_matched,
        snapshot_replay_execution_digest,
        snapshot_replay_serial_blake3,
    })
}

/// Verify a single run's Pure Noble OS architectural & interactive session invariants.
pub fn validate_single_pvh_run(
    obs: &PvhRunObservation,
    expected_elf_blake3: &str,
    expected_seed: u64,
    require_snapshot_replay: bool,
) -> Result<usize, String> {
    if obs.status != "ok" {
        return Err(format!("PVH run status `{}` != `ok`", obs.status));
    }
    if obs.seed != expected_seed {
        return Err(format!(
            "PVH run seed {} != expected {expected_seed}",
            obs.seed
        ));
    }
    if obs.elf_blake3 != expected_elf_blake3 {
        return Err(format!(
            "PVH run elf_blake3 `{}` != expected `{expected_elf_blake3}`",
            obs.elf_blake3
        ));
    }
    if !obs.halted {
        return Err("Pure Noble OS did not reach clean terminal halt (`cli; hlt`)".to_string());
    }
    if obs.panic_detected {
        return Err("Pure Noble OS triggered panic_detected=true".to_string());
    }
    if obs.exit_count == 0 || obs.io_exit_count == 0 {
        return Err(format!(
            "PVH run recorded zero exits (exits={}, io_exits={})",
            obs.exit_count, obs.io_exit_count
        ));
    }
    if (obs.cr0 & 0x8000_0000) == 0 {
        return Err(format!("CR0.PG not enabled (cr0={:#x})", obs.cr0));
    }
    if (obs.cr4 & 0x20) == 0 {
        return Err(format!("CR4.PAE not enabled (cr4={:#x})", obs.cr4));
    }
    if obs.cr3 != PURE_NOBLE_OS_PML4_VADDR {
        return Err(format!(
            "CR3 {:#x} != expected static W^X PML4 {:#x}",
            obs.cr3, PURE_NOBLE_OS_PML4_VADDR
        ));
    }
    if require_snapshot_replay {
        if !obs.snapshot_replay_enabled || !obs.snapshot_replay_matched {
            return Err(format!(
                "mid-execution snapshot replay failed (enabled={}, matched={})",
                obs.snapshot_replay_enabled, obs.snapshot_replay_matched
            ));
        }
    }
    validate_pvh_session_serial(&obs.serial_output)
}

/// Compare two independent same-seed deterministic Static-PVH KVM runs and assert
/// 100% bit-for-bit identical serial output, exit counts, virtual TSC, registers,
/// guest RAM hash, and execution digest. Exhaustively checks every field (zero `..`).
pub fn compare_paired_pvh_runs(
    run_a: &PvhRunObservation,
    run_b: &PvhRunObservation,
    expected_elf_blake3: &str,
    expected_seed: u64,
    require_snapshot_replay: bool,
) -> Result<Value, String> {
    let steps_a = validate_single_pvh_run(
        run_a,
        expected_elf_blake3,
        expected_seed,
        require_snapshot_replay,
    )?;
    let steps_b = validate_single_pvh_run(
        run_b,
        expected_elf_blake3,
        expected_seed,
        require_snapshot_replay,
    )?;

    // Destructure every field explicitly so adding a field is a compile error if unchecked.
    let PvhRunObservation {
        status: status_a,
        seed: seed_a,
        elf_blake3: elf_b3_a,
        serial_output: serial_a,
        serial_blake3: serial_b3_a,
        exit_count: exits_a,
        io_exit_count: io_a,
        virtual_tsc: tsc_a,
        halted: halted_a,
        panic_detected: panic_a,
        cr0: cr0_a,
        cr3: cr3_a,
        cr4: cr4_a,
        final_regs: regs_a,
        ram_blake3: ram_b3_a,
        execution_digest: exec_dig_a,
        snapshot_replay_enabled: sr_en_a,
        snapshot_replay_matched: sr_ok_a,
        snapshot_replay_execution_digest: sr_dig_a,
        snapshot_replay_serial_blake3: sr_sb3_a,
    } = run_a;

    let PvhRunObservation {
        status: status_b,
        seed: seed_b,
        elf_blake3: elf_b3_b,
        serial_output: serial_b,
        serial_blake3: serial_b3_b,
        exit_count: exits_b,
        io_exit_count: io_b,
        virtual_tsc: tsc_b,
        halted: halted_b,
        panic_detected: panic_b,
        cr0: cr0_b,
        cr3: cr3_b,
        cr4: cr4_b,
        final_regs: regs_b,
        ram_blake3: ram_b3_b,
        execution_digest: exec_dig_b,
        snapshot_replay_enabled: sr_en_b,
        snapshot_replay_matched: sr_ok_b,
        snapshot_replay_execution_digest: sr_dig_b,
        snapshot_replay_serial_blake3: sr_sb3_b,
    } = run_b;

    let identical = status_a == status_b
        && seed_a == seed_b
        && elf_b3_a == elf_b3_b
        && serial_a == serial_b
        && serial_b3_a == serial_b3_b
        && exits_a == exits_b
        && io_a == io_b
        && tsc_a == tsc_b
        && halted_a == halted_b
        && panic_a == panic_b
        && cr0_a == cr0_b
        && cr3_a == cr3_b
        && cr4_a == cr4_b
        && regs_a == regs_b
        && ram_b3_a == ram_b3_b
        && exec_dig_a == exec_dig_b
        && sr_en_a == sr_en_b
        && sr_ok_a == sr_ok_b
        && sr_dig_a == sr_dig_b
        && sr_sb3_a == sr_sb3_b
        && steps_a == steps_b;

    if !identical {
        return Err(format!(
            "paired same-seed PVH replay diverged: serial_b3 ({serial_b3_a} vs {serial_b3_b}), \
             exits ({exits_a} vs {exits_b}), io ({io_a} vs {io_b}), tsc ({tsc_a} vs {tsc_b}), \
             ram_b3 ({ram_b3_a} vs {ram_b3_b}), exec_digest ({exec_dig_a} vs {exec_dig_b})"
        ));
    }

    Ok(json!({
        "schema": "noble-pvh-chaoscontrol-replay-receipt/v1",
        "passed": true,
        "seed": seed_a,
        "elf_blake3": elf_b3_a,
        "session_commands_verified": steps_a,
        "serial_bytes": serial_a.len(),
        "serial_blake3": serial_b3_a,
        "run_a_serial_blake3": serial_b3_a,
        "run_b_serial_blake3": serial_b3_b,
        "exit_count": exits_a,
        "io_exit_count": io_a,
        "virtual_tsc": tsc_a,
        "halted": halted_a,
        "panic_detected": panic_a,
        "cr0_hex": format!("{cr0_a:#x}"),
        "cr3_hex": format!("{cr3_a:#x}"),
        "cr4_hex": format!("{cr4_a:#x}"),
        "ram_blake3": ram_b3_a,
        "run_a_execution_digest": exec_dig_a,
        "run_b_execution_digest": exec_dig_b,
        "snapshot_replay_enabled": sr_en_a,
        "snapshot_replay_matched": sr_ok_a,
        "snapshot_replay_execution_digest": sr_dig_a,
        "snapshot_replay_serial_blake3": sr_sb3_a,
        "identical_deterministic_replay": true,
    }))
}

/// Fail-closed verdict evaluator combining build/verify, tamper negative controls,
/// and paired deterministic Static-PVH KVM replay receipts.
pub fn evaluate_pvh_verdict_from_json(
    build_val: &Value,
    tamper_val: &Value,
    replay_val: &Value,
) -> (bool, Value) {
    let build_elf_b3 = build_val.get("elf_blake3").and_then(Value::as_str);
    let tamper_clean_b3 = tamper_val.get("clean_elf_blake3").and_then(Value::as_str);
    let replay_elf_b3 = replay_val.get("elf_blake3").and_then(Value::as_str);
    let elf_binding_consistent = match (build_elf_b3, tamper_clean_b3, replay_elf_b3) {
        (Some(a), Some(b), Some(c)) if !a.is_empty() => a == b && b == c,
        _ => false,
    };

    let build_ok = build_val.get("passed").and_then(Value::as_bool) == Some(true)
        && build_val.get("c_lines").and_then(Value::as_u64) == Some(0)
        && build_val.get("clang_invocations").and_then(Value::as_u64) == Some(0)
        && build_val.get("elf_size_bytes").and_then(Value::as_u64)
            == Some(PURE_NOBLE_OS_ELF_BYTES as u64)
        && build_val.get("verus_pt_audit_passed").and_then(Value::as_bool) == Some(true)
        && build_val
            .get("noble_pcc_static_pvh_verified")
            .and_then(Value::as_bool)
            == Some(true);

    let tamper_ok = tamper_val.get("passed").and_then(Value::as_bool) == Some(true)
        && tamper_val
            .get("rx_1bit_rejected_fail_closed")
            .and_then(Value::as_bool)
            == Some(true)
        && tamper_val
            .get("wx_pt_load_rejected_fail_closed")
            .and_then(Value::as_bool)
            == Some(true)
        && tamper_val
            .get("guard_page_mapped_rejected_fail_closed")
            .and_then(Value::as_bool)
            == Some(true);

    let replay_ok = replay_val.get("passed").and_then(Value::as_bool) == Some(true)
        && replay_val
            .get("identical_deterministic_replay")
            .and_then(Value::as_bool)
            == Some(true)
        && replay_val.get("halted").and_then(Value::as_bool) == Some(true)
        && replay_val.get("panic_detected").and_then(Value::as_bool) == Some(false)
        && replay_val
            .get("session_commands_verified")
            .and_then(Value::as_u64)
            == Some(PURE_NOBLE_OS_SESSION_STEPS.len() as u64);

    let all_passed = build_ok && tamper_ok && replay_ok && elf_binding_consistent;

    let verdict = json!({
        "schema": "noble-pvh-chaoscontrol-dst-verdict/v1",
        "all_gates_passed": all_passed,
        "gates": {
            "build_and_static_pvh_verify": build_ok,
            "tamper_negative_controls": tamper_ok,
            "paired_deterministic_kvm_replay": replay_ok,
            "cross_stage_elf_blake3_binding": elf_binding_consistent,
        },
        "summary": {
            "elf_blake3": build_val.get("elf_blake3").cloned().unwrap_or(Value::Null),
            "elf_size_bytes": build_val.get("elf_size_bytes").cloned().unwrap_or(Value::Null),
            "raw_linked_text_blake3": build_val.get("raw_linked_text_blake3").cloned().unwrap_or(Value::Null),
            "seed": replay_val.get("seed").cloned().unwrap_or(Value::Null),
            "serial_blake3": replay_val.get("serial_blake3").cloned().unwrap_or(Value::Null),
            "ram_blake3": replay_val.get("ram_blake3").cloned().unwrap_or(Value::Null),
            "execution_digest": replay_val.get("run_a_execution_digest").cloned().unwrap_or(Value::Null),
            "exit_count": replay_val.get("exit_count").cloned().unwrap_or(Value::Null),
            "io_exit_count": replay_val.get("io_exit_count").cloned().unwrap_or(Value::Null),
            "virtual_tsc": replay_val.get("virtual_tsc").cloned().unwrap_or(Value::Null),
            "session_commands_verified": replay_val.get("session_commands_verified").cloned().unwrap_or(Value::Null),
            "snapshot_replay_matched": replay_val.get("snapshot_replay_matched").cloned().unwrap_or(Value::Null),
        }
    });
    (all_passed, verdict)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn synthetic_serial_transcript() -> String {
        let mut s = String::new();
        s.push_str(PURE_NOBLE_OS_BOOT_BANNER);
        s.push('\n');
        s.push_str(PURE_NOBLE_OS_PROMPT);
        for &(cmd, out) in PURE_NOBLE_OS_SESSION_STEPS {
            s.push_str(out);
            s.push('\n');
            if cmd != "shutdown" {
                s.push_str(PURE_NOBLE_OS_PROMPT);
            }
        }
        s
    }

    fn synthetic_run_json(seed: u64, serial: &str, elf_b3: &str) -> Value {
        let serial_b3 = blake3::hash(serial.as_bytes()).to_hex().to_string();
        json!({
            "status": "ok",
            "seed": seed,
            "elf_blake3": elf_b3,
            "serial_output": serial,
            "serial_blake3": serial_b3,
            "exit_count": 1420,
            "io_exit_count": 1390,
            "virtual_tsc": 142000,
            "halted": true,
            "panic_detected": false,
            "final_regs": {
                "rip": 0x0020_0145u64,
                "cr0": 0x8001_0033u64,
                "cr3": PURE_NOBLE_OS_PML4_VADDR,
                "cr4": 0x0000_0020u64,
            },
            "ram_blake3": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
            "execution_digest": "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
            "snapshot_replay": {
                "enabled": true,
                "matched": true,
                "replay_execution_digest": "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
                "replay_serial_blake3": serial_b3,
            }
        })
    }

    #[test]
    fn pvh_session_serial_validator_accepts_full_transcript_and_rejects_missing_neg_controls() {
        let full = synthetic_serial_transcript();
        let matched = validate_pvh_session_serial(&full).expect("valid transcript must pass");
        assert_eq!(matched, PURE_NOBLE_OS_SESSION_STEPS.len());

        let missing_esc = full.replace("ERR_HOTSWAP_ESCALATION", "HOTSWAP_OK");
        let err = validate_pvh_session_serial(&missing_esc)
            .expect_err("missing ERR_HOTSWAP_ESCALATION must fail closed");
        assert!(err.contains("ERR_HOTSWAP_ESCALATION"), "unexpected: {err}");

        let missing_cap = full.replace("ERR_CAP_DENIED", "MESH_OK");
        let err = validate_pvh_session_serial(&missing_cap)
            .expect_err("missing ERR_CAP_DENIED must fail closed");
        assert!(err.contains("ERR_CAP_DENIED"), "unexpected: {err}");
    }

    #[test]
    fn paired_pvh_replay_accepts_identical_and_rejects_drift() {
        let serial = synthetic_serial_transcript();
        let elf_b3 = "5e8274564ff80e7465405b14c43ba7d9c411814852883483eaa30707c3446380";
        let a_val = synthetic_run_json(1337, &serial, elf_b3);
        let b_val = synthetic_run_json(1337, &serial, elf_b3);
        let a = parse_pvh_run_observation(&a_val).expect("parse A");
        let b = parse_pvh_run_observation(&b_val).expect("parse B");

        let receipt =
            compare_paired_pvh_runs(&a, &b, elf_b3, 1337, true).expect("identical pair passes");
        assert_eq!(receipt.get("passed").and_then(Value::as_bool), Some(true));
        assert_eq!(
            receipt
                .get("identical_deterministic_replay")
                .and_then(Value::as_bool),
            Some(true)
        );

        let mut drifted = b;
        drifted.virtual_tsc += 1;
        let err = compare_paired_pvh_runs(&a, &drifted, elf_b3, 1337, true)
            .expect_err("1-tick virtual TSC drift must fail closed");
        assert!(err.contains("diverged"), "unexpected: {err}");
    }

    #[test]
    fn tamper_helpers_flip_exact_bits_and_reject_out_of_bounds() {
        let mut fake_elf = vec![0u8; PURE_NOBLE_OS_ELF_BYTES];
        // Set PT_LOAD[0].p_flags to PF_R | PF_X (5)
        fake_elf[68..72].copy_from_slice(&5u32.to_le_bytes());

        let rx_t = flip_rx_bit(&fake_elf, PURE_NOBLE_OS_KERNEL_FILE_OFFSET, 0).expect("flip rx");
        assert_eq!(rx_t[PURE_NOBLE_OS_KERNEL_FILE_OFFSET], 1);
        assert!(flip_rx_bit(&fake_elf, 0x100, 0).is_err());

        let wx_t = tamper_pt_load_wx(&fake_elf).expect("tamper wx");
        let flags = u32::from_le_bytes([wx_t[68], wx_t[69], wx_t[70], wx_t[71]]);
        assert_eq!(flags, 7);

        let guard_t = tamper_guard_page_present(&fake_elf).expect("tamper guard");
        let off = PURE_NOBLE_OS_PT_FILE_OFFSET + PURE_NOBLE_OS_GUARD_PT_INDEX * 8;
        let pte = u64::from_le_bytes([
            guard_t[off],
            guard_t[off + 1],
            guard_t[off + 2],
            guard_t[off + 3],
            guard_t[off + 4],
            guard_t[off + 5],
            guard_t[off + 6],
            guard_t[off + 7],
        ]);
        assert_eq!(pte & 1, 1);
    }

    #[test]
    fn pvh_verdict_enforces_cross_stage_elf_binding_fail_closed() {
        let elf_b3 = "5e8274564ff80e7465405b14c43ba7d9c411814852883483eaa30707c3446380";
        let build = json!({
            "passed": true,
            "elf_blake3": elf_b3,
            "elf_size_bytes": PURE_NOBLE_OS_ELF_BYTES,
            "c_lines": 0,
            "clang_invocations": 0,
            "verus_pt_audit_passed": true,
            "noble_pcc_static_pvh_verified": true,
            "raw_linked_text_blake3": "c1163e6918242dc0a9d29fe628b78fdb4e9d90d790d2c3ce8c301c51a484b191",
        });
        let tamper = json!({
            "passed": true,
            "clean_elf_blake3": elf_b3,
            "rx_1bit_rejected_fail_closed": true,
            "wx_pt_load_rejected_fail_closed": true,
            "guard_page_mapped_rejected_fail_closed": true,
        });
        let replay = json!({
            "passed": true,
            "elf_blake3": elf_b3,
            "seed": 1337,
            "serial_blake3": "1111",
            "ram_blake3": "2222",
            "run_a_execution_digest": "3333",
            "exit_count": 100,
            "io_exit_count": 90,
            "virtual_tsc": 1000,
            "halted": true,
            "panic_detected": false,
            "session_commands_verified": PURE_NOBLE_OS_SESSION_STEPS.len(),
            "snapshot_replay_matched": true,
            "identical_deterministic_replay": true,
        });

        let (ok, _) = evaluate_pvh_verdict_from_json(&build, &tamper, &replay);
        assert!(ok, "consistent passing receipts must pass");

        let mut mismatch_replay = replay.clone();
        mismatch_replay["elf_blake3"] = json!("deadbeef");
        let (ok_mismatch, _) = evaluate_pvh_verdict_from_json(&build, &tamper, &mismatch_replay);
        assert!(
            !ok_mismatch,
            "cross-stage ELF BLAKE3 mismatch must fail closed"
        );
    }
}
