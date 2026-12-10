#![forbid(unsafe_code)]
//! PID 1 ChaosControl KVM guest binary for Noble Deterministic Simulation Testing.
//!
//! Runs inside ChaosControl's deterministic KVM kernel + VirtIO-Blk `/dev/vda`,
//! or locally under `CHAOSCONTROL_SDK_LOCAL_OUTPUT` for fast instrumentation checks.

use std::path::PathBuf;

use chaoscontrol_sdk::prelude::*;
use noble_chaoscontrol_dst::cafs_disk::{
    BlockDevicePort, FileBlockDevice, MemBlockDevice, PlantedBug,
};
use noble_chaoscontrol_dst::workload::{NobleDstEngine, WORKLOAD_NAME};

const DEFAULT_DISK_BLOCKS: u64 = 4096; // 16 MiB (4096 * 4 KiB)
const LOCAL_DEFAULT_STEPS: u64 = 64;

fn cmdline_value(cmdline: &str, name: &str) -> Option<String> {
    let prefix = format!("{name}=");
    cmdline
        .split_whitespace()
        .find_map(|tok| tok.strip_prefix(&prefix).map(str::to_owned))
}

fn resolve_planted_bug() -> PlantedBug {
    if let Ok(env_val) = std::env::var("NOBLE_DST_BUG") {
        if let Some(bug) = PlantedBug::parse(&env_val) {
            return bug;
        }
    }
    if let Ok(cmdline) = std::fs::read_to_string("/proc/cmdline") {
        if let Some(val) = cmdline_value(&cmdline, "noble_dst_bug") {
            if let Some(bug) = PlantedBug::parse(&val) {
                return bug;
            }
        }
    }
    PlantedBug::None
}

fn open_virtio_blk_with_retry(path: &std::path::Path) -> Result<FileBlockDevice, String> {
    let mut last_err = String::new();
    for attempt in 0..60u32 {
        match FileBlockDevice::open_path(path, DEFAULT_DISK_BLOCKS) {
            Ok(dev) => {
                println!(
                    "noble-dst-guest: opened block device `{}` ({} blocks, attempt {})",
                    path.display(),
                    dev.total_blocks(),
                    attempt
                );
                return Ok(dev);
            }
            Err(e) => {
                last_err = e.to_string();
                for _ in 0..50_000u32 {
                    core::hint::spin_loop();
                }
            }
        }
    }
    Err(last_err)
}

fn main() {
    let local_mode = std::env::var_os("CHAOSCONTROL_SDK_LOCAL_OUTPUT").is_some();
    if local_mode {
        chaoscontrol_init();
    } else {
        guest_init();
    }

    let bug = resolve_planted_bug();
    let max_steps = if local_mode {
        std::env::var("NOBLE_DST_LOCAL_STEPS")
            .ok()
            .and_then(|v| v.parse::<u64>().ok())
            .or(Some(LOCAL_DEFAULT_STEPS))
    } else {
        None
    };

    if local_mode {
        let disk_path = std::env::var_os("NOBLE_DST_DISK_PATH").map(PathBuf::from);
        if let Some(path) = disk_path {
            let dev = match FileBlockDevice::open_path(&path, DEFAULT_DISK_BLOCKS) {
                Ok(d) => d,
                Err(e) => {
                    eprintln!("noble-dst-guest: failed to open local disk: {e}");
                    std::process::exit(2);
                }
            };
            run_with_device(dev, bug, max_steps, "local-file");
        } else {
            let dev = MemBlockDevice::new(DEFAULT_DISK_BLOCKS as usize);
            run_with_device(dev, bug, max_steps, "local-mem");
        }
        return;
    }

    let blk_path = PathBuf::from("/dev/vda");
    let blk_res = open_virtio_blk_with_retry(&blk_path);
    cc_assert_always_category!(
        WORKLOAD_NAME,
        "invariant",
        blk_res.is_ok(),
        "VirtIO-Blk /dev/vda opened cleanly inside ChaosControl VM"
    );
    match blk_res {
        Ok(dev) => run_with_device(dev, bug, None, "virtio-blk"),
        Err(err) => {
            eprintln!("noble-dst-guest: fatal VirtIO-Blk open failure: {err}");
            std::process::exit(2);
        }
    }
}

fn run_with_device<D: BlockDevicePort>(
    dev: D,
    bug: PlantedBug,
    max_steps: Option<u64>,
    backend: &str,
) {
    let boot_res = NobleDstEngine::bootstrap(dev, bug);
    cc_assert_always_category!(
        WORKLOAD_NAME,
        "invariant",
        boot_res.is_ok(),
        "CAFS and atomic slot table bootstrap cleanly"
    );
    let mut engine = match boot_res {
        Ok(e) => e,
        Err(err) => {
            eprintln!("noble-dst-guest: bootstrap failed closed: {err}");
            std::process::exit(2);
        }
    };

    engine.verify_cafs_geometry();

    setup_complete(&json!({
        "program": WORKLOAD_NAME,
        "backend": backend,
        "planted_bug": bug.as_str(),
        "cafs_generation": engine.cafs.generation,
        "slot_generation": engine.slots.generation,
        "disk_blocks": engine.dev.total_blocks(),
    }));

    println!(
        "noble-dst-guest: setup_complete backend={backend} bug={} cafs_gen={} slot_gen={}",
        bug.as_str(),
        engine.cafs.generation,
        engine.slots.generation
    );

    engine.run_loop(max_steps);

    send_event(
        "noble_dst_local_complete",
        &json!({
            "steps": engine.stats.steps_executed,
            "cafs_appends": engine.stats.cafs_appends_committed,
            "slot_installs": engine.stats.slot_initial_installs,
            "slot_swaps": engine.stats.slot_honest_swaps,
            "downgrades_rejected": engine.stats.slot_downgrades_rejected,
            "tampers_rejected": engine.stats.slot_tampers_rejected,
            "cold_recoveries": engine.stats.cold_recoveries_ok,
            "corrupt_bank_fallbacks": engine.stats.corrupt_bank_fallbacks,
            "cap_steps": engine.stats.cap_steps,
            "ring_steps": engine.stats.ring_steps,
            "elf_steps": engine.stats.elf_steps,
        }),
    );
}
