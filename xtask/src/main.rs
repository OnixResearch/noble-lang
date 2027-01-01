#![forbid(unsafe_code)]

use std::env;
use std::process::ExitCode;

fn usage() -> &'static str {
    "\
Usage: cargo xtask <command> [args...]

Pure-Rust automation replacing all repository bash and Python scripts.

Hygiene, TCB & CLI:
  check-tcb-hygiene            Static TCB, downward LOC, zero-POSIX, JS, script, Lean, admission-binding, proof-attachment, sprawl, single-container & monotonic ratchet gates (23/23)
  check-proof-sync             Gate 20 alone: fast (<50 ms) cross-file cryptographic proof-sync drift gate
  check-tools-wiring           Static anti-drift audit of flake.nix HoTT checks, self-RSI DAG, CLIs & optional --build-tools
  check-admission-binding      Gate 17 alone: typed .npkg v3 admission ledger (fast; used by pre-commit)
  ratchet-scorecard            Gate 22 alone: zero-headroom monotonic ratchet scorecard & next-target selector
  dev-check                    Fast (<15s) local gate: Gate 17 + guard-nssa .nssa sweep + readme --check
  install-hooks                Idempotently install/check Lattice pre-commit hook (workflows/pre-commit.ncl)
  pre-commit-vein-fixpoint     Staged-safe fixpoint Vein convergence + anti-line-packing scorecard gate
  check-public-release         Public-release governance, license, private-leak scan & 17/17 hygiene gate
  check-mantle-native          Canonical zero-Nix Mantle manifest, toolchain pins, polyglot DAG, SBOM & Nix-elimination ratchet gate
  check-zero-posix             Zero-POSIX #![no_std] & 3-target freestanding C99 verification (7/7)
  readme                       Render tree-derived facts into README.md's generated regions (--check, --list)
  sync-mneme-vault             Audit/sync docs/vault/*.adoc into Mneme (--check-hygiene-only, --dry-run)
  test-gate-coverage-controls  Run negative coverage-control tests
  noble                        Unified thin Noble CLI dispatcher (replaces scripts/noble)

Verus & Vermilion Verification:
  verify-verus                 Pinned Verus verification closure + strict AST audit
  verus-reviewed-properties    Extract/check scripts/verus-reviewed-properties.json pins
  verify-vermilion-core        Vermilion -> Lean 4 #vrml_audit probe & solver provenance report

PQC, Lean & Silicon Harnesses:
  verify-pqc-ci                PQC CI modes (hosted, lean-triple-kernel, proof-boundaries, blocks/myers/regmyers)
  verify-gpu-npkg              Verify all 53x3=159 .nssa.gpu shaders (SPIR-V/Metal/PTX), static VC, Noble Store & Lean 4.35 proofs
  verify-mean-bean-4th-kernel  4th independent kernel (mean-bean) polyglot check
  lean-diagnostic-module-check Compile & axiom-audit a Lean 4.35 diagnostic module
  step3-check-cross-ab         Step-3 cross-A/B proof/KVM artifact verifier

Conformance Fixtures & Fuzzing:
  generate-npkg-fixtures       Generate deterministic tests/npkg-conformance-v1 fixtures
  diff-fuzz-5-verifiers        5-verifier differential fuzzer for .npkg containers

OS/VMM, Release Bundle, Benchmarks & Misc:
  run-noble-os-chv             Boot & smoke-test NobleOS PVH unikernel on Cloud Hypervisor / QEMU
  run-pure-noble-os-chv        Boot & smoke-test Pure Noble OS PVH unikernel on Cloud Hypervisor / QEMU
  test-r5-composed-nvme-kvm    R5 composed NVMe/Auth KVM verification suite
  build-consumer-bundle        Build reproducible x86_64-linux Noble consumer release tarball
  test-cleanroom               Run clean-room verification of consumer release bundle
  autoresearch                 Run autoresearch outer benchmark/check loop
  autoresearch-checks          Run autoresearch verification checks
  levenshtein-bind             Bind native Levenshtein proofs (blocks|myers|regmyers <out_dir>)
"
}

fn dispatch(cmd: &str, args: &[String]) -> Result<(), String> {
    match cmd {
        // Worker 1 (xt-hygiene)
        "check-tcb-hygiene" => xtask::hygiene::run_check_tcb_hygiene(args),
        "check-proof-sync" => xtask::proof_sync::run(args),
        "check-tools-wiring" => xtask::tools_wiring::run(args),
        "check-admission-binding" => xtask::admission_gate::run(args),
        "ratchet-scorecard" => xtask::ratchet::run_ratchet_scorecard(args),
        "dev-check" => xtask::dev_check::run(args),
        "install-hooks" => xtask::hooks::run_install_hooks(args),
        "pre-commit-vein-fixpoint" => xtask::hooks::run_pre_commit_vein_fixpoint(args),
        "check-public-release" => xtask::public_release::run(args),
        "check-mantle-native" => xtask::mantle_native::run(args),
        "test-gate-coverage-controls" => xtask::hygiene::run_test_gate_coverage_controls(args),
        "check-zero-posix" => xtask::zero_posix::run(args),
        "readme" => xtask::readme::run(args),
        "sync-mneme-vault" => xtask::mneme_vault::run(args),
        "noble" => xtask::noble_cli::run(args),

        // Worker 2 (xt-verus)
        "verify-verus" => xtask::verify_verus::run(args),
        "verus-reviewed-properties" => xtask::verus_pins::run(args),
        "verify-vermilion-core" => xtask::vermilion::run(args),

        // Worker 3 (xt-pqc-lean)
        "verify-gpu-npkg" => xtask::gpu_npkg::run(args),
        "verify-pqc-ci" => xtask::verify_pqc::run(args),
        "verify-mean-bean-4th-kernel" => xtask::lean_checks::run_verify_mean_bean(args),
        "lean-diagnostic-module-check" => {
            xtask::lean_checks::run_lean_diagnostic_module_check(args)
        }
        "step3-check-cross-ab" => xtask::lean_checks::run_step3_check_cross_ab(args),

        // Worker 4 (xt-conformance)
        "generate-npkg-fixtures" => xtask::npkg_fixtures::run(args),
        "diff-fuzz-5-verifiers" => xtask::npkg_diff_fuzz::run(args),

        // Worker 5 (xt-os-release)
        "run-noble-os-chv" => xtask::os_vmm::run_noble_os_chv(args),
        "run-pure-noble-os-chv" => xtask::os_vmm::run_pure_noble_os_chv(args),
        "test-r5-composed-nvme-kvm" => xtask::os_vmm::run_test_r5_composed_nvme_kvm(args),
        "build-consumer-bundle" => xtask::release_bundle::run_build_consumer_bundle(args),
        "test-cleanroom" => xtask::release_bundle::run_test_cleanroom(args),
        "autoresearch" => xtask::bench_misc::run_autoresearch(args),
        "autoresearch-checks" => xtask::bench_misc::run_autoresearch_checks(args),
        "levenshtein-bind" => xtask::bench_misc::run_levenshtein_bind(args),

        "-h" | "--help" | "help" => {
            print!("{}", usage());
            Ok(())
        }
        other => Err(format!("unknown xtask command `{other}`\n\n{}", usage())),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let Some((cmd, rest)) = args.split_first() else {
        eprint!("{}", usage());
        return ExitCode::from(2);
    };
    match dispatch(cmd, rest) {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("[xtask ERROR] {msg}");
            ExitCode::FAILURE
        }
    }
}
