# Typed Lattice DAG: Noble v2.0 Minimal Zero-Glue `#![no_std]` Admitter & Self-Hosted `.nssa` TCB Gate
#
# Chains four parallel verification stages into a native Lattice `merge` + `condition`
# fail-closed gate:
#   0. `baremetal-nostd-build`  : verifies `tools/noble-pcc-self` links ONLY `noble-pcc-elf-core`
#                                 (zero `std`/`noble-pcc`/`noble-witness-check`/`noble-verify-core`/
#                                 `noble-ssa`/`noble-lower`/`serde`) and compiles offline `#![no_std]`
#                                 for `x86_64-unknown-none`, `aarch64-unknown-none`, and
#                                 `riscv64gc-unknown-none-elf`.
#   1. `loc-and-hygiene-gate`   : enforces `< 1,500` prod LOC facade ceiling, `#![no_std]`,
#                                 `#![forbid(unsafe_code)]`, `0` `#[allow]`, and `0` `..` wildcards.
#   2. `three-way-parity-zen5`  : runs all `.npkg` v3 security invariant tests (LMS/HSS, unconditional
#                                 `DEV_CI_LMS_PUBKEY_BLAKE3` firewall, unbound statement rejection,
#                                 Verus `lean_kernel_driver_core` CIC replay + forgery/axiom/ELF
#                                 exploit regressions) AND `>= 245` 3-way differential parity cases
#                                 comparing minimal Rust admitter vs live AMD Zen 5 `PROT_NONE`
#                                 compiled `.nssa` kernels vs ISO C89 Stage0.
#   3. `stage0-c89-freestanding`: compiles freestanding zero-libc ISO C89 Stage0 core object and
#                                 verifies `0` undefined symbols.
#
# Validate:
#   nickel typecheck workflows/noble-minimal-tcb.ncl
#   lattice import workflows/noble-minimal-tcb.ncl
# Run:
#   lattice run noble-minimal-tcb --allow-local-effects
let shared = import "./shared.ncl" in
let Workflow = shared.Workflow in

let gate_env = [
  { key = "NOBLE_REPO_ROOT", value = "." },
  {
    key = "NOBLE_RUST_BIN",
    value = "/nix/store/1yvh3d6y3fj3xk2dgwczrp1dj5svd92c-rust-default-1.96.0-nightly-2026-03-21/bin",
  },
  {
    key = "NOBLE_CC",
    value = "/nix/store/0skhb15j2szcq05929gs9m1dbpiydhb7-clang-21.1.8/bin/clang",
  },
  {
    key = "NOBLE_NM",
    value = "/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin/llvm-nm",
  },
] in

let run_stage = fun node_id timeout pipe_stdin script =>
  shared.shell_config node_id gate_env timeout pipe_stdin script
in

(
  {
    meta = {
      name = "noble-minimal-tcb",
      description = "Noble v2.0 Pillar #2 minimal #![no_std] .npkg v3 admitter gate: verifies bare-metal x86_64/aarch64/riscv64 zero-dep build, < 1,500 prod LOC facade ceiling, freestanding ISO C89 Stage0 core, CIC/axiom/ELF exploit regressions, and >= 245 3-way Rust + Zen 5 PROT_NONE .nssa + Stage0 differential parity cases.",
      created = "2026-12-17T00:00:00Z",
      modified = "2026-12-17T00:00:00Z",
    },
    nodes = [
      shared.shell_node 0 "baremetal-nostd-build" 0 0 0,
      shared.shell_node 1 "loc-and-hygiene-gate" 0 1 4,
      shared.shell_node 2 "three-way-parity-zen5" 0 2 8,
      shared.shell_node 3 "stage0-c89-freestanding" 0 3 12,
      shared.merge_node
        4
        "collect-minimal-tcb"
        1
        1
        [
          shared.port 20 "baremetal" "any",
          shared.port 21 "loc_hygiene" "any",
          shared.port 22 "three_way_parity" "any",
          shared.port 23 "stage0_c89" "any",
        ]
        24,
      shared.shell_node 5 "evaluate-minimal-tcb" 2 1 30,
      shared.condition_node 6 "minimal-tcb-gate" 3 1 40 41 42,
      shared.shell_node 7 "minimal-tcb-pass" 4 0 50,
      shared.shell_node 8 "minimal-tcb-fail" 4 2 54,
    ],
    edges = [
      shared.edge 1 20,
      shared.edge 5 21,
      shared.edge 9 22,
      shared.edge 13 23,
      shared.edge 24 30,
      shared.edge 31 40,
      shared.edge 41 50,
      shared.edge 42 54,
    ],
    configs = [
      # Stage 0: Zero-dep cargo tree audit + offline bare-metal #![no_std] builds.
      run_stage 0 600 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        if [ -d "${NOBLE_RUST_BIN:-}" ]; then export PATH="$NOBLE_RUST_BIN:$PATH"; fi
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-v2-admitter}"
        TREE="$(cargo --offline tree --manifest-path tools/noble-pcc-self/Cargo.toml --edges normal)"
        printf '%s\n' "$TREE" >&2
        for forb in noble-pcc-core noble-verify-core noble-witness-check noble-ssa noble-lower serde blake3; do
          case "$TREE" in
            *"$forb"*) echo "ERROR: forbidden prod dep $forb in cargo tree" >&2; exit 1 ;;
          esac
        done
        if printf '%s\n' "$TREE" | grep -Eq 'noble-pcc v'; then
          echo "ERROR: forbidden prod dep noble-pcc in cargo tree" >&2
          exit 1
        fi
        for tgt in x86_64-unknown-none aarch64-unknown-none riscv64gc-unknown-none-elf; do
          cargo --offline check --manifest-path tools/noble-pcc-self/Cargo.toml \
            --no-default-features --lib -Z build-std=core,alloc --target "$tgt" >&2
        done
        printf 'baremetal-nostd-ok\n'
      "%,

      # Stage 1: Minimal facade LOC ceiling (< 1,500 prod LOC) + zero-allow / zero-wildcard hygiene gate.
      run_stage 1 300 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        if [ -d "${NOBLE_RUST_BIN:-}" ]; then export PATH="$NOBLE_RUST_BIN:$PATH"; fi
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-v2-admitter}"
        cargo --offline test --manifest-path tools/noble-pcc-self/Cargo.toml \
          --test minimal_admitter_parity minimal_tcb_loc_and_zero_dep_gate -- --nocapture >&2
        printf 'loc-hygiene-ok\n'
      "%,

      # Stage 2: .npkg v3 invariants + >= 200 3-way Rust / Zen 5 PROT_NONE .nssa / Stage0 C89 parity.
      run_stage 2 600 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        if [ -d "${NOBLE_RUST_BIN:-}" ]; then export PATH="$NOBLE_RUST_BIN:$PATH"; fi
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-v2-admitter}"
        cargo --offline test --manifest-path tools/noble-pcc-self/Cargo.toml \
          --test minimal_admitter_parity -- --nocapture >&2
        printf 'three-way-parity-ok\n'
      "%,

      # Stage 3: Freestanding zero-libc ISO C89 Stage0 core build (0 undefined symbols).
      run_stage 3 300 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        cc="${NOBLE_CC:-clang}"
        nm_bin="${NOBLE_NM:-nm}"
        tmpdir="$(mktemp -d)"
        trap 'rm -rf "$tmpdir"' EXIT
        NIX_HARDENING_ENABLE="" "$cc" -ffreestanding -nostdlib -fno-stack-protector -fno-builtin \
          -c -std=c89 -Wall -Wextra -Werror -pedantic -DSTAGE0_FREESTANDING \
          tools/noble-stage0-check/nld1_stage0_check.c -o "$tmpdir/stage0_core.o" >&2
        undef="$("$nm_bin" -u "$tmpdir/stage0_core.o")"
        if [ -n "$undef" ]; then
          echo "ERROR: freestanding stage0_core.o has undefined symbols: $undef" >&2
          exit 1
        fi
        printf 'stage0-c89-ok\n'
      "%,

      # Stage 4: Merge all four upstream stages.
      shared.merge_config 4 ["baremetal", "loc_hygiene", "three_way_parity", "stage0_c89"],

      # Stage 5: Fail-closed gate evaluator.
      run_stage 5 60 true m%%"
        set -eu
        MERGED="$(cat)"
        for tag in baremetal-nostd-ok loc-hygiene-ok three-way-parity-ok stage0-c89-ok; do
          case "$MERGED" in
            *"$tag"*) ;;
            *)
              echo "MISSING required minimal-tcb evidence tag: $tag" >&2
              printf '{"verdict":"GATE_FAIL","missing":"%s","passed":false}\n' "$tag"
              exit 0
              ;;
          esac
        done
        printf '{"verdict":"GATE_PASS","detail":"minimal_tcb_all_four_stages_verified","passed":true}\n'
      "%%,

      # Stage 6: Native Lattice condition branch.
      shared.condition_config 6 shared.fail_closed_branches,

      # Stage 7: Certified pass.
      run_stage 7 60 true m%"
        set -eu
        cat >&2
        printf 'NOBLE_MINIMAL_TCB_GATE_PASSED\n'
      "%,

      # Stage 8: Fail-closed denial.
      run_stage 8 60 true m%"
        set -eu
        cat >&2
        echo "NOBLE_MINIMAL_TCB_GATE_FAILED: missing or failed verification evidence" >&2
        exit 1
      "%,
    ],
  } | Workflow
)
