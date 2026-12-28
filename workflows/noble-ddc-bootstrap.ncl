# Typed Lattice DAG: Noble v3.0 Pillar #2 — 2-Compiler Diverse Double-Compiling (DDC)
# Stage0 Bootstrap + Self-Hosted `.nssa` CIC Admitter + Ouroboros Self-Hosted Store
# Genesis, Lean 4.35 Triple-Kernel Functor, & 10-Node Store Deployment Gate
#
# Chains seven parallel verification stages into a native Lattice `merge` + `condition`
# fail-closed gate:
#   0. `ddc-stage0-clang-gcc`     : compiles freestanding zero-libc ISO C89 Stage0 core
#                                   (`tools/noble-stage0-check/nld1_stage0_check.c`) with BOTH
#                                   `clang` (LLVM 21.1.8) AND `gcc` (GNU GCC) under
#                                   `-std=c89 -pedantic-errors -Wall -Wextra -Werror -ffreestanding -fno-builtin -fno-stack-protector`,
#                                   verifies `0` undefined symbols on BOTH `core_clang.o` and `core_gcc.o`,
#                                   and executes the full 129-case Stage0 parity suite under BOTH compilers.
#   1. `facade-loc-and-baremetal` : enforces `tools/noble-pcc-self` `< 1,500` prod LOC facade ceiling,
#                                   zero forbidden prod deps, zero `#[allow]`, zero `..` wildcards,
#                                   and offline `#![no_std]` bare-metal builds across
#                                   `x86_64-unknown-none`, `aarch64-unknown-none`, and
#                                   `riscv64gc-unknown-none-elf`.
#   2. `four-way-ddc-zen5-parity` : compiles `admitter_nld1_cic_full.nssa` (`<= 16 KiB` x86-64) +
#                                   `admitter_npkg_v3.nssa` via `noble-lower`, verifies 4-way
#                                   bit-identical differential parity (`>= 266` unique cases,
#                                   `>= 5,000` live AMD Zen 5 `PROT_NONE` + poisoned-stack calls,
#                                   `0` mismatches, `0` ABI clobbers) across Clang-Stage0,
#                                   GCC-Stage0, Rust `noble-pcc-self`, and compiled `.nssa`, plus
#                                   explicit statement-digest match/mismatch & CIC forgery tests.
#   3. `verify-abi-minimal-bridge`: verifies `noble_verify_abi_admit_npkg_v3_minimal` C-ABI cutover
#                                   (NULL/len hygiene, alignment safety, mandatory `expected_statements`,
#                                   unconditional `DEV_CI_LMS_PUBKEY_BLAKE3` firewall, honest
#                                   `is_independent_kernel_verified == 0`) AND `#![no_std]`
#                                   `--no-default-features --features baremetal-panic-handler --release` check.
#   4. `ouroboros-verus-genesis`  : verifies Verus-proven `ouroboros_binding_core` via
#                                   `cargo --offline xtask verify-verus`, `compile_fail` doctests on
#                                   `tools/noble-pcc-self`, and `genesis_code_bound_e2e` code-bound
#                                   Genesis admission & fail-closed negative controls.
#   5. `ouroboros-lean-functor`   : verifies `NobleOuroborosDagFunctor` triple-kernel soundness
#                                   (`nix build --offline --no-link .#checks.x86_64-linux.lean-tk-ouroboros-dag-functor`
#                                   or pinned Lean 4.35 + `nanoda_bin` strict 8 MiB stack +
#                                   `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`).
#   6. `ouroboros-store-deploy`   : runs `noble-store-core` `compile_fail` doctests and
#                                   `ouroboros_self_host_e2e`, then deploys & audits a live 10-node
#                                   Noble Store Ouroboros DAG with Gen-1->Gen-2 `v_blake3` zero-reproof
#                                   hot-swap and 4-way fixed-point verification via
#                                   `noble ouroboros bootstrap` and `noble ouroboros verify`.
#
# Validate:
#   nickel typecheck workflows/noble-ddc-bootstrap.ncl
#   lattice --data-dir "$HOME/.cache/noble-v3-lattice-ddc" import workflows/noble-ddc-bootstrap.ncl
# Run:
#   lattice --data-dir "$HOME/.cache/noble-v3-lattice-ddc" run noble-ddc-bootstrap --allow-local-effects
let shared = import "./shared.ncl" in
let Workflow = shared.Workflow in

let gate_env = [
  { key = "NOBLE_REPO_ROOT", value = "." },
  {
    key = "NOBLE_RUST_BIN",
    value = "/nix/store/1yvh3d6y3fj3xk2dgwczrp1dj5svd92c-rust-default-1.96.0-nightly-2026-03-21/bin",
  },
  {
    key = "NOBLE_CLANG_RAW",
    value = "/nix/store/0skhb15j2szcq05929gs9m1dbpiydhb7-clang-21.1.8/bin/clang",
  },
  {
    key = "NOBLE_CLANG",
    value = "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang",
  },
  {
    key = "NOBLE_GCC",
    value = "/nix/store/kbw2j1vag664b3sj3rjwz9v53cqx87sb-gcc-wrapper-15.2.0/bin/gcc",
  },
  {
    key = "NOBLE_NM",
    value = "/nix/store/4yi6jj75bb5hhdzpzlxfyf69d35wsf2x-binutils-wrapper-2.44/bin/nm",
  },
  {
    key = "NOBLE_LLVM_NM",
    value = "/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin/llvm-nm",
  },
  {
    key = "NOBLE_LEAN_BIN",
    value = "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin",
  },
  { key = "NIX_BIN", value = "nix" },
] in

let run_stage = fun node_id timeout pipe_stdin script =>
  shared.shell_config node_id gate_env timeout pipe_stdin script
in

(
  {
    meta = {
      name = "noble-ddc-bootstrap",
      description = "Noble v3.0 Pillar #2 DDC + Ouroboros Self-Hosted Store bootstrap gate: 2-compiler Clang+GCC freestanding ISO C89 Stage0 (0 undef symbols), 4-way bit-identical DDC + Zen 5 PROT_NONE parity, < 1,500 prod LOC facade + bare-metal #![no_std] checks, noble-verify-abi minimal cutover bridge, Verus Genesis code-bound admission, Lean 4.35 triple-kernel NobleOuroborosDagFunctor, and live 10-node Noble Store Ouroboros deployment & Gen-1->Gen-2 v_blake3 zero-reproof hot-swap verification.",
      created = "2026-12-17T00:00:00Z",
      modified = "2026-12-24T00:00:00Z",
    },
    nodes = [
      shared.shell_node 0 "ddc-stage0-clang-gcc" 0 0 0,
      shared.shell_node 1 "facade-loc-and-baremetal" 0 1 4,
      shared.shell_node 2 "four-way-ddc-zen5-parity" 0 2 8,
      shared.shell_node 3 "verify-abi-minimal-bridge" 0 3 12,
      shared.shell_node 4 "ouroboros-verus-genesis" 0 4 16,
      shared.shell_node 5 "ouroboros-lean-functor" 0 5 20,
      shared.shell_node 6 "ouroboros-store-deploy" 0 6 24,
      shared.merge_node
        7
        "collect-ddc-bootstrap"
        1
        3
        [
          shared.port 30 "ddc_stage0" "any",
          shared.port 31 "facade_baremetal" "any",
          shared.port 32 "four_way_ddc" "any",
          shared.port 33 "minimal_bridge" "any",
          shared.port 34 "ouroboros_verus_genesis" "any",
          shared.port 35 "ouroboros_lean_functor" "any",
          shared.port 36 "ouroboros_store_deploy" "any",
        ]
        37,
      shared.shell_node 8 "evaluate-ddc-bootstrap" 2 3 40,
      shared.condition_node 9 "ddc-bootstrap-gate" 3 3 50 51 52,
      shared.shell_node 10 "ddc-bootstrap-pass" 4 2 60,
      shared.shell_node 11 "ddc-bootstrap-fail" 4 4 64,
    ],
    edges = [
      shared.edge 1 30,
      shared.edge 5 31,
      shared.edge 9 32,
      shared.edge 13 33,
      shared.edge 17 34,
      shared.edge 21 35,
      shared.edge 25 36,
      shared.edge 37 40,
      shared.edge 41 50,
      shared.edge 51 60,
      shared.edge 52 64,
    ],
    configs = [
      # Stage 0: 2-Compiler Diverse Double-Compiling (Clang + GCC) freestanding ISO C89 Stage0 core (0 undef symbols) + parity suite.
      run_stage 0 300 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        clang_raw="${NOBLE_CLANG_RAW:-clang}"
        clang_cc="${NOBLE_CLANG:-clang}"
        gcc_cc="${NOBLE_GCC:-gcc}"
        nm_bin="${NOBLE_NM:-nm}"
        llvm_nm="${NOBLE_LLVM_NM:-$nm_bin}"
        tmpdir="$(mktemp -d)"
        trap 'rm -rf "$tmpdir"' EXIT

        "$clang_raw" --version | head -n 1 >&2
        "$gcc_cc" --version | head -n 1 >&2

        NIX_HARDENING_ENABLE="" "$clang_raw" -std=c89 -pedantic-errors -Wall -Wextra -Werror \
          -ffreestanding -fno-builtin -fno-stack-protector -DSTAGE0_FREESTANDING \
          -c tools/noble-stage0-check/nld1_stage0_check.c -o "$tmpdir/core_clang.o" >&2
        undef_clang="$("$llvm_nm" -u "$tmpdir/core_clang.o")"
        if [ -n "$undef_clang" ]; then
          echo "ERROR: freestanding core_clang.o has undefined symbols: $undef_clang" >&2
          exit 1
        fi

        NIX_HARDENING_ENABLE="" "$gcc_cc" -std=c89 -pedantic-errors -Wall -Wextra -Werror \
          -ffreestanding -fno-builtin -fno-stack-protector -DSTAGE0_FREESTANDING \
          -c tools/noble-stage0-check/nld1_stage0_check.c -o "$tmpdir/core_gcc.o" >&2
        undef_gcc="$("$nm_bin" -u "$tmpdir/core_gcc.o")"
        if [ -n "$undef_gcc" ]; then
          echo "ERROR: freestanding core_gcc.o has undefined symbols: $undef_gcc" >&2
          exit 1
        fi

        "$clang_cc" -O2 -std=c89 -pedantic-errors -Wall -Wextra -Werror -DSTAGE0_NO_MAIN \
          tools/noble-stage0-check/nld1_stage0_check.c \
          tools/noble-stage0-check/test_stage0_parity.c -o "$tmpdir/parity_clang" >&2
        out_clang="$("$tmpdir/parity_clang" tests/npkg-conformance-v1)"
        printf 'clang_stage0: %s\n' "$out_clang" >&2
        case "$out_clang" in *STAGE0_PARITY_PASSED*failed=0*) ;; *) echo "clang Stage0 parity failed" >&2; exit 1 ;; esac

        "$gcc_cc" -O2 -std=c89 -pedantic-errors -Wall -Wextra -Werror -DSTAGE0_NO_MAIN \
          tools/noble-stage0-check/nld1_stage0_check.c \
          tools/noble-stage0-check/test_stage0_parity.c -o "$tmpdir/parity_gcc" >&2
        out_gcc="$("$tmpdir/parity_gcc" tests/npkg-conformance-v1)"
        printf 'gcc_stage0: %s\n' "$out_gcc" >&2
        case "$out_gcc" in *STAGE0_PARITY_PASSED*failed=0*) ;; *) echo "gcc Stage0 parity failed" >&2; exit 1 ;; esac

        printf 'ddc-stage0-clang-gcc-ok\n'
      "%,

      # Stage 1: Minimal facade LOC (< 1,500 prod LOC), zero-dep cargo tree, and offline bare-metal #![no_std] checks.
      run_stage 1 600 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        if [ -d "${NOBLE_RUST_BIN:-}" ]; then export PATH="$NOBLE_RUST_BIN:$PATH"; fi
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-v3-ddc}"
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
        cargo --offline test --manifest-path tools/noble-pcc-self/Cargo.toml \
          --test minimal_admitter_parity minimal_tcb_loc_and_zero_dep_gate -- --nocapture >&2
        printf 'facade-loc-baremetal-ok\n'
      "%,

      # Stage 2: 4-way DDC differential parity (Clang-Stage0 + GCC-Stage0 + Rust noble-pcc-self + Zen 5 PROT_NONE <= 16 KiB .nssa).
      run_stage 2 600 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        if [ -d "${NOBLE_RUST_BIN:-}" ]; then export PATH="$NOBLE_RUST_BIN:$PATH"; fi
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-v3-ddc}"
        cargo --offline test --manifest-path tools/noble-pcc-self/Cargo.toml \
          --test minimal_admitter_parity -- --nocapture >&2
        printf 'four-way-ddc-zen5-ok\n'
      "%,

      # Stage 3: Production runtime minimal-admitter C-ABI cutover bridge tests + bare-metal #![no_std] check.
      run_stage 3 600 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        if [ -d "${NOBLE_RUST_BIN:-}" ]; then export PATH="$NOBLE_RUST_BIN:$PATH"; fi
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-v3-ddc}"
        cargo --offline check --manifest-path tools/noble-verify-abi/Cargo.toml \
          --no-default-features --features baremetal-panic-handler --release >&2
        cargo --offline test --manifest-path tools/noble-verify-abi/Cargo.toml \
          --lib admit_minimal_bridge -- --nocapture >&2
        printf 'verify-abi-minimal-bridge-ok\n'
      "%,

      # Stage 4: Verus Genesis code-binding (`ouroboros_binding_core`) + `noble-pcc-self` compile_fail doctests & E2E tests.
      run_stage 4 900 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        if [ -d "${NOBLE_RUST_BIN:-}" ]; then export PATH="$NOBLE_RUST_BIN:$PATH"; fi
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-v3-ddc}"
        RUSTC_WRAPPER="" cargo --offline xtask verify-verus >&2
        RUSTC_WRAPPER="" cargo --offline test --manifest-path tools/noble-pcc-self/Cargo.toml --doc >&2
        RUSTC_WRAPPER="" cargo --offline test --manifest-path tools/noble-pcc-self/Cargo.toml \
          --test genesis_code_bound_e2e -- --nocapture >&2
        printf 'ouroboros-verus-genesis-ok\n'
      "%,

      # Stage 5: Lean 4.35 triple-kernel verification of `NobleOuroborosDagFunctor` (nanoda_bin 8 MiB + con-ron + leanchecker-paranoid).
      run_stage 5 900 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        nix_bin="${NIX_BIN:-nix}"
        if command -v "$nix_bin" >/dev/null 2>&1; then
          "$nix_bin" build --offline --no-link .#checks.x86_64-linux.lean-tk-ouroboros-dag-functor >&2
        else
          if [ -d "${NOBLE_LEAN_BIN:-}" ]; then export PATH="$NOBLE_LEAN_BIN:$PATH"; fi
          tmpdir="$(mktemp -d)"
          trap 'rm -rf "$tmpdir"' EXIT
          export LEAN_PATH="verification/gpu-lower/proofs:$tmpdir"
          lean -o "$tmpdir/NobleOuroborosDagFunctor.olean" \
            verification/gpu-lower/proofs/NobleOuroborosDagFunctor.lean >&2
          leanexport NobleOuroborosDagFunctor > "$tmpdir/NobleOuroborosDagFunctor.export"
          ( ulimit -s 8192 && nanoda_bin "$tmpdir/NobleOuroborosDagFunctor.export" ) >&2
          con-ron --verified --jobs=1 "$tmpdir/NobleOuroborosDagFunctor.export" >&2
          leanchecker-paranoid --fresh NobleOuroborosDagFunctor >&2
        fi
        printf 'ouroboros-lean-functor-ok\n'
      "%,

      # Stage 6: 10-node Noble Store Ouroboros deployment, Gen-1->Gen-2 v_blake3 zero-reproof hot-swap, & 4-way fixed-point verification.
      run_stage 6 900 false m%"
        set -eu
        cd "${NOBLE_REPO_ROOT:-.}"
        if [ -d "${NOBLE_RUST_BIN:-}" ]; then export PATH="$NOBLE_RUST_BIN:$PATH"; fi
        export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$HOME/.cache/noble-v3-ddc}"
        tmpdir="$(mktemp -d)"
        trap 'rm -rf "$tmpdir"' EXIT
        RUSTC_WRAPPER="" cargo --offline test -p noble-store-core --doc >&2
        RUSTC_WRAPPER="" cargo --offline test -p noble-store-core --test ouroboros_self_host_e2e -- --nocapture >&2
        RUSTC_WRAPPER="" cargo --offline run -p noble-tools --bin noble -- \
          ouroboros bootstrap --store-dir "$tmpdir/ouroboros-store" >&2
        RUSTC_WRAPPER="" cargo --offline run -p noble-tools --bin noble -- \
          ouroboros verify --store-dir "$tmpdir/ouroboros-store" >&2
        printf 'ouroboros-store-deploy-ok\n'
      "%,

      # Stage 7: Merge all seven upstream DDC + Ouroboros verification stages.
      shared.merge_config
        7
        [
          "ddc_stage0",
          "facade_baremetal",
          "four_way_ddc",
          "minimal_bridge",
          "ouroboros_verus_genesis",
          "ouroboros_lean_functor",
          "ouroboros_store_deploy",
        ],

      # Stage 8: Fail-closed gate evaluator.
      run_stage 8 60 true m%%"
        set -eu
        MERGED="$(cat)"
        for tag in \
          ddc-stage0-clang-gcc-ok \
          facade-loc-baremetal-ok \
          four-way-ddc-zen5-ok \
          verify-abi-minimal-bridge-ok \
          ouroboros-verus-genesis-ok \
          ouroboros-lean-functor-ok \
          ouroboros-store-deploy-ok; do
          case "$MERGED" in
            *"$tag"*) ;;
            *)
              echo "MISSING required DDC/Ouroboros bootstrap evidence tag: $tag" >&2
              printf '{"verdict":"GATE_FAIL","missing":"%s","passed":false}\n' "$tag"
              exit 0
              ;;
          esac
        done
        printf '{"verdict":"GATE_PASS","detail":"noble_ddc_ouroboros_bootstrap_all_seven_stages_verified","passed":true}\n'
      "%%,

      # Stage 9: Native Lattice condition branch.
      shared.condition_config 9 shared.fail_closed_branches,

      # Stage 10: Certified pass.
      run_stage 10 60 true m%"
        set -eu
        cat >&2
        printf 'NOBLE_DDC_BOOTSTRAP_GATE_PASSED\n'
      "%,

      # Stage 11: Fail-closed denial.
      run_stage 11 60 true m%"
        set -eu
        cat >&2
        echo "NOBLE_DDC_BOOTSTRAP_GATE_FAILED: missing or failed verification evidence" >&2
        exit 1
      "%,
    ],
  } | Workflow
)
