{
  description = "Noble: Proof-Carrying Code substrate, reloc-free .npkg toolchain, and verified ELF/Option B checker";

  inputs = {
    # Direct public GitHub inputs pinned to the exact revisions in `flake.lock` so any
    # external Linux user can evaluate and build with zero SSH keys while preserving
    # bit-for-bit offline `/nix/store` cache parity and deterministic `autoPatchelfHook`
    # output digests on the Lean 4.35.0 verifier closure.
    nixpkgs.url = "github:NixOS/nixpkgs/9cf7092bdd603554bd8b63c216e8943cf9b12512";
    rust-overlay = {
      url = "github:oxalica/rust-overlay/a1d497a9415999853809ba22a7959b1c36dc6554";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs =
    {
      self,
      nixpkgs,
      rust-overlay,
    }:
    let
      system = "x86_64-linux";
      nixpkgsRev = "9cf7092bdd603554bd8b63c216e8943cf9b12512";
      pkgs = import nixpkgs {
        inherit system;
        overlays = [ (import rust-overlay) ];
      };
      rust = pkgs.rust-bin.fromRustupToolchainFile ./rust-toolchain.toml;
      selectionPolicy = builtins.fromJSON (builtins.readFile ./policy/tool-selection.json);
      lean = import ./nix/lean-release.nix {
        inherit pkgs;
        selection = selectionPolicy;
      };
      # M4/Wave 19/Wave 20/Wave 22 Verifier Provenance Ledger:
      # Exact BLAKE3-256 (primary default) + SHA-256 (Nix compatibility) hashes enforced fail-closed
      # at runtime by `crates/noble-pcc/src/pcc_elf/toolchain.rs` (`PINNED_LEAN_435_*_BLAKE3` / `*_SHA256`).
      #
      # Content-Addressed BLAKE3-Primary Portability Model:
      # - Tool binaries (`lean`, `libleanshared.so`, `libInit_shared.so`, `leanexport`, `nanoda_bin`,
      #   `con-ron`, `leanchecker-paranoid`) are resolved portably in precedence order:
      #     explicit CLI/API path -> `$NOBLE_TOOLCHAIN_DIR/bin/<tool>` -> sibling `bin/<tool>` -> `PATH` -> Nix fallback.
      # - Every resolved binary and sibling `.so` MUST match its exact compiled-in BLAKE3-256 digest
      #   recorded in `nix/verifiers.nix`; any non-`/nix/store/` toolchain root is additionally enforced
      #   symlink-free, regular-file-only, and non-group/world-writable (`mode & 0o022 == 0`).
      # - Because `nix/lean-release.nix` applies `pkgs.autoPatchelfHook` from the pinned `nixpkgs`
      #   revision above, any `x86_64-linux` host building `.#lean` reproduces the exact store path and
      #   byte-for-byte patched binary hashes (unpatched upstream tarball hashes are also recorded in
      #   `verifierProvenance` for transparent ELF/Nix auditability).
      # - `brittonr/vermilion` is pinned to exact git commit `e73578c7cc307cfd333f506ac2b0ab063e3bdd3a`
      #   and enforced fail-closed by `scripts/verify-vermilion-core.sh` (unless `--allow-unpinned-vermilion`).
      verifiers = import ./nix/verifiers.nix {
        inherit pkgs lean nixpkgsRev;
        selection = selectionPolicy;
      };
      inherit (verifiers) verifierProvenance verifierProvenanceCheck;

      # Wave 17: Content-addressed prebuilt Lean 4.35 base `.olean` closure for Option B staging
      # (`crates/noble-pcc/src/release/base_olean_stage.rs`, `NOBLE_PCC_BASE_OLEANS_DIR`).
      # Inputs are strictly the pinned Lean 4.35 toolchain + exact base `.lean` source files so
      # unrelated Rust/doc edits never invalidate the cached `.olean` derivation.
      baseOleanModules = [
        "NobleMemSem"
        "X86_64MemSem"
        "X86_64LoopInv"
        "X86_64Avx2Sem"
        "X86_64Fnv1aSem"
        "X86_64MemEqSem"
        "X86_64CksumSem"
        "X86_64RespIndexSem"
        "X86_64CallLinkSem"
        "X86_64StoreWorldSem"
        "NobleRfc8439Sem"
      ];
      baseOleanSources = pkgs.runCommand "noble-base-olean-sources" { } ''
        mkdir -p "$out"
        ${builtins.concatStringsSep "\n" (
          map (m: ''cp "${./verification/gpu-lower/proofs + "/${m}.lean"}" "$out/${m}.lean"'') baseOleanModules
        )}
      '';
      nobleBaseOleans = pkgs.stdenvNoCC.mkDerivation {
        pname = "noble-base-oleans";
        version = selectionPolicy.lean.version;
        src = baseOleanSources;
        nativeBuildInputs = [
          lean
          pkgs.b3sum
          pkgs.coreutils
        ];
        dontConfigure = true;
        dontFixup = true;
        buildPhase = ''
          runHook preBuild
          LEAN_BIN="${lean}/bin/lean"
          LIB_SO="${lean}/lib/lean/libleanshared.so"
          LEAN_B3="$(b3sum --no-names "$LEAN_BIN")"
          LIB_B3="$(b3sum --no-names "$LIB_SO")"
          if [ "$LEAN_B3" != "${verifierProvenance.lean_release.binaries.lean.blake3}" ]; then
            echo "lean binary BLAKE3 mismatch: $LEAN_B3" >&2
            exit 1
          fi
          if [ "$LIB_B3" != "${verifierProvenance.lean_release.binaries.libleanshared.blake3}" ]; then
            echo "libleanshared BLAKE3 mismatch: $LIB_B3" >&2
            exit 1
          fi

          mkdir -p "$PWD/build_out"
          export LEAN_PATH="$PWD/build_out"
          compile_mod() {
            "$LEAN_BIN" -R "$PWD" -o "$PWD/build_out/$1.olean" "$PWD/$1.lean"
          }
          compile_mod NobleMemSem
          compile_mod X86_64MemSem
          compile_mod X86_64LoopInv
          compile_mod X86_64Avx2Sem & p1=$!
          compile_mod X86_64Fnv1aSem & p2=$!
          compile_mod X86_64CksumSem & p3=$!
          wait "$p1" "$p2" "$p3"
          compile_mod X86_64MemEqSem & p4=$!
          compile_mod X86_64RespIndexSem & p5=$!
          wait "$p4" "$p5"
          compile_mod X86_64CallLinkSem
          compile_mod X86_64StoreWorldSem
          compile_mod NobleRfc8439Sem
          runHook postBuild
        '';
        installPhase = ''
          runHook preInstall
          mkdir -p "$out"
          LEAN_SHA="${verifierProvenance.lean_release.binaries.lean.sha256}"
          LIB_SHA="${verifierProvenance.lean_release.binaries.libleanshared.sha256}"

          emit_closure() {
            local closure_b3="$1"
            shift
            local cache_key
            cache_key="$(printf '%s\0%s\0%s\0%s' "noble-optb-base-olean-stage/v1" "$LEAN_SHA" "$LIB_SHA" "$closure_b3" | b3sum --no-names -)"
            local dst="$out/$cache_key"
            mkdir -p "$dst"
            local sorted_fnames
            sorted_fnames="$(printf '%s.olean\n' "$@" | LC_ALL=C sort)"
            local manifest_pre
            manifest_pre="$(mktemp)"
            printf '%s\0%s\0%s\0%s\0%s\0%s\0' \
              "noble-optb-base-olean-manifest/v1" \
              "noble-optb-base-olean-stage-manifest/v1" \
              "$cache_key" \
              "$LEAN_SHA" \
              "$LIB_SHA" \
              "$closure_b3" > "$manifest_pre"

            local json_entries=""
            local first=1
            for fname in $sorted_fnames; do
              cp "$PWD/build_out/$fname" "$dst/$fname"
              chmod 0444 "$dst/$fname"
              local fsha
              fsha="$(sha256sum "$dst/$fname" | cut -d' ' -f1)"
              printf '%s\0%s\0' "$fname" "$fsha" >> "$manifest_pre"
              if [ "$first" -eq 0 ]; then
                json_entries="$json_entries,"
              fi
              first=0
              json_entries="$json_entries
    \"$fname\": \"$fsha\""
            done

            local manifest_b3
            manifest_b3="$(b3sum --no-names "$manifest_pre")"
            rm -f "$manifest_pre"

            cat > "$dst/base-oleans-manifest.json" <<EOF
{
  "schema": "noble-optb-base-olean-stage-manifest/v1",
  "cache_key": "$cache_key",
  "lean_binary_sha256": "$LEAN_SHA",
  "libleanshared_sha256": "$LIB_SHA",
  "base_closure_blake3": "$closure_b3",
  "olean_sha256": {$json_entries
  },
  "manifest_blake3": "$manifest_b3"
}
EOF
            chmod 0444 "$dst/base-oleans-manifest.json"
          }

          emit_closure "927364884b4f871cd5c7c67fe4c883d91ba0c2615bd9c7471c875b197cabae81" \
            NobleMemSem X86_64MemSem X86_64LoopInv X86_64Avx2Sem X86_64Fnv1aSem \
            X86_64MemEqSem X86_64CksumSem X86_64RespIndexSem X86_64CallLinkSem X86_64StoreWorldSem
          emit_closure "243d3e59b9ca49bd3f3f66a2756e7da082422b8334ef7deccbe8cfa968a77491" \
            NobleMemSem X86_64MemSem X86_64LoopInv X86_64Avx2Sem X86_64Fnv1aSem \
            X86_64MemEqSem X86_64CksumSem X86_64RespIndexSem X86_64CallLinkSem X86_64StoreWorldSem NobleRfc8439Sem
          runHook postInstall
        '';
      };
      rustPlatform = pkgs.makeRustPlatform {
        cargo = rust;
        rustc = rust;
      };
      noble-execd = rustPlatform.buildRustPackage {
        pname = "noble-execd";
        version = "0.1.0";
        src = self;
        cargoRoot = "tools/noble-execd";
        buildAndTestSubdir = "tools/noble-execd";
        cargoLock.lockFile = ./tools/noble-execd/Cargo.lock;
        postInstall = ''
          install -Dm0644 tools/noble-execd/packaging/noble-execd.service "$out/share/noble-execd/noble-execd.service"
          install -Dm0644 tools/noble-execd/packaging/noble-npkg.conf "$out/share/noble-execd/noble-npkg.conf"
        '';
        meta = {
          description = "Portable zero-kernel-patch .npkg execution daemon (noble-execd) and binfmt_misc handler (noble-exec)";
          mainProgram = "noble-execd";
        };
      };
      noble-agent-firewall = rustPlatform.buildRustPackage {
        pname = "noble-agent-firewall";
        version = "0.1.0";
        src = self;
        cargoRoot = "tools/noble-agent-firewall";
        buildAndTestSubdir = "tools/noble-agent-firewall";
        cargoLock.lockFile = ./tools/noble-agent-firewall/Cargo.lock;
        meta = {
          description = "Fail-closed JSON-RPC 2.0 MCP security proxy authenticated by proof-carrying .npkg policy bundles";
          mainProgram = "noble-agent-firewall";
        };
      };
      noble-pack = rustPlatform.buildRustPackage {
        pname = "noble-pack";
        version = "0.1.0";
        src = self;
        cargoRoot = "tools/noble-pack";
        buildAndTestSubdir = "tools/noble-pack";
        cargoLock.lockFile = ./tools/noble-pack/Cargo.lock;
        nativeCheckInputs = [ pkgs.bun ];
        meta = {
          description = "Single-file page-aligned proof-carrying .npkg container packer, inspector, SQL projector, and verifier";
          mainProgram = "noble-pack";
        };
      };
      noble-witness-check = rustPlatform.buildRustPackage {
        pname = "noble-witness-check";
        version = "0.1.0";
        src = self;
        cargoBuildFlags = [ "-p" "noble-witness-check" ];
        cargoLock.lockFile = ./Cargo.lock;
        doCheck = false;
        meta = {
          description = "Standalone zero-compiler-dependency Noble PCC witness, LMS manifest, .so, and .npkg verifier";
          mainProgram = "noble-witness-check";
        };
      };

      rust-tcb-lap-and-gates = rustPlatform.buildRustPackage {
        pname = "noble-rust-tcb-lap-and-gates";
        version = "0.1.0";
        src = self;
        cargoLock.lockFile = ./Cargo.lock;
        cargoBuildFlags = [
          "-p"
          "noble-lower"
          "-p"
          "noble-pcc"
          "-p"
          "noble-witness-check"
          "-p"
          "noble-ci-gates"
        ];
        nativeCheckInputs = [
          lean
          pkgs.python3
          pkgs.b3sum
          pkgs.git
        ];
        NOBLE_TOOLCHAIN_DIR = "${lean}";
        NOBLE_LEAN_BIN = "${lean}/bin/lean";
        NOBLE_REQUIRE_LEAN_DIFF = "1";
        NOBLE_PCC_BASE_OLEANS_DIR = "${nobleBaseOleans}";
        checkPhase = ''
          runHook preCheck

          export HOME="$TMPDIR/home"
          mkdir -p "$HOME"

          # Initialize a clean local git index over the tracked `.mjs` files inside the pure Nix sandbox
          # so `noble-ci-gates mjs-ratchet` (and its parity test) inspects the exact tracked `.mjs` set.
          git init -q
          find . -maxdepth 8 -not -path './target*' -not -path './.git*' -name '*.mjs' -exec git add -f -- {} +

          # Pre-stage the 10-module pinned StoreWorld base `.olean`s into writable `$TMPDIR` caches so
          # `x86_typed_differential` and `witness_check_cli` reuse the verified base closure.
          BASE_CACHE_DIR="$(find "${nobleBaseOleans}" -mindepth 1 -maxdepth 1 -type d | LC_ALL=C sort | head -n 1)"
          if [ -n "$BASE_CACHE_DIR" ]; then
            export NOBLE_LEAN_OLEAN_DIR="$TMPDIR/x86-diff-oleans"
            SW_WITNESS_CACHE="$TMPDIR/noble-witness-sw-base-cache-927364884b4f871c"
            mkdir -p "$NOBLE_LEAN_OLEAN_DIR" "$SW_WITNESS_CACHE"
            for mod in NobleMemSem X86_64MemSem X86_64LoopInv X86_64Avx2Sem X86_64Fnv1aSem \
                       X86_64MemEqSem X86_64CksumSem X86_64RespIndexSem X86_64CallLinkSem X86_64StoreWorldSem; do
              cp "$BASE_CACHE_DIR/$mod.olean" "$NOBLE_LEAN_OLEAN_DIR/$mod.olean"
              cp "$BASE_CACHE_DIR/$mod.olean" "$SW_WITNESS_CACHE/$mod.olean"
            done
            chmod 0644 "$NOBLE_LEAN_OLEAN_DIR"/*.olean "$SW_WITNESS_CACHE"/*.olean
          fi

          # Expose compiled release binaries under `target/release` as well as the triple target dir.
          TARGET_TRIPLE="${pkgs.stdenv.hostPlatform.rust.rustcTargetSpec}"
          RELEASE_DIR="target/$TARGET_TRIPLE/release"
          mkdir -p target/release
          for bin in noble-lower noble-pcc noble-witness-check noble-ci-gates; do
            if [ -x "$RELEASE_DIR/$bin" ] && [ ! -e "target/release/$bin" ]; then
              ln -s "$PWD/$RELEASE_DIR/$bin" "target/release/$bin"
            fi
          done

          echo "=== [1/6] cargo test: TCB cores, witness-check, ci-gates ==="
          cargo test --offline --frozen --release --target "$TARGET_TRIPLE" \
            -p noble-pcc-elf-core \
            -p noble-pcc-core \
            -p noble-ssa-ast \
            -p noble-verify-core \
            -p noble-store-core \
            -p noble-embed \
            -p noble-witness-check \
            -p noble-ci-gates

          echo "=== [2/6] cargo test: Adapted LAP + live Lean 4.35 X86_64EncodingDiff ==="
          cargo test --offline --frozen --release --target "$TARGET_TRIPLE" \
            -p noble-lower --test x86_typed_differential

          GATES_BIN="$PWD/$RELEASE_DIR/noble-ci-gates"
          LOWER_BIN="$PWD/$RELEASE_DIR/noble-lower"

          echo "=== [3/6] noble-ci-gates check-tcb-rule-ledger ==="
          "$GATES_BIN" check-tcb-rule-ledger

          echo "=== [4/6] noble-ci-gates lean-core-uniqueness ==="
          "$GATES_BIN" lean-core-uniqueness

          echo "=== [5/6] noble-ci-gates tcb-footprint-report ==="
          "$GATES_BIN" tcb-footprint-report --json > "$TMPDIR/tcb-footprint.json"
          head -c 400 "$TMPDIR/tcb-footprint.json"
          echo

          echo "=== [6/6] noble-ci-gates baseline-manifest --check ==="
          "$GATES_BIN" baseline-manifest --check --noble-lower "$LOWER_BIN"

          runHook postCheck
        '';
        meta = {
          description = "Offline Rust TCB core tests, Adapted LAP + live Lean 4.35 encoding differential, and noble-ci-gates proof check";
        };
      };

      tcb-hygiene-and-zero-posix = pkgs.stdenvNoCC.mkDerivation {
        pname = "noble-tcb-hygiene-and-zero-posix";
        version = "0.1.0";
        src = self;
        nativeBuildInputs = [
          pkgs.python3
          pkgs.git
          pkgs.llvmPackages_21.clang-unwrapped
          pkgs.coreutils
          pkgs.gnugrep
          pkgs.findutils
        ];
        dontConfigure = true;
        dontFixup = true;
        buildPhase = ''
          runHook preBuild

          export HOME="$TMPDIR/home"
          mkdir -p "$HOME"
          WORK="$TMPDIR/repo"
          cp -a "$src" "$WORK"
          chmod -R u+w "$WORK"
          patchShebangs "$WORK/scripts"
          cd "$WORK"

          # Create a clean git index over the flake source tree so `git ls-files '*.mjs'`
          # executes identically inside Nix's pure sandbox.
          git init -q
          git add -A

          export NOBLE_FREESTANDING_CLANG="${pkgs.llvmPackages_21.clang-unwrapped}/bin/clang"

          echo "=== [1/2] ./scripts/check-tcb-hygiene.sh ==="
          bash ./scripts/check-tcb-hygiene.sh | tee "$TMPDIR/tcb-hygiene.log"

          echo "=== [2/2] Multi-target freestanding C99 zero-POSIX compile check ==="
          for tgt in x86_64-unknown-none aarch64-unknown-none wasm32-unknown-unknown; do
            "$NOBLE_FREESTANDING_CLANG" \
              -ffreestanding -nostdlib -std=c99 -Wall -Wextra -Werror \
              -DNOBLE_FREESTANDING_TEST -Itools/noble-pack/include \
              -target "$tgt" -c examples/ff-consumer-demo/test_freestanding_npkg.c \
              -o "$TMPDIR/test_freestanding_npkg.$tgt.o"
            echo "[FREESTANDING C99 PASS] $tgt" | tee -a "$TMPDIR/tcb-hygiene.log"
          done

          runHook postBuild
        '';
        installPhase = ''
          runHook preInstall
          mkdir -p "$out"
          cp "$TMPDIR/tcb-hygiene.log" "$out/tcb-hygiene-and-zero-posix.log"
          runHook postInstall
        '';
        meta = {
          description = "Static TCB hygiene gates (12/12) and 3-target freestanding C99 zero-POSIX compile check";
        };
      };

      lean-triple-kernel-master = pkgs.stdenvNoCC.mkDerivation {
        pname = "noble-lean-triple-kernel-master";
        version = selectionPolicy.lean.version;
        src = ./verification/gpu-lower/proofs;
        nativeBuildInputs = [
          lean
          pkgs.python3
          pkgs.coreutils
          pkgs.gnugrep
        ];
        dontConfigure = true;
        dontFixup = true;
        buildPhase = ''
          runHook preBuild

          export PATH="${lean}/bin:$PATH"
          PROOFS_DIR="$TMPDIR/proofs"
          OLEANS_DIR="$TMPDIR/oleans"
          WORK_DIR="$TMPDIR/work"
          mkdir -p "$PROOFS_DIR" "$OLEANS_DIR" "$WORK_DIR"
          cp "$src"/*.lean "$PROOFS_DIR/"
          chmod 0644 "$PROOFS_DIR"/*.lean

          echo "=== [1/5] Cold-building NobleSystemMasterE2E full transitive closure in parallel ==="
          python3 - "$PROOFS_DIR" "$OLEANS_DIR" "${lean}/bin/lean" <<'PY'
import concurrent.futures
import os
import re
import subprocess
import sys
import time

proofs_dir, oleans_dir, lean_bin = sys.argv[1:4]
root_mod = "NobleSystemMasterE2E"
imports_re = re.compile(r'^\s*import\s+([A-Za-z0-9_.\']+)', re.MULTILINE)

deps_map: dict[str, set[str]] = {}

def visit(mod: str) -> None:
    if mod in deps_map:
        return
    path = os.path.join(proofs_dir, f"{mod}.lean")
    if not os.path.isfile(path):
        raise SystemExit(f"ERROR: missing local Lean module {path}")
    src = open(path, encoding="utf-8").read()
    local_deps = set()
    for m in imports_re.finditer(src):
        d = m.group(1)
        if os.path.isfile(os.path.join(proofs_dir, f"{d}.lean")):
            local_deps.add(d)
    deps_map[mod] = local_deps
    for d in sorted(local_deps):
        visit(d)

visit(root_mod)

# Compute reverse deps and critical-path height (for scheduling longest chains first).
rdeps: dict[str, list[str]] = {m: [] for m in deps_map}
for m, ds in deps_map.items():
    for d in ds:
        rdeps[d].append(m)

height: dict[str, int] = {}
def calc_height(m: str, stack: set[str]) -> int:
    if m in height:
        return height[m]
    if m in stack:
        raise SystemExit(f"ERROR: cyclic Lean import involving {m}")
    stack.add(m)
    h = 1 + max((calc_height(p, stack) for p in rdeps[m]), default=0)
    stack.remove(m)
    height[m] = h
    return h

for m in deps_map:
    calc_height(m, set())

remaining_deps = {m: set(ds) for m, ds in deps_map.items()}
ready = sorted([m for m, ds in remaining_deps.items() if not ds], key=lambda x: (-height[x], x))

env_cores = int(os.environ.get("NIX_BUILD_CORES", "0") or "0")
cpu_cores = os.cpu_count() or 4
max_workers = max(1, min(env_cores if env_cores > 0 else cpu_cores, 12))
print(f"Building {len(deps_map)} Lean modules cold with max_workers={max_workers}...", flush=True)

t0 = time.monotonic()
completed = 0
total = len(deps_map)

def build_mod(mod: str) -> tuple[str, float]:
    mt0 = time.monotonic()
    out_olean = os.path.join(oleans_dir, f"{mod}.olean")
    src_lean = os.path.join(proofs_dir, f"{mod}.lean")
    env = os.environ.copy()
    env["LEAN_PATH"] = oleans_dir
    proc = subprocess.run(
        [lean_bin, "-R", proofs_dir, "-o", out_olean, src_lean],
        env=env,
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        sys.stderr.write(f"ERROR compiling {mod}.lean (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}\n")
        raise RuntimeError(f"Lean compile failed for {mod}")
    return mod, time.monotonic() - mt0

with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
    in_flight: dict[concurrent.futures.Future, str] = {}
    while ready or in_flight:
        while ready and len(in_flight) < max_workers:
            m = ready.pop(0)
            in_flight[pool.submit(build_mod, m)] = m
        done, _ = concurrent.futures.wait(in_flight, return_when=concurrent.futures.FIRST_COMPLETED)
        for fut in done:
            in_flight.pop(fut)
            mod, dt = fut.result()
            completed += 1
            print(f"  [{completed:2d}/{total}] {mod}.olean ({dt:.1f}s)", flush=True)
            newly_ready = []
            for parent in rdeps[mod]:
                remaining_deps[parent].remove(mod)
                if not remaining_deps[parent]:
                    newly_ready.append(parent)
            if newly_ready:
                ready.extend(newly_ready)
                ready.sort(key=lambda x: (-height[x], x))

if completed != total:
    raise SystemExit(f"ERROR: built {completed}/{total} modules (dependency graph incomplete)")
print(f"Cold-built all {total} modules cleanly in {time.monotonic() - t0:.1f}s", flush=True)
PY

          MASTER_THEOREMS=(
            "NobleSystemMasterE2E.proof_chain_vertical_4stage_sound_and_bound"
            "NobleSystemMasterE2E.layer1_spec_to_admitted_bytes_sound"
            "NobleSystemMasterE2E.layer2_linked_inclusive_ct_sound"
            "NobleSystemMasterE2E.layer3_proof_chain_algebra_sound"
            "NobleSystemMasterE2E.layer4_zero_trust_auto_opt_sound"
            "NobleSystemMasterE2E.layer5_hw_isolation_dma_hardening_sound"
            "NobleSystemMasterE2E.noble_system_master_e2e_sound"
            "NobleSystemMasterE2E.noble_system_master_e2e_nonvacuous"
          )

          echo "=== [2/5] Exhaustive #print axioms + Lean.collectAxioms audit ==="
          AX_LEAN="$WORK_DIR/AuditMasterAxioms.lean"
          {
            echo "import Lean"
            echo "import NobleSystemMasterE2E"
            for thm in "''${MASTER_THEOREMS[@]}"; do
              echo "#print axioms $thm"
            done
            cat <<'LEAN'
open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `NobleSystemMasterE2E
    | throwError "ERROR: NobleSystemMasterE2E module missing from environment"
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let names := env.header.moduleData[idx.toNat]!.constNames
  let mut checked : Nat := 0
  for n in names do
    if let some info := env.find? n then
      match info with
      | .thmInfo _ | .defnInfo _ =>
        let axioms ← collectAxioms n
        for ax in axioms do
          if !allowed.contains ax then
            throwError "FORBIDDEN AXIOM {ax} in declaration {n}"
        checked := checked + 1
      | _ => pure ()
  if checked < 8 then
    throwError "ERROR: unexpectedly low checked declaration count: {checked}"
  IO.println s!"COLLECT_AXIOMS_EXHAUSTIVE_OK declarations={checked}"
LEAN
          } > "$AX_LEAN"

          AX_OUT="$WORK_DIR/axioms.out"
          LEAN_PATH="$OLEANS_DIR" "${lean}/bin/lean" -R "$WORK_DIR" "$AX_LEAN" > "$AX_OUT" 2>&1 || {
            cat "$AX_OUT" >&2
            exit 1
          }
          cat "$AX_OUT"

          python3 - "$AX_OUT" "''${MASTER_THEOREMS[@]}" <<'PY'
import re, sys

out_path = sys.argv[1]
expected = set(sys.argv[2:])
allowed = {"propext", "Classical.choice", "Quot.sound"}

text = open(out_path, encoding="utf-8").read()
exhaustive_match = re.search(r'^COLLECT_AXIOMS_EXHAUSTIVE_OK declarations=([1-9][0-9]*)$', text, re.MULTILINE)
if not exhaustive_match:
    raise SystemExit(f"ERROR: missing COLLECT_AXIOMS_EXHAUSTIVE_OK sentinel:\n{text}")

cleaned = re.sub(r'^COLLECT_AXIOMS_EXHAUSTIVE_OK declarations=[0-9]+\n?', "", text, flags=re.MULTILINE)
record = re.compile(r"'([^\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])")
seen = set()
pos = 0
for match in record.finditer(cleaned):
    thm, names = match.groups()
    if cleaned[pos:match.start()].strip() or thm in seen or thm not in expected:
        raise SystemExit(f"ERROR: unexpected or duplicate axiom record: {cleaned[pos:match.end()]}")
    pos = match.end()
    seen.add(thm)
    if names is not None:
        bad = set(a.strip() for a in names.split(",")) - allowed
        if bad:
            raise SystemExit(f"ERROR: theorem `{thm}` uses forbidden axiom(s): {sorted(bad)}")
if cleaned[pos:].strip():
    raise SystemExit(f"ERROR: unexpected trailing axiom output: {cleaned[pos:]}")
missing = sorted(expected - seen)
if missing:
    raise SystemExit(f"ERROR: missing #print axioms output for: {missing}")
print(f"[AXIOMS PASS] {len(expected)} master theorems + {exhaustive_match.group(1)} exhaustive declarations strictly ⊆ {sorted(allowed)}")
PY

          echo "=== [3/5] Exporting NobleSystemMasterE2E via leanexport ==="
          EXPORT_FILE="$WORK_DIR/NobleSystemMasterE2E.export.ndjson"
          LEAN_PATH="$OLEANS_DIR" "${lean}/bin/leanexport" NobleSystemMasterE2E -- "''${MASTER_THEOREMS[@]}" > "$EXPORT_FILE"
          if [ ! -s "$EXPORT_FILE" ]; then
            echo "ERROR: leanexport produced empty output for NobleSystemMasterE2E" >&2
            exit 1
          fi
          EXPORT_BYTES="$(wc -c < "$EXPORT_FILE" | tr -d '[:space:]')"
          echo "Exported NobleSystemMasterE2E.export.ndjson ($EXPORT_BYTES bytes)"

          echo "=== [4/5] Running all 3 independent kernels in parallel ==="
          NANODA_CFG="$WORK_DIR/nanoda.json"
          NANODA_OUT="$WORK_DIR/nanoda.out"
          CONRON_OUT="$WORK_DIR/con_ron.out"
          CONRON_ERR="$WORK_DIR/con_ron.err"
          PARANOID_OUT="$WORK_DIR/paranoid.out"

          cat > "$NANODA_CFG" <<EOF
{
  "export_file_path": "$EXPORT_FILE",
  "use_stdin": false,
  "num_threads": 1,
  "stack_size_bytes": 8388608,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "unsafe_permit_all_axioms": false,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true,
  "pp_to_stdout": true
}
EOF

          (
            ulimit -s 8192
            "${lean}/bin/nanoda_bin" "$NANODA_CFG"
          ) > "$NANODA_OUT" 2>&1 &
          PID_NANODA=$!

          "${lean}/bin/con-ron" --verified --jobs=1 "$EXPORT_FILE" > "$CONRON_OUT" 2> "$CONRON_ERR" &
          PID_CONRON=$!

          LEAN_PATH="$OLEANS_DIR" "${lean}/bin/leanchecker-paranoid" --fresh --verbose NobleSystemMasterE2E > "$PARANOID_OUT" 2>&1 &
          PID_PARANOID=$!

          FAIL_K=0
          if ! wait "$PID_NANODA"; then
            echo "ERROR: nanoda_bin failed:" >&2
            cat "$NANODA_OUT" >&2
            FAIL_K=1
          fi
          if ! wait "$PID_CONRON"; then
            echo "ERROR: con-ron --verified failed:" >&2
            cat "$CONRON_ERR" >&2
            cat "$CONRON_OUT" >&2
            FAIL_K=1
          fi
          if ! wait "$PID_PARANOID"; then
            echo "ERROR: leanchecker-paranoid --fresh failed:" >&2
            cat "$PARANOID_OUT" >&2
            FAIL_K=1
          fi
          if [ "$FAIL_K" -ne 0 ]; then
            exit 1
          fi

          echo "=== [5/5] Validating triple-kernel verdicts fail-closed ==="
          if ! grep -qE 'Checked [1-9][0-9]* declarations with no errors' "$NANODA_OUT"; then
            echo "ERROR: nanoda_bin (8 MiB stack) missing success sentinel:" >&2
            cat "$NANODA_OUT" >&2
            exit 1
          fi
          NANODA_LINE="$(grep -E 'Checked [1-9][0-9]* declarations with no errors' "$NANODA_OUT" | tail -n 1)"
          echo "[nanoda_bin 8 MiB PASS] $NANODA_LINE"

          if [ -s "$CONRON_ERR" ]; then
            BAD_ERR="$(grep -vE '^con-ron: [1-9][0-9]* declarations? hoisted ahead of the pinned Nat operations they ground: ' "$CONRON_ERR" || true)"
            if [ -n "$BAD_ERR" ]; then
              echo "ERROR: con-ron --verified emitted unexpected stderr:" >&2
              cat "$CONRON_ERR" >&2
              exit 1
            fi
          fi
          CONRON_LINES="$(wc -l < "$CONRON_OUT" | tr -d '[:space:]')"
          CONRON_LINE="$(cat "$CONRON_OUT")"
          if [ "$CONRON_LINES" -ne 1 ] || ! printf '%s\n' "$CONRON_LINE" | grep -qE '^con-ron: accepted [1-9][0-9]* declarations \(--verified\)$'; then
            echo "ERROR: unexpected con-ron --verified verdict: $CONRON_LINE" >&2
            exit 1
          fi
          echo "[con-ron --verified PASS] $CONRON_LINE"

          if ! grep -qF "replaying NobleSystemMasterE2E with --fresh" "$PARANOID_OUT"; then
            echo "ERROR: leanchecker-paranoid missing expected replay sentinel:" >&2
            cat "$PARANOID_OUT" >&2
            exit 1
          fi
          echo "[leanchecker-paranoid --fresh PASS] NobleSystemMasterE2E verified"

          {
            echo "TRIPLE_KERNEL_MASTER_PASS"
            echo "module=NobleSystemMasterE2E"
            echo "export_bytes=$EXPORT_BYTES"
            echo "nanoda_8mib=$NANODA_LINE"
            echo "con_ron=$CONRON_LINE"
            echo "leanchecker_paranoid=replaying NobleSystemMasterE2E with --fresh"
            cat "$AX_OUT"
          } > "$WORK_DIR/receipt.log"

          runHook postBuild
        '';
        installPhase = ''
          runHook preInstall
          mkdir -p "$out"
          cp "$TMPDIR/work/receipt.log" "$out/lean-triple-kernel-master.log"
          runHook postInstall
        '';
        meta = {
          description = "Cold Lean 4.35 build of NobleSystemMasterE2E closure + exhaustive axiom audit + triple independent kernel verification (nanoda_bin 8 MiB, con-ron --verified, leanchecker-paranoid --fresh)";
        };
      };

      lean-triple-kernel-universal = pkgs.stdenvNoCC.mkDerivation {
        pname = "noble-lean-triple-kernel-universal";
        version = selectionPolicy.lean.version;
        src = ./verification/gpu-lower/proofs;
        nativeBuildInputs = [
          lean
          pkgs.python3
          pkgs.coreutils
          pkgs.gnugrep
        ];
        dontConfigure = true;
        dontFixup = true;
        buildPhase = ''
          runHook preBuild

          export PATH="${lean}/bin:$PATH"
          PROOFS_DIR="$TMPDIR/proofs"
          OLEANS_DIR="$TMPDIR/oleans"
          WORK_DIR="$TMPDIR/work"
          mkdir -p "$PROOFS_DIR" "$OLEANS_DIR" "$WORK_DIR"
          cp "$src"/*.lean "$PROOFS_DIR/"
          chmod 0644 "$PROOFS_DIR"/*.lean

          echo "=== [1/4] Cold-building Universal Parsers + LitFind + AEAD transitive closures in parallel ==="
          python3 - "$PROOFS_DIR" "$OLEANS_DIR" "${lean}/bin/lean" \
            NobleFullParserUniversal NobleLitFindFirstMatch NobleAeadUniversalE2E <<'PY'
import concurrent.futures
import os
import re
import subprocess
import sys
import time

proofs_dir, oleans_dir, lean_bin = sys.argv[1:4]
root_mods = sys.argv[4:]
imports_re = re.compile(r'^\s*import\s+([A-Za-z0-9_.\']+)', re.MULTILINE)

deps_map: dict[str, set[str]] = {}

def visit(mod: str) -> None:
    if mod in deps_map:
        return
    path = os.path.join(proofs_dir, f"{mod}.lean")
    if not os.path.isfile(path):
        raise SystemExit(f"ERROR: missing local Lean module {path}")
    src = open(path, encoding="utf-8").read()
    local_deps = set()
    for m in imports_re.finditer(src):
        d = m.group(1)
        if os.path.isfile(os.path.join(proofs_dir, f"{d}.lean")):
            local_deps.add(d)
    deps_map[mod] = local_deps
    for d in sorted(local_deps):
        visit(d)

for root_mod in root_mods:
    visit(root_mod)

rdeps: dict[str, list[str]] = {m: [] for m in deps_map}
for m, ds in deps_map.items():
    for d in ds:
        rdeps[d].append(m)

height: dict[str, int] = {}
def calc_height(m: str, stack: set[str]) -> int:
    if m in height:
        return height[m]
    if m in stack:
        raise SystemExit(f"ERROR: cyclic Lean import involving {m}")
    stack.add(m)
    h = 1 + max((calc_height(p, stack) for p in rdeps[m]), default=0)
    stack.remove(m)
    height[m] = h
    return h

for m in deps_map:
    calc_height(m, set())

remaining_deps = {m: set(ds) for m, ds in deps_map.items()}
ready = sorted([m for m, ds in remaining_deps.items() if not ds], key=lambda x: (-height[x], x))

env_cores = int(os.environ.get("NIX_BUILD_CORES", "0") or "0")
cpu_cores = os.cpu_count() or 4
max_workers = max(1, min(env_cores if env_cores > 0 else cpu_cores, 12))
print(f"Building {len(deps_map)} Lean modules cold for {root_mods} with max_workers={max_workers}...", flush=True)

t0 = time.monotonic()
completed = 0
total = len(deps_map)

def build_mod(mod: str) -> tuple[str, float]:
    mt0 = time.monotonic()
    out_olean = os.path.join(oleans_dir, f"{mod}.olean")
    src_lean = os.path.join(proofs_dir, f"{mod}.lean")
    env = os.environ.copy()
    env["LEAN_PATH"] = oleans_dir
    proc = subprocess.run(
        [lean_bin, "-R", proofs_dir, "-o", out_olean, src_lean],
        env=env,
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        sys.stderr.write(f"ERROR compiling {mod}.lean (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}\n")
        raise RuntimeError(f"Lean compile failed for {mod}")
    return mod, time.monotonic() - mt0

with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
    in_flight: dict[concurrent.futures.Future, str] = {}
    while ready or in_flight:
        while ready and len(in_flight) < max_workers:
            m = ready.pop(0)
            in_flight[pool.submit(build_mod, m)] = m
        done, _ = concurrent.futures.wait(in_flight, return_when=concurrent.futures.FIRST_COMPLETED)
        for fut in done:
            in_flight.pop(fut)
            mod, dt = fut.result()
            completed += 1
            print(f"  [{completed:2d}/{total}] {mod}.olean ({dt:.1f}s)", flush=True)
            newly_ready = []
            for parent in rdeps[mod]:
                remaining_deps[parent].remove(mod)
                if not remaining_deps[parent]:
                    newly_ready.append(parent)
            if newly_ready:
                ready.extend(newly_ready)
                ready.sort(key=lambda x: (-height[x], x))

if completed != total:
    raise SystemExit(f"ERROR: built {completed}/{total} modules (dependency graph incomplete)")
print(f"Cold-built all {total} modules cleanly in {time.monotonic() - t0:.1f}s", flush=True)
PY

          verify_universal_module() {
            local mod="$1"
            shift
            local thms=("$@")
            local mdir="$WORK_DIR/$mod"
            mkdir -p "$mdir"

            echo "=== [2/4] Exhaustive Lean.collectAxioms + #print axioms audit: $mod ==="
            local ax_lean="$mdir/AuditAxioms.lean"
            {
              echo "import Lean"
              echo "import $mod"
              for thm in "''${thms[@]}"; do
                echo "#print axioms $thm"
              done
              cat <<LEAN
open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? \`$mod
    | throwError "ERROR: $mod module missing from environment"
  let allowed : List Name := [\`propext, \`Classical.choice, \`Quot.sound]
  let names := env.header.moduleData[idx.toNat]!.constNames
  let mut checked : Nat := 0
  for n in names do
    if let some info := env.find? n then
      match info with
      | .thmInfo _ | .defnInfo _ =>
        let axioms ← collectAxioms n
        for ax in axioms do
          if !allowed.contains ax then
            throwError "FORBIDDEN AXIOM {ax} in declaration {n}"
        checked := checked + 1
      | _ => pure ()
  if checked < 10 then
    throwError "ERROR: unexpectedly low checked declaration count for $mod: {checked}"
  IO.println s!"COLLECT_AXIOMS_EXHAUSTIVE_OK module=$mod declarations={checked}"
LEAN
            } > "$ax_lean"

            local ax_out="$mdir/axioms.out"
            LEAN_PATH="$OLEANS_DIR" "${lean}/bin/lean" -R "$mdir" "$ax_lean" > "$ax_out" 2>&1 || {
              cat "$ax_out" >&2
              exit 1
            }
            cat "$ax_out"

            python3 - "$ax_out" "$mod" "''${thms[@]}" <<'PY'
import re, sys

out_path = sys.argv[1]
mod_name = sys.argv[2]
expected = set(sys.argv[3:])
allowed = {"propext", "Classical.choice", "Quot.sound"}

text = open(out_path, encoding="utf-8").read()
pat = rf'^COLLECT_AXIOMS_EXHAUSTIVE_OK module={re.escape(mod_name)} declarations=([1-9][0-9]*)$'
exhaustive_match = re.search(pat, text, re.MULTILINE)
if not exhaustive_match:
    raise SystemExit(f"ERROR: missing COLLECT_AXIOMS_EXHAUSTIVE_OK sentinel for {mod_name}:\n{text}")

cleaned = re.sub(pat + r'\n?', "", text, flags=re.MULTILINE)
record = re.compile(r"'([^\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])")
seen = set()
pos = 0
for match in record.finditer(cleaned):
    thm, names = match.groups()
    if cleaned[pos:match.start()].strip() or thm in seen or thm not in expected:
        raise SystemExit(f"ERROR: unexpected or duplicate axiom record: {cleaned[pos:match.end()]}")
    pos = match.end()
    seen.add(thm)
    if names is not None:
        bad = set(a.strip() for a in names.split(",")) - allowed
        if bad:
            raise SystemExit(f"ERROR: theorem `{thm}` uses forbidden axiom(s): {sorted(bad)}")
if cleaned[pos:].strip():
    raise SystemExit(f"ERROR: unexpected trailing axiom output: {cleaned[pos:]}")
missing = sorted(expected - seen)
if missing:
    raise SystemExit(f"ERROR: missing #print axioms output for: {missing}")
print(f"[AXIOMS PASS] {mod_name}: {len(expected)} flagship theorems + {exhaustive_match.group(1)} exhaustive declarations strictly ⊆ {sorted(allowed)}")
PY

            echo "=== [3/4] Exporting $mod via leanexport ==="
            local export_file="$mdir/$mod.export.ndjson"
            LEAN_PATH="$OLEANS_DIR" "${lean}/bin/leanexport" "$mod" -- "''${thms[@]}" > "$export_file"
            if [ ! -s "$export_file" ]; then
              echo "ERROR: leanexport produced empty output for $mod" >&2
              exit 1
            fi
            local export_bytes
            export_bytes="$(wc -c < "$export_file" | tr -d '[:space:]')"
            echo "Exported $mod.export.ndjson ($export_bytes bytes)"

            echo "=== [4/4] Triple independent kernels (nanoda 8 MiB + con-ron + leanchecker-paranoid): $mod ==="
            local nanoda_cfg="$mdir/nanoda.json"
            local nanoda_out="$mdir/nanoda.out"
            local conron_out="$mdir/con_ron.out"
            local conron_err="$mdir/con_ron.err"
            local paranoid_out="$mdir/paranoid.out"

            cat > "$nanoda_cfg" <<EOF
{
  "export_file_path": "$export_file",
  "use_stdin": false,
  "num_threads": 1,
  "stack_size_bytes": 8388608,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "unsafe_permit_all_axioms": false,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true,
  "pp_to_stdout": true
}
EOF

            (
              ulimit -s 8192
              "${lean}/bin/nanoda_bin" "$nanoda_cfg"
            ) > "$nanoda_out" 2>&1 &
            local pid_nanoda=$!

            "${lean}/bin/con-ron" --verified --jobs=1 "$export_file" > "$conron_out" 2> "$conron_err" &
            local pid_conron=$!

            LEAN_PATH="$OLEANS_DIR" "${lean}/bin/leanchecker-paranoid" --fresh --verbose "$mod" > "$paranoid_out" 2>&1 &
            local pid_paranoid=$!

            local fail_k=0
            if ! wait "$pid_nanoda"; then
              echo "ERROR: nanoda_bin failed for $mod:" >&2
              cat "$nanoda_out" >&2
              fail_k=1
            fi
            if ! wait "$pid_conron"; then
              echo "ERROR: con-ron --verified failed for $mod:" >&2
              cat "$conron_err" >&2
              cat "$conron_out" >&2
              fail_k=1
            fi
            if ! wait "$pid_paranoid"; then
              echo "ERROR: leanchecker-paranoid --fresh failed for $mod:" >&2
              cat "$paranoid_out" >&2
              fail_k=1
            fi
            if [ "$fail_k" -ne 0 ]; then
              exit 1
            fi

            if ! grep -qE 'Checked [1-9][0-9]* declarations with no errors' "$nanoda_out"; then
              echo "ERROR: nanoda_bin (8 MiB stack) missing success sentinel for $mod:" >&2
              cat "$nanoda_out" >&2
              exit 1
            fi
            local nanoda_line
            nanoda_line="$(grep -E 'Checked [1-9][0-9]* declarations with no errors' "$nanoda_out" | tail -n 1)"
            echo "[$mod nanoda_bin 8 MiB PASS] $nanoda_line"

            if [ -s "$conron_err" ]; then
              local bad_err
              bad_err="$(grep -vE '^con-ron: [1-9][0-9]* declarations? hoisted ahead of the pinned Nat operations they ground: ' "$conron_err" || true)"
              if [ -n "$bad_err" ]; then
                echo "ERROR: con-ron --verified emitted unexpected stderr for $mod:" >&2
                cat "$conron_err" >&2
                exit 1
              fi
            fi
            local conron_lines conron_line
            conron_lines="$(wc -l < "$conron_out" | tr -d '[:space:]')"
            conron_line="$(cat "$conron_out")"
            if [ "$conron_lines" -ne 1 ] || ! printf '%s\n' "$conron_line" | grep -qE '^con-ron: accepted [1-9][0-9]* declarations \(--verified\)$'; then
              echo "ERROR: unexpected con-ron --verified verdict for $mod: $conron_line" >&2
              exit 1
            fi
            echo "[$mod con-ron --verified PASS] $conron_line"

            if ! grep -qF "replaying $mod with --fresh" "$paranoid_out"; then
              echo "ERROR: leanchecker-paranoid missing expected replay sentinel for $mod:" >&2
              cat "$paranoid_out" >&2
              exit 1
            fi
            echo "[$mod leanchecker-paranoid --fresh PASS] $mod verified"

            {
              echo "MODULE_PASS=$mod"
              echo "  export_bytes=$export_bytes"
              echo "  nanoda_8mib=$nanoda_line"
              echo "  con_ron=$conron_line"
              echo "  leanchecker_paranoid=replaying $mod with --fresh"
            } >> "$WORK_DIR/universal-receipt.log"
          }

          echo "TRIPLE_KERNEL_UNIVERSAL_PASS" > "$WORK_DIR/universal-receipt.log"

          verify_universal_module NobleFullParserUniversal \
            NobleFullParserUniversal.dns_universal \
            NobleFullParserUniversal.http_universal \
            NobleFullParserUniversal.all_parsers_universal \
            NobleFullParserUniversal.http_native_reject_cl_te_smuggling \
            NobleFullParserUniversal.dns_native_reject_first_name_self_or_forward_ptr \
            NobleFullParserUniversal.http_universal_witness_valid_get \
            NobleFullParserUniversal.dns_universal_witness_valid_query

          verify_universal_module NobleLitFindFirstMatch \
            NobleSearch.LiteralFind.FirstMatch.lit_find_image_len \
            NobleSearch.LiteralFind.FirstMatch.lit_find_first_match_native_run \
            NobleSearch.LiteralFind.FirstMatch.lit_find_first_match_native_search_run \
            NobleSearch.LiteralFind.FirstMatch.witness_swar_loop_found \
            NobleSearch.LiteralFind.FirstMatch.witness_scalar_tail_found \
            NobleSearch.LiteralFind.FirstMatch.witness_not_found \
            NobleSearch.LiteralFind.FirstMatch.witness_refusal_oversized_needle

          verify_universal_module NobleAeadUniversalE2E \
            NobleAeadUniversalE2E.aead_seal_open_universal_roundtrip \
            NobleAeadUniversalE2E.aead_open_tamper_zero_wipe_universal \
            NobleAeadUniversalE2E.aead_universal_ct_noninterference \
            NobleAeadUniversalE2E.univAead_seal_driver_ct_noninterference \
            NobleAeadUniversalE2E.univAead_open_driver_ct_noninterference \
            NobleAeadUniversalE2E.univAead_driver_ct_nonvacuous \
            NobleAeadUniversalE2E.aead_universal_linked_execution_sound \
            NobleAeadUniversalE2E.aead_universal_nonvacuous \
            NobleAeadUniversalE2E.neg_aead_1bit_ct_tamper_zero_wipe \
            NobleAeadUniversalE2E.neg_early_exit_tag_cmp_violates_ct

          runHook postBuild
        '';
        installPhase = ''
          runHook preInstall
          mkdir -p "$out"
          cp "$TMPDIR/work/universal-receipt.log" "$out/lean-triple-kernel-universal.log"
          runHook postInstall
        '';
        meta = {
          description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleFullParserUniversal, NobleLitFindFirstMatch, and NobleAeadUniversalE2E";
        };
      };
    in
    {
      inherit verifierProvenance;
      packages.${system} = {
        inherit
          rust
          lean
          nobleBaseOleans
          noble-execd
          noble-agent-firewall
          noble-pack
          noble-witness-check
          ;
        bun = pkgs.bun;
        b3sum = pkgs.b3sum;
        node = pkgs.nodejs_24;
        wasm-tools = pkgs.wasm-tools;
        binaryen = pkgs.binaryen;
        elan = pkgs.elan;
      };

      checks.${system} = {
        verifier-provenance = verifierProvenanceCheck;
        noble-base-oleans = nobleBaseOleans;
        inherit
          rust-tcb-lap-and-gates
          tcb-hygiene-and-zero-posix
          lean-triple-kernel-master
          lean-triple-kernel-universal
          ;
      };

      devShells.${system}.default = pkgs.mkShell {
        packages = [
          rust
          lean
          pkgs.bun
          pkgs.git
          pkgs.pre-commit
          pkgs.b3sum
          pkgs.coreutils
          pkgs.gcc
          pkgs.binutils
          pkgs.python3
        ];
        shellHook = ''
          unset DYLINT_RUSTFLAGS RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER
          unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
          export NOBLE_TOOLCHAIN_DIR="${lean}"
        '';
      };
    };
}
