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
      #   recorded in `pins/verifier-toolchain.json` (the single source of truth shared by `flake.nix`
      #   and `crates/noble-pcc/build.rs`); any non-`/nix/store/` toolchain root is additionally enforced
      #   symlink-free, regular-file-only, and non-group/world-writable (`mode & 0o022 == 0`).
      # - Because `nix/lean-release.nix` applies `pkgs.autoPatchelfHook` from the pinned `nixpkgs`
      #   revision above, any `x86_64-linux` host building `.#lean` reproduces the exact store path and
      #   byte-for-byte patched binary hashes (unpatched upstream hashes are also recorded in
      #   `verifierProvenance` for transparent ELF/Nix auditability).
      # - `brittonr/vermilion` is pinned to exact git commit `e73578c7cc307cfd333f506ac2b0ab063e3bdd3a`
      #   and enforced fail-closed by `scripts/verify-vermilion-core.sh` (unless `--allow-unpinned-vermilion`).
      verifierPins = builtins.fromJSON (builtins.readFile ./pins/verifier-toolchain.json);
      verifiers = import ./nix/verifiers.nix {
        inherit pkgs lean nixpkgsRev;
        selection = selectionPolicy;
      };
      verifierProvenance =
        verifiers.verifierProvenance
        // {
          pins_schema = verifierPins.schema;
          pins_source = "pins/verifier-toolchain.json";
          lean_release =
            verifiers.verifierProvenance.lean_release
            // {
              version = verifierPins.lean_version;
              nix_store_prefix = verifierPins.nix_store_prefix;
              binaries = builtins.mapAttrs (
                name: pin:
                (verifiers.verifierProvenance.lean_release.binaries.${name} or { })
                // {
                  inherit (pin) rel_path blake3 sha256;
                }
              ) verifierPins.binaries;
            };
        };
      verifierProvenanceCheck =
        let
          verifyPinLines = builtins.concatStringsSep "\n" (
            map (
              name:
              let
                entry = verifierPins.binaries.${name};
              in
              ''
                check_bin "${name}" "${lean}/${entry.rel_path}" "${entry.blake3}" "${entry.sha256}"
              ''
            ) (builtins.attrNames verifierPins.binaries)
          );
        in
        pkgs.runCommand "noble-verifier-provenance-check-${verifierPins.lean_version}"
          {
            nativeBuildInputs = [
              pkgs.b3sum
              pkgs.coreutils
            ];
          }
          ''
            set -euo pipefail
            if [ "${lean}/" != "${verifierPins.nix_store_prefix}" ]; then
              echo "FAIL store prefix mismatch: got ${lean}/, want ${verifierPins.nix_store_prefix}" >&2
              exit 1
            fi
            if [ "${lean}/bin/lean" != "${verifierPins.default_lean_bin}" ]; then
              echo "FAIL default_lean_bin mismatch: got ${lean}/bin/lean, want ${verifierPins.default_lean_bin}" >&2
              exit 1
            fi
            check_bin() {
              local name="$1"
              local path="$2"
              local want_b3="$3"
              local want_sha="$4"
              if [ ! -f "$path" ] || [ -L "$path" ]; then
                echo "FAIL $name: missing or symlink at $path" >&2
                exit 1
              fi
              local got_b3 got_sha
              got_b3="$(b3sum --no-names "$path")"
              got_sha="$(sha256sum "$path" | cut -d' ' -f1)"
              if [ "$got_b3" != "$want_b3" ]; then
                echo "FAIL $name: BLAKE3 mismatch (got $got_b3, want $want_b3)" >&2
                exit 1
              fi
              if [ "$got_sha" != "$want_sha" ]; then
                echo "FAIL $name: SHA-256 mismatch (got $got_sha, want $want_sha)" >&2
                exit 1
              fi
              echo "OK $name ($path): blake3=$got_b3 sha256=$got_sha" >> "$out"
            }
            : > "$out"
            ${verifyPinLines}
          '';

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

          echo "=== [1/6] cargo test: TCB cores, witness-check, ci-gates, noble CLI ==="
          cargo test --offline --frozen --release --target "$TARGET_TRIPLE" \
            -p noble-pcc-elf-core \
            -p noble-pcc-core \
            -p noble-ssa-ast \
            -p noble-verify-core \
            -p noble-store-core \
            -p noble-isa-lap \
            -p noble-embed \
            -p noble-witness-check \
            -p noble-ci-gates
          cargo test --offline --frozen --release --target "$TARGET_TRIPLE" \
            -p noble-tools --lib --test noble_cli_smoke --test noble_check_smoke --test noble_delta_smoke

          echo "=== [2/6] cargo test: Adapted LAP + live Lean 4.35 X86_64EncodingDiff & Aarch64EncodingDiff + AArch64 E2E + RewriteOpt + Standing Recipes + Workflow Foundry/ECP5 ==="
          cargo test --offline --frozen --release --target "$TARGET_TRIPLE" \
            -p noble-lower --test x86_typed_differential --test aarch64_typed_differential --test aarch64_lower_e2e --test rewrite_opt_e2e --test recipe_standing_replay
          cargo test --offline --frozen --release --target "$TARGET_TRIPLE" \
            -p noble-workflow-tools --lib --example rsi_foundry_demo --example ecp5_live_bench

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

      proofsDir = ./verification/gpu-lower/proofs;
      proofsEntries = builtins.readDir proofsDir;
      directLocalLeanImports =
        mod:
        let
          content = builtins.readFile (proofsDir + "/${mod}.lean");
          lines = builtins.filter builtins.isString (builtins.split "\n" content);
          parseImport =
            line:
            let
              m = builtins.match "^[[:space:]]*import[[:space:]]+([A-Za-z0-9_.'-]+).*" line;
            in
            if m == null then null else builtins.elemAt m 0;
          rawImports = builtins.filter (x: x != null) (map parseImport lines);
        in
        builtins.filter (d: builtins.hasAttr "${d}.lean" proofsEntries) rawImports;

      resolveLeanClosure =
        roots:
        let
          step =
            visited: queue:
            if queue == [ ] then
              builtins.attrNames visited
            else
              let
                cur = builtins.head queue;
                rest = builtins.tail queue;
              in
              if builtins.hasAttr cur visited then
                step visited rest
              else
                let
                  deps = directLocalLeanImports cur;
                  newDeps = builtins.filter (d: !(builtins.hasAttr d visited)) deps;
                in
                step (visited // { ${cur} = true; }) (newDeps ++ rest);
        in
        step { } roots;

      mkLeanTripleKernelCheck =
        {
          pname,
          description,
          receiptName,
          passBanner,
          modules,
        }:
        let
          lib = pkgs.lib;
          rootMods = map (m: m.name) modules;
          leanClosure = resolveLeanClosure rootMods;
          leanSrc = lib.fileset.toSource {
            root = proofsDir;
            fileset = lib.fileset.unions (map (m: proofsDir + "/${m}.lean") leanClosure);
          };
          rootModsShell = lib.concatMapStringsSep " " lib.escapeShellArg rootMods;
          verifyModuleCalls = lib.concatMapStringsSep "\n" (
            m:
            "          verify_module ${lib.escapeShellArg m.name} ${toString m.minDecls} "
            + lib.concatMapStringsSep " " lib.escapeShellArg m.theorems
          ) modules;
        in
        pkgs.stdenvNoCC.mkDerivation {
          inherit pname;
          version = verifierPins.lean_version;
          src = leanSrc;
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

            echo "=== [1/4] Cold-building Lean transitive closure(s) in parallel: ${lib.concatStringsSep ", " rootMods} ==="
            python3 - "$PROOFS_DIR" "$OLEANS_DIR" "${lean}/bin/lean" ${rootModsShell} <<'PY'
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

            verify_module() {
              local mod="$1"
              local min_decls="$2"
              shift 2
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
  if checked < $min_decls then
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
                cat "$ax_out"
              } >> "$WORK_DIR/receipt.log"
            }

            printf '%s\n' ${lib.escapeShellArg passBanner} > "$WORK_DIR/receipt.log"

${verifyModuleCalls}

            runHook postBuild
          '';
          installPhase = ''
            runHook preInstall
            mkdir -p "$out"
            cp "$TMPDIR/work/receipt.log" "$out/${receiptName}"
            runHook postInstall
          '';
          meta = {
            inherit description;
          };
        };

      lean-triple-kernel-master = mkLeanTripleKernelCheck {
        pname = "noble-lean-triple-kernel-master";
        description = "Cold Lean 4.35 build of NobleSystemMasterE2E closure + exhaustive axiom audit + triple independent kernel verification (nanoda_bin 8 MiB, con-ron --verified, leanchecker-paranoid --fresh)";
        receiptName = "lean-triple-kernel-master.log";
        passBanner = "TRIPLE_KERNEL_MASTER_PASS";
        modules = [
          {
            name = "NobleSystemMasterE2E";
            minDecls = 8;
            theorems = [
              "NobleSystemMasterE2E.proof_chain_vertical_4stage_sound_and_bound"
              "NobleSystemMasterE2E.layer1_spec_to_admitted_bytes_sound"
              "NobleSystemMasterE2E.layer2_linked_inclusive_ct_sound"
              "NobleSystemMasterE2E.layer3_proof_chain_algebra_sound"
              "NobleSystemMasterE2E.layer4_zero_trust_auto_opt_sound"
              "NobleSystemMasterE2E.layer5_hw_isolation_dma_hardening_sound"
              "NobleSystemMasterE2E.noble_system_master_e2e_sound"
              "NobleSystemMasterE2E.noble_system_master_e2e_nonvacuous"
            ];
          }
        ];
      };

      lean-triple-kernel-universal = mkLeanTripleKernelCheck {
        pname = "noble-lean-triple-kernel-universal";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleFullParserUniversal, NobleLitFindFirstMatch, and NobleAeadUniversalE2E";
        receiptName = "lean-triple-kernel-universal.log";
        passBanner = "TRIPLE_KERNEL_UNIVERSAL_PASS";
        modules = [
          {
            name = "NobleFullParserUniversal";
            minDecls = 10;
            theorems = [
              "NobleFullParserUniversal.dns_universal"
              "NobleFullParserUniversal.http_universal"
              "NobleFullParserUniversal.all_parsers_universal"
              "NobleFullParserUniversal.http_native_reject_cl_te_smuggling"
              "NobleFullParserUniversal.dns_native_reject_first_name_self_or_forward_ptr"
              "NobleFullParserUniversal.http_universal_witness_valid_get"
              "NobleFullParserUniversal.dns_universal_witness_valid_query"
            ];
          }
          {
            name = "NobleLitFindFirstMatch";
            minDecls = 10;
            theorems = [
              "NobleSearch.LiteralFind.FirstMatch.lit_find_image_len"
              "NobleSearch.LiteralFind.FirstMatch.lit_find_first_match_native_run"
              "NobleSearch.LiteralFind.FirstMatch.lit_find_first_match_native_search_run"
              "NobleSearch.LiteralFind.FirstMatch.witness_swar_loop_found"
              "NobleSearch.LiteralFind.FirstMatch.witness_scalar_tail_found"
              "NobleSearch.LiteralFind.FirstMatch.witness_not_found"
              "NobleSearch.LiteralFind.FirstMatch.witness_refusal_oversized_needle"
            ];
          }
          {
            name = "NobleAeadUniversalE2E";
            minDecls = 10;
            theorems = [
              "NobleAeadUniversalE2E.aead_seal_open_universal_roundtrip"
              "NobleAeadUniversalE2E.aead_open_tamper_zero_wipe_universal"
              "NobleAeadUniversalE2E.aead_universal_ct_noninterference"
              "NobleAeadUniversalE2E.univAead_seal_driver_ct_noninterference"
              "NobleAeadUniversalE2E.univAead_open_driver_ct_noninterference"
              "NobleAeadUniversalE2E.univAead_driver_ct_nonvacuous"
              "NobleAeadUniversalE2E.aead_universal_linked_execution_sound"
              "NobleAeadUniversalE2E.aead_universal_nonvacuous"
              "NobleAeadUniversalE2E.neg_aead_1bit_ct_tamper_zero_wipe"
              "NobleAeadUniversalE2E.neg_early_exit_tag_cmp_violates_ct"
            ];
          }
        ];
      };

      lean-triple-kernel-pqc-cnsa2 = mkLeanTripleKernelCheck {
        pname = "noble-lean-triple-kernel-pqc-cnsa2";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of ML-KEM-1024, ML-DSA-87, SHA3/SHAKE, CNSA 2.0 Channel, and Universal CNSA 2.0 + AEAD+CT Channel E2E proofs";
        receiptName = "lean-triple-kernel-pqc-cnsa2.log";
        passBanner = "TRIPLE_KERNEL_PQC_CNSA2_PASS";
        modules = [
          {
            name = "NobleMlKem1024E2E";
            minDecls = 80;
            theorems = [
              "NobleMlKem1024E2E.mlkem_ct_select_sw_pcc_sound"
              "NobleMlKem1024E2E.mlkem_ct_select_sw_pcc_sound_nonvacuous"
              "NobleMlKem1024E2E.kpke_encrypt_decrypt_roundtrip"
              "NobleMlKem1024E2E.mlKemDecaps_both_branches"
              "NobleMlKem1024E2E.mlKemDecaps_one_bit_flip_implicit_reject"
              "NobleMlKem1024E2E.mlkem_ct_select_x86_refines_fo_spec"
              "NobleMlKem1024E2E.mlKem1024_e2e_nonvacuous"
            ];
          }
          {
            name = "NobleMlDsa87E2E";
            minDecls = 100;
            theorems = [
              "NobleMlDsa87E2E.ml_dsa87_verify_gate_sw_pcc_sound"
              "NobleMlDsa87E2E.ml_dsa87_verify_gate_sw_pcc_sound_nonvacuous"
              "NobleMlDsa87E2E.mldsa87_useHint_recovers_w1"
              "NobleMlDsa87E2E.mldsa87_verify_accept_iff"
              "NobleMlDsa87E2E.mldsa87_rejects_1bit_challenge_tamper"
              "NobleMlDsa87E2E.ml_dsa87_verify_gate_x86_refines_spec"
              "NobleMlDsa87E2E.mldsa87_fiat_shamir_nonvacuous"
            ];
          }
          {
            name = "NobleSha3ShakeE2E";
            minDecls = 300;
            theorems = [
              "NobleSha3ShakeE2E.sha3_absorb_pad_sw_pcc_sound"
              "NobleSha3ShakeE2E.sha3_absorb_pad_sw_pcc_sound_nonvacuous"
              "NobleSha3ShakeE2E.fips202_output_lengths"
              "NobleSha3ShakeE2E.shake256_prefix_consistent"
              "NobleSha3ShakeE2E.sha3_absorb_pad_x86_refines_fips202"
              "NobleSha3ShakeE2E.sha3_shake_e2e_nonvacuous"
            ];
          }
          {
            name = "NobleCnsa2ChannelE2E";
            minDecls = 400;
            theorems = [
              "NobleCnsa2ChannelE2E.cnsa2_channel_gate_sw_pcc_sound"
              "NobleCnsa2ChannelE2E.cnsa2_channel_gate_sw_pcc_sound_nonvacuous"
              "NobleCnsa2ChannelE2E.cnsa2_channel_handshake_and_record_roundtrip"
              "NobleCnsa2ChannelE2E.cnsa2_channel_fail_closed_aead_tag_1bit_tamper"
              "NobleCnsa2ChannelE2E.cnsa2_channel_anti_replay_and_anti_exhaustion"
              "NobleCnsa2ChannelE2E.cnsa2_channel_gate_x86_bridges_channelOpenRecord"
              "NobleCnsa2ChannelE2E.cnsa2_channel_e2e_nonvacuous"
            ];
          }
          {
            name = "NobleCnsa2UniversalChannelE2E";
            minDecls = 100;
            theorems = [
              "NobleCnsa2UniversalChannelE2E.cnsa2_universal_channel_handshake_and_all_msg_roundtrip"
              "NobleCnsa2UniversalChannelE2E.cnsa2_universal_channel_tamper_zero_wipe_and_reject"
              "NobleCnsa2UniversalChannelE2E.cnsa2_universal_channel_whole_driver_ct_noninterference"
              "NobleCnsa2UniversalChannelE2E.cnsa2_universal_channel_nonvacuous"
            ];
          }
        ];
      };

      lean-tk-native-refine-ext = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-native-refine-ext";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleNativeRefineExt (BE load/store, rol, imul32, alu32, call_sw)";
        receiptName = "lean-tk-native-refine-ext.log";
        passBanner = "TRIPLE_KERNEL_NATIVE_REFINE_EXT_PASS";
        modules = [
          {
            name = "NobleNativeRefineExt";
            minDecls = 40;
            theorems = [
              "NobleNativeExt.validateExt_sound"
              "NobleNativeExt.callSW_inclusive_composition"
              "NobleNativeExt.inst1_kvSlotCommit_sound"
              "NobleNativeExt.neg_inst1_be_mutant_refuted"
              "NobleNativeExt.inst2_mixRolImulAlu32_sound"
              "NobleNativeExt.neg_inst2_stale_flag_after_rol_faults"
              "NobleNativeExt.inst3_linked_callSW_sound"
              "NobleNativeExt.neg_inst3_callee_clobbers_saved"
            ];
          }
        ];
      };

      lean-tk-aarch64-lower = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-aarch64-lower";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of Aarch64LowerRefinement (ARM64 FNV-1a + RFC 8439 ChaCha20 QR)";
        receiptName = "lean-tk-aarch64-lower.log";
        passBanner = "TRIPLE_KERNEL_AARCH64_LOWER_PASS";
        modules = [
          {
            name = "Aarch64LowerRefinement";
            minDecls = 10;
            theorems = [
              "Aarch64LowerRefinement.a64_lowered_cap_attenuate_matches_pure_sem"
              "Aarch64LowerRefinement.a64_lowered_mesh_delegate_matches_pure_sem"
              "Aarch64LowerRefinement.a64_lowered_sip_subsumption_matches_pure_sem"
              "Aarch64LowerRefinement.a64_fnv1a_step_u64_sound"
              "Aarch64LowerRefinement.a64_chacha20_quarter_round_sound"
              "Aarch64LowerRefinement.a64_fnv1a_tamper_1bit_rejected"
              "Aarch64LowerRefinement.a64_chacha20_tamper_1bit_rejected"
              "Aarch64LowerRefinement.a64_callee_saved_x19_clobber_rejected"
            ];
          }
        ];
      };

      lean-tk-rewrite-trace-sem = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-rewrite-trace-sem";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleRewriteTraceSem";
        receiptName = "lean-tk-rewrite-trace-sem.log";
        passBanner = "TRIPLE_KERNEL_REWRITE_TRACE_SEM_PASS";
        modules = [
          {
            name = "NobleRewriteTraceSem";
            minDecls = 25;
            theorems = [
              "NobleRewriteTrace.replayRewriteTrace_sound"
              "NobleRewriteTrace.checkProgramCT_sound"
              "NobleRewriteTrace.positive_multi_rule_rewrite_and_ct_sound"
              "NobleRewriteTrace.length_changing_rewrite_alters_fetch_trace"
              "NobleRewriteTrace.neg_secret_branch_rewrite_rejected"
              "NobleRewriteTrace.neg_secret_addr_rewrite_rejected"
              "NobleRewriteTrace.alphaRefactor_preserves_eval_and_spec"
              "NobleRewriteTrace.demoAlphaRefactor_transfers_spec"
            ];
          }
        ];
      };

      lean-tk-rewrite-trace-ext = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-rewrite-trace-ext";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleRewriteTraceExt";
        receiptName = "lean-tk-rewrite-trace-ext.log";
        passBanner = "TRIPLE_KERNEL_REWRITE_TRACE_EXT_PASS";
        modules = [
          {
            name = "NobleRewriteTraceExt";
            minDecls = 21;
            theorems = [
              "NobleRewriteTraceExt.totalCertifiedRewriteRuleCount_ge_20"
              "NobleRewriteTraceExt.replayExtRewriteTrace_sound"
              "NobleRewriteTraceExt.checkExtProgramCT_sound"
              "NobleRewriteTraceExt.positive_ext_rewrite_and_ct_sound"
              "NobleRewriteTraceExt.rol64_comp"
              "NobleRewriteTraceExt.v128Rol32x4_comp"
              "NobleRewriteTraceExt.v128Rol64x2_comp"
              "NobleRewriteTraceExt.neg_ext_secret_branch_rejected"
              "NobleRewriteTraceExt.neg_ext_secret_load_addr_rejected"
              "NobleRewriteTraceExt.neg_ext_secret_store_addr_rejected"
              "NobleRewriteTraceExt.neg_ext_addImm_overflow_rejected"
            ];
          }
        ];
      };

      lean-triple-kernel-native-ext-aarch64 = pkgs.symlinkJoin {
        name = "noble-lean-triple-kernel-native-ext-aarch64-${verifierPins.lean_version}";
        paths = [
          lean-tk-native-refine-ext
          lean-tk-aarch64-lower
          lean-tk-rewrite-trace-sem
          lean-tk-rewrite-trace-ext
        ];
        postBuild = ''
          {
            echo "TRIPLE_KERNEL_NATIVE_EXT_AARCH64_PASS"
            cat "${lean-tk-native-refine-ext}/lean-tk-native-refine-ext.log"
            cat "${lean-tk-aarch64-lower}/lean-tk-aarch64-lower.log"
            cat "${lean-tk-rewrite-trace-sem}/lean-tk-rewrite-trace-sem.log"
            cat "${lean-tk-rewrite-trace-ext}/lean-tk-rewrite-trace-ext.log"
          } > "$out/lean-triple-kernel-native-ext-aarch64.log"
        '';
        meta = {
          description = "Aggregate of 4 independent per-root-module triple-kernel checks (NobleNativeRefineExt, Aarch64LowerRefinement, NobleRewriteTraceSem, NobleRewriteTraceExt)";
        };
      };

      fpgaToolchainPins = builtins.fromJSON (builtins.readFile ./pins/fpga-toolchain.json);
    in
    {
      inherit verifierProvenance fpgaToolchainPins;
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
          lean-triple-kernel-pqc-cnsa2
          lean-triple-kernel-native-ext-aarch64
          lean-tk-native-refine-ext
          lean-tk-aarch64-lower
          lean-tk-rewrite-trace-sem
          lean-tk-rewrite-trace-ext
          ;
      };

      devShells.${system} = {
        default = pkgs.mkShell {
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
            pkgs.go
          ];
          shellHook = ''
            unset DYLINT_RUSTFLAGS RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER
            unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
            export NOBLE_TOOLCHAIN_DIR="${lean}"
          '';
        };

        fpga = pkgs.mkShell {
          packages = [
            rust
            pkgs.yosys
            pkgs.nextpnr
            pkgs.trellis
            pkgs.openfpgaloader
            pkgs.iverilog
            pkgs.libftdi1
            pkgs.b3sum
            pkgs.coreutils
            pkgs.python3
            pkgs.git
          ];
          shellHook = ''
            unset DYLINT_RUSTFLAGS RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER
            unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
            export NOBLE_FPGA_PINS_SCHEMA="${fpgaToolchainPins.schema}"
          '';
        };
      };
    };
}
