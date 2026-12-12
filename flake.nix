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
