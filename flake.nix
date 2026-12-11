{
  description = "Noble SSA workspace: 3-crate PCC systems compiler (noble-ssa, noble-pcc, noble-lower) and pinned Lean 4.35 / Bun toolchain";

  inputs = {
    # Retain locked inputs from flake.lock so offline `nix develop` uses the cached nixpkgs + rust-overlay closure.
    octet.url = "git+ssh://git@github.com/OnixResearch/octet?rev=9d134f00e902586c08bc71e8dc910d305c8dd875";
    aeneas.url = "github:AeneasVerif/aeneas/1238879f9ea550512096e9bf8bd6fe7407b3eaef";
    aeneas-lean = {
      url = "github:AeneasVerif/aeneas/1238879f9ea550512096e9bf8bd6fe7407b3eaef";
      flake = false;
    };
    cairn.url = "git+ssh://git@github.com/OnixResearch/cairn?rev=15f00875562025e7ea7e0d1f4af24d1a2e2ac06f";
    nixpkgs.follows = "octet/nixpkgs";
    rust-overlay.follows = "aeneas/charon/rust-overlay";
  };

  outputs =
    inputs@{
      self,
      nixpkgs,
      rust-overlay,
      ...
    }:
    let
      system = "x86_64-linux";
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
      # M4/Wave 19/Wave 20 Verifier Provenance Ledger:
      # Exact BLAKE3-256 (primary default) + SHA-256 (Nix compatibility) hashes enforced fail-closed
      # at runtime by `crates/noble-pcc/src/pcc_elf.rs` (`PINNED_LEAN_435_*_BLAKE3` / `*_SHA256`).
      #
      # Content-Addressed BLAKE3-Primary Portability Model (Wave 19 + Wave 20):
      # - Tool binaries (`lean`, `libleanshared.so`, `libInit_shared.so`, `leanexport`, `nanoda_bin`,
      #   `con-ron`, `leanchecker-paranoid`) are resolved portably in precedence order:
      #     explicit CLI/API path -> `$NOBLE_TOOLCHAIN_DIR/bin/<tool>` -> sibling `bin/<tool>` -> `PATH` -> Nix fallback.
      # - Every resolved binary and sibling `.so` MUST match its exact compiled-in BLAKE3-256 digest below;
      #   any non-`/nix/store/` toolchain root is additionally enforced symlink-free, regular-file-only,
      #   and non-group/world-writable (`mode & 0o022 == 0`). Thus any `x86_64-linux` host (Nix store
      #   with any store hash or unpacked release tarball) achieves the identical strict triple-kernel
      #   `trust_model` with zero host-local store-path hardcoding.
      # - `brittonr/vermilion` is pinned to exact git commit `ce38109a2fa49adefa76c0305236d36d68dc96bf`
      #   and enforced fail-closed by `scripts/verify-vermilion-core.sh` (unless `--allow-unpinned-vermilion`).
      verifierProvenance = {
        schema = "noble-verifier-provenance/v1";
        lean_release = {
          version = "4.35.0";
          toolchain = "leanprover/lean4:v4.35.0";
          upstream_rev = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc";
          nix_store_prefix = "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/";
          binaries = {
            lean = {
              rel_path = "bin/lean";
              blake3 = "5207829387ba5b34576b0f558535ba239d4c5df5dedf78362f563e4da15961cf";
              sha256 = "f494cd9b0cbe5b85fe87ab98e31b4b1d2b3857db19db4acbfd5eb0c0af39380c";
              role = "Lean 4.35.0 elaborator & primary kernel";
            };
            libleanshared = {
              rel_path = "lib/lean/libleanshared.so";
              blake3 = "2f28e96803da9aeab54aa07c680e713ffef2d035dff45a42a109487279913fcc";
              sha256 = "efef27df56f2197139afe12f1a2b63913a05f1aba81ce88824c44100431ed8c4";
              role = "Pinned Lean 4.35.0 runtime shared library";
            };
            libInit_shared = {
              rel_path = "lib/lean/libInit_shared.so";
              blake3 = "f8a0209f2bdd738f170e855cef837e4a78d39e427b82bdd885f53c48573df01e";
              sha256 = "7831b707e868cee76c353d26649fbd8981b2f4d7e0329af55bbf4fa9e0c69350";
              role = "Pinned Lean 4.35.0 Init shared library";
            };
            leanexport = {
              rel_path = "bin/leanexport";
              blake3 = "c5ba6c7e39749e762a15da058986e721774aa0606202a4ef889cad0c12650b70";
              sha256 = "beb75c89dab5e6e40e781a006fe4340dcca81d5896e61f305e858fea491fc57f";
              role = "Lean 4 NDJSON proof-term exporter";
            };
            nanoda_bin = {
              rel_path = "bin/nanoda_bin";
              blake3 = "9b860d9e30bd76204c63772c5a779a6e35a9562b079da3561a960dcad4269983";
              sha256 = "42c552c48618da739861c1b807240df6b83587ab38b015b69dff0d850ed95770";
              role = "Independent Rust Lean 4 kernel (strict 8 MiB stack, hard axiom error)";
              provenance_note = "BLAKE3-primary (SHA-256 Nix-compat) pinned binary in noble-lean-release-4.35.0 closure; from-source flake input tracked";
            };
            con_ron = {
              rel_path = "bin/con-ron";
              blake3 = "0a43f56c7a3ab6094e8ae02ccaa5fb140946572a625bd1c304a69124b3f7ccd8";
              sha256 = "6a546cccd55ca70f1b1337baaa1424fab6a98542491b09ab816fcb7b6882db73";
              role = "Independent Rust Lean 4 kernel (--verified --jobs=1)";
              provenance_note = "BLAKE3-primary (SHA-256 Nix-compat) pinned binary in noble-lean-release-4.35.0 closure; from-source flake input tracked";
            };
            leanchecker_paranoid = {
              rel_path = "bin/leanchecker-paranoid";
              blake3 = "92540a60e67f5aae979eb8b3dff18d79fd4d6dd5b7d199aaf5853d70c0469c7c";
              sha256 = "ff6f621b28bd12e7cf7c3836d80d7f8e5dc9a9661b188a6837ea53044297f8ea";
              role = "Paranoid fresh-export Lean 4 checker (--fresh --from-export --verbose)";
              provenance_note = "BLAKE3-primary (SHA-256 Nix-compat) pinned binary in noble-lean-release-4.35.0 closure; from-source flake input tracked";
            };
          };
        };
        vermilion = {
          repo = "brittonr/vermilion";
          expected_rev = "ce38109a2fa49adefa76c0305236d36d68dc96bf";
          enforced_by = "scripts/verify-vermilion-core.sh";
          dev_override_flag = "--allow-unpinned-vermilion";
        };
      };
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

          emit_closure "618f40225a03c4e66f4edb3c7ecb5a8f6ab1ca7d316aec6671965ffeeb4419e7" \
            NobleMemSem X86_64MemSem X86_64LoopInv X86_64Avx2Sem X86_64Fnv1aSem \
            X86_64MemEqSem X86_64CksumSem X86_64RespIndexSem X86_64CallLinkSem X86_64StoreWorldSem
          emit_closure "41deae6da9cb0a74c56112d08eaa16942fe6a903ac6d2270ad9d904fc3bcdef6" \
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
      noble-pack = rustPlatform.buildRustPackage {
        pname = "noble-pack";
        version = "0.1.0";
        src = ./tools/noble-pack;
        cargoLock.lockFile = ./tools/noble-pack/Cargo.lock;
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
        inherit rust lean nobleBaseOleans noble-execd noble-pack noble-witness-check;
        bun = pkgs.bun;
        b3sum = pkgs.b3sum;
        node = pkgs.nodejs_24;
        wasm-tools = pkgs.wasm-tools;
        binaryen = pkgs.binaryen;
        elan = pkgs.elan;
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
        ];
        shellHook = ''
          unset DYLINT_RUSTFLAGS RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER
          unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
          export NOBLE_TOOLCHAIN_DIR="${lean}"
        '';
      };
    };
}
