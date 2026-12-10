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
      # M4 Verifier Provenance Ledger:
      # Exact SHA-256 hashes and Nix store prefix enforced fail-closed at runtime by
      # `crates/noble-pcc/src/pcc_elf.rs` (`PINNED_LEAN_435_*`) and `scripts/verify-vermilion-core.sh`.
      #
      # Provenance transparency note (M4):
      # - `lean` 4.35.0 is built from the SHA-256-pinned upstream release archive via `nix/lean-release.nix`
      #   (`policy/tool-selection.json`).
      # - `leanexport`, `nanoda_bin`, `con-ron`, and `leanchecker-paranoid` are currently bundled inside
      #   the pinned `/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0` closure and
      #   authenticated at runtime by SHA-256 + store-prefix anchoring; full from-source Nix flake builds
      #   for each independent checker remain tracked for end-to-end source-rebuild auditability.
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
              sha256 = "f494cd9b0cbe5b85fe87ab98e31b4b1d2b3857db19db4acbfd5eb0c0af39380c";
              role = "Lean 4.35.0 elaborator & primary kernel";
            };
            libleanshared = {
              rel_path = "lib/lean/libleanshared.so";
              sha256 = "efef27df56f2197139afe12f1a2b63913a05f1aba81ce88824c44100431ed8c4";
              role = "Pinned Lean 4.35.0 runtime shared library";
            };
            libInit_shared = {
              rel_path = "lib/lean/libInit_shared.so";
              sha256 = "7831b707e868cee76c353d26649fbd8981b2f4d7e0329af55bbf4fa9e0c69350";
              role = "Pinned Lean 4.35.0 Init shared library";
            };
            leanexport = {
              rel_path = "bin/leanexport";
              sha256 = "beb75c89dab5e6e40e781a006fe4340dcca81d5896e61f305e858fea491fc57f";
              role = "Lean 4 NDJSON proof-term exporter";
            };
            nanoda_bin = {
              rel_path = "bin/nanoda_bin";
              sha256 = "42c552c48618da739861c1b807240df6b83587ab38b015b69dff0d850ed95770";
              role = "Independent Rust Lean 4 kernel (strict 8 MiB stack, hard axiom error)";
              provenance_note = "SHA-256-pinned binary in noble-lean-release-4.35.0 closure; from-source flake input tracked";
            };
            con_ron = {
              rel_path = "bin/con-ron";
              sha256 = "6a546cccd55ca70f1b1337baaa1424fab6a98542491b09ab816fcb7b6882db73";
              role = "Independent Rust Lean 4 kernel (--verified --jobs=1)";
              provenance_note = "SHA-256-pinned binary in noble-lean-release-4.35.0 closure; from-source flake input tracked";
            };
            leanchecker_paranoid = {
              rel_path = "bin/leanchecker-paranoid";
              sha256 = "ff6f621b28bd12e7cf7c3836d80d7f8e5dc9a9661b188a6837ea53044297f8ea";
              role = "Paranoid fresh-export Lean 4 checker (--fresh --from-export --verbose)";
              provenance_note = "SHA-256-pinned binary in noble-lean-release-4.35.0 closure; from-source flake input tracked";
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
    in
    {
      inherit verifierProvenance;
      packages.${system} = {
        inherit rust lean;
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
        '';
      };
    };
}
