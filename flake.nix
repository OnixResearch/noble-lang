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
    in
    {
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
