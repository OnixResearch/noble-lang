# Prebuilt upstream Lean 4.35.0 Linux release tarball (`leanprover/lean4` v4.35.0),
# fixed by SHA-256 in `policy/tool-selection.json` and ELF-patched for Nix dynamic
# linking via `pkgs.autoPatchelfHook`.
#
# Honest provenance note:
# - Upstream `lean-4.35.0-linux.tar.zst` bundles `bin/lean`, `lib/lean/libleanshared.so`,
#   `lib/lean/libInit_shared.so`, `bin/leanexport`, `bin/nanoda_bin`, `bin/con-ron`, and
#   `bin/leanchecker-paranoid` as prebuilt binaries. This derivation does NOT compile
#   them from source.
# - `autoPatchelfHook` deterministically patches `PT_INTERP` / `DT_RUNPATH` on the 5
#   executables using pinned `nixpkgs` (`flake.lock`), yielding the exact Nix store path
#   and BLAKE3/SHA-256 digests enforced by `crates/noble-pcc/src/pcc_elf/toolchain.rs`
#   and verified by `checks.x86_64-linux.verifier-provenance` (`nix/verifiers.nix`).
# - This package is a tool dependency, not Noble-owned verified code.
{ pkgs, selection }:
pkgs.stdenvNoCC.mkDerivation {
  pname = "noble-lean-release";
  version = selection.lean.version;
  src = pkgs.fetchurl {
    url = selection.lean.archive_url;
    sha256 = selection.lean.archive_sha256;
  };
  nativeBuildInputs = [
    pkgs.zstd
    pkgs.autoPatchelfHook
  ];
  buildInputs = [ pkgs.stdenv.cc.cc.lib ];
  dontConfigure = true;
  dontBuild = true;
  dontStrip = true;
  installPhase = ''
    runHook preInstall
    mkdir -p "$out"
    cp -r ./. "$out/"
    runHook postInstall
  '';
  meta = {
    description = "Pinned upstream Lean 4.35.0 release closure (lean, leanexport, nanoda_bin, con-ron, leanchecker-paranoid) patched via autoPatchelfHook";
    homepage = "https://github.com/leanprover/lean4/releases/tag/v4.35.0";
    platforms = [ "x86_64-linux" ];
  };
}
