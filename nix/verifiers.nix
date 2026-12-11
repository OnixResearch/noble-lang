# Honest Verifier Provenance Ledger & Check Derivation for Noble's Pinned Lean 4.35.0 Closure.
#
# All 7 binaries enforced fail-closed by `crates/noble-pcc/src/pcc_elf/toolchain.rs`
# (`PINNED_LEAN_435_*_BLAKE3` / `*_SHA256`) originate from the single official public
# upstream release archive `leanprover/lean4` v4.35.0 (`lean-4.35.0-linux.tar.zst`),
# unpacked by `nix/lean-release.nix` and patched for Nix dynamic linking via
# `pkgs.autoPatchelfHook` from the pinned `nixpkgs` revision in `flake.lock`.
{
  pkgs,
  lean,
  selection,
  nixpkgsRev,
}:
let
  verifierProvenance = {
    schema = "noble-verifier-provenance/v1";
    lean_release = {
      version = selection.lean.version;
      toolchain = selection.lean.toolchain;
      upstream_rev = selection.lean.rev;
      archive_url = selection.lean.archive_url;
      archive_sha256 = selection.lean.archive_sha256;
      assembly = "prebuilt-upstream-release-tarball+autoPatchelfHook";
      nixpkgs_rev = nixpkgsRev;
      nix_store_prefix = "${lean}/";
      provenance_summary =
        "All 7 pinned verifier binaries (lean, libleanshared.so, libInit_shared.so, leanexport, nanoda_bin, con-ron, leanchecker-paranoid) are unpacked directly from the official public upstream leanprover/lean4 v4.35.0 Linux release tarball by nix/lean-release.nix (not compiled from source by this flake). The 2 shared libraries are byte-identical to the upstream archive; the 5 ELF executables have PT_INTERP and DT_RUNPATH deterministically patched by pkgs.autoPatchelfHook from pinned nixpkgs, so their pinned hashes bind the reproducible Nix-patched closure (unpatched upstream hashes are recorded alongside for auditability).";
      binaries = {
        lean = {
          rel_path = "bin/lean";
          blake3 = "5207829387ba5b34576b0f558535ba239d4c5df5dedf78362f563e4da15961cf";
          sha256 = "f494cd9b0cbe5b85fe87ab98e31b4b1d2b3857db19db4acbfd5eb0c0af39380c";
          upstream_unpatched_blake3 = "aeb4eeced4a82e25e26a54c40a5fdf53a386d8c0c6b37874c0b9a501c9300897";
          upstream_unpatched_sha256 = "bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38";
          origin = "upstream-lean-4.35.0-tarball+autoPatchelf";
          role = "Lean 4.35.0 elaborator & primary kernel";
          provenance_note = "Prebuilt upstream leanprover/lean4 v4.35.0 binary; PT_INTERP/RUNPATH patched by autoPatchelfHook in nix/lean-release.nix";
        };
        libleanshared = {
          rel_path = "lib/lean/libleanshared.so";
          blake3 = "2f28e96803da9aeab54aa07c680e713ffef2d035dff45a42a109487279913fcc";
          sha256 = "efef27df56f2197139afe12f1a2b63913a05f1aba81ce88824c44100431ed8c4";
          upstream_unpatched_blake3 = "2f28e96803da9aeab54aa07c680e713ffef2d035dff45a42a109487279913fcc";
          upstream_unpatched_sha256 = "efef27df56f2197139afe12f1a2b63913a05f1aba81ce88824c44100431ed8c4";
          origin = "upstream-lean-4.35.0-tarball-verbatim";
          role = "Pinned Lean 4.35.0 runtime shared library";
          provenance_note = "Byte-identical to official upstream lean-4.35.0-linux.tar.zst (RUNPATH already $ORIGIN/..:$ORIGIN)";
        };
        libInit_shared = {
          rel_path = "lib/lean/libInit_shared.so";
          blake3 = "f8a0209f2bdd738f170e855cef837e4a78d39e427b82bdd885f53c48573df01e";
          sha256 = "7831b707e868cee76c353d26649fbd8981b2f4d7e0329af55bbf4fa9e0c69350";
          upstream_unpatched_blake3 = "f8a0209f2bdd738f170e855cef837e4a78d39e427b82bdd885f53c48573df01e";
          upstream_unpatched_sha256 = "7831b707e868cee76c353d26649fbd8981b2f4d7e0329af55bbf4fa9e0c69350";
          origin = "upstream-lean-4.35.0-tarball-verbatim";
          role = "Pinned Lean 4.35.0 Init shared library";
          provenance_note = "Byte-identical to official upstream lean-4.35.0-linux.tar.zst (RUNPATH already $ORIGIN/..:$ORIGIN)";
        };
        leanexport = {
          rel_path = "bin/leanexport";
          blake3 = "c5ba6c7e39749e762a15da058986e721774aa0606202a4ef889cad0c12650b70";
          sha256 = "beb75c89dab5e6e40e781a006fe4340dcca81d5896e61f305e858fea491fc57f";
          upstream_unpatched_blake3 = "8269d40aa9eff5c5eab5a922c9da4db844eb133ec6ee638b4d670b457227207f";
          upstream_unpatched_sha256 = "f6a6483d518a11b323c28b9bac176d2220df0e9fc3230833815db9586669c074";
          origin = "upstream-lean-4.35.0-tarball+autoPatchelf";
          role = "Lean 4 NDJSON proof-term exporter";
          provenance_note = "Bundled prebuilt in official upstream lean-4.35.0-linux.tar.zst; PT_INTERP/RUNPATH patched by autoPatchelfHook in nix/lean-release.nix";
        };
        nanoda_bin = {
          rel_path = "bin/nanoda_bin";
          blake3 = "9b860d9e30bd76204c63772c5a779a6e35a9562b079da3561a960dcad4269983";
          sha256 = "42c552c48618da739861c1b807240df6b83587ab38b015b69dff0d850ed95770";
          upstream_unpatched_blake3 = "53a32a6643fbafe1cb2749b486da0a3e5bd82cf22e1fcd502a6720da83dbef8d";
          upstream_unpatched_sha256 = "cbf13950fc4a48f635a0beceeb5ed32dd82568b870cfd081b6391c1f2cf02ba5";
          origin = "upstream-lean-4.35.0-tarball+autoPatchelf";
          role = "Independent Rust Lean 4 kernel (strict 8 MiB stack, hard axiom error)";
          provenance_note = "Bundled prebuilt in official upstream lean-4.35.0-linux.tar.zst; PT_INTERP/RUNPATH patched by autoPatchelfHook in nix/lean-release.nix (not built from source by this flake)";
        };
        con_ron = {
          rel_path = "bin/con-ron";
          blake3 = "0a43f56c7a3ab6094e8ae02ccaa5fb140946572a625bd1c304a69124b3f7ccd8";
          sha256 = "6a546cccd55ca70f1b1337baaa1424fab6a98542491b09ab816fcb7b6882db73";
          upstream_unpatched_blake3 = "9a5037989e9647c4aee4335203a5c144779d30cc2f874f373f2b267ec43ca548";
          upstream_unpatched_sha256 = "60f4ca9fb9436c323789fa49aae33af6dcd1b9b54b43a66b461779ce79fd8eec";
          origin = "upstream-lean-4.35.0-tarball+autoPatchelf";
          role = "Independent Rust Lean 4 kernel (--verified --jobs=1)";
          provenance_note = "Bundled prebuilt in official upstream lean-4.35.0-linux.tar.zst; PT_INTERP/RUNPATH patched by autoPatchelfHook in nix/lean-release.nix (not built from source by this flake)";
        };
        leanchecker_paranoid = {
          rel_path = "bin/leanchecker-paranoid";
          blake3 = "92540a60e67f5aae979eb8b3dff18d79fd4d6dd5b7d199aaf5853d70c0469c7c";
          sha256 = "ff6f621b28bd12e7cf7c3836d80d7f8e5dc9a9661b188a6837ea53044297f8ea";
          upstream_unpatched_blake3 = "a0f60f767cc5dbbada5fba135665acd1d69df7ca7239716ca576aec92a8ad742";
          upstream_unpatched_sha256 = "ca74d1e9a856149ed05acb600d8931a574dd9f465745beeaf93e3de7b7cbe274";
          origin = "upstream-lean-4.35.0-tarball+autoPatchelf";
          role = "Paranoid fresh-export Lean 4 checker (--fresh --from-export --verbose)";
          provenance_note = "Bundled prebuilt in official upstream lean-4.35.0-linux.tar.zst; PT_INTERP patched by autoPatchelfHook in nix/lean-release.nix (not built from source by this flake)";
        };
      };
    };
    vermilion = {
      repo = "brittonr/vermilion";
      expected_rev = "e73578c7cc307cfd333f506ac2b0ab063e3bdd3a";
      enforced_by = "scripts/verify-vermilion-core.sh";
      dev_override_flag = "--allow-unpinned-vermilion";
    };
  };

  verifyBinaryLines = builtins.concatStringsSep "\n" (
    map (
      name:
      let
        entry = verifierProvenance.lean_release.binaries.${name};
      in
      ''
        check_bin "${name}" "${lean}/${entry.rel_path}" "${entry.blake3}" "${entry.sha256}"
      ''
    ) (builtins.attrNames verifierProvenance.lean_release.binaries)
  );

  verifierProvenanceCheck = pkgs.runCommand "noble-verifier-provenance-check-${selection.lean.version}"
    {
      nativeBuildInputs = [
        pkgs.b3sum
        pkgs.coreutils
      ];
    }
    ''
      set -euo pipefail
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
      ${verifyBinaryLines}
    '';
in
{
  inherit verifierProvenance verifierProvenanceCheck;
}
