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
      # - `vermilion` is pinned to exact git commit `e73578c7cc307cfd333f506ac2b0ab063e3bdd3a`
      #   and enforced fail-closed by `cargo xtask verify-vermilion-core` (unless `--allow-unpinned-vermilion`).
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

      # Wave 52: Second-tier content-addressed prebuilt Lean 4.35 `.olean` layer for shared
      # regalloc / bounded-break base modules built strictly on top of verified `nobleBaseOleans`.
      # Inputs are strictly the pinned Lean 4.35 toolchain, `nobleBaseOleans`, and these 4 `.lean` files.
      regAllocBaseOleanModules = [
        "X86_64RegAllocSem"
        "X86_64ScalarSuperoptSem"
        "X86_64RegAllocLinkedSem"
        "NobleBoundedBreakSem"
      ];
      regAllocBaseOleanSources = pkgs.runCommand "noble-regalloc-base-olean-sources" { } ''
        mkdir -p "$out"
        ${builtins.concatStringsSep "\n" (
          map (m: ''cp "${./verification/gpu-lower/proofs + "/${m}.lean"}" "$out/${m}.lean"'') regAllocBaseOleanModules
        )}
      '';
      nobleSharedRegAllocOleans = pkgs.stdenvNoCC.mkDerivation {
        pname = "noble-shared-regalloc-oleans";
        version = selectionPolicy.lean.version;
        src = regAllocBaseOleanSources;
        nativeBuildInputs = [
          lean
          pkgs.python3
          pkgs.b3sum
          pkgs.coreutils
        ];
        dontConfigure = true;
        dontFixup = true;
        buildPhase = ''
          runHook preBuild
          STAGED_BASE="$TMPDIR/staged-base-oleans"
          BUILD_OUT="$PWD/build_out"
          mkdir -p "$STAGED_BASE" "$BUILD_OUT"

          python3 - \
            "${lean}/bin/lean" \
            "${lean}/lib/lean/libleanshared.so" \
            "${verifierProvenance.lean_release.binaries.lean.blake3}" \
            "${verifierProvenance.lean_release.binaries.lean.sha256}" \
            "${verifierProvenance.lean_release.binaries.libleanshared.blake3}" \
            "${verifierProvenance.lean_release.binaries.libleanshared.sha256}" \
            "${nobleBaseOleans}" \
            "${baseOleanSources}" \
            "$STAGED_BASE" \
            "$TMPDIR/parent_closure_b3.txt" <<'PY'
import hashlib, json, os, shutil, stat, struct, subprocess, sys

(
    lean_bin,
    lib_so,
    want_lean_b3,
    want_lean_sha,
    want_lib_b3,
    want_lib_sha,
    base_oleans_root,
    base_sources_dir,
    staged_base_dir,
    parent_closure_out,
) = sys.argv[1:11]

def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

def b3_hex_bytes(data: bytes) -> str:
    return subprocess.check_output(["b3sum", "--no-names", "-"], input=data).decode().strip()

def b3_hex_file(path: str) -> str:
    return subprocess.check_output(["b3sum", "--no-names", path]).decode().strip()

def assert_regular(path: str) -> None:
    st = os.lstat(path)
    if stat.S_ISLNK(st.st_mode) or not stat.S_ISREG(st.st_mode):
        raise SystemExit(f"ERROR: expected regular non-symlink file: {path}")

for label, path, wb3, wsha in [
    ("lean", lean_bin, want_lean_b3, want_lean_sha),
    ("libleanshared.so", lib_so, want_lib_b3, want_lib_sha),
]:
    assert_regular(path)
    gb3 = b3_hex_file(path)
    gsha = sha256_file(path)
    if gb3 != wb3 or gsha != wsha:
        raise SystemExit(f"ERROR: {label} pin mismatch: got b3={gb3} sha={gsha}, want b3={wb3} sha={wsha}")

base_fnames = sorted(f for f in os.listdir(base_sources_dir) if f.endswith(".lean"))
buf = bytearray(b"noble-pcc-release-source-closure/v1\0")
for fname in base_fnames:
    fpath = os.path.join(base_sources_dir, fname)
    assert_regular(fpath)
    raw = open(fpath, "rb").read()
    buf.extend(fname.encode("utf-8"))
    buf.append(0)
    buf.extend(struct.pack("<Q", len(raw)))
    buf.extend(bytes.fromhex(b3_hex_bytes(raw)))
closure_b3 = b3_hex_bytes(bytes(buf))

cache_key = b3_hex_bytes(
    f"noble-optb-base-olean-stage/v1\0{want_lean_sha}\0{want_lib_sha}\0{closure_b3}".encode("utf-8")
)
manifest_path = os.path.join(base_oleans_root, cache_key, "base-oleans-manifest.json")
assert_regular(manifest_path)
manifest = json.load(open(manifest_path, encoding="utf-8"))
if manifest.get("schema") != "noble-optb-base-olean-stage-manifest/v1":
    raise SystemExit(f"ERROR: unexpected base manifest schema: {manifest.get('schema')}")
if manifest.get("cache_key") != cache_key:
    raise SystemExit("ERROR: base manifest cache_key mismatch")
if manifest.get("lean_binary_sha256") != want_lean_sha or manifest.get("libleanshared_sha256") != want_lib_sha:
    raise SystemExit("ERROR: base manifest toolchain hash mismatch")
if manifest.get("base_closure_blake3") != closure_b3:
    raise SystemExit("ERROR: base manifest base_closure_blake3 mismatch")

pre = bytearray()
for part in [
    "noble-optb-base-olean-manifest/v1",
    manifest["schema"],
    manifest["cache_key"],
    manifest["lean_binary_sha256"],
    manifest["libleanshared_sha256"],
    manifest["base_closure_blake3"],
]:
    pre.extend(part.encode("utf-8"))
    pre.append(0)
for fname in sorted(manifest["olean_sha256"].keys()):
    pre.extend(fname.encode("utf-8"))
    pre.append(0)
    pre.extend(manifest["olean_sha256"][fname].encode("utf-8"))
    pre.append(0)
if b3_hex_bytes(bytes(pre)) != manifest.get("manifest_blake3"):
    raise SystemExit("ERROR: base manifest_blake3 verification failed")

for fname, want_sha in sorted(manifest["olean_sha256"].items()):
    src_olean = os.path.join(base_oleans_root, cache_key, fname)
    assert_regular(src_olean)
    got_sha = sha256_file(src_olean)
    if got_sha != want_sha:
        raise SystemExit(f"ERROR: base .olean SHA-256 mismatch for {fname}: got {got_sha}, want {want_sha}")
    dst_olean = os.path.join(staged_base_dir, fname)
    shutil.copyfile(src_olean, dst_olean)
    os.chmod(dst_olean, 0o400)

os.chmod(staged_base_dir, 0o500)
with open(parent_closure_out, "w", encoding="utf-8") as f:
    f.write(closure_b3)
print(f"Verified and staged {len(manifest['olean_sha256'])} base .oleans (closure={closure_b3[:16]}...)", flush=True)
PY

          LEAN_BIN="${lean}/bin/lean"
          # TCB Invariant #3: LEAN_PATH strictly [out_olean, staged_base].
          export LEAN_PATH="$BUILD_OUT:$STAGED_BASE"
          compile_mod() {
            echo "  compiling $1.lean ..."
            "$LEAN_BIN" -R "$PWD" -o "$BUILD_OUT/$1.olean" "$PWD/$1.lean"
          }
          compile_mod X86_64RegAllocSem
          compile_mod X86_64ScalarSuperoptSem & p1=$!
          compile_mod X86_64RegAllocLinkedSem & p2=$!
          wait "$p1" "$p2"
          compile_mod NobleBoundedBreakSem
          runHook postBuild
        '';
        installPhase = ''
          runHook preInstall
          mkdir -p "$out"
          python3 - \
            "$PWD" \
            "$PWD/build_out" \
            "$out" \
            "${verifierProvenance.lean_release.binaries.lean.sha256}" \
            "${verifierProvenance.lean_release.binaries.libleanshared.sha256}" \
            "$TMPDIR/parent_closure_b3.txt" \
            ${pkgs.lib.concatMapStringsSep " " pkgs.lib.escapeShellArg regAllocBaseOleanModules} <<'PY'
import hashlib, json, os, shutil, subprocess, sys

src_dir, build_out, out_dir, lean_sha, lib_sha, parent_closure_path = sys.argv[1:7]
mods = sorted(sys.argv[7:])
parent_closure_b3 = open(parent_closure_path, encoding="utf-8").read().strip()

def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

def b3_hex_file(path: str) -> str:
    return subprocess.check_output(["b3sum", "--no-names", path]).decode().strip()

def b3_hex_bytes(data: bytes) -> str:
    return subprocess.check_output(["b3sum", "--no-names", "-"], input=data).decode().strip()

source_blake3 = {}
source_sha256 = {}
olean_blake3 = {}
olean_sha256 = {}

for mod in mods:
    sf = f"{mod}.lean"
    of = f"{mod}.olean"
    sp = os.path.join(src_dir, sf)
    op = os.path.join(build_out, of)
    dst_op = os.path.join(out_dir, of)
    shutil.copyfile(op, dst_op)
    os.chmod(dst_op, 0o444)
    source_blake3[sf] = b3_hex_file(sp)
    source_sha256[sf] = sha256_file(sp)
    olean_blake3[of] = b3_hex_file(dst_op)
    olean_sha256[of] = sha256_file(dst_op)

schema = "noble-lean-ci-olean-layer/v1"
pre = bytearray()
for part in [
    "noble-lean-ci-olean-layer-manifest/v1",
    schema,
    lean_sha,
    lib_sha,
    parent_closure_b3,
]:
    pre.extend(part.encode("utf-8"))
    pre.append(0)
for section_name, mapping in [
    ("source_blake3", source_blake3),
    ("source_sha256", source_sha256),
    ("olean_blake3", olean_blake3),
    ("olean_sha256", olean_sha256),
]:
    pre.extend(section_name.encode("utf-8"))
    pre.append(0)
    for k in sorted(mapping.keys()):
        pre.extend(k.encode("utf-8"))
        pre.append(0)
        pre.extend(mapping[k].encode("utf-8"))
        pre.append(0)

manifest = {
    "schema": schema,
    "lean_binary_sha256": lean_sha,
    "libleanshared_sha256": lib_sha,
    "parent_base_closure_blake3": parent_closure_b3,
    "source_blake3": source_blake3,
    "source_sha256": source_sha256,
    "olean_blake3": olean_blake3,
    "olean_sha256": olean_sha256,
    "manifest_blake3": b3_hex_bytes(bytes(pre)),
}
mpath = os.path.join(out_dir, "layer-manifest.json")
with open(mpath, "w", encoding="utf-8") as f:
    json.dump(manifest, f, indent=2, sort_keys=True)
    f.write("\n")
os.chmod(mpath, 0o444)
PY
          runHook postInstall
        '';
      };
      rustPlatform = pkgs.makeRustPlatform {
        cargo = rust;
        rustc = rust;
      };
      mkRustFleetPackages = targetPkgs: rp: {
        noble = rp.buildRustPackage {
          pname = "noble";
          version = "0.1.0";
          src = self;
          cargoBuildFlags = [
            "-p"
            "noble-tools"
            "--bin"
            "noble"
          ];
          cargoLock.lockFile = ./Cargo.lock;
          doCheck = false;
          meta = {
            description = "Unified Noble CLI for proof-carrying code, UCM content-addressed store, and verification";
            mainProgram = "noble";
          };
        };
        noble-iroh-store = rp.buildRustPackage {
          pname = "noble-iroh-store";
          version = "0.1.0";
          src = self;
          cargoRoot = "tools";
          buildAndTestSubdir = "tools";
          cargoBuildFlags = [
            "-p"
            "noble-iroh-store"
            "--bin"
            "noble-iroh-store"
          ];
          cargoLock.lockFile = ./tools/Cargo.lock;
          doCheck = false;
          meta = {
            description = "Zero-trust distributed code/proof store CLI and daemon over Iroh QUIC (strictly outside Noble TCB)";
            mainProgram = "noble-iroh-store";
          };
        };
        noble-execd = rp.buildRustPackage {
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
        noble-pack = rp.buildRustPackage {
          pname = "noble-pack";
          version = "0.1.0";
          src = self;
          cargoRoot = "tools/noble-pack";
          buildAndTestSubdir = "tools/noble-pack";
          cargoLock.lockFile = ./tools/noble-pack/Cargo.lock;
          nativeCheckInputs = [ targetPkgs.bun ];
          meta = {
            description = "Single-file page-aligned proof-carrying .npkg container packer, inspector, SQL projector, and verifier";
            mainProgram = "noble-pack";
          };
        };
        noble-witness-check = rp.buildRustPackage {
          pname = "noble-witness-check";
          version = "0.1.0";
          src = self;
          cargoBuildFlags = [
            "-p"
            "noble-witness-check"
          ];
          cargoLock.lockFile = ./Cargo.lock;
          doCheck = false;
          meta = {
            description = "Standalone zero-compiler-dependency Noble PCC witness, LMS manifest, .so, and .npkg verifier";
            mainProgram = "noble-witness-check";
          };
        };
        noble-human-signer = rp.buildRustPackage {
          pname = "noble-human-signer";
          version = "0.1.0";
          src = self;
          cargoRoot = "tools";
          buildAndTestSubdir = "tools";
          cargoBuildFlags = [
            "-p"
            "noble-human-signer"
            "--bin"
            "noble-human-signer"
          ];
          cargoLock.lockFile = ./tools/Cargo.lock;
          doCheck = false;
          meta = {
            description = "Outside-TCB stateful 2-level NIST SP 800-208 HSS/LMS human-approval signer CLI for Noble spec dossiers";
            mainProgram = "noble-human-signer";
          };
        };
        noble-xtask = rp.buildRustPackage {
          pname = "xtask";
          version = "0.1.0";
          src = self;
          cargoBuildFlags = [
            "-p"
            "xtask"
          ];
          cargoLock.lockFile = ./Cargo.lock;
          doCheck = false;
          meta = {
            description = "Pure-Rust cargo xtask automation replacing repository bash and Python scripts";
            mainProgram = "xtask";
          };
        };
      };
      rustFleetPackagesX86 = mkRustFleetPackages pkgs rustPlatform;
      inherit (rustFleetPackagesX86)
        noble
        noble-iroh-store
        noble-execd
        noble-pack
        noble-witness-check
        noble-human-signer
        noble-xtask
        ;

      pkgsAarch64 = import nixpkgs {
        system = "aarch64-linux";
        overlays = [ (import rust-overlay) ];
      };
      rustAarch64 = pkgsAarch64.rust-bin.fromRustupToolchainFile ./rust-toolchain.toml;
      rustPlatformAarch64 = pkgsAarch64.makeRustPlatform {
        cargo = rustAarch64;
        rustc = rustAarch64;
      };
      rustFleetPackagesAarch64 = mkRustFleetPackages pkgsAarch64 rustPlatformAarch64;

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

          echo "=== [2/6] cargo test: Adapted LAP + live Lean 4.35 X86_64EncodingDiff & Aarch64EncodingDiff + AArch64 E2E + RewriteOpt + Standing Recipes + Corpus Coverage + Workflow Foundry/ECP5 ==="
          cargo test --offline --frozen --release --target "$TARGET_TRIPLE" \
            -p noble-lower \
            --test x86_typed_differential \
            --test aarch64_typed_differential \
            --test aarch64_lower_e2e \
            --test rewrite_opt_e2e \
            --test recipe_standing_replay \
            --test native_refine_corpus_coverage
          cargo test --offline --frozen --release --target "$TARGET_TRIPLE" \
            -p noble-workflow-tools --lib --example rsi_foundry_demo --example ecp5_live_bench
          cargo test --offline --frozen --release --target "$TARGET_TRIPLE" \
            -p noble-workflow-tools --example ecp5_spatial_bench -- --skip live_yosys_formal_equiv_all_three_engines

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

          echo "=== [6/7] noble-ci-gates baseline-manifest --check ==="
          "$GATES_BIN" baseline-manifest --check --noble-lower "$LOWER_BIN"

          echo "=== [7/7] noble-ci-gates verus-ast-audit ==="
          "$GATES_BIN" verus-ast-audit > "$TMPDIR/verus-ast-audit.json"
          head -c 400 "$TMPDIR/verus-ast-audit.json"
          echo

          runHook postCheck
        '';
        meta = {
          description = "Offline Rust TCB core tests, Adapted LAP + live Lean 4.35 encoding differential, and noble-ci-gates proof check";
        };
      };

      verus-ast-audit = pkgs.runCommand "noble-verus-ast-audit"
        {
          nativeBuildInputs = [ rust-tcb-lap-and-gates ];
        }
        ''
          set -euo pipefail
          mkdir -p "$out"
          noble-ci-gates verus-ast-audit --repo-root "${self}" > "$out/verus-ast-audit.json"
          echo "VERUS_AST_AUDIT_PASS" > "$out/status.txt"
        '';

      tcb-hygiene-and-zero-posix = pkgs.stdenvNoCC.mkDerivation {
        pname = "noble-tcb-hygiene-and-zero-posix";
        version = "0.1.0";
        src = self;
        nativeBuildInputs = [
          noble-xtask
          pkgs.git
          pkgs.llvmPackages_21.clang-unwrapped
          pkgs.coreutils
        ];
        dontConfigure = true;
        dontFixup = true;
        buildPhase = ''
          set -eo pipefail
          runHook preBuild

          export HOME="$TMPDIR/home"
          mkdir -p "$HOME"
          WORK="$TMPDIR/repo"
          cp -a "$src" "$WORK"
          chmod -R u+w "$WORK"
          cd "$WORK"

          # Create a clean git index over the flake source tree so `git ls-files`
          # executes identically inside Nix's pure sandbox.
          git init -q
          git add -A

          export NOBLE_FREESTANDING_CLANG="${pkgs.llvmPackages_21.clang-unwrapped}/bin/clang"

          echo "=== [1/2] xtask check-tcb-hygiene ==="
          xtask check-tcb-hygiene | tee "$TMPDIR/tcb-hygiene.log"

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
          description = "Static TCB hygiene gates (14/14) and 3-target freestanding C99 zero-POSIX compile check";
        };
      };

      sdk-conformance-and-workflows =
        let
          lib = pkgs.lib;
          sdkWorkflowSrc = lib.fileset.toSource {
            root = ./.;
            fileset = lib.fileset.unions [
              ./.cargo
              ./Cargo.toml
              ./Cargo.lock
              ./crates
              ./xtask
              ./pins
              ./examples/sdk-bun
              ./examples/sdk-go
              ./tests/npkg-conformance-v1
              ./tests/nsto-conformance-v1
              ./workflows
            ];
          };
        in
        pkgs.stdenv.mkDerivation {
          pname = "noble-sdk-conformance-and-workflows";
          version = "0.1.0";
          src = sdkWorkflowSrc;
          cargoDeps = rustPlatform.importCargoLock {
            lockFile = ./Cargo.lock;
          };
          nativeBuildInputs = [
            rust
            rustPlatform.cargoSetupHook
            noble-xtask
            pkgs.python3
            pkgs.bun
            pkgs.go
            pkgs.nickel
            pkgs.b3sum
            pkgs.coreutils
          ];
          dontConfigure = true;
          dontFixup = true;
          buildPhase = ''
            set -eo pipefail
            runHook preBuild

            export HOME="$TMPDIR/home"
            export GOCACHE="$TMPDIR/go-cache"
            export GOPATH="$TMPDIR/gopath"
            export GOPROXY="off"
            export GOSUMDB="off"
            export CARGO_TARGET_DIR="$TMPDIR/cargo-target"
            mkdir -p "$HOME" "$GOCACHE" "$GOPATH" "$CARGO_TARGET_DIR/release"
            ln -s "${noble-witness-check}/bin/noble-witness-check" "$CARGO_TARGET_DIR/release/noble-witness-check"

            LOG="$TMPDIR/sdk-conformance-and-workflows.log"
            : > "$LOG"

            echo "=== [1/4] Bun SDK (.npkg 46-vector zero-dlopen conformance) ===" | tee -a "$LOG"
            bun test examples/sdk-bun/ 2>&1 | tee -a "$LOG"

            echo "=== [3/5] Go SDK (.npkg 46-vector + NSTO v1 40-vector conformance) ===" | tee -a "$LOG"
            (cd examples/sdk-go && go test -count=1 -v ./...) 2>&1 | tee -a "$LOG"

            echo "=== [4/5] 5-Verifier Cross-Language .npkg Differential Fuzzer (250 seeded cases: Python, Bun, Go, noble-witness-check, #![no_std] noble-verify-core) ===" | tee -a "$LOG"
            xtask diff-fuzz-5-verifiers --seed 53 --cases 250 2>&1 | tee -a "$LOG"

            echo "=== [5/5] Nickel static typecheck + export validation (workflows/*.ncl) ===" | tee -a "$LOG"
            python3 - "$PWD/workflows" <<'PY' 2>&1 | tee -a "$LOG"
import glob, json, os, subprocess, sys

wf_dir = sys.argv[1]
files = sorted(glob.glob(os.path.join(wf_dir, "*.ncl")))
if len(files) < 27:
    raise SystemExit(f"ERROR: expected >= 27 workflows/*.ncl files, found {len(files)}")

for path in files:
    rel = os.path.basename(path)
    tc = subprocess.run(["nickel", "typecheck", path], capture_output=True, text=True)
    if tc.returncode != 0:
        raise SystemExit(f"ERROR: nickel typecheck failed for {rel}:\n{tc.stdout}\n{tc.stderr}")
    ex = subprocess.run(["nickel", "export", path], capture_output=True, text=True)
    if ex.returncode != 0:
        raise SystemExit(f"ERROR: nickel export failed for {rel}:\n{ex.stdout}\n{ex.stderr}")
    try:
        parsed = json.loads(ex.stdout)
    except json.JSONDecodeError as e:
        raise SystemExit(f"ERROR: nickel export produced invalid JSON for {rel}: {e}")
    if not isinstance(parsed, dict) or not parsed:
        raise SystemExit(f"ERROR: nickel export for {rel} did not produce a non-empty JSON object")
    print(f"  [NICKEL OK] workflows/{rel} (keys={len(parsed)})", flush=True)

print(f"[WORKFLOWS PASS] {len(files)}/{len(files)} workflows/*.ncl passed nickel typecheck + export", flush=True)
PY

            echo "SDK_CONFORMANCE_AND_WORKFLOWS_PASS" | tee -a "$LOG"
            runHook postBuild
          '';
          installPhase = ''
            runHook preInstall
            mkdir -p "$out"
            cp "$TMPDIR/sdk-conformance-and-workflows.log" "$out/sdk-conformance-and-workflows.log"
            runHook postInstall
          '';
          meta = {
            description = "Pure-sandbox offline Python, Bun, and Go .npkg SDK conformance tests, 5-verifier differential fuzzer, and Nickel static typecheck & export of all workflows/*.ncl";
          };
        };

      # Reproducible offline ULX3S Lattice ECP5 split bitstreams built with flake-pinned nixpkgs
      # (`yosys 0.62` + `nextpnr 0.9` + `ecppack`, 3/3 positive timing slack on Wave 52 v2 tops).
      # Note: Wave 53 v3 crystal-locked EHXPLLL full-die tops (`ulx3s_noble_{chacha20_12lane,mlkem_9lane,blake3_8lane}_v3_top.v`)
      # require `yosys 0.70` + `nextpnr 0.11.1` per `pins/fpga-toolchain.json` (`105.98 > 100.0 MHz` on blake3_8lane_v3,
      # vs `99.78 MHz` on older nixpkgs `yosys 0.62` / `nextpnr 0.9`); we never pass `--timing-allow-fail`.
      fpga-ecp5-bitstreams =
        let
          lib = pkgs.lib;
          rtlSrc = lib.fileset.toSource {
            root = ./tools/noble-rtl;
            fileset = lib.fileset.unions [
              ./tools/noble-rtl/noble_spatial_crypto_rtl.v
              ./tools/noble-rtl/ulx3s_noble_chacha20_8lane_top.v
              ./tools/noble-rtl/ulx3s_noble_mlkem_dsp_top.v
              ./tools/noble-rtl/ulx3s_noble_blake3_4lane_top.v
              ./tools/noble-rtl/ulx3s_v20.lpf
            ];
          };
        in
        pkgs.stdenvNoCC.mkDerivation {
          pname = "noble-fpga-ecp5-bitstreams";
          version = "0.1.0";
          src = rtlSrc;
          nativeBuildInputs = [
            pkgs.yosys
            pkgs.nextpnr
            pkgs.trellis
            pkgs.b3sum
            pkgs.python3
            pkgs.coreutils
          ];
          dontConfigure = true;
          dontFixup = true;
          buildPhase = ''
            runHook preBuild
            WORK="$TMPDIR/fpga-work"
            OUT_BITS="$TMPDIR/fpga-bits"
            mkdir -p "$WORK" "$OUT_BITS"
            cp "$src"/*.v "$src"/*.lpf "$WORK/"
            chmod 0644 "$WORK"/*.v "$WORK"/*.lpf
            cd "$WORK"

            build_bitstream() {
              local top="$1"
              echo "=== [FPGA] yosys + nextpnr-ecp5 (router1, seed=1, timeout 180s) + ecppack --compress: $top ==="
              yosys -q -p "read_verilog noble_spatial_crypto_rtl.v ''${top}.v; synth_ecp5 -top ''${top} -json ''${top}.json; tee -q -o stat_''${top}.json stat -json"
              timeout 180 nextpnr-ecp5 -q \
                --25k --package CABGA381 --speed 6 \
                --seed 1 --router router1 \
                --json "''${top}.json" \
                --lpf ulx3s_v20.lpf \
                --textcfg "''${top}.config" \
                --report "''${top}_pnr_report.json"
              ecppack --compress "''${top}.config" "$OUT_BITS/''${top}.bit"
            }

            build_bitstream ulx3s_noble_chacha20_8lane_top & p1=$!
            build_bitstream ulx3s_noble_mlkem_dsp_top & p2=$!
            build_bitstream ulx3s_noble_blake3_4lane_top & p3=$!
            fail_fpga=0
            wait "$p1" || fail_fpga=1
            wait "$p2" || fail_fpga=1
            wait "$p3" || fail_fpga=1
            if [ "$fail_fpga" -ne 0 ]; then
              echo "ERROR: one or more ECP5 split bitstream builds failed" >&2
              exit 1
            fi

            python3 - "$WORK" "$OUT_BITS" "$TMPDIR/manifest.json" \
              "${pkgs.yosys}/bin/yosys" \
              "${pkgs.nextpnr}/bin/nextpnr-ecp5" \
              "${pkgs.trellis}/bin/ecppack" <<'PY'
import hashlib, json, os, subprocess, sys

work_dir, bits_dir, manifest_out, yosys_bin, nextpnr_bin, ecppack_bin = sys.argv[1:7]

def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

def b3_hex_file(path: str) -> str:
    return subprocess.check_output(["b3sum", "--no-names", path]).decode().strip()

def b3_hex_bytes(data: bytes) -> str:
    return subprocess.check_output(["b3sum", "--no-names", "-"], input=data).decode().strip()

def tool_version(bin_path: str) -> str:
    proc = subprocess.run([bin_path, "--version"], capture_output=True, text=True)
    text = (proc.stdout or proc.stderr).strip()
    return text.splitlines()[0] if text else "unknown"

rtl_files = [
    "noble_spatial_crypto_rtl.v",
    "ulx3s_noble_blake3_4lane_top.v",
    "ulx3s_noble_chacha20_8lane_top.v",
    "ulx3s_noble_mlkem_dsp_top.v",
    "ulx3s_v20.lpf",
]
rtl_sources = {}
for fname in sorted(rtl_files):
    p = os.path.join(work_dir, fname)
    rtl_sources[fname] = {
        "bytes": os.path.getsize(p),
        "blake3": b3_hex_file(p),
        "sha256": sha256_file(p),
    }

engines = [
    ("ulx3s_noble_blake3_4lane_top", False),
    ("ulx3s_noble_chacha20_8lane_top", False),
    ("ulx3s_noble_mlkem_dsp_top", True),
]
bitstreams = {}
bundle_pre = bytearray(b"noble-ecp5-w52-split-bitstream-bundle/v1\0")

for top, requires_dsp in engines:
    bit_name = f"{top}.bit"
    bit_path = os.path.join(bits_dir, bit_name)
    if not os.path.isfile(bit_path) or os.path.getsize(bit_path) == 0:
        raise SystemExit(f"ERROR: missing or empty bitstream {bit_path}")
    stat_val = json.load(open(os.path.join(work_dir, f"stat_{top}.json"), encoding="utf-8"))
    pnr_val = json.load(open(os.path.join(work_dir, f"{top}_pnr_report.json"), encoding="utf-8"))

    cells = stat_val.get("design", {}).get("num_cells_by_type", {})
    yosys_dsp = int(cells.get("MULT18X18D", 0))
    util = pnr_val.get("utilization", {})
    comb_used = int(util.get("TRELLIS_COMB", {}).get("used", 0))
    ff_used = int(util.get("TRELLIS_FF", {}).get("used", 0))
    dsp_used = int(util.get("MULT18X18D", {}).get("used", 0))

    if requires_dsp and (yosys_dsp == 0 or dsp_used == 0):
        raise SystemExit(f"ERROR: {top} failed DSP check (yosys_dsp={yosys_dsp}, pnr_dsp={dsp_used})")

    sys_fmax = 0.0
    sys_constraint = 0.0
    for clk_name, entry in (pnr_val.get("fmax") or {}).items():
        if clk_name == "sys_clk" or "sys_clk" in clk_name:
            sys_fmax = float(entry.get("achieved", 0.0))
            sys_constraint = float(entry.get("constraint", 0.0))
    if sys_fmax <= 0.0 or sys_fmax <= sys_constraint:
        raise SystemExit(
            f"ERROR: {top} timing closure failed: sys_clk achieved={sys_fmax:.2f} MHz <= constraint={sys_constraint:.2f} MHz"
        )

    bit_b3 = b3_hex_file(bit_path)
    bit_sha = sha256_file(bit_path)
    bit_bytes = os.path.getsize(bit_path)
    bundle_pre.extend(bit_name.encode("utf-8"))
    bundle_pre.append(0)
    bundle_pre.extend(bit_b3.encode("utf-8"))
    bundle_pre.append(0)

    bitstreams[bit_name] = {
        "top_module": top,
        "bytes": bit_bytes,
        "blake3": bit_b3,
        "sha256": bit_sha,
        "lut4": int(cells.get("LUT4", 0)),
        "trellis_comb_used": comb_used,
        "trellis_ff_used": ff_used,
        "mult18x18d_used": dsp_used,
        "sys_clk_fmax_mhz": round(sys_fmax, 2),
        "sys_clk_constraint_mhz": round(sys_constraint, 2),
    }
    print(
        f"[FPGA BITSTREAM OK] {bit_name}: {bit_bytes} B, blake3={bit_b3[:16]}..., "
        f"COMB={comb_used}, FF={ff_used}, DSP={dsp_used}, sys_clk={sys_fmax:.2f}>{sys_constraint:.2f} MHz",
        flush=True,
    )

toolchain = {
    "yosys": {"version": tool_version(yosys_bin), "blake3": b3_hex_file(yosys_bin)},
    "nextpnr_ecp5": {"version": tool_version(nextpnr_bin), "blake3": b3_hex_file(nextpnr_bin)},
    "ecppack": {"version": tool_version(ecppack_bin), "blake3": b3_hex_file(ecppack_bin)},
}
bundle_b3 = b3_hex_bytes(bytes(bundle_pre))

manifest = {
    "schema": "noble-fpga-ecp5-bitstreams-manifest/v1",
    "target": {
        "board": "ulx3s",
        "device": "LFE5U-25F",
        "package": "CABGA381",
        "speed_grade": 6,
        "nextpnr_router": "router1",
        "nextpnr_seed": 1,
        "ecppack_flags": ["--compress"],
    },
    "toolchain": toolchain,
    "rtl_sources": rtl_sources,
    "bitstreams": bitstreams,
    "bundle_blake3": bundle_b3,
}
canonical = json.dumps(manifest, sort_keys=True, separators=(",", ":")).encode("utf-8")
manifest["manifest_blake3"] = b3_hex_bytes(b"noble-fpga-ecp5-bitstreams-manifest/v1\0" + canonical)

with open(manifest_out, "w", encoding="utf-8") as f:
    json.dump(manifest, f, indent=2, sort_keys=True)
    f.write("\n")
print(f"[FPGA MANIFEST OK] bundle_blake3={bundle_b3} manifest_blake3={manifest['manifest_blake3']}", flush=True)
PY
            runHook postBuild
          '';
          installPhase = ''
            runHook preInstall
            mkdir -p "$out"
            cp "$TMPDIR/fpga-bits"/*.bit "$out/"
            cp "$TMPDIR/manifest.json" "$out/manifest.json"
            chmod 0444 "$out"/*.bit "$out/manifest.json"
            runHook postInstall
          '';
          meta = {
            description = "Reproducible offline Lattice ECP5 ULX3S split spatial bitstreams (v2 nixpkgs yosys-0.62/nextpnr-0.9: ChaCha20-8lane, ML-KEM-DSP, BLAKE3-4lane; v3 full-die requires pins/fpga-toolchain.json yosys-0.70/nextpnr-0.11.1)";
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

      # Wave 53 Track A: Per-Module Content-Addressed Lean 4.35 `.olean` Nix DAG.
      # Every canonical proof module `M` gets its own minimal-input Nix derivation
      # (`noble-lean-olean-<M>`) whose inputs are strictly:
      #   1. The pinned Lean 4.35.0 toolchain (`lean`, verified against `verifierProvenance`
      #      exact SHA-256 + BLAKE3 pins for both `lean` and `libleanshared.so`),
      #   2. The single source file `verification/gpu-lower/proofs/<M>.lean`, and
      #   3. The per-module `.olean` derivations for its transitive local dependencies.
      #
      # Each derivation verifies every transitive dependency's `module-manifest.json`
      # (`manifest_blake3`, exact toolchain SHA-256 + BLAKE3 pins, transitive dependency
      # consistency, and per-`.olean` SHA-256 + BLAKE3), stages them into a private
      # read-only `0o500`/`0o400` `staged_base_dir` with `LEAN_PATH=[out_olean, staged_base]`
      # (TCB Invariant #3), compiles `<M>.lean`, and emits `$out/<M>.olean` + a
      # domain-separated BLAKE3-committed `$out/module-manifest.json`.
      allProofModNames = map (f: pkgs.lib.removeSuffix ".lean" f) (
        builtins.filter (f: pkgs.lib.hasSuffix ".lean" f) (builtins.attrNames proofsEntries)
      );

      mkSingleLeanOlean =
        mod:
        let
          lib = pkgs.lib;
          transDeps = builtins.sort builtins.lessThan (
            builtins.filter (d: d != mod) (resolveLeanClosure [ mod ])
          );
          directDeps = builtins.sort builtins.lessThan (directLocalLeanImports mod);
          depSpecs = map (d: {
            module = d;
            dir = toString leanModuleOleans.${d};
          }) transDeps;
          modSrc = lib.fileset.toSource {
            root = proofsDir;
            fileset = proofsDir + "/${mod}.lean";
          };
        in
        pkgs.stdenvNoCC.mkDerivation {
          pname = "noble-lean-olean-${mod}";
          version = verifierPins.lean_version;
          src = modSrc;
          nativeBuildInputs = [
            lean
            pkgs.python3
            pkgs.b3sum
            pkgs.coreutils
          ];
          depSpecsJson = builtins.toJSON depSpecs;
          directDepsJson = builtins.toJSON directDeps;
          passAsFile = [
            "depSpecsJson"
            "directDepsJson"
          ];
          dontConfigure = true;
          dontFixup = true;
          buildPhase = ''
            runHook preBuild
            PROOFS_DIR="$TMPDIR/proofs"
            BUILD_OUT="$TMPDIR/build_out"
            STAGED_BASE="$TMPDIR/staged-base-oleans"
            mkdir -p "$PROOFS_DIR" "$BUILD_OUT" "$STAGED_BASE"
            cp "$src/${mod}.lean" "$PROOFS_DIR/${mod}.lean"
            chmod 0644 "$PROOFS_DIR/${mod}.lean"

            python3 - \
              "${mod}" \
              "$PROOFS_DIR" \
              "$BUILD_OUT" \
              "$STAGED_BASE" \
              "$TMPDIR/out_manifest.json" \
              "${lean}/bin/lean" \
              "${lean}/lib/lean/libleanshared.so" \
              "${verifierProvenance.lean_release.binaries.lean.blake3}" \
              "${verifierProvenance.lean_release.binaries.lean.sha256}" \
              "${verifierProvenance.lean_release.binaries.libleanshared.blake3}" \
              "${verifierProvenance.lean_release.binaries.libleanshared.sha256}" \
              "$depSpecsJsonPath" \
              "$directDepsJsonPath" <<'PY'
import hashlib, json, os, re, shutil, stat, subprocess, sys, time

(
    mod_name,
    proofs_dir,
    build_out,
    staged_base_dir,
    out_manifest_path,
    lean_bin,
    lib_so,
    want_lean_b3,
    want_lean_sha,
    want_lib_b3,
    want_lib_sha,
    dep_specs_path,
    direct_deps_path,
) = sys.argv[1:14]

SCHEMA = "noble-lean-per-module-olean/v1"

def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

def b3_hex_bytes(data: bytes) -> str:
    return subprocess.check_output(["b3sum", "--no-names", "-"], input=data).decode().strip()

def b3_hex_files(paths: list[str]) -> dict[str, str]:
    if not paths:
        return {}
    out = subprocess.check_output(["b3sum", "--no-names", *paths]).decode().splitlines()
    if len(out) != len(paths):
        raise SystemExit(f"ERROR: b3sum returned {len(out)} digests for {len(paths)} files")
    return dict(zip(paths, (line.strip() for line in out)))

def assert_regular(path: str) -> None:
    st = os.lstat(path)
    if stat.S_ISLNK(st.st_mode) or not stat.S_ISREG(st.st_mode):
        raise SystemExit(f"ERROR: expected regular non-symlink file: {path}")

def compute_manifest_blake3(m: dict) -> str:
    pre = bytearray()
    for part in [
        "noble-lean-per-module-olean-manifest/v1",
        m["schema"],
        m["module"],
        m["lean_binary_sha256"],
        m["lean_binary_blake3"],
        m["libleanshared_sha256"],
        m["libleanshared_blake3"],
        m["source_file"],
        m["source_blake3"],
        m["source_sha256"],
        m["olean_file"],
        m["olean_blake3"],
        m["olean_sha256"],
    ]:
        pre.extend(part.encode("utf-8"))
        pre.append(0)
    pre.extend(b"transitive_deps\0")
    for dep_mod in sorted(m["transitive_deps"].keys()):
        info = m["transitive_deps"][dep_mod]
        for part in [dep_mod, info["source_blake3"], info["olean_sha256"], info["olean_blake3"]]:
            pre.extend(part.encode("utf-8"))
            pre.append(0)
    return b3_hex_bytes(bytes(pre))

# TCB Invariant #5: verify exact pinned Lean binary & libleanshared.so digests.
assert_regular(lean_bin)
assert_regular(lib_so)
tool_b3 = b3_hex_files([lean_bin, lib_so])
for label, path, wb3, wsha in [
    ("lean", lean_bin, want_lean_b3, want_lean_sha),
    ("libleanshared.so", lib_so, want_lib_b3, want_lib_sha),
]:
    gb3 = tool_b3[path]
    gsha = sha256_file(path)
    if gb3 != wb3 or gsha != wsha:
        raise SystemExit(f"ERROR: {label} pin mismatch: got b3={gb3} sha={gsha}, want b3={wb3} sha={wsha}")

dep_specs = json.load(open(dep_specs_path, encoding="utf-8"))
direct_deps = set(json.load(open(direct_deps_path, encoding="utf-8")))

# Verify all transitive dependency manifests & `.olean` files before staging.
verified_deps: dict[str, dict] = {}
olean_paths: list[str] = []
dep_entries: list[tuple[str, str, dict]] = []
for spec in dep_specs:
    dep = spec["module"]
    dep_dir = spec["dir"]
    if dep == mod_name or dep in verified_deps:
        raise SystemExit(f"ERROR: invalid or duplicate dependency {dep} for {mod_name}")
    mpath = os.path.join(dep_dir, "module-manifest.json")
    opath = os.path.join(dep_dir, f"{dep}.olean")
    assert_regular(mpath)
    assert_regular(opath)
    dm = json.load(open(mpath, encoding="utf-8"))
    if dm.get("schema") != SCHEMA or dm.get("module") != dep:
        raise SystemExit(f"ERROR: unexpected manifest schema/module for {dep}: {dm.get('schema')} / {dm.get('module')}")
    if (
        dm.get("lean_binary_sha256") != want_lean_sha
        or dm.get("lean_binary_blake3") != want_lean_b3
        or dm.get("libleanshared_sha256") != want_lib_sha
        or dm.get("libleanshared_blake3") != want_lib_b3
    ):
        raise SystemExit(f"ERROR: toolchain pin mismatch in dependency manifest {dep}")
    if compute_manifest_blake3(dm) != dm.get("manifest_blake3"):
        raise SystemExit(f"ERROR: manifest_blake3 verification failed for dependency {dep}")
    dep_entries.append((dep, opath, dm))
    olean_paths.append(opath)
    verified_deps[dep] = dm

dep_olean_b3 = b3_hex_files(olean_paths)
for dep, opath, dm in dep_entries:
    got_sha = sha256_file(opath)
    got_b3 = dep_olean_b3[opath]
    if got_sha != dm["olean_sha256"] or got_b3 != dm["olean_blake3"]:
        raise SystemExit(
            f"ERROR: dependency {dep}.olean tamper: got sha={got_sha} b3={got_b3}, want sha={dm['olean_sha256']} b3={dm['olean_blake3']}"
        )
    for sub_dep, sub_info in dm["transitive_deps"].items():
        if sub_dep not in verified_deps:
            raise SystemExit(f"ERROR: {dep} requires transitive dep {sub_dep} missing from inputs of {mod_name}")
        sub_m = verified_deps[sub_dep]
        if (
            sub_info["source_blake3"] != sub_m["source_blake3"]
            or sub_info["olean_sha256"] != sub_m["olean_sha256"]
            or sub_info["olean_blake3"] != sub_m["olean_blake3"]
        ):
            raise SystemExit(f"ERROR: transitive dep digest mismatch between {dep} and {sub_dep}")

missing_direct = sorted(direct_deps - set(verified_deps.keys()))
if missing_direct:
    raise SystemExit(f"ERROR: direct imports missing from verified deps for {mod_name}: {missing_direct}")

# TCB Invariant #3: stage verified transitive `.olean`s into private 0o500/0o400 dir
# and set LEAN_PATH strictly to [out_olean, staged_base].
for dep, opath, dm in dep_entries:
    dst_olean = os.path.join(staged_base_dir, f"{dep}.olean")
    shutil.copyfile(opath, dst_olean)
    if sha256_file(dst_olean) != dm["olean_sha256"]:
        raise SystemExit(f"ERROR: post-copy SHA-256 mismatch for staged {dep}.olean")
    os.chmod(dst_olean, 0o400)

if dep_entries:
    os.chmod(staged_base_dir, 0o500)
    effective_lean_path = f"{build_out}:{staged_base_dir}"
else:
    effective_lean_path = build_out

src_file = f"{mod_name}.lean"
src_path = os.path.join(proofs_dir, src_file)
assert_regular(src_path)
out_file = f"{mod_name}.olean"
out_olean = os.path.join(build_out, out_file)

t0 = time.monotonic()
env = os.environ.copy()
env["LEAN_PATH"] = effective_lean_path
proc = subprocess.run(
    [lean_bin, "-R", proofs_dir, "-o", out_olean, src_path],
    env=env,
    capture_output=True,
    text=True,
)
if proc.returncode != 0:
    sys.stderr.write(f"ERROR compiling {src_file} (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}\n")
    raise SystemExit(proc.returncode)
dt = time.monotonic() - t0
assert_regular(out_olean)

out_b3 = b3_hex_files([src_path, out_olean])
manifest = {
    "schema": SCHEMA,
    "module": mod_name,
    "lean_binary_sha256": want_lean_sha,
    "lean_binary_blake3": want_lean_b3,
    "libleanshared_sha256": want_lib_sha,
    "libleanshared_blake3": want_lib_b3,
    "source_file": src_file,
    "source_blake3": out_b3[src_path],
    "source_sha256": sha256_file(src_path),
    "olean_file": out_file,
    "olean_blake3": out_b3[out_olean],
    "olean_sha256": sha256_file(out_olean),
    "transitive_deps": {
        dep: {
            "source_blake3": verified_deps[dep]["source_blake3"],
            "olean_sha256": verified_deps[dep]["olean_sha256"],
            "olean_blake3": verified_deps[dep]["olean_blake3"],
        }
        for dep in sorted(verified_deps.keys())
    },
}
manifest["manifest_blake3"] = compute_manifest_blake3(manifest)
with open(out_manifest_path, "w", encoding="utf-8") as f:
    json.dump(manifest, f, indent=2, sort_keys=True)
    f.write("\n")

print(
    f"[LEAN OLEAN DAG] {mod_name}.olean compiled in {dt:.1f}s "
    f"(staged_deps={len(verified_deps)}, olean_sha256={manifest['olean_sha256'][:16]}...)",
    flush=True,
)
PY
            runHook postBuild
          '';
          installPhase = ''
            runHook preInstall
            mkdir -p "$out"
            cp "$TMPDIR/build_out/${mod}.olean" "$out/${mod}.olean"
            cp "$TMPDIR/out_manifest.json" "$out/module-manifest.json"
            chmod 0444 "$out/${mod}.olean" "$out/module-manifest.json"
            runHook postInstall
          '';
          meta = {
            description = "Content-addressed verified Lean 4.35 .olean artifact for ${mod}";
          };
        };

      leanModuleOleans = builtins.listToAttrs (
        map (mod: {
          name = mod;
          value = mkSingleLeanOlean mod;
        }) allProofModNames
      );

      mkLeanTripleKernelCheck =
        {
          pname,
          description,
          receiptName,
          passBanner,
          modules,
          usePerModuleOleans ? true,
          prebuiltBaseOleans ? nobleBaseOleans,
          prebuiltBaseSources ? baseOleanSources,
          prebuiltRegAllocOleans ? nobleSharedRegAllocOleans,
        }:
        let
          lib = pkgs.lib;
          rootMods = map (m: m.name) modules;
          leanClosure = resolveLeanClosure rootMods;
          nonRootMods = builtins.sort builtins.lessThan (
            builtins.filter (m: !(builtins.elem m rootMods)) leanClosure
          );
          perModSpecs =
            if usePerModuleOleans then
              map (m: {
                module = m;
                dir = toString leanModuleOleans.${m};
              }) nonRootMods
            else
              [ ];
          leanSrc = lib.fileset.toSource {
            root = proofsDir;
            fileset = lib.fileset.unions (map (m: proofsDir + "/${m}.lean") leanClosure);
          };
          usesBaseOleans =
            (!usePerModuleOleans)
            && prebuiltBaseOleans != null
            && prebuiltBaseSources != null
            && builtins.any (m: builtins.elem m baseOleanModules) leanClosure;
          usesRegAllocOleans =
            usesBaseOleans
            && prebuiltRegAllocOleans != null
            && builtins.any (m: builtins.elem m regAllocBaseOleanModules) leanClosure;
          baseOleansArg = if usesBaseOleans then toString prebuiltBaseOleans else "";
          baseSourcesArg = if usesBaseOleans then toString prebuiltBaseSources else "";
          regAllocOleansArg = if usesRegAllocOleans then toString prebuiltRegAllocOleans else "";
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
            pkgs.b3sum
            pkgs.coreutils
            pkgs.gnugrep
          ];
          perModOleansJson = builtins.toJSON perModSpecs;
          passAsFile = [ "perModOleansJson" ];
          dontConfigure = true;
          dontFixup = true;
          buildPhase = ''
            runHook preBuild

            export PATH="${lean}/bin:$PATH"
            PROOFS_DIR="$TMPDIR/proofs"
            OLEANS_DIR="$TMPDIR/oleans"
            STAGED_BASE_DIR="$TMPDIR/staged-base-oleans"
            WORK_DIR="$TMPDIR/work"
            mkdir -p "$PROOFS_DIR" "$OLEANS_DIR" "$STAGED_BASE_DIR" "$WORK_DIR"
            cp "$src"/*.lean "$PROOFS_DIR/"
            chmod 0644 "$PROOFS_DIR"/*.lean

            echo "=== [1/4] Verifying prebuilt base .oleans & building Lean closure(s) in parallel: ${lib.concatStringsSep ", " rootMods} ==="
            python3 - \
              "$PROOFS_DIR" \
              "$OLEANS_DIR" \
              "$STAGED_BASE_DIR" \
              "$WORK_DIR/stage_summary.txt" \
              "${lean}/bin/lean" \
              "${lean}/lib/lean/libleanshared.so" \
              "${verifierProvenance.lean_release.binaries.lean.blake3}" \
              "${verifierProvenance.lean_release.binaries.lean.sha256}" \
              "${verifierProvenance.lean_release.binaries.libleanshared.blake3}" \
              "${verifierProvenance.lean_release.binaries.libleanshared.sha256}" \
              ${lib.escapeShellArg baseOleansArg} \
              ${lib.escapeShellArg baseSourcesArg} \
              ${lib.escapeShellArg regAllocOleansArg} \
              "$perModOleansJsonPath" \
              ${rootModsShell} <<'PY'
import concurrent.futures
import hashlib
import json
import os
import re
import shutil
import stat
import struct
import subprocess
import sys
import time

(
    proofs_dir,
    oleans_dir,
    staged_base_dir,
    stage_summary_path,
    lean_bin,
    lib_so,
    want_lean_b3,
    want_lean_sha,
    want_lib_b3,
    want_lib_sha,
    base_oleans_root,
    base_sources_dir,
    regalloc_oleans_root,
    per_mod_oleans_json_path,
) = sys.argv[1:15]
root_mods = sys.argv[15:]
root_mods_set = set(root_mods)
imports_re = re.compile(r'^\s*import\s+([A-Za-z0-9_.\']+)', re.MULTILINE)

def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

def b3_hex_bytes(data: bytes) -> str:
    return subprocess.check_output(["b3sum", "--no-names", "-"], input=data).decode().strip()

def b3_hex_file(path: str) -> str:
    return subprocess.check_output(["b3sum", "--no-names", path]).decode().strip()

def b3_hex_files(paths: list[str]) -> dict[str, str]:
    if not paths:
        return {}
    out = subprocess.check_output(["b3sum", "--no-names", *paths]).decode().splitlines()
    if len(out) != len(paths):
        raise SystemExit(f"ERROR: b3sum returned {len(out)} digests for {len(paths)} files")
    return dict(zip(paths, (line.strip() for line in out)))

def compute_per_mod_manifest_blake3(m: dict) -> str:
    pre = bytearray()
    for part in [
        "noble-lean-per-module-olean-manifest/v1",
        m["schema"],
        m["module"],
        m["lean_binary_sha256"],
        m["lean_binary_blake3"],
        m["libleanshared_sha256"],
        m["libleanshared_blake3"],
        m["source_file"],
        m["source_blake3"],
        m["source_sha256"],
        m["olean_file"],
        m["olean_blake3"],
        m["olean_sha256"],
    ]:
        pre.extend(part.encode("utf-8"))
        pre.append(0)
    pre.extend(b"transitive_deps\0")
    for dep_mod in sorted(m["transitive_deps"].keys()):
        info = m["transitive_deps"][dep_mod]
        for part in [dep_mod, info["source_blake3"], info["olean_sha256"], info["olean_blake3"]]:
            pre.extend(part.encode("utf-8"))
            pre.append(0)
    return b3_hex_bytes(bytes(pre))

def assert_regular(path: str) -> None:
    st = os.lstat(path)
    if stat.S_ISLNK(st.st_mode) or not stat.S_ISREG(st.st_mode):
        raise SystemExit(f"ERROR: expected regular non-symlink file: {path}")

# TCB Invariant #5: verify exact pinned Lean binary & libleanshared.so digests.
for label, path, wb3, wsha in [
    ("lean", lean_bin, want_lean_b3, want_lean_sha),
    ("libleanshared.so", lib_so, want_lib_b3, want_lib_sha),
]:
    assert_regular(path)
    gb3 = b3_hex_file(path)
    gsha = sha256_file(path)
    if gb3 != wb3 or gsha != wsha:
        raise SystemExit(f"ERROR: {label} pin mismatch: got b3={gb3} sha={gsha}, want b3={wb3} sha={wsha}")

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

# Verify prebuilt `.olean` layers and collect cryptographically matched candidates:
# candidate_oleans[mod] = (src_olean_path, expected_olean_sha256, layer_label)
candidate_oleans: dict[str, tuple[str, str, str]] = {}
verified_base_closure_b3: str | None = None

t_stage0 = time.monotonic()
if base_oleans_root and base_sources_dir:
    base_fnames = sorted(f for f in os.listdir(base_sources_dir) if f.endswith(".lean"))
    buf = bytearray(b"noble-pcc-release-source-closure/v1\0")
    base_src_hashes: dict[str, tuple[int, str, str]] = {}
    for fname in base_fnames:
        fpath = os.path.join(base_sources_dir, fname)
        assert_regular(fpath)
        raw = open(fpath, "rb").read()
        fb3 = b3_hex_bytes(raw)
        fsha = hashlib.sha256(raw).hexdigest()
        base_src_hashes[fname] = (len(raw), fb3, fsha)
        buf.extend(fname.encode("utf-8"))
        buf.append(0)
        buf.extend(struct.pack("<Q", len(raw)))
        buf.extend(bytes.fromhex(fb3))
    closure_b3 = b3_hex_bytes(bytes(buf))
    cache_key = b3_hex_bytes(
        f"noble-optb-base-olean-stage/v1\0{want_lean_sha}\0{want_lib_sha}\0{closure_b3}".encode("utf-8")
    )
    manifest_path = os.path.join(base_oleans_root, cache_key, "base-oleans-manifest.json")
    if os.path.exists(manifest_path):
        assert_regular(manifest_path)
        manifest = json.load(open(manifest_path, encoding="utf-8"))
        if manifest.get("schema") != "noble-optb-base-olean-stage-manifest/v1":
            raise SystemExit(f"ERROR: unexpected nobleBaseOleans manifest schema: {manifest.get('schema')}")
        if manifest.get("cache_key") != cache_key:
            raise SystemExit("ERROR: nobleBaseOleans manifest cache_key mismatch")
        if manifest.get("lean_binary_sha256") != want_lean_sha or manifest.get("libleanshared_sha256") != want_lib_sha:
            raise SystemExit("ERROR: nobleBaseOleans manifest toolchain SHA-256 mismatch")
        if manifest.get("base_closure_blake3") != closure_b3:
            raise SystemExit("ERROR: nobleBaseOleans manifest base_closure_blake3 mismatch")
        pre = bytearray()
        for part in [
            "noble-optb-base-olean-manifest/v1",
            manifest["schema"],
            manifest["cache_key"],
            manifest["lean_binary_sha256"],
            manifest["libleanshared_sha256"],
            manifest["base_closure_blake3"],
        ]:
            pre.extend(part.encode("utf-8"))
            pre.append(0)
        for fname in sorted(manifest["olean_sha256"].keys()):
            pre.extend(fname.encode("utf-8"))
            pre.append(0)
            pre.extend(manifest["olean_sha256"][fname].encode("utf-8"))
            pre.append(0)
        if b3_hex_bytes(bytes(pre)) != manifest.get("manifest_blake3"):
            raise SystemExit("ERROR: nobleBaseOleans manifest_blake3 verification failed")
        verified_base_closure_b3 = closure_b3

        for mod in sorted(deps_map.keys()):
            sf = f"{mod}.lean"
            of = f"{mod}.olean"
            if sf not in base_src_hashes or of not in manifest["olean_sha256"]:
                continue
            proof_src_path = os.path.join(proofs_dir, sf)
            assert_regular(proof_src_path)
            raw = open(proof_src_path, "rb").read()
            if (len(raw), b3_hex_bytes(raw), hashlib.sha256(raw).hexdigest()) != base_src_hashes[sf]:
                print(f"  [BASE SKIP] {mod}.lean differs from nobleBaseOleans source; will cold-rebuild", flush=True)
                continue
            src_olean = os.path.join(base_oleans_root, cache_key, of)
            assert_regular(src_olean)
            want_osha = manifest["olean_sha256"][of]
            got_osha = sha256_file(src_olean)
            if got_osha != want_osha:
                raise SystemExit(f"ERROR: nobleBaseOleans {of} SHA-256 tamper: got {got_osha}, want {want_osha}")
            candidate_oleans[mod] = (src_olean, want_osha, "nobleBaseOleans")
    else:
        print(f"  [BASE FALLBACK] nobleBaseOleans cache_key {cache_key[:16]}... absent (base sources changed); cold-building all modules", flush=True)

if regalloc_oleans_root and verified_base_closure_b3 is not None:
    layer_manifest_path = os.path.join(regalloc_oleans_root, "layer-manifest.json")
    if os.path.exists(layer_manifest_path):
        assert_regular(layer_manifest_path)
        lm = json.load(open(layer_manifest_path, encoding="utf-8"))
        if lm.get("schema") != "noble-lean-ci-olean-layer/v1":
            raise SystemExit(f"ERROR: unexpected regalloc layer manifest schema: {lm.get('schema')}")
        if lm.get("lean_binary_sha256") != want_lean_sha or lm.get("libleanshared_sha256") != want_lib_sha:
            raise SystemExit("ERROR: regalloc layer manifest toolchain SHA-256 mismatch")
        if lm.get("parent_base_closure_blake3") != verified_base_closure_b3:
            print("  [LAYER2 FALLBACK] parent_base_closure_blake3 mismatch; will cold-rebuild layer-2 modules", flush=True)
        else:
            pre = bytearray()
            for part in [
                "noble-lean-ci-olean-layer-manifest/v1",
                lm["schema"],
                lm["lean_binary_sha256"],
                lm["libleanshared_sha256"],
                lm["parent_base_closure_blake3"],
            ]:
                pre.extend(part.encode("utf-8"))
                pre.append(0)
            for section_name in ["source_blake3", "source_sha256", "olean_blake3", "olean_sha256"]:
                pre.extend(section_name.encode("utf-8"))
                pre.append(0)
                mapping = lm[section_name]
                for k in sorted(mapping.keys()):
                    pre.extend(k.encode("utf-8"))
                    pre.append(0)
                    pre.extend(mapping[k].encode("utf-8"))
                    pre.append(0)
            if b3_hex_bytes(bytes(pre)) != lm.get("manifest_blake3"):
                raise SystemExit("ERROR: regalloc layer manifest_blake3 verification failed")

            for mod in sorted(deps_map.keys()):
                sf = f"{mod}.lean"
                of = f"{mod}.olean"
                if sf not in lm["source_blake3"] or of not in lm["olean_sha256"]:
                    continue
                proof_src_path = os.path.join(proofs_dir, sf)
                assert_regular(proof_src_path)
                raw = open(proof_src_path, "rb").read()
                if b3_hex_bytes(raw) != lm["source_blake3"][sf] or hashlib.sha256(raw).hexdigest() != lm["source_sha256"][sf]:
                    print(f"  [LAYER2 SKIP] {mod}.lean differs from nobleSharedRegAllocOleans source; will cold-rebuild", flush=True)
                    continue
                src_olean = os.path.join(regalloc_oleans_root, of)
                assert_regular(src_olean)
                want_osha = lm["olean_sha256"][of]
                want_ob3 = lm["olean_blake3"][of]
                got_osha = sha256_file(src_olean)
                got_ob3 = b3_hex_file(src_olean)
                if got_osha != want_osha or got_ob3 != want_ob3:
                    raise SystemExit(
                        f"ERROR: regalloc layer {of} digest tamper: got sha={got_osha} b3={got_ob3}, want sha={want_osha} b3={want_ob3}"
                    )
                candidate_oleans[mod] = (src_olean, want_osha, "nobleSharedRegAllocOleans")

# Wave 53 Track A: verify per-module content-addressed `.olean` Nix DAG artifacts.
# Every module manifest is verified against exact `lean` + `libleanshared.so` SHA-256 + BLAKE3 pins,
# recomputed domain-separated `manifest_blake3`, exact local `.lean` source SHA-256 + BLAKE3,
# exact `.olean` SHA-256 + BLAKE3, and full transitive dependency consistency before staging.
if per_mod_oleans_json_path and os.path.isfile(per_mod_oleans_json_path):
    per_mod_specs = json.load(open(per_mod_oleans_json_path, encoding="utf-8"))
    verified_per_mod: dict[str, tuple[str, dict]] = {}
    pm_olean_paths: list[str] = []
    pm_source_paths: list[str] = []
    pm_items: list[tuple[str, str, str, dict]] = []
    for spec in per_mod_specs:
        mod = spec["module"]
        mod_dir = spec["dir"]
        if mod not in deps_map or mod in root_mods_set:
            continue
        mpath = os.path.join(mod_dir, "module-manifest.json")
        opath = os.path.join(mod_dir, f"{mod}.olean")
        spath = os.path.join(proofs_dir, f"{mod}.lean")
        assert_regular(mpath)
        assert_regular(opath)
        assert_regular(spath)
        pm = json.load(open(mpath, encoding="utf-8"))
        if pm.get("schema") != "noble-lean-per-module-olean/v1" or pm.get("module") != mod:
            raise SystemExit(f"ERROR: unexpected per-module manifest schema/module for {mod}")
        if (
            pm.get("lean_binary_sha256") != want_lean_sha
            or pm.get("lean_binary_blake3") != want_lean_b3
            or pm.get("libleanshared_sha256") != want_lib_sha
            or pm.get("libleanshared_blake3") != want_lib_b3
        ):
            raise SystemExit(f"ERROR: per-module manifest toolchain pin mismatch for {mod}")
        if compute_per_mod_manifest_blake3(pm) != pm.get("manifest_blake3"):
            raise SystemExit(f"ERROR: per-module manifest_blake3 verification failed for {mod}")
        pm_items.append((mod, opath, spath, pm))
        pm_olean_paths.append(opath)
        pm_source_paths.append(spath)

    pm_b3 = b3_hex_files(pm_olean_paths + pm_source_paths)
    for mod, opath, spath, pm in pm_items:
        got_src_b3 = pm_b3[spath]
        got_src_sha = sha256_file(spath)
        if got_src_b3 != pm["source_blake3"] or got_src_sha != pm["source_sha256"]:
            print(f"  [PER-MOD SKIP] {mod}.lean differs from per-module manifest; will cold-rebuild", flush=True)
            continue
        got_ob3 = pm_b3[opath]
        got_osha = sha256_file(opath)
        if got_ob3 != pm["olean_blake3"] or got_osha != pm["olean_sha256"]:
            raise SystemExit(
                f"ERROR: per-module {mod}.olean digest tamper: got sha={got_osha} b3={got_ob3}, "
                f"want sha={pm['olean_sha256']} b3={pm['olean_blake3']}"
            )
        verified_per_mod[mod] = (opath, pm)

    # Verify transitive dependency digest consistency before admitting any per-module candidate.
    for mod, (opath, pm) in sorted(verified_per_mod.items()):
        tdeps = pm["transitive_deps"]
        consistent = True
        for direct_dep in deps_map[mod]:
            if direct_dep not in tdeps:
                consistent = False
                break
        if consistent:
            for sub_dep, sub_info in tdeps.items():
                if sub_dep not in verified_per_mod:
                    consistent = False
                    break
                _, sub_pm = verified_per_mod[sub_dep]
                if (
                    sub_info["source_blake3"] != sub_pm["source_blake3"]
                    or sub_info["olean_sha256"] != sub_pm["olean_sha256"]
                    or sub_info["olean_blake3"] != sub_pm["olean_blake3"]
                ):
                    raise SystemExit(
                        f"ERROR: per-module transitive dep digest mismatch between {mod} and {sub_dep}"
                    )
        if consistent:
            candidate_oleans[mod] = (opath, pm["olean_sha256"], "perModuleOleanDag")

# Transitive closure soundness filter:
# Stage a module ONLY if it is a verified candidate, NOT a root target module, and EVERY local
# dependency in `deps_map[mod]` is ALSO staged (zero stale-import possibility).
staged_mods: set[str] = set()
topo_pending = {m: set(ds) for m, ds in deps_map.items()}
topo_ready = sorted(m for m, ds in topo_pending.items() if not ds)
while topo_ready:
    cur = topo_ready.pop(0)
    if (
        cur in candidate_oleans
        and cur not in root_mods_set
        and all(d in staged_mods for d in deps_map[cur])
    ):
        staged_mods.add(cur)
    for parent in rdeps[cur]:
        topo_pending[parent].remove(cur)
        if not topo_pending[parent]:
            topo_ready.append(parent)
            topo_ready.sort()

for mod in sorted(staged_mods):
    src_olean, want_osha, _layer = candidate_oleans[mod]
    dst_olean = os.path.join(staged_base_dir, f"{mod}.olean")
    shutil.copyfile(src_olean, dst_olean)
    if sha256_file(dst_olean) != want_osha:
        raise SystemExit(f"ERROR: post-copy SHA-256 mismatch for staged {mod}.olean")
    os.chmod(dst_olean, 0o400)

if staged_mods:
    os.chmod(staged_base_dir, 0o500)
    effective_lean_path = f"{oleans_dir}:{staged_base_dir}"
else:
    effective_lean_path = oleans_dir

stage_dt = time.monotonic() - t_stage0
remaining_deps = {
    m: {d for d in ds if d not in staged_mods}
    for m, ds in deps_map.items()
    if m not in staged_mods
}
ready = sorted([m for m, ds in remaining_deps.items() if not ds], key=lambda x: (-height[x], x))

env_cores = int(os.environ.get("NIX_BUILD_CORES", "0") or "0")
cpu_cores = os.cpu_count() or 4
max_workers = max(1, min(env_cores if env_cores > 0 else cpu_cores, 12))
total_all = len(deps_map)
total_build = len(remaining_deps)
print(
    f"Staged {len(staged_mods)}/{total_all} verified prebuilt base .olean modules in {stage_dt:.2f}s "
    f"(LEAN_PATH=[out_olean, staged_base]); compiling remaining {total_build} module(s) for {root_mods} "
    f"with max_workers={max_workers}...",
    flush=True,
)
if staged_mods:
    print(f"  staged modules: {', '.join(sorted(staged_mods))}", flush=True)

t0 = time.monotonic()
completed = 0

def build_mod(mod: str) -> tuple[str, float]:
    mt0 = time.monotonic()
    out_olean = os.path.join(oleans_dir, f"{mod}.olean")
    src_lean = os.path.join(proofs_dir, f"{mod}.lean")
    env = os.environ.copy()
    env["LEAN_PATH"] = effective_lean_path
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
            print(f"  [{completed:2d}/{total_build}] {mod}.olean ({dt:.1f}s)", flush=True)
            newly_ready = []
            for parent in rdeps[mod]:
                if parent in remaining_deps:
                    remaining_deps[parent].remove(mod)
                    if not remaining_deps[parent]:
                        newly_ready.append(parent)
            if newly_ready:
                ready.extend(newly_ready)
                ready.sort(key=lambda x: (-height[x], x))

if completed != total_build:
    raise SystemExit(f"ERROR: built {completed}/{total_build} modules (dependency graph incomplete)")
compile_dt = time.monotonic() - t0
print(
    f"Built {total_build}/{total_all} modules cleanly in {compile_dt:.1f}s "
    f"(staged={len(staged_mods)} verified base .oleans in {stage_dt:.2f}s)",
    flush=True,
)
with open(stage_summary_path, "w", encoding="utf-8") as sf:
    sf.write(f"STAGE_SUMMARY staged={len(staged_mods)}/{total_all} compiled={total_build} stage_s={stage_dt:.2f} compile_s={compile_dt:.1f}\n")
    if staged_mods:
        sf.write(f"  staged_modules={','.join(sorted(staged_mods))}\n")
PY

            # TCB Invariant #3: LEAN_PATH strictly [out_olean, staged_base].
            if [ -n "$(ls -A "$STAGED_BASE_DIR" 2>/dev/null || true)" ]; then
              EFFECTIVE_LEAN_PATH="$OLEANS_DIR:$STAGED_BASE_DIR"
            else
              EFFECTIVE_LEAN_PATH="$OLEANS_DIR"
            fi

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
              LEAN_PATH="$EFFECTIVE_LEAN_PATH" "${lean}/bin/lean" -R "$mdir" "$ax_lean" > "$ax_out" 2>&1 || {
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
              LEAN_PATH="$EFFECTIVE_LEAN_PATH" "${lean}/bin/leanexport" "$mod" -- "''${thms[@]}" > "$export_file"
              if [ ! -s "$export_file" ]; then
                echo "ERROR: leanexport produced empty output for $mod" >&2
                exit 1
              fi
              local export_bytes
              export_bytes="$(wc -c < "$export_file" | tr -d '[:space:]')"
              echo "Exported $mod.export.ndjson ($export_bytes bytes)"

              echo "=== [4/4] Triple independent kernels (nanoda 8 MiB + con-ron + leanchecker-paranoid --from-export): $mod ==="
              local nanoda_cfg="$mdir/nanoda.json"
              local nanoda_out="$mdir/nanoda.out"
              local conron_out="$mdir/con_ron.out"
              local conron_err="$mdir/con_ron.err"
              local paranoid_out="$mdir/paranoid.out"
              local paranoid_err="$mdir/paranoid.err"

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

              (
                unset LEAN_PATH
                exec "${lean}/bin/leanchecker-paranoid" --fresh --from-export --verbose "$export_file"
              ) > "$paranoid_out" 2> "$paranoid_err" &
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
                echo "ERROR: leanchecker-paranoid --fresh --from-export failed for $mod:" >&2
                cat "$paranoid_err" >&2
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

              if ! grep -qxF "Lean default kernel accepts the solution" "$paranoid_out"; then
                echo "ERROR: leanchecker-paranoid --fresh --from-export missing expected stdout sentinel for $mod:" >&2
                cat "$paranoid_out" >&2
                cat "$paranoid_err" >&2
                exit 1
              fi
              if grep -qiE 'rejects the solution|\(kernel\)|unknown constant|uncaught exception|error:' "$paranoid_out" "$paranoid_err"; then
                echo "ERROR: leanchecker-paranoid --fresh --from-export emitted forbidden error diagnostics for $mod:" >&2
                cat "$paranoid_out" >&2
                cat "$paranoid_err" >&2
                exit 1
              fi
              echo "[$mod leanchecker-paranoid --fresh --from-export PASS] Lean default kernel accepts the solution"

              {
                echo "MODULE_PASS=$mod"
                echo "  export_bytes=$export_bytes"
                echo "  nanoda_8mib=$nanoda_line"
                echo "  con_ron=$conron_line"
                echo "  leanchecker_paranoid=from-export --fresh"
                cat "$ax_out"
              } >> "$WORK_DIR/receipt.log"
            }

            {
              printf '%s\n' ${lib.escapeShellArg passBanner}
              cat "$WORK_DIR/stage_summary.txt"
            } > "$WORK_DIR/receipt.log"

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
              "NobleNativeExt.inst5_chacha20Avx2FinalAdd_decodes"
              "NobleNativeExt.inst5_chacha20Avx2FinalAdd_sound"
            ];
          }
        ];
      };

      lean-tk-aarch64-lower = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-aarch64-lower";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of Aarch64LowerRefinement (ARM64 FNV-1a + RFC 8439 ChaCha20 QR + MemAuth guard-page safety)";
        receiptName = "lean-tk-aarch64-lower.log";
        passBanner = "TRIPLE_KERNEL_AARCH64_LOWER_PASS";
        modules = [
          {
            name = "Aarch64LowerRefinement";
            minDecls = 15;
            theorems = [
              "Aarch64LowerRefinement.a64_lowered_cap_attenuate_matches_pure_sem"
              "Aarch64LowerRefinement.a64_lowered_mesh_delegate_matches_pure_sem"
              "Aarch64LowerRefinement.a64_lowered_sip_subsumption_matches_pure_sem"
              "Aarch64LowerRefinement.a64_fnv1a_step_u64_sound"
              "Aarch64LowerRefinement.a64_chacha20_quarter_round_sound"
              "Aarch64LowerRefinement.a64_fnv1a_tamper_1bit_rejected"
              "Aarch64LowerRefinement.a64_chacha20_tamper_1bit_rejected"
              "Aarch64LowerRefinement.a64_callee_saved_x19_clobber_rejected"
              "Aarch64LowerRefinement.a64_cap_attenuate_sound_auth"
              "Aarch64LowerRefinement.a64_mesh_delegate_sound_auth"
              "Aarch64LowerRefinement.a64_sip_subsumption_sound_auth"
              "Aarch64LowerRefinement.a64_chacha20_quarter_round_sound_auth"
              "Aarch64LowerRefinement.a64_all_5_kernels_guard_page_safe_auth"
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
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleRewriteTraceExt (incl. byte-level scalar/VEX2/EVEX decoder roundtrip)";
        receiptName = "lean-tk-rewrite-trace-ext.log";
        passBanner = "TRIPLE_KERNEL_REWRITE_TRACE_EXT_PASS";
        modules = [
          {
            name = "NobleRewriteTraceExt";
            minDecls = 24;
            theorems = [
              "NobleRewriteTraceExt.totalCertifiedRewriteRuleCount_ge_20"
              "NobleRewriteTraceExt.totalCertifiedRewriteRuleCount_eq_50"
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
              "NobleRewriteTraceExt.decodeExtInst_encodeExtInst_roundtrip"
              "NobleRewriteTraceExt.decodeExtProg_encodeExtProg_roundtrip"
              "NobleRewriteTraceExt.neg_ext_truncated_5byte_evex_rejected"
            ];
          }
        ];
      };

      lean-tk-store-linked = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-store-linked";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of StoreLinkedBaseSem (NSTO v1 storeld semantics, decoded-body bridge, zero-rebuild hot-swap soundness & O(artifacts) relocations)";
        receiptName = "lean-tk-store-linked.log";
        passBanner = "TRIPLE_KERNEL_STORE_LINKED_PASS";
        modules = [
          {
            name = "StoreLinkedBaseSem";
            minDecls = 35;
            theorems = [
              "StoreLinkedBaseSem.decodeX86NstoTrampoline_encode_roundtrip"
              "StoreLinkedBaseSem.x86NstoTrampoline_zero_indirect_gadgets"
              "StoreLinkedBaseSem.decodeA64NstoTrampoline_encode_roundtrip"
              "StoreLinkedBaseSem.storeld_base_offset_call_sound"
              "StoreLinkedBaseSem.storeld_zero_callee_byte_duplication"
              "StoreLinkedBaseSem.storeld_hotswap_preserves_caller_soundness"
              "StoreLinkedBaseSem.storeld_reloc_writes_eq_dep_count"
              "StoreLinkedBaseSem.storeld_reloc_write_at_idx"
              "StoreLinkedBaseSem.witness_scaling_4_deps_4096_symbols"
              "StoreLinkedBaseSem.witness_x86_64_storeld_e2e"
              "StoreLinkedBaseSem.witness_hotswap_shifted_body_offset_zero_caller_rebuild"
              "StoreLinkedBaseSem.witness_aarch64_storeld_trampoline_roundtrip"
              "StoreLinkedBaseSem.neg_overlapping_artifact_ranges_rejected"
              "StoreLinkedBaseSem.neg_trampoline_oob_target_rejected"
              "StoreLinkedBaseSem.neg_indirect_gadget_in_trampoline_rejected"
              "StoreLinkedBaseSem.neg_hotswap_cap_escalation_rejected"
              "StoreLinkedBaseSem.neg_hotswap_stack_widening_rejected"
              "StoreLinkedBaseSem.storeld_decoded_x86_call_agrees"
              "StoreLinkedBaseSem.storeld_decoded_a64_call_agrees"
              "StoreLinkedBaseSem.storeld_hotswap_preserves_decoded_x86_call"
              "StoreLinkedBaseSem.storeld_hotswap_preserves_decoded_a64_call"
              "StoreLinkedBaseSem.witness_decoded_x86_hotswap_e2e"
              "StoreLinkedBaseSem.witness_decoded_a64_fnv1a_hotswap_e2e"
              "StoreLinkedBaseSem.neg_trap_body_fails_decoded_bridge"
            ];
          }
        ];
      };

      lean-tk-zero-trust-auto-opt = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-zero-trust-auto-opt";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleZeroTrustAutoOpt (incl. byte-level core instruction decoder roundtrip)";
        receiptName = "lean-tk-zero-trust-auto-opt.log";
        passBanner = "TRIPLE_KERNEL_ZERO_TRUST_AUTO_OPT_PASS";
        modules = [
          {
            name = "NobleZeroTrustAutoOpt";
            minDecls = 80;
            theorems = [
              "NobleZeroTrustAutoOpt.ztDecodeCoreInsn_encode_roundtrip"
              "NobleZeroTrustAutoOpt.ztDecodeCoreProg_encode_roundtrip"
              "NobleZeroTrustAutoOpt.neg_zt_decode_invalid_bytes_none"
              "NobleZeroTrustAutoOpt.zero_trust_adversarial_safety"
              "NobleZeroTrustAutoOpt.auto_opt_step_preserves_invariant"
              "NobleZeroTrustAutoOpt.auto_opt_step_preserves_spec_ct_and_improves_bound"
              "NobleZeroTrustAutoOpt.auto_opt_trace_invariant"
              "NobleZeroTrustAutoOpt.auto_opt_channel_trace_invariant"
              "NobleZeroTrustAutoOpt.auto_opt_preserves_caller_without_reproof"
              "NobleZeroTrustAutoOpt.zt_concrete_rewrite_auto_opt_sequence"
              "NobleZeroTrustAutoOpt.neg_zt_secret_branch_rejected"
              "NobleZeroTrustAutoOpt.neg_zt_fake_bound_rejected"
              "NobleZeroTrustAutoOpt.neg_zt_byte_tamper_rejected"
              "NobleZeroTrustAutoOpt.neg_zt_rewrite_encoding_mismatch_rejected"
              "NobleZeroTrustAutoOpt.neg_zt_stack_budget_exceeded_rejected"
              "NobleZeroTrustAutoOpt.zt_auto_opt_nonvacuous"
              "NobleZeroTrustAutoOpt.zt_sample_callees_decode_roundtrip"
            ];
          }
        ];
      };

      lean-tk-companion-link = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-companion-link";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleCompanionLinkSoundSem";
        receiptName = "lean-tk-companion-link.log";
        passBanner = "TRIPLE_KERNEL_COMPANION_LINK_PASS";
        modules = [
          {
            name = "NobleCompanionLinkSoundSem";
            minDecls = 10;
            theorems = [
              "NobleCompanionLinkSoundSem.neg_empty_link_companion_unsound"
              "NobleCompanionLinkSoundSem.linked_companion_eq_preserves_refinement"
              "NobleCompanionLinkSoundSem.linked_companion_eq_transfers_validated_inclusive"
              "NobleCompanionLinkSoundSem.linked_companion_eq_nonvacuous"
            ];
          }
        ];
      };

      lean-tk-os-roles-loop = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-os-roles-loop";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleOsRolesLoopSoundSem";
        receiptName = "lean-tk-os-roles-loop.log";
        passBanner = "TRIPLE_KERNEL_OS_ROLES_LOOP_PASS";
        modules = [
          {
            name = "NobleOsRolesLoopSoundSem";
            minDecls = 30;
            theorems = [
              "NobleOsRolesLoopSoundSem.checkBody_preserves_shape"
              "NobleOsRolesLoopSoundSem.checkBody_sound"
              "NobleOsRolesLoopSoundSem.os_roles_converged_loop_sound"
              "NobleOsRolesLoopSoundSem.checkForLoop_sound"
              "NobleOsRolesLoopSoundSem.neg_dropped_break_if_unsound"
              "NobleOsRolesLoopSoundSem.neg_nonconvergent_3pass_shift_register_unsound"
            ];
          }
        ];
      };

      lean-tk-affine-conservation = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-affine-conservation";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleAffineConservationSem";
        receiptName = "lean-tk-affine-conservation.log";
        passBanner = "TRIPLE_KERNEL_AFFINE_CONSERVATION_PASS";
        modules = [
          {
            name = "NobleAffineConservationSem";
            minDecls = 30;
            theorems = [
              "NobleAffineConservationSem.affine_check_preserves_linear_conservation"
              "NobleAffineConservationSem.affine_check_init_linear_conservation"
              "NobleAffineConservationSem.neg_branch_discard_duplicates_handle"
              "NobleAffineConservationSem.neg_iterate_stack_double_free"
              "NobleAffineConservationSem.neg_inl_laundering_duplicates_handle"
            ];
          }
        ];
      };

      lean-tk-aead-streaming = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-aead-streaming";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleAeadStreamingUniversal";
        receiptName = "lean-tk-aead-streaming.log";
        passBanner = "TRIPLE_KERNEL_AEAD_STREAMING_PASS";
        modules = [
          {
            name = "NobleAeadStreamingUniversal";
            minDecls = 20;
            theorems = [
              "NobleAeadStreamingUniversal.chunksAligned_64_imp_16"
              "NobleAeadStreamingUniversal.chacha20BlockLoop_eq_rfc8439"
              "NobleAeadStreamingUniversal.chunked_chacha20_counter_loop_eq_rfc8439"
              "NobleAeadStreamingUniversal.streaming_aead_chunk_framing_eq_rfc8439"
              "NobleAeadStreamingUniversal.streaming_aead_seal_eq_rfc8439"
              "NobleAeadStreamingUniversal.streaming_aead_open_eq_rfc8439"
              "NobleAeadStreamingUniversal.streaming_aead_seal_open_roundtrip_arbitrary_len"
              "NobleAeadStreamingUniversal.streaming_aead_tamper_fails_closed_arbitrary_len"
              "NobleAeadStreamingUniversal.streaming_aead_nonvacuous_gt_2048"
            ];
          }
        ];
      };

      lean-tk-full-parser-relocatable = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-full-parser-relocatable";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleFullParserRelocatable";
        receiptName = "lean-tk-full-parser-relocatable.log";
        passBanner = "TRIPLE_KERNEL_FULL_PARSER_RELOCATABLE_PASS";
        modules = [
          {
            name = "NobleFullParserRelocatable";
            minDecls = 25;
            theorems = [
              "NobleFullParserRelocatable.stepPicInst_reloc_sim"
              "NobleFullParserRelocatable.pic_parser_relocation_sound"
              "NobleFullParserRelocatable.pic_parser_universal_abi_wrapper_sound"
              "NobleFullParserRelocatable.pic_parser_relocatable_two_layouts_nonvacuous"
              "NobleFullParserRelocatable.neg_overlapping_out_in_breaks_isolation"
            ];
          }
        ];
      };

      lean-tk-ro-pt-immutability = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-ro-pt-immutability";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleRoPtImmutabilitySem";
        receiptName = "lean-tk-ro-pt-immutability.log";
        passBanner = "TRIPLE_KERNEL_RO_PT_IMMUTABILITY_PASS";
        modules = [
          {
            name = "NobleRoPtImmutabilitySem";
            minDecls = 20;
            theorems = [
              "NobleRoPtImmutabilitySem.ro_pt_frames_immutable_single_store"
              "NobleRoPtImmutabilitySem.ro_pt_frames_immutable_under_ring0_writes"
              "NobleRoPtImmutabilitySem.neg_writable_pt_frame_breaks_wx"
            ];
          }
        ];
      };

      lean-tk-lean-export-cic = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-lean-export-cic";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of LeanExportCicSpec (CIC universe/defeq/inductive positivity & fuel-bounded checker soundness)";
        receiptName = "lean-tk-lean-export-cic.log";
        passBanner = "TRIPLE_KERNEL_LEAN_EXPORT_CIC_PASS";
        modules = [
          {
            name = "LeanExportCicSpec";
            minDecls = 40;
            theorems = [
              "Noble.LeanExportCicSpec.normLevel_sound"
              "Noble.LeanExportCicSpec.levelLeq_sound"
              "Noble.LeanExportCicSpec.levelEq_sound"
              "Noble.LeanExportCicSpec.isStrictPropLevel_sound"
              "Noble.LeanExportCicSpec.refutation_param_sort_not_prop"
              "Noble.LeanExportCicSpec.refutation_non_mutual_negative_occurrence"
              "Noble.LeanExportCicSpec.refutation_mutual_scc_negative_occurrence"
              "Noble.LeanExportCicSpec.refutation_unpinned_nested_inductive_rejected"
              "Noble.LeanExportCicSpec.refutation_empty_eq_ctors_rejected"
              "Noble.LeanExportCicSpec.env_wf_implies_permitted_axioms"
              "Noble.LeanExportCicSpec.delta_overlay_preserves_wf"
              "Noble.LeanExportCicSpec.refutation_delta_shadowing_rejected"
              "Noble.LeanExportCicSpec.checkDefEqFuel_sound"
              "Noble.LeanExportCicSpec.inferTypeFuel_sound"
              "Noble.LeanExportCicSpec.checkDeclFuel_sound"
              "Noble.LeanExportCicSpec.checkEnvFuel_sound"
              "Noble.LeanExportCicSpec.fuel_zero_fails_closed"
              "Noble.LeanExportCicSpec.fuel_bounded_checker_sound"
            ];
          }
        ];
      };

      lean-tk-aead-streaming-native = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-aead-streaming-native";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleAeadStreamingNative";
        receiptName = "lean-tk-aead-streaming-native.log";
        passBanner = "TRIPLE_KERNEL_AEAD_STREAMING_NATIVE_PASS";
        modules = [
          {
            name = "NobleAeadStreamingNative";
            minDecls = 20;
            theorems = [
              "NobleAeadStreamingNative.nativeX86ChaChaBlock_contract"
              "NobleAeadStreamingNative.nativeX86Poly1305Step_contract"
              "NobleAeadStreamingNative.native_aead_stream_drivers_decode"
              "NobleAeadStreamingNative.native_streaming_aead_seal_refines_rfc8439"
              "NobleAeadStreamingNative.native_streaming_aead_open_refines_rfc8439"
              "NobleAeadStreamingNative.native_streaming_aead_roundtrip_arbitrary_len"
              "NobleAeadStreamingNative.native_streaming_aead_tamper_1bit_zero_wipe"
              "NobleAeadStreamingNative.native_streaming_aead_nonvacuous_gt_2048"
              "NobleAeadStreamingNative.neg_native_counter_wrap_refuted"
              "NobleAeadStreamingNative.neg_native_aead_driver_tamper_rejected"
            ];
          }
        ];
      };

      lean-tk-ct-composition-closed = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-ct-composition-closed";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleCtCompositionClosed";
        receiptName = "lean-tk-ct-composition-closed.log";
        passBanner = "TRIPLE_KERNEL_CT_COMPOSITION_CLOSED_PASS";
        modules = [
          {
            name = "NobleCtCompositionClosed";
            minDecls = 25;
            theorems = [
              "NobleCtCompositionClosed.closed_spill_private_of_bounds"
              "NobleCtCompositionClosed.closed_call_spill_private_of_bounds"
              "NobleCtCompositionClosed.closed_progress_terminates"
              "NobleCtCompositionClosed.checkCtCfg_closed_terminating_sound"
              "NobleCtCompositionClosed.closedCryptoChildTrace_ct_of_checked"
              "NobleCtCompositionClosed.closed_all_4_shipped_protocols_checked_and_contracts"
              "NobleCtCompositionClosed.closed_secret_caller_end_to_end_ct"
              "NobleCtCompositionClosed.closed_open_verdict_without_disclosure_rejected"
              "NobleCtCompositionClosed.closed_open_verdict_caller_end_to_end_ct"
              "NobleCtCompositionClosed.closed_ct_composition_nonvacuous"
              "NobleCtCompositionClosed.neg_differing_child_trace_refuted"
            ];
          }
        ];
      };

      lean-tk-full-parser-shipped-reloc = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-full-parser-shipped-reloc";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleFullParserShippedReloc";
        receiptName = "lean-tk-full-parser-shipped-reloc.log";
        passBanner = "TRIPLE_KERNEL_FULL_PARSER_SHIPPED_RELOC_PASS";
        modules = [
          {
            name = "NobleFullParserShippedReloc";
            minDecls = 25;
            theorems = [
              "NobleFullParserShippedReloc.shipped_parsers_artifact_metadata"
              "NobleFullParserShippedReloc.shipped_parser_reloc_universal_sound"
              "NobleFullParserShippedReloc.shipped_parser_lift_from_canonical_harness"
              "NobleFullParserShippedReloc.shipped_parsers_reject_len_gt_4097"
              "NobleFullParserShippedReloc.shipped_pic_gates_decode_cleanly"
              "NobleFullParserShippedReloc.http1_pic_gate_bytes_relocated_sound"
              "NobleFullParserShippedReloc.asn1_cbor_pic_gates_decode_cleanly"
              "NobleFullParserShippedReloc.asn1_der_relocatable_native_sound"
              "NobleFullParserShippedReloc.cbor_canon_relocatable_native_sound"
              "NobleFullParserShippedReloc.shipped_http1_dns_two_layouts_nonvacuous"
              "NobleFullParserShippedReloc.asn1_cbor_positive_kats_relocatable"
              "NobleFullParserShippedReloc.neg_asn1_der_malformed_refutations"
              "NobleFullParserShippedReloc.neg_cbor_canon_malformed_refutations"
              "NobleFullParserShippedReloc.asn1_cbor_high_layout_nonvacuous"
            ];
          }
        ];
      };

      lean-tk-aarch64-wave50 = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-aarch64-wave50";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of Aarch64Wave50Refinement";
        receiptName = "lean-tk-aarch64-wave50.log";
        passBanner = "TRIPLE_KERNEL_AARCH64_WAVE50_PASS";
        modules = [
          {
            name = "Aarch64Wave50Refinement";
            minDecls = 50;
            theorems = [
              "Aarch64Wave50Refinement.a64_blake3_g_sound_auth_ct"
              "Aarch64Wave50Refinement.a64_blake3_g_ct_independent"
              "Aarch64Wave50Refinement.poly1305StepLimbsSpec_mod_prime"
              "Aarch64Wave50Refinement.a64_poly1305_step_sound_auth_ct"
              "Aarch64Wave50Refinement.a64_poly1305_step_ct_independent"
              "Aarch64Wave50Refinement.a64_utf8_ascii_fast_sound_auth_ct"
              "Aarch64Wave50Refinement.a64_utf8_ascii_fast_ct_independent"
              "Aarch64Wave50Refinement.a64_http_method_gate_sound_auth_ct"
              "Aarch64Wave50Refinement.a64_dns_hdr_gate_sound_auth_ct"
              "Aarch64Wave50Refinement.a64_wave50_all_5_kernels_verified"
              "Aarch64Wave50Refinement.neg_a64_blake3_g_tamper_rejected"
              "Aarch64Wave50Refinement.neg_a64_poly1305_step_tamper_rejected"
              "Aarch64Wave50Refinement.neg_a64_wave50_x19_clobber_rejected"
              "Aarch64Wave50Refinement.neg_http_method_gate_distinct_methods_distinct_trace"
            ];
          }
        ];
      };

      lean-tk-native-refine-ext2 = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-native-refine-ext2";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleNativeRefineExt2";
        receiptName = "lean-tk-native-refine-ext2.log";
        passBanner = "TRIPLE_KERNEL_NATIVE_REFINE_EXT2_PASS";
        modules = [
          {
            name = "NobleNativeRefineExt2";
            minDecls = 40;
            theorems = [
              "NobleNativeExt2.decodeExt2Inst_encodeExt2Only"
              "NobleNativeExt2.stepExt2_clears_flags"
              "NobleNativeExt2.validateBound_run"
              "NobleNativeExt2.witness1_e2e"
              "NobleNativeExt2.witness2_e2e"
              "NobleNativeExt2.witness3_e2e"
              "NobleNativeExt2.witness4_closed_form_bounds"
              "NobleNativeExt2.witness4_e2e"
              "NobleNativeExt2.neg1_callee_stack_overflow_faults"
              "NobleNativeExt2.neg2_missing_bswap64_rejected"
              "NobleNativeExt2.neg3_stale_flags_cleared"
              "NobleNativeExt2.neg4_storeBE32_ro_faults"
              "NobleNativeExt2.neg5_wrong_call_target_rejected"
            ];
          }
        ];
      };

      lean-tk-scalar-lev-complete = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-scalar-lev-complete";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleScalarLevComplete";
        receiptName = "lean-tk-scalar-lev-complete.log";
        passBanner = "TRIPLE_KERNEL_SCALAR_LEV_COMPLETE_PASS";
        modules = [
          {
            name = "NobleScalarLevComplete";
            minDecls = 40;
            theorems = [
              "NobleByteLev.Scalar.decoded_image"
              "NobleByteLev.Scalar.frame_extent"
              "NobleByteLev.Scalar.image_bound_ok"
              "NobleByteLev.Scalar.image_bytes_len"
              "NobleByteLev.Scalar.valid_run"
              "NobleByteLev.Scalar.reject_run"
              "NobleByteLev.Scalar.witness_empty_m"
              "NobleByteLev.Scalar.witness_cat_cut"
              "NobleByteLev.Scalar.witness_kitten_sitting"
              "NobleByteLev.Scalar.witness_reject_m_gt_n"
            ];
          }
        ];
      };

      lean-tk-rtl-netlist-extract = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-rtl-netlist-extract";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleRtlNetlistExtract";
        receiptName = "lean-tk-rtl-netlist-extract.log";
        passBanner = "TRIPLE_KERNEL_RTL_NETLIST_EXTRACT_PASS";
        modules = [
          {
            name = "NobleRtlNetlistExtract";
            minDecls = 30;
            theorems = [
              "NobleRtlNetlistExtract.evalRtlNetlist_fnv1a_eq_clocked_spec"
              "NobleRtlNetlistExtract.runRtlNetlist_fnv1a_eq_trace"
              "NobleRtlNetlistExtract.fnv1aNetlist_refines_fnv1aSpec"
              "NobleRtlNetlistExtract.evalRtlNetlist_rfc1071_eq_clocked_spec"
              "NobleRtlNetlistExtract.evalRtlNetlist_k1_eq_clocked_spec"
              "NobleRtlNetlistExtract.evalRtlNetlist_chacha20_qr_eq_clocked_spec"
              "NobleRtlNetlistExtract.chacha20Qr_4cycle_refines_rfc8439"
              "NobleRtlNetlistExtract.evalRtlNetlist_eq_clocked_spec"
              "NobleRtlNetlistExtract.rvSoftcore_retire_equiv_stepOne"
              "NobleRtlNetlistExtract.rvSoftcore_retireN_equiv_stepN"
              "NobleRtlNetlistExtract.neg_fnv1a_1bit_mutant_refuted"
              "NobleRtlNetlistExtract.noble_rtl_netlist_extract_master_certificate"
            ];
          }
        ];
      };

      lean-tk-core-wasm-module = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-core-wasm-module";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleCoreWasmModuleSem";
        receiptName = "lean-tk-core-wasm-module.log";
        passBanner = "TRIPLE_KERNEL_CORE_WASM_MODULE_PASS";
        modules = [
          {
            name = "NobleCoreWasmModuleSem";
            minDecls = 50;
            theorems = [
              "NobleCoreWasmModuleSem.decodeUleb128_fifth_byte_overflow_rejected"
              "NobleCoreWasmModuleSem.decodeUleb128_encodeUleb128"
              "NobleCoreWasmModuleSem.wasmMemLimits_valid_4gib_ceiling"
              "NobleCoreWasmModuleSem.wasmMemLoad32_store32_same"
              "NobleCoreWasmModuleSem.wasmMemStore32_disjoint_preserves"
              "NobleCoreWasmModuleSem.guarded_wrap_no_truncation"
              "NobleCoreWasmModuleSem.guarded_wrap_no_aliasing"
              "NobleCoreWasmModuleSem.guarded_wrap_rejects_ge_u32"
              "NobleCoreWasmModuleSem.guardedMemLoad32FromI64_sound"
              "NobleCoreWasmModuleSem.pos_guarded_i32_wrap_i64_accepted"
              "NobleCoreWasmModuleSem.decodeWasmModule_encodeWasmModule"
              "NobleCoreWasmModuleSem.validateWasmModule_sound"
              "NobleCoreWasmModuleSem.cert_full_wasm_vec_push_status_u32"
              "NobleCoreWasmModuleSem.cert_full_wasm_frame_step_status"
              "NobleCoreWasmModuleSem.neg_bad_magic_rejected"
              "NobleCoreWasmModuleSem.neg_bad_version_rejected"
              "NobleCoreWasmModuleSem.neg_out_of_order_sections_rejected"
              "NobleCoreWasmModuleSem.neg_duplicate_section_rejected"
              "NobleCoreWasmModuleSem.neg_unauthorized_import_module_rejected"
              "NobleCoreWasmModuleSem.neg_uleb128_5th_byte_overflow_rejected"
              "NobleCoreWasmModuleSem.neg_oob_linear_mem_rejected"
              "NobleCoreWasmModuleSem.neg_unguarded_i32_wrap_i64_rejected"
              "NobleCoreWasmModuleSem.noble_core_wasm_module_master_certificate"
            ];
          }
        ];
      };

      lean-tk-lap-symbolic-roundtrip = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-lap-symbolic-roundtrip";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleLapSymbolicRoundtrip";
        receiptName = "lean-tk-lap-symbolic-roundtrip.log";
        passBanner = "TRIPLE_KERNEL_LAP_SYMBOLIC_ROUNDTRIP_PASS";
        modules = [
          {
            name = "NobleLapSymbolicRoundtrip";
            minDecls = 40;
            theorems = [
              "NobleLapSymbolicRoundtrip.x86Base_symbolic_roundtrip_append"
              "NobleLapSymbolicRoundtrip.x86Base_symbolic_roundtrip"
              "NobleLapSymbolicRoundtrip.x86Base_jccRel32_roundtrip"
              "NobleLapSymbolicRoundtrip.x86Base_jmpRel32_roundtrip"
              "NobleLapSymbolicRoundtrip.x86Base_movImm32S_sext32_roundtrip"
              "NobleLapSymbolicRoundtrip.lapX86Ext_symbolic_roundtrip"
              "NobleLapSymbolicRoundtrip.a64Pure_symbolic_roundtrip"
              "NobleLapSymbolicRoundtrip.lapA64Ext_symbolic_roundtrip"
              "NobleLapSymbolicRoundtrip.lapA64Ext_bytes_roundtrip"
              "NobleLapSymbolicRoundtrip.lap_x86_negative_controls"
              "NobleLapSymbolicRoundtrip.lap_a64_negative_controls"
              "NobleLapSymbolicRoundtrip.lap_inventory_counts"
              "NobleLapSymbolicRoundtrip.noble_lap_symbolic_roundtrip_master_certificate"
            ];
          }
        ];
      };

      lean-tk-protocol-universal = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-protocol-universal";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleProtocolUniversal";
        receiptName = "lean-tk-protocol-universal.log";
        passBanner = "TRIPLE_KERNEL_PROTOCOL_UNIVERSAL_PASS";
        modules = [
          {
            name = "NobleProtocolUniversal";
            minDecls = 40;
            theorems = [
              "NobleProtocolUniversal.mlkem1024_universal_all_input_native_linked"
              "NobleProtocolUniversal.mldsa87_universal_all_input_native_linked"
              "NobleProtocolUniversal.cnsa2ConcreteKpkeEnc_ne_msg"
              "NobleProtocolUniversal.cnsa2ConcreteKpke_roundtrip"
              "NobleProtocolUniversal.cnsa2ConcreteKpke_fo_consistent"
              "NobleProtocolUniversal.cnsa2ConcreteOracles_exact_fips_bindings"
              "NobleProtocolUniversal.cnsa2_universal_channel_concrete_linked"
              "NobleProtocolUniversal.cnsa2_universal_channel_concrete_linked_nonvacuous"
              "NobleProtocolUniversal.neg_cnsa2_concrete_ek_1byte_ge_q_rejected"
              "NobleProtocolUniversal.neg_cnsa2_concrete_sig_tamper_rejected"
              "NobleProtocolUniversal.neg_cnsa2_oracle_mismatch_rejected"
              "NobleProtocolUniversal.neg_cnsa2_concrete_ct_tamper_fo_implicit_reject"
            ];
          }
        ];
      };

      lean-tk-aarch64-crypto-parse-universal = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-aarch64-crypto-parse-universal";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of Aarch64CryptoParseUniversal";
        receiptName = "lean-tk-aarch64-crypto-parse-universal.log";
        passBanner = "TRIPLE_KERNEL_AARCH64_CRYPTO_PARSE_UNIVERSAL_PASS";
        modules = [
          {
            name = "Aarch64CryptoParseUniversal";
            minDecls = 390;
            theorems = [
              "Aarch64CryptoParseUniversal.a64_aead_ct_tag_verify_sound_auth_ct"
              "Aarch64CryptoParseUniversal.a64_aead_xor_block8_sound_auth_ct"
              "Aarch64CryptoParseUniversal.a64_aead_universal_composed_sound"
              "Aarch64CryptoParseUniversal.a64_mlkem1024_ntt_butterfly_modq_sound_auth_ct"
              "Aarch64CryptoParseUniversal.a64_mlkem1024_ct_select_32b_sound_auth_ct"
              "Aarch64CryptoParseUniversal.a64_mldsa87_ntt_butterfly_modq_sound_auth_ct"
              "Aarch64CryptoParseUniversal.a64_mldsa87_verify_gate_sound_auth_ct"
              "Aarch64CryptoParseUniversal.a64_utf8_reloc_8b_sound_auth_ct"
              "Aarch64CryptoParseUniversal.a64_http_reloc_method_gate_sound_auth_ct"
              "Aarch64CryptoParseUniversal.a64_dns_reloc_hdr_gate_sound_auth_ct"
              "Aarch64CryptoParseUniversal.neg_a64_guard_page_fault_tag_verify_unreadable"
              "Aarch64CryptoParseUniversal.neg_a64_guard_page_fault_xor_unwritable"
              "Aarch64CryptoParseUniversal.neg_a64_crypto_parse_opcode_tamper_rejected"
              "Aarch64CryptoParseUniversal.neg_a64_mldsa87_verify_gate_rejects_with_identical_ct_trace"
              "Aarch64CryptoParseUniversal.a64_crypto_parse_universal_all_verified"
            ];
          }
        ];
      };

      lean-tk-corpus-modular-bridge = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-corpus-modular-bridge";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleCorpusModularBridge";
        receiptName = "lean-tk-corpus-modular-bridge.log";
        passBanner = "TRIPLE_KERNEL_CORPUS_MODULAR_BRIDGE_PASS";
        modules = [
          {
            name = "NobleCorpusModularBridge";
            minDecls = 170;
            theorems = [
              "NobleCorpusModularBridge.safeUnitDepth_within_nanoda_8mib"
              "NobleCorpusModularBridge.pipeline_all_units_within_nanoda_8mib"
              "NobleCorpusModularBridge.chunked_loop_compose_sound"
              "NobleCorpusModularBridge.keccak_f1600_modular_e2e"
              "NobleCorpusModularBridge.lms_verify_modular_e2e"
              "NobleCorpusModularBridge.mcp_gatekeeper_modular_e2e"
              "NobleCorpusModularBridge.http1_req_parse_modular_e2e"
              "NobleCorpusModularBridge.corpus76_zero_skips_complete"
              "NobleCorpusModularBridge.neg1_monolithic_exceeds_nanoda_8mib"
              "NobleCorpusModularBridge.neg2_lms_stack_headroom_overflow_faults"
              "NobleCorpusModularBridge.neg3_mcp_ro_footprint_tamper_rejected"
            ];
          }
        ];
      };

      lean-tk-evidence-monotonicity = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-evidence-monotonicity";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleEvidenceMonotonicity";
        receiptName = "lean-tk-evidence-monotonicity.log";
        passBanner = "TRIPLE_KERNEL_EVIDENCE_MONOTONICITY_PASS";
        modules = [
          {
            name = "NobleEvidenceMonotonicity";
            minDecls = 280;
            theorems = [
              "NobleEvidenceMonotonicity.evid_no_upgrade_without_full_spec_join"
              "NobleEvidenceMonotonicity.evid_repackage_antitone_authority"
              "NobleEvidenceMonotonicity.evid_repackage_chain_monotone"
              "NobleEvidenceMonotonicity.evid_compose_monotone_assumptions"
              "NobleEvidenceMonotonicity.evid_upgrade_chain_monotone"
              "NobleEvidenceMonotonicity.evid_upgrade_chain_anti_rollback"
              "NobleEvidenceMonotonicity.evid_store_append_preserves_admitted"
              "NobleEvidenceMonotonicity.evid_gc_retention_monotone"
              "NobleEvidenceMonotonicity.caller_admitted_under_tighter_callee"
            ];
          }
        ];
      };

      lean-tk-kernel-fuel-monotonicity = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-kernel-fuel-monotonicity";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleKernelFuelMonotonicity";
        receiptName = "lean-tk-kernel-fuel-monotonicity.log";
        passBanner = "TRIPLE_KERNEL_KERNEL_FUEL_MONOTONICITY_PASS";
        modules = [
          {
            name = "NobleKernelFuelMonotonicity";
            minDecls = 230;
            theorems = [
              "NobleKernelFuelMonotonicity.levelLeqCore_fuel_mono"
              "NobleKernelFuelMonotonicity.checkDefEqFuel_fuel_mono"
              "NobleKernelFuelMonotonicity.inferTypeFuel_fuel_mono"
              "NobleKernelFuelMonotonicity.checkDeclFuel_fuel_mono"
              "NobleKernelFuelMonotonicity.checkTheoremFuel_fuel_le"
              "NobleKernelFuelMonotonicity.kf_memo_insert_preserves_sound"
              "NobleKernelFuelMonotonicity.cic_env_weakening"
              "NobleKernelFuelMonotonicity.cic_ctx_tail_weakening"
              "NobleKernelFuelMonotonicity.kf_kleene_converges_within_height"
            ];
          }
        ];
      };

      lean-tk-rewrite-ct-monotonicity = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-rewrite-ct-monotonicity";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleRewriteCtMonotonicity";
        receiptName = "lean-tk-rewrite-ct-monotonicity.log";
        passBanner = "TRIPLE_KERNEL_REWRITE_CT_MONOTONICITY_PASS";
        modules = [
          {
            name = "NobleRewriteCtMonotonicity";
            minDecls = 250;
            theorems = [
              "NobleRewriteCtMonotonicity.applyRule_cost_monotone"
              "NobleRewriteCtMonotonicity.replayTrace_cost_monotone"
              "NobleRewriteCtMonotonicity.named_rewrite_rules_cost_monotone"
              "NobleRewriteCtMonotonicity.ctStepAbstract_monotone_and_safe_antitone"
              "NobleRewriteCtMonotonicity.ct_taint_non_amplification_named_rules"
              "NobleRewriteCtMonotonicity.linearBound_input_monotone"
              "NobleRewriteCtMonotonicity.boundExpr_input_monotone"
              "NobleRewriteCtMonotonicity.nested_callee_bounds_monotone"
            ];
          }
        ];
      };

      lean-tk-lifecycle-monotonicity = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-lifecycle-monotonicity";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleLifecycleMonotonicity";
        receiptName = "lean-tk-lifecycle-monotonicity.log";
        passBanner = "TRIPLE_KERNEL_LIFECYCLE_MONOTONICITY_PASS";
        modules = [
          {
            name = "NobleLifecycleMonotonicity";
            minDecls = 360;
            theorems = [
              "NobleLifecycleMonotonicity.wx_state_pte_always_strict_wx"
              "NobleLifecycleMonotonicity.wx_lifecycle_no_backward_transition"
              "NobleLifecycleMonotonicity.wx_step_preserves_inv"
              "NobleLifecycleMonotonicity.wx_shootdown_eliminates_stale_tlb_exec"
              "NobleLifecycleMonotonicity.pddb_trace_keyEpoch_and_records_monotone"
              "NobleLifecycleMonotonicity.replay_log_prefix_monotone"
              "NobleLifecycleMonotonicity.crash_recovery_preserves_nonce_lower_bound"
              "NobleLifecycleMonotonicity.sip_phase_and_tokens_monotone"
              "NobleLifecycleMonotonicity.continuation_token_single_use_irreversible"
              "NobleLifecycleMonotonicity.model_migration_soundness_preserved"
            ];
          }
        ];
      };

      lean-tk-standards-spec-lib = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-standards-spec-lib";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleStandardsSpecLib";
        receiptName = "lean-tk-standards-spec-lib.log";
        passBanner = "TRIPLE_KERNEL_STANDARDS_SPEC_LIB_PASS";
        modules = [
          {
            name = "NobleStandardsSpecLib";
            minDecls = 960;
            theorems = [
              "NobleStandardsSpecLib.std_rfc8439_chacha20_poly1305_correspondence"
              "NobleStandardsSpecLib.std_blake3_correspondence"
              "NobleStandardsSpecLib.std_fips202_sha3_shake256_correspondence"
              "NobleStandardsSpecLib.std_fips203_mlkem1024_correspondence"
              "NobleStandardsSpecLib.std_fips204_mldsa87_correspondence"
              "NobleStandardsSpecLib.std_sp800_208_lms_hss_correspondence"
              "NobleStandardsSpecLib.std_rfc3629_utf8_correspondence"
              "NobleStandardsSpecLib.std_rfc9112_http1_correspondence"
              "NobleStandardsSpecLib.std_rfc1035_dns_correspondence"
              "NobleStandardsSpecLib.std_rfc8949_cbor_correspondence"
              "NobleStandardsSpecLib.std_x690_asn1_der_correspondence"
            ];
          }
        ];
      };

      lean-tk-aarch64-native-refine = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-aarch64-native-refine";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of Aarch64NativeRefine";
        receiptName = "lean-tk-aarch64-native-refine.log";
        passBanner = "TRIPLE_KERNEL_AARCH64_NATIVE_REFINE_PASS";
        modules = [
          {
            name = "Aarch64NativeRefine";
            minDecls = 800;
            theorems = [
              "Aarch64NativeRefine.a64_stp_ldp_roundtrip_arbitrary_mem"
              "Aarch64NativeRefine.execA64ExtLogged_ro_preserved"
              "Aarch64NativeRefine.a64_sp_16_aligned_preserved"
              "Aarch64NativeRefine.validateA64BodyWords_preserves_callee_saved"
              "Aarch64NativeRefine.a64_spill_callee_save_sound"
              "Aarch64NativeRefine.a64_bounded_loop_ro_sound"
              "Aarch64NativeRefine.a64_linked_call_sw_sound"
              "Aarch64NativeRefine.neg_callee_saved_x19_clobber_rejected"
              "Aarch64NativeRefine.neg_misaligned_stack_frame_rejected"
              "Aarch64NativeRefine.neg_ro_buffer_write_rejected"
              "Aarch64NativeRefine.neg_linked_stack_headroom_overflow_rejected"
              "Aarch64NativeRefine.neg_tampered_opcode_word_rejected"
              "Aarch64NativeRefine.neg_bl_without_saved_lr_rejected"
            ];
          }
        ];
      };

      lean-tk-riscv64-encoding-diff = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-riscv64-encoding-diff";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of Riscv64EncodingDiff";
        receiptName = "lean-tk-riscv64-encoding-diff.log";
        passBanner = "TRIPLE_KERNEL_RISCV64_ENCODING_DIFF_PASS";
        modules = [
          {
            name = "Riscv64EncodingDiff";
            minDecls = 660;
            theorems = [
              "Riscv64EncodingDiff.coveredRv64Tags_length"
              "Riscv64EncodingDiff.decodeRv64Full_encodeRv64Full"
              "Riscv64EncodingDiff.decodeRv64im_encode_base"
              "Riscv64EncodingDiff.fetchDecodeRv64Full_encode_roundtrip"
              "Riscv64EncodingDiff.rv64_llvm_mc_oracle_r_type"
              "Riscv64EncodingDiff.rv64_llvm_mc_oracle_i_u_type"
              "Riscv64EncodingDiff.rv64_llvm_mc_oracle_load_store"
              "Riscv64EncodingDiff.rv64_llvm_mc_oracle_ctrl_trap"
              "Riscv64EncodingDiff.decodeRv64Full_negative_controls"
            ];
          }
        ];
      };

      lean-tk-riscv64-lower-refinement = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-riscv64-lower-refinement";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of Riscv64LowerRefinement";
        receiptName = "lean-tk-riscv64-lower-refinement.log";
        passBanner = "TRIPLE_KERNEL_RISCV64_LOWER_REFINEMENT_PASS";
        modules = [
          {
            name = "Riscv64LowerRefinement";
            minDecls = 700;
            theorems = [
              "Riscv64LowerRefinement.rv64_ro_mem_immutable"
              "Riscv64LowerRefinement.rv64_caller_stack_preserved"
              "Riscv64LowerRefinement.rv64_lp64_spill_callee_save_refines"
              "Riscv64LowerRefinement.rv64_lp64_linked_call_sw_refines"
              "Riscv64LowerRefinement.rv64_lp64_bounded_loop_sum_refines"
              "Riscv64LowerRefinement.rv64_subword_rw_heap_refines"
              "Riscv64LowerRefinement.rv64_neg_s0_clobber_refuted"
              "Riscv64LowerRefinement.rv64_neg_sp_leak_refuted"
              "Riscv64LowerRefinement.rv64_neg_misaligned_frame_refuted"
              "Riscv64LowerRefinement.rv64_neg_oob_stack_write_faults"
              "Riscv64LowerRefinement.rv64_neg_tampered_opcode_faults"
            ];
          }
        ];
      };

      lean-tk-isa-sail-asl-correspondence = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-isa-sail-asl-correspondence";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of IsaSailAslCorrespondence and NobleLeakageContract MicroArchObserver";
        receiptName = "lean-tk-isa-sail-asl-correspondence.log";
        passBanner = "TRIPLE_KERNEL_ISA_SAIL_ASL_CORRESPONDENCE_PASS";
        modules = [
          {
            name = "IsaSailAslCorrespondence";
            minDecls = 1580;
            theorems = [
              "IsaSailAslCorrespondence.SailToNobleRiscv_step_eq"
              "IsaSailAslCorrespondence.AslToNobleA64_step_eq"
              "IsaSailAslCorrespondence.aslAddWithCarry_sub_flags_eq"
              "IsaSailAslCorrespondence.RefToNobleX86_step_eq"
              "IsaSailAslCorrespondence.RefToNobleX86Linked_ret_step_eq"
              "IsaSailAslCorrespondence.refX86Linked_push_ret_roundtrip"
              "IsaSailAslCorrespondence.isa_sail_asl_x86_all_correspondence_verified"
              "IsaSailAslCorrespondence.neg_rv64_buggy_x0_write_refutes_correspondence"
              "IsaSailAslCorrespondence.neg_a64_inverted_borrow_flag_refutes_correspondence"
              "IsaSailAslCorrespondence.neg_x86_missing_32bit_zext_refutes_correspondence"
            ];
          }
          {
            name = "NobleLeakageContract";
            minDecls = 360;
            theorems = [
              "NobleLeakageContract.dit_ct_program_microarch_noninterference"
              "NobleLeakageContract.dit_ct_composed_env_microarch_noninterference"
              "NobleLeakageContract.neg_secret_indexed_cacheline_leaks"
              "NobleLeakageContract.neg_secret_branch_pc_leaks"
              "NobleLeakageContract.neg_non_dit_div_leaks"
            ];
          }
        ];
      };

      lean-tk-nssa-vcgen = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-nssa-vcgen";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleNssaVcGen (Sections 1-8 incl. postcondition-parameterized combinators and first-order refinements)";
        receiptName = "lean-tk-nssa-vcgen.log";
        passBanner = "TRIPLE_KERNEL_NSSA_VCGEN_PASS";
        modules = [
          {
            name = "NobleNssaVcGen";
            minDecls = 780;
            theorems = [
              "NobleNssaVcGen.vcGen_sound"
              "NobleNssaVcGen.vcGen_to_bridge_spec_verified"
              "NobleNssaVcGen.vcGenNested_sound"
              "NobleNssaVcGen.vcGenNested_to_bridge_spec_verified"
              "NobleNssaVcGen.vcGenAuto_twoPass_writesOnly"
              "NobleNssaVcGen.vcGenAuto_threePass_writesOnly"
              "NobleNssaVcGen.vcGenAuto_nested2D_writesOnly"
              "NobleNssaVcGen.vcGenAuto_twoPass_spec"
              "NobleNssaVcGen.vcGenAuto_nested2D_spec"
              "NobleNssaVcGen.vcGenAuto_twoPass_spec_xor_content_witness"
              "NobleNssaVcGen.vcGenAuto_nested2D_spec_mem_inner_witness"
              "NobleNssaVcGen.vcGenMaskBound_holds"
              "NobleNssaVcGen.vcGenAligned_page_add"
              "NobleNssaVcGen.vcGen_refinement_desugar_sound"
              "NobleNssaVcGen.vcGenPodConstruct_sound"
              "NobleNssaVcGen.vcGenPodUpdate_sound"
              "NobleNssaVcGen.neg_nested_frame_escape_unprovable"
              "NobleNssaVcGen.neg_lex_measure_nondecreasing_false"
              "NobleNssaVcGen.neg_raw_u64_forgery_priv_port_rejected"
              "NobleNssaVcGen.neg_pod_field_forgery_rejected"
            ];
          }
        ];
      };

      lean-tk-fast-vc-sound = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-fast-vc-sound";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleFastVcSound";
        receiptName = "lean-tk-fast-vc-sound.log";
        passBanner = "TRIPLE_KERNEL_FAST_VC_SOUND_PASS";
        modules = [
          {
            name = "NobleFastVcSound";
            minDecls = 1400;
            theorems = [
              "NobleFastVcSound.checkIntervalBitmask_sound"
              "NobleFastVcSound.checkLiaFarkas_sound"
              "NobleFastVcSound.checkBvCongruence_sound"
              "NobleFastVcSound.checkSliceDisjointFrame_sound"
              "NobleFastVcSound.checkLoopInvInduct_sound"
              "NobleFastVcSound.checkFastVcCert_sound"
              "NobleFastVcSound.checkFastVcBundle_sound"
              "NobleFastVcSound.neg_liaFarkas_negative_weight"
              "NobleFastVcSound.neg_intervalBitmask_overflow_add"
              "NobleFastVcSound.neg_bvCongruence_invalid_mask"
              "NobleFastVcSound.neg_sliceDisjointFrame_overlap"
              "NobleFastVcSound.neg_sliceDisjointFrame_u64_overflow"
              "NobleFastVcSound.neg_loopInvInduct_broken_step"
            ];
          }
        ];
      };

      lean-tk-native-refine-ext3 = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-native-refine-ext3";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleNativeRefineExt3";
        receiptName = "lean-tk-native-refine-ext3.log";
        passBanner = "TRIPLE_KERNEL_NATIVE_REFINE_EXT3_PASS";
        modules = [
          {
            name = "NobleNativeRefineExt3";
            minDecls = 120;
            theorems = [
              "NobleNativeExt3.avx2_vpaddq_refines_scalar4"
              "NobleNativeExt3.avx2_vpxor_refines_scalar4"
              "NobleNativeExt3.avx2_vpshufb_bswap64_refines_scalar4"
              "NobleNativeExt3.decodeExt3Inst_roundtrip"
              "NobleNativeExt3.decodeExt3Inst_avx2_roundtrip"
              "NobleNativeExt3.ext3_llvm_mc_21_1_8_encoding_parity"
              "NobleNativeExt3.callChainInclusiveSteps_le_concreteFuelBound"
              "NobleNativeExt3.stepExt3_vpaddq_refines_scalar4"
              "NobleNativeExt3.stepExt3_vpxor_refines_scalar4"
              "NobleNativeExt3.stepExt3_vpshufb_bswap64_refines_scalar4"
              "NobleNativeExt3.call_sw_compose_sound"
              "NobleNativeExt3.checkMirRewriteRule_sound"
              "NobleNativeExt3.checkMirRewriteWitness_sound"
              "NobleNativeExt3.ext3_opt_witness_validates"
              "NobleNativeExt3.ext3_opt_witness_e2e_sound"
              "NobleNativeExt3.ext3_two_callee_chain_bounds"
              "NobleNativeExt3.neg1_wrong_bswap_endianness_rejected"
              "NobleNativeExt3.neg2_clobbered_callee_saved_rejected"
              "NobleNativeExt3.neg2b_unaligned_stack_call_sw_rejected"
              "NobleNativeExt3.neg3_invalid_strength_reduce_overflow_rejected"
              "NobleNativeExt3.neg4_corrupted_avx2_lane_diverges"
              "NobleNativeExt3.neg5_unjustified_dead_branch_rejected"
              "NobleNativeExt3.neg6_div_rem_by_zero_traps_and_cannot_be_dropped"
            ];
          }
        ];
      };

      lean-tk-zk-air-sem = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-zk-air-sem";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleZkAirSem";
        receiptName = "lean-tk-zk-air-sem.log";
        passBanner = "TRIPLE_KERNEL_ZK_AIR_SEM_PASS";
        modules = [
          {
            name = "NobleZkAirSem";
            minDecls = 800;
            theorems = [
              "NobleZkAirSem.goldilocksP_prime"
              "NobleZkAirSem.gfMul_inv"
              "NobleZkAirSem.airSelector_unique_oneHot"
              "NobleZkAirSem.airStep_sound"
              "NobleZkAirSem.air_valid_implies_exec_matches"
              "NobleZkAirSem.exec_implies_air_valid"
              "NobleZkAirSem.nssa_no_wrap_refines_zk_air"
              "NobleZkAirSem.sampleProg_honest_valid"
              "NobleZkAirSem.seven_is_qnr"
              "NobleZkAirSem.fp2Mul_inv"
              "NobleZkAirSem.twoLimbAdd_eq_u64_add"
              "NobleZkAirSem.twoLimbSub_eq_u64_sub"
              "NobleZkAirSem.twoLimbMul_eq_u64_mul"
              "NobleZkAirSem.logup_sum_eq_implies_membership"
              "NobleZkAirSem.sorted_ram_trace_sound"
              "NobleZkAirSem.ram_grand_product_sound"
              "NobleZkAirSem.neg_forged_output_rejected"
              "NobleZkAirSem.neg_skipped_step_rejected"
              "NobleZkAirSem.neg_corrupted_state_transition_rejected"
              "NobleZkAirSem.neg_forged_final_mem_rejected"
              "NobleZkAirSem.neg_non_halt_pc_rejected"
              "NobleZkAirSem.neg_wrap_sub_and_mul_diverge"
              "NobleZkAirSem.neg_forged_carry_bit_rejected"
              "NobleZkAirSem.neg_forged_ram_stale_read_rejected"
              "NobleZkAirSem.neg_forged_lookup_entry_rejected"
            ];
          }
        ];
      };

      lean-tk-cfg-regalloc-valid = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-cfg-regalloc-valid";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleCfgRegAllocValid";
        receiptName = "lean-tk-cfg-regalloc-valid.log";
        passBanner = "TRIPLE_KERNEL_CFG_REGALLOC_VALID_PASS";
        modules = [
          {
            name = "NobleCfgRegAllocValid";
            minDecls = 900;
            theorems = [
              "NobleCfgRegAllocValid.validate_cfg_regalloc_sound"
              "NobleCfgRegAllocValid.execTargetCfg_mono"
              "NobleCfgRegAllocValid.validate_cfg_regalloc_sound_any_fuel"
              "NobleCfgRegAllocValid.pos_split_loop_hoisted_spill_valid"
              "NobleCfgRegAllocValid.pos_split_loop_hoisted_spill_sound"
              "NobleCfgRegAllocValid.pos_unrolled_loop_valid"
              "NobleCfgRegAllocValid.pos_unrolled_loop_sound"
              "NobleCfgRegAllocValid.neg_forged_entry_equation_rejected"
              "NobleCfgRegAllocValid.neg_clobbered_live_reg_across_split_edge_rejected"
              "NobleCfgRegAllocValid.neg_uninit_stack_reload_from_arbitrary_stackMem0_rejected"
              "NobleCfgRegAllocValid.neg_exceeded_peak_stack_bound_rejected"
              "NobleCfgRegAllocValid.neg_callee_saved_clobber_rejected"
              "NobleCfgRegAllocValid.neg_inserted_cycle_rejected"
            ];
          }
        ];
      };

      lean-tk-adler32-avx512-byte-proof = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-adler32-avx512-byte-proof";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleAdler32Avx512ByteProof";
        receiptName = "lean-tk-adler32-avx512-byte-proof.log";
        passBanner = "TRIPLE_KERNEL_ADLER32_AVX512_BYTE_PROOF_PASS";
        modules = [
          {
            name = "NobleAdler32Avx512ByteProof";
            minDecls = 760;
            theorems = [
              "NobleAdler32Avx512ByteProof.adler32Avx512Bytes_length"
              "NobleAdler32Avx512ByteProof.adler32Avx512_all_10_blocks_decode_200_insts"
              "NobleAdler32Avx512ByteProof.adler32Avx512_zero_memory_writes"
              "NobleAdler32Avx512ByteProof.vnni_block64_refines_adler32Raw"
              "NobleAdler32Avx512ByteProof.vnni_block256_step_sound"
              "NobleAdler32Avx512ByteProof.nmax_5552_no_u32_overflow"
              "NobleAdler32Avx512ByteProof.mod65521Fold2_eq_mod"
              "NobleAdler32Avx512ByteProof.adler32ChunkedAlgo_eq_adler32Mod"
              "NobleAdler32Avx512ByteProof.execAdlerAvx512_preserves_mem_and_callee_saved"
              "NobleAdler32Avx512ByteProof.witness_325b_full_pipeline_kat"
              "NobleAdler32Avx512ByteProof.neg_tamper_evex_fails_decode"
              "NobleAdler32Avx512ByteProof.neg_oob_read_refused"
            ];
          }
        ];
      };

      lean-tk-blake3-superopt-byte-proof = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-blake3-superopt-byte-proof";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleBlake3SuperoptByteProof";
        receiptName = "lean-tk-blake3-superopt-byte-proof.log";
        passBanner = "TRIPLE_KERNEL_BLAKE3_SUPEROPT_BYTE_PROOF_PASS";
        modules = [
          {
            name = "NobleBlake3SuperoptByteProof";
            minDecls = 1350;
            theorems = [
              "NobleBlake3SuperoptByteProof.blake3SuperoptBytes_length"
              "NobleBlake3SuperoptByteProof.blake3Superopt_peak_stack_eq"
              "NobleBlake3SuperoptByteProof.blake3AbiPre_non_vacuous"
              "NobleBlake3SuperoptByteProof.blake3Superopt_full_binary_decodes"
              "NobleBlake3SuperoptByteProof.blake3Superopt_op1_refines_spec"
              "NobleBlake3SuperoptByteProof.blake3Superopt_op2_refines_spec"
              "NobleBlake3SuperoptByteProof.blake3Superopt_invalid_op_fails_closed"
              "NobleBlake3SuperoptByteProof.blake3Superopt_empty_kat"
              "NobleBlake3SuperoptByteProof.blake3Superopt_64b_kat"
              "NobleBlake3SuperoptByteProof.blake3Superopt_multichunk_kat"
            ];
          }
        ];
      };

      lean-tk-levenshtein-superopt-byte-proof = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-levenshtein-superopt-byte-proof";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleLevenshteinSuperoptByteProof";
        receiptName = "lean-tk-levenshtein-superopt-byte-proof.log";
        passBanner = "TRIPLE_KERNEL_LEVENSHTEIN_SUPEROPT_BYTE_PROOF_PASS";
        modules = [
          {
            name = "NobleLevenshteinSuperoptByteProof";
            minDecls = 1000;
            theorems = [
              "NobleLevenshteinSuperoptByteProof.levSuperoptBytes_length"
              "NobleLevenshteinSuperoptByteProof.levSuperoptBytes_decoded_inst_count"
              "NobleLevenshteinSuperoptByteProof.levSuperoptBytes_decodes_all_1951_bytes"
              "NobleLevenshteinSuperoptByteProof.neg_tamper_andn_vex_rejected"
              "NobleLevenshteinSuperoptByteProof.myers_word1_bmi1_eq_noble"
              "NobleLevenshteinSuperoptByteProof.superoptMultiWordStep_eq_noble"
            ];
          }
        ];
      };

      lean-tk-literal-find-avx512-byte-proof = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-literal-find-avx512-byte-proof";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleLiteralFindAvx512ByteProof";
        receiptName = "lean-tk-literal-find-avx512-byte-proof.log";
        passBanner = "TRIPLE_KERNEL_LITERAL_FIND_AVX512_BYTE_PROOF_PASS";
        modules = [
          {
            name = "NobleLiteralFindAvx512ByteProof";
            minDecls = 550;
            theorems = [
              "NobleLiteralFindAvx512ByteProof.literalFindAvx512Bytes_length"
              "NobleLiteralFindAvx512ByteProof.literalFindSwarFastBytes_length"
              "NobleLiteralFindAvx512ByteProof.literalFindSwarFast_decodes_scalar_only"
              "NobleLiteralFindAvx512ByteProof.avx512_zero_writes"
              "NobleLiteralFindAvx512ByteProof.literalFindAvx512_decodes"
              "NobleLiteralFindAvx512ByteProof.avx512_abi_preserved"
              "NobleLiteralFindAvx512ByteProof.avx512_refuse_bad_op"
              "NobleLiteralFindAvx512ByteProof.avx512_masked_filter_complete"
              "NobleLiteralFindAvx512ByteProof.avx512_first_match_sound"
              "NobleLiteralFindAvx512ByteProof.swar_3byte_filter_complete"
              "NobleLiteralFindAvx512ByteProof.witness_avx512_128B_chunk0_lazy_filter_and_hit"
              "NobleLiteralFindAvx512ByteProof.witness_swar_fast_e2e"
              "NobleLiteralFindAvx512ByteProof.neg_avx512_read_past_readable_refused"
            ];
          }
        ];
      };

      lean-tk-literal-find-avx2 = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-literal-find-avx2";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleLiteralFindAvx2ByteProof";
        receiptName = "lean-tk-literal-find-avx2.log";
        passBanner = "TRIPLE_KERNEL_LITERAL_FIND_AVX2_PASS";
        modules = [
          {
            name = "NobleLiteralFindAvx2ByteProof";
            minDecls = 450;
            theorems = [
              "NobleLiteralFindAvx2ByteProof.literalFindAvx2Bytes_length"
              "NobleLiteralFindAvx2ByteProof.literalFindAvx2_decodes"
              "NobleLiteralFindAvx2ByteProof.literalFindAvx2_zero_writes_static"
              "NobleLiteralFindAvx2ByteProof.literalFindAvx2_callee_saved_static"
              "NobleLiteralFindAvx2ByteProof.avx2_zero_writes"
              "NobleLiteralFindAvx2ByteProof.avx2_abi_preserved"
              "NobleLiteralFindAvx2ByteProof.avx2_refuse_bad_op"
              "NobleLiteralFindAvx2ByteProof.avx2_refuse_bad_len"
              "NobleLiteralFindAvx2ByteProof.avx2_refuse_invalid_needle_len"
              "NobleLiteralFindAvx2ByteProof.avx2_32B_window_reads_in_bounds"
              "NobleLiteralFindAvx2ByteProof.avx2Mask2_getLsbD"
              "NobleLiteralFindAvx2ByteProof.avx2_2byte_filter_complete"
              "NobleLiteralFindAvx2ByteProof.avx2_inner_verify_iff_matchAt"
              "NobleLiteralFindAvx2ByteProof.popcnt32_ctz_and_clear_lowest_bit"
              "NobleLiteralFindAvx2ByteProof.avx2_window_first_match_sound"
              "NobleLiteralFindAvx2ByteProof.avx2_first_match_sound"
              "NobleLiteralFindAvx2ByteProof.witness_bad_op"
              "NobleLiteralFindAvx2ByteProof.witness_len_too_large"
              "NobleLiteralFindAvx2ByteProof.witness_needle_len_zero"
              "NobleLiteralFindAvx2ByteProof.witness_needle_len_65"
              "NobleLiteralFindAvx2ByteProof.witness_needle_len_high_byte"
              "NobleLiteralFindAvx2ByteProof.witness_tail_found"
              "NobleLiteralFindAvx2ByteProof.witness_tail_none"
              "NobleLiteralFindAvx2ByteProof.witness_haystack_shorter_than_needle"
              "NobleLiteralFindAvx2ByteProof.witness_vector_found"
              "NobleLiteralFindAvx2ByteProof.witness_vector_false_candidate_then_found"
              "NobleLiteralFindAvx2ByteProof.witness_vector_then_tail_found"
              "NobleLiteralFindAvx2ByteProof.witness_vector_none"
              "NobleLiteralFindAvx2ByteProof.witness_needle_len_64"
              "NobleLiteralFindAvx2ByteProof.neg_read_past_readable_refused"
              "NobleLiteralFindAvx2ByteProof.neg_tampered_not_found_differs"
            ];
          }
        ];
      };

      lean-tk-self-fixedpoint-pcc-proof = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-self-fixedpoint-pcc-proof";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleSelfFixedpointPccProof";
        receiptName = "lean-tk-self-fixedpoint-pcc-proof.log";
        passBanner = "TRIPLE_KERNEL_SELF_FIXEDPOINT_PCC_PROOF_PASS";
        modules = [
          {
            name = "NobleSelfFixedpointPccProof";
            minDecls = 850;
            theorems = [
              "NobleSelfFixedpointPccProof.selfPccElfAuditBytes_length"
              "NobleSelfFixedpointPccProof.selfPccElfAudit_decode_exact"
              "NobleSelfFixedpointPccProof.self_pcc_elf_audit_machine_contract"
              "NobleSelfFixedpointPccProof.self_pcc_elf_audit_accept_sound"
              "NobleSelfFixedpointPccProof.self_pcc_elf_audit_rejects_wx"
              "NobleSelfFixedpointPccProof.self_pcc_elf_audit_rejects_exec_stack"
              "NobleSelfFixedpointPccProof.self_pcc_elf_audit_rejects_dynamic"
              "NobleSelfFixedpointPccProof.self_pcc_elf_audit_rejects_zero_exec"
              "NobleSelfFixedpointPccProof.admit_ok_axiom_closure"
              "NobleSelfFixedpointPccProof.admit_rejects_sorryAx"
              "NobleSelfFixedpointPccProof.admit_rejects_cycle"
              "NobleSelfFixedpointPccProof.self_fixedpoint_v_of_v_sound"
              "NobleSelfFixedpointPccProof.self_fixedpoint_concrete_v_of_v"
              "NobleSelfFixedpointPccProof.noble_self_fixedpoint_master_certificate"
            ];
          }
        ];
      };

      lean-tk-self-tv-checkers-byte-proof = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-self-tv-checkers-byte-proof";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleSelfTvCheckersByteProof";
        receiptName = "lean-tk-self-tv-checkers-byte-proof.log";
        passBanner = "TRIPLE_KERNEL_SELF_TV_CHECKERS_BYTE_PROOF_PASS";
        modules = [
          {
            name = "NobleSelfTvCheckersByteProof";
            minDecls = 870;
            theorems = [
              "NobleSelfTvCheckersByteProof.tv_cfg_regalloc_accept_preserves_semantics"
              "NobleSelfTvCheckersByteProof.tv_cfg_parcopy_noninterference_sound"
              "NobleSelfTvCheckersByteProof.neg_tv_cfg_parcopy_interference_refuted"
              "NobleSelfTvCheckersByteProof.tv_cfg_regalloc_negative_controls"
              "NobleSelfTvCheckersByteProof.tv_peephole_equiv_sound"
              "NobleSelfTvCheckersByteProof.tv_autovec_byte_scan_chunked_equiv"
              "NobleSelfTvCheckersByteProof.tv_autovec_monoid_reduce_chunked_equiv"
              "NobleSelfTvCheckersByteProof.tv_autovec_equiv_accept_sound"
              "NobleSelfTvCheckersByteProof.pos_tv_autovec_scan_valid"
              "NobleSelfTvCheckersByteProof.pos_tv_autovec_reduce_valid"
              "NobleSelfTvCheckersByteProof.neg_tv_autovec_bad_stride"
              "NobleSelfTvCheckersByteProof.neg_tv_autovec_loop_carried_dep"
              "NobleSelfTvCheckersByteProof.neg_tv_autovec_missing_scalar_tail"
              "NobleSelfTvCheckersByteProof.tvAutovecEquivX86Bytes_length"
              "NobleSelfTvCheckersByteProof.tvAutovecEquiv_bytes_decode_exact"
              "NobleSelfTvCheckersByteProof.tvSiblingCheckers_abi_frame_balanced"
              "NobleSelfTvCheckersByteProof.neg_tv_autovec_tampered_syscall_rejected"
              "NobleSelfTvCheckersByteProof.neg_tv_autovec_tampered_hlt_rejected"
            ];
          }
        ];
      };

      lean-tk-pure-microvm-fastpath-proof = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-pure-microvm-fastpath-proof";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NoblePureMicroVmFastpathProof";
        receiptName = "lean-tk-pure-microvm-fastpath-proof.log";
        passBanner = "TRIPLE_KERNEL_PURE_MICROVM_FASTPATH_PROOF_PASS";
        modules = [
          {
            name = "NoblePureMicroVmFastpathProof";
            minDecls = 460;
            theorems = [
              "NoblePureMicroVmFastpathProof.fastpath_zero_double_fetch"
              "NoblePureMicroVmFastpathProof.fastpath_toctou_invariance"
              "NoblePureMicroVmFastpathProof.fastpath_prewrap_bounds_sound"
              "NoblePureMicroVmFastpathProof.fastpath_arena_bounds_isolation"
              "NoblePureMicroVmFastpathProof.pos_fastpath_valid_resp_dispatched"
              "NoblePureMicroVmFastpathProof.pos_fastpath_valid_sip_dispatched"
              "NoblePureMicroVmFastpathProof.neg_fastpath_uninit_ring_rejected"
              "NoblePureMicroVmFastpathProof.neg_fastpath_oob_ring_index_rejected"
              "NoblePureMicroVmFastpathProof.neg_fastpath_oversized_frame_rejected"
              "NoblePureMicroVmFastpathProof.neg_fastpath_unauth_cap_rejected"
              "NoblePureMicroVmFastpathProof.neg_fastpath_oob_payload_span_and_u64_wrap_rejected"
              "NoblePureMicroVmFastpathProof.neg_fastpath_malformed_frame_rejected"
              "NoblePureMicroVmFastpathProof.osVirtioFastpathX86Bytes_length"
              "NoblePureMicroVmFastpathProof.fastpath_all_branch_targets_are_exact_boundaries"
              "NoblePureMicroVmFastpathProof.osVirtioFastpath_bytes_decode_exact"
              "NoblePureMicroVmFastpathProof.neg_fastpath_tampered_hlt_rejected"
              "NoblePureMicroVmFastpathProof.neg_fastpath_tampered_syscall_rejected"
              "NoblePureMicroVmFastpathProof.neg_fastpath_tampered_cli_sti_out_in_rejected"
            ];
          }
        ];
      };

      lean-tk-sqlite-core-byte-proof = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-sqlite-core-byte-proof";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleSqliteCoreByteProof";
        receiptName = "lean-tk-sqlite-core-byte-proof.log";
        passBanner = "TRIPLE_KERNEL_SQLITE_CORE_BYTE_PROOF_PASS";
        modules = [
          {
            name = "NobleSqliteCoreByteProof";
            minDecls = 480;
            theorems = [
              "NobleSqliteCoreByteProof.sqlVarintDecode_sound"
              "NobleSqliteCoreByteProof.sqlVarintDecode_encode_roundtrip"
              "NobleSqliteCoreByteProof.sqlVarintDecode_all_cont_prefix_none"
              "NobleSqliteCoreByteProof.sqlVarint_edge_cases_and_truncation"
              "NobleSqliteCoreByteProof.sqlBtreeSearch_complete"
              "NobleSqliteCoreByteProof.neg_sqlBtreeSearch_absent_and_unsorted"
              "NobleSqliteCoreByteProof.sqlWalChecksum_append"
              "NobleSqliteCoreByteProof.sqlWalStep_w0_flip_changes_state"
              "NobleSqliteCoreByteProof.sqlWalStep_w1_flip_changes_state"
              "NobleSqliteCoreByteProof.walReplay_rejects_corrupt_frame"
              "NobleSqliteCoreByteProof.sqlFilterAgg_avx512_equiv_scalar"
              "NobleSqliteCoreByteProof.sqlFilterSumAvx512_bytes_verified"
              "NobleSqliteCoreByteProof.sqlBtreeBsearchX86_bytes_verified"
              "NobleSqliteCoreByteProof.sqlVarintBatchX86_bytes_verified"
              "NobleSqliteCoreByteProof.sqlWalChecksumX86_bytes_verified"
              "NobleSqliteCoreByteProof.neg_sql_tampered_opcodes_rejected"
              "NobleSqliteCoreByteProof.neg_sql_mid_insn_branch_target_rejected"
            ];
          }
        ];
      };

      lean-tk-pure-sqlite-nssa-byte-proof = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-pure-sqlite-nssa-byte-proof";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NoblePureSqliteNssaByteProof";
        receiptName = "lean-tk-pure-sqlite-nssa-byte-proof.log";
        passBanner = "TRIPLE_KERNEL_PURE_SQLITE_NSSA_BYTE_PROOF_PASS";
        modules = [
          {
            name = "NoblePureSqliteNssaByteProof";
            minDecls = 920;
            theorems = [
              "NoblePureSqliteNssaByteProof.pureSqlWalRecover_committed_prefix_sound"
              "NoblePureSqliteNssaByteProof.pureSqlWalRecover_discards_trailing_uncommitted"
              "NoblePureSqliteNssaByteProof.pureSqlWalRecover_rejects_salt_mismatch"
              "NoblePureSqliteNssaByteProof.pureSqlWalRecover_rejects_frame_word_flip"
              "NoblePureSqliteNssaByteProof.pureSqlWalRecover_rejects_header_word_flip"
              "NoblePureSqliteNssaByteProof.pureSqlBtreeLeafSplit_preserves_order_and_keys"
              "NoblePureSqliteNssaByteProof.pureSqlBtreePageCellBounds_isolation"
              "NoblePureSqliteNssaByteProof.pureSqlParse_exhausts_whole_input"
              "NoblePureSqliteNssaByteProof.pureSqlParse_rejects_trailing_tokens"
              "NoblePureSqliteNssaByteProof.pureSqlParse_column_fidelity"
              "NoblePureSqliteNssaByteProof.neg_pureSqlParse_wrong_cols_and_trailing_rejected"
              "NoblePureSqliteNssaByteProof.sqlWalEngineBytes_length"
              "NoblePureSqliteNssaByteProof.sqlWalEngine_all_branch_targets_are_exact_boundaries"
              "NoblePureSqliteNssaByteProof.sqlWalEngine_bytes_verified"
              "NoblePureSqliteNssaByteProof.neg_pureSql_tampered_privileged_opcodes_rejected"
              "NoblePureSqliteNssaByteProof.neg_pureSql_mid_insn_branch_target_rejected"
              "NoblePureSqliteNssaByteProof.sqlPagerBtree_abi_frame_verified"
              "NoblePureSqliteNssaByteProof.sqlParserVdbe_abi_frame_verified"
              "NoblePureSqliteNssaByteProof.neg_sibling_abi_frame_mismatch_rejected"
            ];
          }
        ];
      };

      lean-tk-sqlite-composed-npkg-v3-proof = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-sqlite-composed-npkg-v3-proof";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleSqliteComposedNpkgV3Proof";
        receiptName = "lean-tk-sqlite-composed-npkg-v3-proof.log";
        passBanner = "TRIPLE_KERNEL_SQLITE_COMPOSED_NPKG_V3_PROOF_PASS";
        modules = [
          {
            name = "NobleSqliteComposedNpkgV3Proof";
            minDecls = 185;
            theorems = [
              "NobleSqliteComposedNpkgV3Proof.sqlWorld_disjoint_addr_ne"
              "NobleSqliteComposedNpkgV3Proof.sqlWorld_addr_lt_1mib"
              "NobleSqliteComposedNpkgV3Proof.sqlWorldSubArenas_pairwise_disjoint_and_in_bounds"
              "NobleSqliteComposedNpkgV3Proof.sqlVdbeRoot_inclusive_stack_and_layout_verified"
              "NobleSqliteComposedNpkgV3Proof.sqlVdbeRoot_any_bounded_callee_stack_safe"
              "NobleSqliteComposedNpkgV3Proof.txBegin_gt61_pages_fail_closed"
              "NobleSqliteComposedNpkgV3Proof.multiRowAutoGuard_gt61_fail_closed"
              "NobleSqliteComposedNpkgV3Proof.walCommit_gt63_dirty_fail_closed"
              "NobleSqliteComposedNpkgV3Proof.vdbeDispatchLoop_negative_callee_aborts"
              "NobleSqliteComposedNpkgV3Proof.neg_sqlVdbeRoot_fail_closed_controls"
              "NobleSqliteComposedNpkgV3Proof.sqlVdbeRoot_abi_frame_verified"
              "NobleSqliteComposedNpkgV3Proof.neg_sqlVdbeRoot_frame_mismatch_rejected"
              "NobleSqliteComposedNpkgV3Proof.noble_sqlite_vdbe_root_composed_cert"
              "NobleSqliteComposedNpkgV3Proof.noble_sqlite_leaf_filter_sum_cert"
              "NobleSqliteComposedNpkgV3Proof.noble_sqlite_leaf_btree_bsearch_cert"
              "NobleSqliteComposedNpkgV3Proof.noble_sqlite_leaf_varint_batch_cert"
              "NobleSqliteComposedNpkgV3Proof.noble_sqlite_leaf_wal_checksum_cert"
            ];
          }
        ];
      };

      lean-tk-sqlite-behavioral-refine-proof = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-sqlite-behavioral-refine-proof";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleSqliteBehavioralRefineProof";
        receiptName = "lean-tk-sqlite-behavioral-refine-proof.log";
        passBanner = "TRIPLE_KERNEL_SQLITE_BEHAVIORAL_REFINE_PROOF_PASS";
        modules = [
          {
            name = "NobleSqliteBehavioralRefineProof";
            minDecls = 1350;
            theorems = [
              "NobleSqliteBehavioralRefineProof.sqlBtreeBsearchX86_refines_spec"
              "NobleSqliteBehavioralRefineProof.sqlWalChecksumX86_refines_spec"
              "NobleSqliteBehavioralRefineProof.sqlVarintBatchSpec_congr"
              "NobleSqliteBehavioralRefineProof.sqlVarintBatchX86_refines_spec"
              "NobleSqliteBehavioralRefineProof.sqlVarintBatchX86_truncated_stops_cleanly_no_oob"
              "NobleSqliteBehavioralRefineProof.neg_btree_mutated_byte_violates_spec"
              "NobleSqliteBehavioralRefineProof.neg_wal_mutated_byte_violates_spec"
              "NobleSqliteBehavioralRefineProof.neg_varint_mutated_byte_violates_spec"
              "NobleSqliteBehavioralRefineProof.sqlWalChecksumX86_preserves_arbitrary_stackMem0"
            ];
          }
        ];
      };

      lean-tk-dogfood-self-scan-proof = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-dogfood-self-scan-proof";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleDogfoodSelfScanProof";
        receiptName = "lean-tk-dogfood-self-scan-proof.log";
        passBanner = "TRIPLE_KERNEL_DOGFOOD_SELF_SCAN_PROOF_PASS";
        modules = [
          {
            name = "NobleDogfoodSelfScanProof";
            minDecls = 570;
            theorems = [
              "NobleDogfoodSelfScanProof.hygieneScan_oob_fail_closed"
              "NobleDogfoodSelfScanProof.hygieneScan_bad_mode_fail_closed"
              "NobleDogfoodSelfScanProof.scan_detects_forbidden_token"
              "NobleDogfoodSelfScanProof.scan_clean_returns_zero"
              "NobleDogfoodSelfScanProof.alphaHashPrepChecked_oob_fail_closed"
              "NobleDogfoodSelfScanProof.alphaHashPrep_length_le"
              "NobleDogfoodSelfScanProof.alphaHashPrep_idempotent"
              "NobleDogfoodSelfScanProof.nobleHygieneScanBytes_length"
              "NobleDogfoodSelfScanProof.hygieneScan_all_branch_targets_are_exact_boundaries"
              "NobleDogfoodSelfScanProof.nobleHygieneScan_bytes_verified"
              "NobleDogfoodSelfScanProof.neg_dogfood_tampered_privileged_opcodes_rejected"
              "NobleDogfoodSelfScanProof.neg_dogfood_mid_insn_branch_target_rejected"
              "NobleDogfoodSelfScanProof.noble_dogfood_hygiene_scan_cert"
            ];
          }
        ];
      };

      # Fleet Security TCB models (audit L1): these theorems are about the Lean `eval…` models
      # of the `kernels/fleet/*.nssa` kernels, not about the `.nssa` programs or either ISA's
      # bytes. The model/kernel correspondence is differential-test evidence only.
      lean-tk-fleet-security-tcb = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-fleet-security-tcb";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of the Fleet Security TCB model proofs";
        receiptName = "lean-tk-fleet-security-tcb.log";
        passBanner = "TRIPLE_KERNEL_FLEET_SECURITY_TCB_PASS";
        modules = [
          {
            name = "FleetAntiLockoutProof";
            minDecls = 80;
            theorems = [
              "FleetAntiLockoutProof.rescue_guard_admitted_preserves_allowlist"
              "FleetAntiLockoutProof.rescue_guard_admitted_preserves_two_channels"
              "FleetAntiLockoutProof.rescue_guard_admitted_forbids_gc_blessed"
              "FleetAntiLockoutProof.rescue_guard_deploy_requires_watchdog"
              "FleetAntiLockoutProof.rescue_guard_preserves_iphone_se_quorum"
              "FleetAntiLockoutProof.rescue_guard_admitted_framing"
              "FleetAntiLockoutProof.rescue_guard_non_vacuous"
            ];
          }
          {
            name = "FleetMantleSealProof";
            minDecls = 170;
            theorems = [
              "FleetMantleSealProof.ctDigestDiff_eq_zero_iff"
              "FleetMantleSealProof.mantle_seal_zero_nix_enforced"
              "FleetMantleSealProof.mantle_seal_double_build_distinct_and_equal"
              "FleetMantleSealProof.mantle_seal_symlink_confined_to_store_or_dev_null"
              "FleetMantleSealProof.mantle_seal_rejects_dev_null2"
              "FleetMantleSealProof.mantle_seal_eval_rejects_dev_null2"
              "FleetMantleSealProof.mantle_seal_rejects_store_root_aliases"
              "FleetMantleSealProof.mantle_seal_eval_rejects_store_root"
              "FleetMantleSealProof.mantle_seal_symlink_confined"
              "FleetMantleSealProof.mantle_seal_symlink_no_control_bytes"
              "FleetMantleSealProof.mantle_seal_eval_rejects_del"
              "FleetMantleSealProof.mantle_seal_non_vacuous"
              "FleetMantleSealProof.mantle_seal_store_entry_non_vacuous"
            ];
          }
          {
            name = "FleetOnixMeshFsmProof";
            minDecls = 12;
            theorems = [
              "FleetOnixMeshFsmProof.drop_transition_exact_legal_set"
              "FleetOnixMeshFsmProof.drop_transition_terminal_states_absorbing"
              "FleetOnixMeshFsmProof.drop_transition_out_of_range_fail_closed"
              "FleetOnixMeshFsmProof.drop_transition_strictly_increasing"
              "FleetOnixMeshFsmProof.drop_transition_range_binary"
            ];
          }
          {
            name = "FleetRisingTideProof";
            minDecls = 50;
            theorems = [
              "FleetRisingTideProof.promotion_gate_admitted_sound"
              "FleetRisingTideProof.promotion_gate_empty_non_claims_always_denied"
              "FleetRisingTideProof.promotion_gate_substitution_always_denied"
              "FleetRisingTideProof.promotion_gate_override_admits_iff_clean"
              "FleetRisingTideProof.promotion_gate_stale_denied_without_override"
              "FleetRisingTideProof.promotion_gate_empty_required_fail_closed"
              "FleetRisingTideProof.promotion_gate_missing_provenance_denied"
              "FleetRisingTideProof.promotion_gate_return_code_exhaustive"
              "FleetRisingTideProof.promotion_gate_non_vacuous_normal"
              "FleetRisingTideProof.promotion_gate_non_vacuous_override"
            ];
          }
          {
            name = "FleetQuorumAuthProof";
            minDecls = 125;
            theorems = [
              "FleetQuorumAuthProof.quorum_admitted_no_ttl_escalation"
              "FleetQuorumAuthProof.quorum_admitted_not_expired_and_fresh_nonce"
              "FleetQuorumAuthProof.quorum_tier0_requires_iphone_se"
              "FleetQuorumAuthProof.quorum_tier2_requires_two_distinct_shards"
              "FleetQuorumAuthProof.quorum_duplicate_iphone_shard_rejected"
              "FleetQuorumAuthProof.quorum_duplicate_iphone_shard_never_admitted"
              "FleetQuorumAuthProof.quorum_tier1_requires_iphone_or_yubikey"
              "FleetQuorumAuthProof.quorum_non_vacuous"
            ];
          }
          {
            name = "FleetStoreWorldRefineProof";
            minDecls = 370;
            theorems = [
              "FleetStoreWorldRefineProof.onix_mesh_drop_nssa_refines_model"
              "FleetStoreWorldRefineProof.onix_mesh_drop_nssa_strictly_increasing"
              "FleetStoreWorldRefineProof.onix_mesh_drop_nssa_terminal_absorbing"
              "FleetStoreWorldRefineProof.rising_tide_gate_nssa_refines_model"
              "FleetStoreWorldRefineProof.rising_tide_gate_nssa_substitution_always_denied"
              "FleetStoreWorldRefineProof.rising_tide_gate_nssa_empty_non_claims_always_denied"
              "FleetStoreWorldRefineProof.quorum_auth_composed_with_verified_sig_producer"
              "FleetStoreWorldRefineProof.mantle_seal_composed_with_crypto_producers"
              "FleetStoreWorldRefineProof.onixos_rescue_guard_nssa_refines_model"
              "FleetStoreWorldRefineProof.onixos_rescue_guard_nssa_admitted_preserves_allowlist"
              "FleetStoreWorldRefineProof.onixos_rescue_guard_nssa_admitted_preserves_two_channels"
              "FleetStoreWorldRefineProof.onixos_rescue_guard_nssa_admitted_forbids_gc_blessed"
              "FleetStoreWorldRefineProof.onixos_rescue_guard_nssa_non_gc_requires_watchdog"
              "FleetStoreWorldRefineProof.onixos_rescue_guard_nssa_preserves_iphone_se_quorum"
              "FleetStoreWorldRefineProof.onixos_rescue_guard_nssa_admitted_framing"
              "FleetStoreWorldRefineProof.onixos_rescue_guard_nssa_req_untouched_when_disjoint"
              "FleetStoreWorldRefineProof.aspen_quorum_auth_nssa_refines_model"
              "FleetStoreWorldRefineProof.aspen_quorum_auth_nssa_no_ttl_escalation"
              "FleetStoreWorldRefineProof.aspen_quorum_auth_nssa_tier2_requires_two_distinct_shards"
              "FleetStoreWorldRefineProof.aspen_quorum_auth_nssa_composed_with_verified_sig_producer"
              "FleetStoreWorldRefineProof.aspen_quorum_auth_nssa_req_untouched_when_disjoint"
              "FleetStoreWorldRefineProof.mantle_seal_verify_nssa_refines_model"
              "FleetStoreWorldRefineProof.mantle_seal_verify_nssa_default_flags_enforces_both"
              "FleetStoreWorldRefineProof.mantle_seal_verify_nssa_symlink_confined"
              "FleetStoreWorldRefineProof.mantle_seal_verify_nssa_composed_with_crypto_producers"
              "FleetStoreWorldRefineProof.mantle_seal_verify_nssa_req_untouched_when_disjoint"
            ];
          }
        ];
      };

      lean-tk-hott-transport-twolevel = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-hott-transport-twolevel";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleBaseDefs, NobleUnivalentTransportSem, NobleOptPathGroupoidSem, and NobleTwoLevelSpecSem";
        receiptName = "lean-tk-hott-transport-twolevel.log";
        passBanner = "TRIPLE_KERNEL_HOTT_TRANSPORT_TWOLEVEL_PASS";
        modules = [
          {
            name = "NobleUnivalentTransportSem";
            minDecls = 230;
            theorems = [
              "NobleUnivalentTransportSem.repEquiv_toFun_injective"
              "NobleUnivalentTransportSem.transportSpec_sound"
              "NobleUnivalentTransportSem.transportOp_commutes"
              "NobleUnivalentTransportSem.transport_refinement_sound"
              "NobleUnivalentTransportSem.transport_memFrame_preserved"
              "NobleUnivalentTransportSem.transport_memFrame_preserved_localMem"
              "NobleUnivalentTransportSem.aosSoa_involution"
              "NobleUnivalentTransportSem.aosSoa_dot2_transport_exact"
              "NobleUnivalentTransportSem.packedU64_xor_transport_exact"
              "NobleUnivalentTransportSem.xorMask_involution"
              "NobleUnivalentTransportSem.xorMask_xor_transport_exact"
              "NobleUnivalentTransportSem.u16ByteLeEquiv_readU16_exact"
              "NobleUnivalentTransportSem.wordByteLeEquiv_readU64_exact"
              "NobleUnivalentTransportSem.neg_lossy_trunc64_to_32_no_equiv"
            ];
          }
          {
            name = "NobleOptPathGroupoidSem";
            minDecls = 150;
            theorems = [
              "NobleOptPathGroupoidSem.pathCost_paretoLeB_iff"
              "NobleOptPathGroupoidSem.paretoLe_trans"
              "NobleOptPathGroupoidSem.paretoStrictlyBetter_irrefl"
              "NobleOptPathGroupoidSem.specRefinesProp_proof_irrel"
              "NobleOptPathGroupoidSem.OptPath.sem_preserved"
              "NobleOptPathGroupoidSem.optPath_trans_refl_sem"
              "NobleOptPathGroupoidSem.optPath_refl_trans_sem"
              "NobleOptPathGroupoidSem.optPath_trans_assoc_sem"
              "NobleOptPathGroupoidSem.optPath_trans_symm_sem"
              "NobleOptPathGroupoidSem.optPath_symm_trans_sem"
              "NobleOptPathGroupoidSem.selectParetoBest_sound"
              "NobleOptPathGroupoidSem.selectParetoBest_cost_le"
              "NobleOptPathGroupoidSem.selectParetoBestList_sound"
              "NobleOptPathGroupoidSem.optPath_of_repEquiv_cost"
              "NobleOptPathGroupoidSem.distinct_homotopic_paths_different_cost"
            ];
          }
          {
            name = "NobleTwoLevelSpecSem";
            minDecls = 65;
            theorems = [
              "NobleTwoLevelSpecSem.strictByteEq_iff_eq"
              "NobleTwoLevelSpecSem.specObsEq_refl"
              "NobleTwoLevelSpecSem.specObsEq_symm"
              "NobleTwoLevelSpecSem.specObsEq_trans"
              "NobleTwoLevelSpecSem.strict_embeds_into_obs"
              "NobleTwoLevelSpecSem.witness_x86_wasm_specObsEq"
              "NobleTwoLevelSpecSem.witness_x86_wasm_not_strictByteEq"
              "NobleTwoLevelSpecSem.obs_does_not_collapse_strict"
              "NobleTwoLevelSpecSem.optPath_preserves_specObsEq"
              "NobleTwoLevelSpecSem.twoLevel_nonleakage_under_optPath_and_repEquiv"
              "NobleTwoLevelSpecSem.neg_level0_byteLen_predicate_leaks"
              "NobleTwoLevelSpecSem.neg_level0_tier_predicate_leaks"
              "NobleTwoLevelSpecSem.neg_level0_stack_predicate_leaks"
            ];
          }
        ];
      };

      lean-tk-kernel-check-rules-sound = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-kernel-check-rules-sound";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleKernelCheckRulesSound (soundness & negative refutations of all 6 core CIC kernel checking rules)";
        receiptName = "lean-tk-kernel-check-rules-sound.log";
        passBanner = "TRIPLE_KERNEL_KERNEL_CHECK_RULES_SOUND_PASS";
        modules = [
          {
            name = "NobleKernelCheckRulesSound";
            minDecls = 300;
            theorems = [
              "NobleKernelCheckRulesSound.checkRecKFlag_iff"
              "NobleKernelCheckRulesSound.neg_k_true_on_zero_ctor_prop_rejected"
              "NobleKernelCheckRulesSound.neg_k_false_on_single_ctor_zero_field_prop_rejected"
              "NobleKernelCheckRulesSound.neg_k_true_on_mutual_or_type_rejected"
              "NobleKernelCheckRulesSound.neg_k_true_on_two_ctor_prop_rejected"
              "NobleKernelCheckRulesSound.neg_k_true_on_nonempty_fields_prop_rejected"
              "NobleKernelCheckRulesSound.pos_k_true_on_eq_accepted"
              "NobleKernelCheckRulesSound.pos_k_false_on_nat_accepted"
              "NobleKernelCheckRulesSound.pos_k_false_on_false_accepted"
              "NobleKernelCheckRulesSound.k_reduction_sound_under_proof_irrel"
              "NobleKernelCheckRulesSound.k_reduction_dependent_sound_under_proof_irrel"
              "NobleKernelCheckRulesSound.checkIndIsRec_iff"
              "NobleKernelCheckRulesSound.neg_forged_isRec_on_nonrecursive_rejected"
              "NobleKernelCheckRulesSound.neg_sibling_isRec_mismatch_rejected"
              "NobleKernelCheckRulesSound.checkIndIsRec_forbids_unwitnessed_rec"
              "NobleKernelCheckRulesSound.pos_ind_isRec_nonrecursive_accepted"
              "NobleKernelCheckRulesSound.pos_ind_isRec_recursive_field_accepted"
              "NobleKernelCheckRulesSound.pos_ind_isRec_nested_accepted"
              "NobleKernelCheckRulesSound.checkPropLargeElim_iff"
              "NobleKernelCheckRulesSound.large_elim_of_two_ctor_prop_inconsistent"
              "NobleKernelCheckRulesSound.large_elim_of_data_field_prop_inconsistent"
              "NobleKernelCheckRulesSound.neg_prop_bool_large_elim_rejected"
              "NobleKernelCheckRulesSound.neg_prop_data_field_large_elim_rejected"
              "NobleKernelCheckRulesSound.neg_mutual_prop_large_elim_rejected"
              "NobleKernelCheckRulesSound.pos_false_large_elim_accepted"
              "NobleKernelCheckRulesSound.pos_eq_large_elim_accepted"
              "NobleKernelCheckRulesSound.prop_zero_ctor_large_elim_sound"
              "NobleKernelCheckRulesSound.checkSortTyping_iff"
              "NobleKernelCheckRulesSound.sort_self_typing_impossible"
              "NobleKernelCheckRulesSound.checkSortTyping_strict_lt"
              "NobleKernelCheckRulesSound.sort_downgrade_impossible"
              "NobleKernelCheckRulesSound.sort_chain_strict_lt"
              "NobleKernelCheckRulesSound.sort_typing_chain_acyclic"
              "NobleKernelCheckRulesSound.pi_imax_zero_iff"
              "NobleKernelCheckRulesSound.pi_sort_into_type_never_prop"
              "NobleKernelCheckRulesSound.pi_imax_predicative_bounds"
              "NobleKernelCheckRulesSound.checkPiSort_iff"
              "NobleKernelCheckRulesSound.neg_pi_into_type_forged_prop_rejected"
              "NobleKernelCheckRulesSound.pos_pi_into_prop_impredicative_accepted"
              "NobleKernelCheckRulesSound.sym_sort_self_typing_impossible"
              "NobleKernelCheckRulesSound.sym_imax_zero_iff"
              "NobleKernelCheckRulesSound.neg_param_level_not_universally_prop"
              "NobleKernelCheckRulesSound.checkPinnedAxiom_iff"
              "NobleKernelCheckRulesSound.pinnedAxiom_sound_no_false_backdoor"
              "NobleKernelCheckRulesSound.neg_forged_propext_false_rejected"
              "NobleKernelCheckRulesSound.neg_forged_propext_false_witness_rejected"
              "NobleKernelCheckRulesSound.neg_sorryAx_rejected"
              "NobleKernelCheckRulesSound.neg_native_decide_axiom_rejected"
              "NobleKernelCheckRulesSound.pinnedAxiom_closed_world_only_three_names"
              "NobleKernelCheckRulesSound.pos_propext_pinned_accepted"
              "NobleKernelCheckRulesSound.pos_classical_choice_pinned_accepted"
              "NobleKernelCheckRulesSound.pos_quot_sound_pinned_accepted"
              "NobleKernelCheckRulesSound.checkStrictlyPositiveField_arrow_neg_rejected"
              "NobleKernelCheckRulesSound.non_strictly_positive_bad_derives_false"
              "NobleKernelCheckRulesSound.neg_negative_occurrence_bad_ind_rejected"
              "NobleKernelCheckRulesSound.neg_double_negative_occurrence_rejected"
              "NobleKernelCheckRulesSound.neg_mutual_negative_occurrence_rejected"
              "NobleKernelCheckRulesSound.neg_unpinned_nested_occurrence_rejected"
              "NobleKernelCheckRulesSound.positive_nat_and_list_accepted"
              "NobleKernelCheckRulesSound.pos_higher_order_wtype_accepted"
              "NobleKernelCheckRulesSound.all_six_kernel_check_rules_sound"
            ];
          }
        ];
      };

      lean-tk-store-dag-composition = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-store-dag-composition";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleStoreDagCompositionProof";
        receiptName = "lean-tk-store-dag-composition.log";
        passBanner = "TRIPLE_KERNEL_STORE_DAG_COMPOSITION_PASS";
        modules = [
          {
            name = "NobleStoreDagCompositionProof";
            minDecls = 90;
            theorems = [
              "NobleStoreDagCompositionProof.store_first_bypass_refuted"
              "NobleStoreDagCompositionProof.store_first_tamper_refuted"
              "NobleStoreDagCompositionProof.store_first_unlinked_refuted"
              "NobleStoreDagCompositionProof.store_first_revoked_refuted"
              "NobleStoreDagCompositionProof.store_first_admitted_iff"
              "NobleStoreDagCompositionProof.build_composed_parent_from_leaf"
              "NobleStoreDagCompositionProof.composed_parent_zero_reproof_hotswap"
              "NobleStoreDagCompositionProof.blake3_v1_satisfies_leaf_contract"
              "NobleStoreDagCompositionProof.blake3_fast_evex_satisfies_leaf_contract"
              "NobleStoreDagCompositionProof.blake3_v1_to_fast_evex_zero_reproof_hotswap"
              "NobleStoreDagCompositionProof.store_dag_stack_and_ct_transitivity"
              "NobleStoreDagCompositionProof.store_dag_subtype_variance_transitive"
              "NobleStoreDagCompositionProof.neg_stack_widening_breaks_abi_cap"
              "NobleStoreDagCompositionProof.neg_ct_downgrade_breaks_non_widening"
              "NobleStoreDagCompositionProof.neg_empty_bytes_not_blake3_leaf"
              "NobleStoreDagCompositionProof.blake3TrampolineParentBytes_len"
              "NobleStoreDagCompositionProof.trampoline_parent_blake3_v1_to_fast_evex_exact"
              "NobleStoreDagCompositionProof.npkg_v3_magic_unique"
              "NobleStoreDagCompositionProof.retired_nsto_magic_refuted"
              "NobleStoreDagCompositionProof.unpkg_magic_refuted"
              "NobleStoreDagCompositionProof.legacy_npkg_v2_magic_refuted"
              "NobleStoreDagCompositionProof.store_native_cas_zero_repack_bytes_eq"
              "NobleStoreDagCompositionProof.neg_secondary_nsto_container_refuted"
              "NobleStoreDagCompositionProof.neg_repacked_code_bytes_refuted"
              "NobleStoreDagCompositionProof.neg_unreplayed_cas_node_refuted"
              "NobleStoreDagCompositionProof.store_native_npkg_v3_cas_dag_hotswap_exact"
              "NobleStoreDagCompositionProof.pareto_dominates_irrefl"
              "NobleStoreDagCompositionProof.pareto_dominates_trans"
              "NobleStoreDagCompositionProof.pareto_dominates_asymm"
              "NobleStoreDagCompositionProof.pareto_dominating_preserves_budget_and_improves"
              "NobleStoreDagCompositionProof.neg_pareto_ct_downgrade_not_dominating"
              "NobleStoreDagCompositionProof.dep_cut_unaffected_preserves_world_projection"
              "NobleStoreDagCompositionProof.dep_cut_early_cutoff_reuses_result"
              "NobleStoreDagCompositionProof.neg_overlapping_dep_cut_refuted"
              "NobleStoreDagCompositionProof.dep_cut_unaffected_iff_land_eq_zero"
              "NobleStoreDagCompositionProof.dep_cut_unaffected_u64_iff"
              "NobleStoreDagCompositionProof.hamt_nibble_lt_16"
              "NobleStoreDagCompositionProof.merkle_equal_root_zero_transfer"
              "NobleStoreDagCompositionProof.merkle_diff_bounded_by_subtree"
            ];
          }
        ];
      };

      lean-tk-ouroboros-dag-functor = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-ouroboros-dag-functor";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleOuroborosDagFunctor";
        receiptName = "lean-tk-ouroboros-dag-functor.log";
        passBanner = "TRIPLE_KERNEL_OUROBOROS_DAG_FUNCTOR_PASS";
        modules = [
          {
            name = "NobleOuroborosDagFunctor";
            minDecls = 850;
            theorems = [
              "NobleOuroborosDagFunctor.dagSpecIds_append"
              "NobleOuroborosDagFunctor.dagTotalStack_append"
              "NobleOuroborosDagFunctor.dagTotalSteps_append"
              "NobleOuroborosDagFunctor.dagMinCt_append"
              "NobleOuroborosDagFunctor.dagMinCt_ge_of_forall"
              "NobleOuroborosDagFunctor.forall_ct_ge_of_dagMinCt"
              "NobleOuroborosDagFunctor.dag_compose_sound"
              "NobleOuroborosDagFunctor.dag_compose_append_sound"
              "NobleOuroborosDagFunctor.dag_node_list_sound_append"
              "NobleOuroborosDagFunctor.subgraph_refines_refl"
              "NobleOuroborosDagFunctor.subgraph_refines_trans"
              "NobleOuroborosDagFunctor.dag_subgraph_hotswap_preserves_root"
              "NobleOuroborosDagFunctor.dag_subgraph_hotswap_strict_speedup"
              "NobleOuroborosDagFunctor.ouroboros_inductive_soundness"
              "NobleOuroborosDagFunctor.ouroboros_fixed_point_sound"
              "NobleOuroborosDagFunctor.ouroboros_6node_verifier_dag_blake3_hotswap_exact"
              "NobleOuroborosDagFunctor.neg_circular_ouroboros_without_genesis_refuted"
              "NobleOuroborosDagFunctor.neg_ouroboros_code_binding_bypass_refuted"
              "NobleOuroborosDagFunctor.neg_store_dag_node_code_binding_bypass_refuted"
              "NobleOuroborosDagFunctor.neg_ouroboros_stack_widening_refuted"
              "NobleOuroborosDagFunctor.neg_ouroboros_ct_downgrade_refuted"
              "NobleOuroborosDagFunctor.neg_ouroboros_four_way_divergence_refuted"
              "NobleOuroborosDagFunctor.ouroboros_14node_store_dag_blake3_hotswap_exact"
              "NobleOuroborosDagFunctor.multi_gen_chain_refines"
              "NobleOuroborosDagFunctor.multi_gen_chain_take"
              "NobleOuroborosDagFunctor.ouroboros_multi_gen_chain_sound"
              "NobleOuroborosDagFunctor.ouroboros_multi_isa_fat_dag_sound"
              "NobleOuroborosDagFunctor.ouroboros_blake3_multi_isa_fat_node_admitted"
              "NobleOuroborosDagFunctor.neg_ouroboros_cross_isa_confusion_refuted"
              "NobleOuroborosDagFunctor.neg_ouroboros_multigen_step_regression_refuted"
              "NobleOuroborosDagFunctor.ouroboros_18node_store_dag_blake3_hotswap_exact"
              "NobleOuroborosDagFunctor.ouroboros_single_funnel_zero_c_exec_equiv"
              "NobleOuroborosDagFunctor.ouroboros_gen4_multi_isa_chain_sound"
              "NobleOuroborosDagFunctor.ouroboros_self_verified_manifest_fixed_point"
              "NobleOuroborosDagFunctor.neg_ouroboros_bypass_c_prot_exec_refuted"
              "NobleOuroborosDagFunctor.neg_ouroboros_18node_missing_node_refuted"
              "NobleOuroborosDagFunctor.ouroboros_22node_store_dag_blake3_hotswap_exact"
              "NobleOuroborosDagFunctor.ouroboros_zero_script_typed_bundle_sound"
              "NobleOuroborosDagFunctor.ouroboros_gen5_multi_isa_chain_sound"
              "NobleOuroborosDagFunctor.ouroboros_22node_manifest_fixed_point"
              "NobleOuroborosDagFunctor.neg_ouroboros_shell_shim_bypass_refuted"
              "NobleOuroborosDagFunctor.neg_ouroboros_22node_missing_node_refuted"
              "NobleOuroborosDagFunctor.ouroboros_26node_store_dag_blake3_hotswap_exact"
              "NobleOuroborosDagFunctor.ouroboros_verus_nld1_shiftleft_equiv"
              "NobleOuroborosDagFunctor.ouroboros_gen6_multi_isa_chain_sound"
              "NobleOuroborosDagFunctor.ouroboros_26node_manifest_fixed_point"
              "NobleOuroborosDagFunctor.neg_ouroboros_nld1_bad_magic_refuted"
              "NobleOuroborosDagFunctor.neg_ouroboros_26node_missing_node_refuted"
              "NobleOuroborosDagFunctor.ouroboros_30node_store_dag_blake3_hotswap_exact"
              "NobleOuroborosDagFunctor.ouroboros_verus_ndjson_shiftleft_equiv"
              "NobleOuroborosDagFunctor.ouroboros_gen7_multi_isa_chain_sound"
              "NobleOuroborosDagFunctor.ouroboros_30node_manifest_fixed_point"
              "NobleOuroborosDagFunctor.neg_ouroboros_ndjson_dup_key_or_ctrl_refuted"
              "NobleOuroborosDagFunctor.neg_ouroboros_30node_missing_node_refuted"
              "NobleOuroborosDagFunctor.ouroboros_34node_store_dag_blake3_hotswap_exact"
              "NobleOuroborosDagFunctor.ouroboros_verus_seal_precond_shiftleft_equiv"
              "NobleOuroborosDagFunctor.ouroboros_gen8_multi_isa_chain_sound"
              "NobleOuroborosDagFunctor.ouroboros_34node_manifest_fixed_point"
              "NobleOuroborosDagFunctor.neg_ouroboros_seal_wrong_isa_or_oob_sym_refuted"
              "NobleOuroborosDagFunctor.neg_ouroboros_34node_missing_node_refuted"
              "NobleOuroborosDagFunctor.ouroboros_40node_store_dag_blake3_hotswap_exact"
              "NobleOuroborosDagFunctor.ouroboros_verus_ssa_definit_shiftleft_equiv"
              "NobleOuroborosDagFunctor.ouroboros_gen9_multi_isa_chain_sound"
              "NobleOuroborosDagFunctor.ouroboros_40node_manifest_fixed_point"
              "NobleOuroborosDagFunctor.neg_ouroboros_ssa_uninit_or_interleaved_abi_refuted"
              "NobleOuroborosDagFunctor.neg_ouroboros_40node_missing_node_refuted"
              "NobleOuroborosDagFunctor.ouroboros_46node_store_dag_blake3_hotswap_exact"
              "NobleOuroborosDagFunctor.ouroboros_verus_manifest_v2_shiftleft_equiv"
              "NobleOuroborosDagFunctor.ouroboros_gen10_multi_isa_chain_sound"
              "NobleOuroborosDagFunctor.ouroboros_46node_manifest_fixed_point"
              "NobleOuroborosDagFunctor.neg_ouroboros_manifest_bad_ver_or_dup_id_refuted"
              "NobleOuroborosDagFunctor.neg_ouroboros_46node_missing_node_refuted"
              "NobleOuroborosDagFunctor.ouroboros_52node_store_dag_blake3_hotswap_exact"
              "NobleOuroborosDagFunctor.ouroboros_verus_receipt_quorum_shiftleft_equiv"
              "NobleOuroborosDagFunctor.ouroboros_gen11_multi_isa_chain_sound"
              "NobleOuroborosDagFunctor.ouroboros_52node_manifest_fixed_point"
              "NobleOuroborosDagFunctor.neg_ouroboros_receipt_bad_stack_or_quorum_refuted"
              "NobleOuroborosDagFunctor.neg_ouroboros_52node_missing_node_refuted"
              "NobleOuroborosDagFunctor.ouroboros_58node_store_dag_blake3_hotswap_exact"
              "NobleOuroborosDagFunctor.ouroboros_verus_base_stage_shiftleft_equiv"
              "NobleOuroborosDagFunctor.ouroboros_gen12_multi_isa_chain_sound"
              "NobleOuroborosDagFunctor.ouroboros_58node_manifest_fixed_point"
              "NobleOuroborosDagFunctor.neg_ouroboros_base_stage_writable_or_raw_path_refuted"
              "NobleOuroborosDagFunctor.neg_ouroboros_58node_missing_node_refuted"
              "NobleOuroborosDagFunctor.ouroboros_64node_store_dag_blake3_hotswap_exact"
              "NobleOuroborosDagFunctor.ouroboros_verus_sandbox_policy_shiftleft_equiv"
              "NobleOuroborosDagFunctor.ouroboros_gen13_multi_isa_chain_sound"
              "NobleOuroborosDagFunctor.ouroboros_64node_manifest_fixed_point"
              "NobleOuroborosDagFunctor.neg_ouroboros_sandbox_isolation_or_mount_overlap_refuted"
              "NobleOuroborosDagFunctor.neg_ouroboros_64node_missing_node_refuted"
              "NobleOuroborosDagFunctor.ouroboros_parametric_any_dag_hotswap_preserves_root"
              "NobleOuroborosDagFunctor.ouroboros_parametric_kgen_chain_monotone_sound"
              "NobleOuroborosDagFunctor.ouroboros_parametric_manifest_coverage_complete"
              "NobleOuroborosDagFunctor.neg_ouroboros_parametric_generation_rollback_refuted"
              "NobleOuroborosDagFunctor.ouroboros_world_dependency_cut_invariant"
              "NobleOuroborosDagFunctor.neg_ouroboros_world_required_dep_removed_refuted"
              "NobleOuroborosDagFunctor.ouroboros_reflective_store_extraction_preserves_root"
              "NobleOuroborosDagFunctor.neg_ouroboros_reflective_extraction_spec_drift_refuted"
              "NobleOuroborosDagFunctor.stage0_admitted_stage1_tcb_cutover_sound_and_subtractive"
              "NobleOuroborosDagFunctor.stage1_tcb_cutover_seq_monotone_contraction"
              "NobleOuroborosDagFunctor.neg_unadmitted_stage1_cutover_or_rust_fallback_rejected"
              "NobleOuroborosDagFunctor.stage0_genesis_closed_tcb_bound_independent_of_store_dag_size"
            ];
          }
        ];
      };

      lean-tk-standards-npkg-v3-contracts = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-standards-npkg-v3-contracts";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of all 10 remaining Foundry standard ISA-refinement .npkg v3 contracts (11/11 total with NobleBlake3NpkgV3Contract)";
        receiptName = "lean-tk-standards-npkg-v3-contracts.log";
        passBanner = "TRIPLE_KERNEL_STANDARDS_NPKG_V3_CONTRACTS_PASS";
        modules = [
          {
            name = "NobleParserGatesNpkgV3Contract";
            minDecls = 8;
            theorems = [
              "NobleParserGatesNpkgV3Contract.rfc9112_http1_gate_refines_std"
              "NobleParserGatesNpkgV3Contract.rfc1035_dns_gate_refines_std"
              "NobleParserGatesNpkgV3Contract.rfc8949_cbor_gate_refines_std"
              "NobleParserGatesNpkgV3Contract.x690_asn1_der_gate_refines_std"
            ];
          }
          {
            name = "NobleUtf8NpkgV3Contract";
            minDecls = 5;
            theorems = [
              "NobleUtf8NpkgV3Contract.utf8_fast_avx2_refines_std"
            ];
          }
          {
            name = "NobleLmsNpkgV3Contract";
            minDecls = 2;
            theorems = [
              "NobleLmsNpkgV3Contract.sp800_208_lms_ct_root_refines_std"
            ];
          }
          {
            name = "NobleRfc8439NpkgV3Contract";
            minDecls = 10;
            theorems = [
              "NobleRfc8439NpkgV3Contract.rfc8439_scalar_chacha20_refines_std"
              "NobleRfc8439NpkgV3Contract.rfc8439_simd_refines_std"
              "NobleRfc8439NpkgV3Contract.rfc8439_simd_chacha20_refines_std"
              "NobleRfc8439NpkgV3Contract.rfc8439_poly1305_refines_std"
              "NobleRfc8439NpkgV3Contract.rfc8439_ct_verify_refines_std"
            ];
          }
          {
            name = "NobleFips202NpkgV3Contract";
            minDecls = 9;
            theorems = [
              "NobleFips202NpkgV3Contract.fips202_keccak_scalar_refines_std"
              "NobleFips202NpkgV3Contract.fips202_fast_refines_std"
              "NobleFips202NpkgV3Contract.fips202_keccak_fast_refines_std"
              "NobleFips202NpkgV3Contract.fips202_absorb_pad_refines_std"
              "NobleFips202NpkgV3Contract.fips202_sw_absorb_refines_std"
            ];
          }
          {
            name = "NobleFips203NpkgV3Contract";
            minDecls = 10;
            theorems = [
              "NobleFips203NpkgV3Contract.fips203_mlkem1024_ntt_scalar_refines_std"
              "NobleFips203NpkgV3Contract.fips203_mlkem1024_ntt_fast_refines_std"
              "NobleFips203NpkgV3Contract.fips203_ntt_avx2_refines_std"
            ];
          }
          {
            name = "NobleFips204NpkgV3Contract";
            minDecls = 10;
            theorems = [
              "NobleFips204NpkgV3Contract.fips204_mldsa87_ntt_scalar_refines_std"
              "NobleFips204NpkgV3Contract.fips204_mldsa87_ntt_fast_refines_std"
              "NobleFips204NpkgV3Contract.fips204_mldsa87_ntt_avx2_refines_std"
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

      lean-tk-track3-machine-byte-closure = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-track3-machine-byte-closure";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification closing all 4 remaining machine-byte proof gaps (FleetX86_64ByteProof, NobleSqliteX86MemSemSimProof, NobleAdler32ScalarSwarByteProof, NobleFullParserSymbolicStepProof)";
        receiptName = "lean-tk-track3-machine-byte-closure.log";
        passBanner = "TRIPLE_KERNEL_TRACK3_MACHINE_BYTE_CLOSURE_PASS";
        modules = [
          {
            name = "FleetX86_64ByteProof";
            minDecls = 1900;
            theorems = [
              "FleetX86_64ByteProof.fleet_five_images_decode_and_cfg_verified"
              "FleetX86_64ByteProof.onix_mesh_drop_x86_refines_model"
              "FleetX86_64ByteProof.rising_tide_gate_x86_refines_model"
              "FleetX86_64ByteProof.onixos_rescue_guard_x86_refines_model"
              "FleetX86_64ByteProof.aspen_quorum_auth_x86_refines_model"
              "FleetX86_64ByteProof.mantle_seal_verify_x86_refines_model"
              "FleetX86_64ByteProof.mantle_seal_verify_x86_composed_with_crypto_producers"
              "FleetX86_64ByteProof.neg_tamper_fleet_mesh_byte_breaks_refinement"
            ];
          }
          {
            name = "NobleSqliteX86MemSemSimProof";
            minDecls = 580;
            theorems = [
              "NobleSqliteX86MemSemSimProof.sql_three_images_decode_and_cfg_sim_verified"
              "NobleSqliteX86MemSemSimProof.execSqlOp_simulates_execMemInstr"
              "NobleSqliteX86MemSemSimProof.execX86Sql_simulates_execX86MemAbi"
              "NobleSqliteX86MemSemSimProof.sqlBtreeBsearch_x86_simulates_execX86MemAbi"
              "NobleSqliteX86MemSemSimProof.sqlWalChecksum_x86_simulates_execX86MemAbi"
              "NobleSqliteX86MemSemSimProof.sqlVarintBatch_x86_simulates_execX86MemAbi"
              "NobleSqliteX86MemSemSimProof.neg_tampered_sql_byte_rejected"
            ];
          }
          {
            name = "NobleAdler32ScalarSwarByteProof";
            minDecls = 680;
            theorems = [
              "NobleAdler32ScalarSwarByteProof.adler32ScalarSwar_decode_and_cfg_verified"
              "NobleAdler32ScalarSwarByteProof.adler32ScalarSwar_universal_machine_byte_refinement"
              "NobleAdler32ScalarSwarByteProof.adler32ScalarSwar_rfc1950_machine_kats"
              "NobleAdler32ScalarSwarByteProof.neg_tamper_swar_mult_breaks_refinement"
            ];
          }
          {
            name = "NobleFullParserSymbolicStepProof";
            minDecls = 1150;
            theorems = [
              "NobleFullParserSymbolicStepProof.parser_reloc_tree_verified"
              "NobleFullParserSymbolicStepProof.exec_lifts_to_execReloc"
              "NobleFullParserSymbolicStepProof.http_symbolic_reloc_exec_universal"
              "NobleFullParserSymbolicStepProof.dns_symbolic_reloc_exec_universal"
              "NobleFullParserSymbolicStepProof.neg_aliased_out_in_corrupts_input_during_symbolic_step"
            ];
          }
        ];
      };

      lean-tk-native-refine-ext4 = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-native-refine-ext4";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleNativeRefineExt4 (non-leaf call_sw, BE, AVX2, closed-form step/stack bound synthesis)";
        receiptName = "lean-tk-native-refine-ext4.log";
        passBanner = "TRIPLE_KERNEL_NATIVE_REFINE_EXT4_PASS";
        modules = [
          {
            name = "NobleNativeRefineExt4";
            minDecls = 1650;
            theorems = [
              "NobleNativeExt4.validateComposedExt4_sound"
              "NobleNativeExt4.synthClosedFormBounds_sound"
              "NobleNativeExt4.witnessExt4Caller_e2e"
              "NobleNativeExt4.witnessExt4Simd_e2e"
              "NobleNativeExt4.synthDepth2_e2e_sound"
              "NobleNativeExt4.negA_under_reported_step_bound_rejected"
              "NobleNativeExt4.negB_uncertified_clobbering_callee_rejected"
              "NobleNativeExt4.negC_mismatched_bswap_endianness_rejected"
            ];
          }
        ];
      };

      lean-tk-native-refine-ext5 = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-native-refine-ext5";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleNativeRefineExt5 (imul imm32, rol, 32-bit ALU, AVX2 lane steps, Z3 hint-guided loop validation)";
        receiptName = "lean-tk-native-refine-ext5.log";
        passBanner = "TRIPLE_KERNEL_NATIVE_REFINE_EXT5_PASS";
        modules = [
          {
            name = "NobleNativeRefineExt5";
            minDecls = 1750;
            theorems = [
              "NobleNativeExt5.imulImm32_eq_mul_sext"
              "NobleNativeExt5.rol64_mod64"
              "NobleNativeExt5.alu32_gap_ops_upper_zero"
              "NobleNativeExt5.validateExt5Kernel_sound"
              "NobleNativeExt5.avx2LaneStep_lane64_eq"
              "NobleNativeExt5.avx2VecLoop_refines_scalar4Loop"
              "NobleNativeExt5.validateHintGuidedLoop_sound"
              "NobleNativeExt5.validateHintGuidedLoopWithKernel_sound"
              "NobleNativeExt5.behavioralNativeKernelCert_of_validate"
              "NobleNativeExt5.behavioralHintLoopCert_of_validate"
              "NobleNativeExt5.behavioralScalarKernelCert_of_validate"
              "NobleNativeExt5.witnessExt5SuperoptMix_e2e"
              "NobleNativeExt5.witnessExt5HintLoop_e2e"
              "NobleNativeExt5.witnessExt5Avx2VecStep_e2e"
              "NobleNativeExt5.negA_bad_hint_rejected"
              "NobleNativeExt5.negB_tampered_byte_rejected"
              "NobleNativeExt5.negC_bad_avx2_lane_step_rejected"
              "NobleNativeExt5.negD_scalar_trailing_bytes_after_ret_rejected"
            ];
          }
        ];
      };

      lean-tk-bytearray-reflect = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-bytearray-reflect";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleByteArrayReflectSem (O(1) BLAKE3 ByteArrayRef reflective code binding soundness and tamper rejection)";
        receiptName = "lean-tk-bytearray-reflect.log";
        passBanner = "TRIPLE_KERNEL_BYTEARRAY_REFLECT_PASS";
        modules = [
          {
            name = "NobleByteArrayReflectSem";
            minDecls = 250;
            theorems = [
              "NobleByteArrayReflect.bytearray_reflect_binding_sound"
              "NobleByteArrayReflect.bytearray_reflect_binding_complete"
              "NobleByteArrayReflect.bytearray_ref_equiv_list_u8"
              "NobleByteArrayReflect.bytearray_ref_o1_term_size"
              "NobleByteArrayReflect.bytearray_ref_beats_legacy_at_16k_64k_128k"
              "NobleByteArrayReflect.neg_bytearray_1bit_tamper_rejected"
              "NobleByteArrayReflect.neg_bytearray_len_mismatch_rejected"
              "NobleByteArrayReflect.neg_bytearray_truncation_rejected"
              "NobleByteArrayReflect.neg_bytearray_zero_digest_rejected"
            ];
          }
        ];
      };

      lean-tk-canonical-x86-sem = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-canonical-x86-sem";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleCanonicalX86Sem (unified canonical x86-64 ABI semantics with required stackMem0 and SQLite/RegionMachine bridges)";
        receiptName = "lean-tk-canonical-x86-sem.log";
        passBanner = "TRIPLE_KERNEL_CANONICAL_X86_SEM_PASS";
        modules = [
          {
            name = "NobleCanonicalX86Sem";
            minDecls = 320;
            theorems = [
              "NobleCanonicalX86Sem.execUnifiedLoopWithPeak_fst_eq_loop"
              "NobleCanonicalX86Sem.execUnifiedMemAbiWithPeak_fst_eq"
              "NobleCanonicalX86Sem.execUnifiedMemAbi_fuel_mono"
              "NobleCanonicalX86Sem.execUnifiedMemAbi_frame_preserved"
              "NobleCanonicalX86Sem.execUnifiedInstr_eq_execMemInstr_of_non_push_pop"
              "NobleCanonicalX86Sem.execUnifiedLoop_eq_execMemLoop_of_no_push_pop"
              "NobleCanonicalX86Sem.canonical_abi_agrees_with_execMemInstr"
              "NobleCanonicalX86Sem.canonical_abi_leaf_stack_invariant"
              "NobleCanonicalX86Sem.canonical_abi_rsp_and_retPc_of_exec"
              "NobleCanonicalX86Sem.canonical_abi_preserves_callee_saved_and_frame"
              "NobleCanonicalX86Sem.canonical_call_contract_readonly_preserved"
              "NobleCanonicalX86Sem.canonical_sql_evalCond_eq_x86MemSem"
              "NobleCanonicalX86Sem.canonical_sql_cmpFlags64_eq_x86MemSem"
              "NobleCanonicalX86Sem.canonical_sql_addFlags64_eq_x86MemSem"
              "NobleCanonicalX86Sem.canonical_sql_logicFlags64_eq_x86MemSem"
              "NobleCanonicalX86Sem.pos_canonical_abi_leaf_add_verified"
              "NobleCanonicalX86Sem.neg_canonical_abi_clobber_refuted"
              "NobleCanonicalX86Sem.neg_canonical_abi_rsp_drift_refuted"
            ];
          }
        ];
      };

      lean-tk-native-refine-ext6 = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-native-refine-ext6";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleNativeRefineExt6 (decoded bounded linear loops, buffer/split_mut, arbitrary-depth call_sw DAG, SWAR/AVX2 ByteArrayRef, AArch64/RV64)";
        receiptName = "lean-tk-native-refine-ext6.log";
        passBanner = "TRIPLE_KERNEL_NATIVE_REFINE_EXT6_PASS";
        modules = [
          {
            name = "NobleNativeRefineExt6";
            minDecls = 500;
            theorems = [
              "NobleNativeExt6.validateExt6DecodedLoop_sound"
              "NobleNativeExt6.ext6DecodedLoopCert_of_validate"
              "NobleNativeExt6.validateExt6DecodedLoopExt3_sound"
              "NobleNativeExt6.ext6SplitMut_disjoint"
              "NobleNativeExt6.validateExt6BufKernel_sound"
              "NobleNativeExt6.ext6BufKernelCert_of_validate"
              "NobleNativeExt6.validateExt6DagCallSw_sound"
              "NobleNativeExt6.validateExt6SwarAvx2_sound"
              "NobleNativeExt6.ext6ByteArrayRefBehavioralCert_of_validate"
              "NobleNativeExt6.ext6ByteArrayRefO1Cert_of_validate"
              "NobleNativeExt6.ext6ByteArrayRefO1Cert_of_validateHex"
              "NobleNativeExt6.validateExt6Aarch64Kernel_sound"
              "NobleNativeExt6.validateExt6Riscv64Kernel_sound"
              "NobleNativeExt6.witnessExt6DecodedLoop_e2e"
              "NobleNativeExt6.witnessExt6BufSplitMut_e2e"
              "NobleNativeExt6.witnessExt6DagDepth5_e2e"
              "NobleNativeExt6.witnessExt6SwarAvx2ByteArrayRef_e2e"
              "NobleNativeExt6.witnessExt6MultiIsa_e2e"
              "NobleNativeExt6.witnessExt6Aarch64MovzLsl16_e2e"
              "NobleNativeExt6.neg1_loop_body_1bit_tamper_rejected"
              "NobleNativeExt6.neg2_bad_z3_inv_hint_rejected"
              "NobleNativeExt6.neg3_u64_overflow_hint_rejected"
              "NobleNativeExt6.neg4_cyclic_call_dag_rejected"
              "NobleNativeExt6.neg5_overlapping_split_mut_rejected"
              "NobleNativeExt6.neg6_multi_isa_tamper_rejected"
            ];
          }
        ];
      };

      lean-tk-canonical-isa-base = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-canonical-isa-base";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleCanonicalIsaBase (compact unified x86-64/AArch64/RV64 ByteArrayRef base closure)";
        receiptName = "lean-tk-canonical-isa-base.log";
        passBanner = "TRIPLE_KERNEL_CANONICAL_ISA_BASE_PASS";
        modules = [
          {
            name = "NobleCanonicalIsaBase";
            minDecls = 120;
            theorems = [
              "NobleCanonicalIsaBase.isaArch_ofWireId_roundtrip"
              "NobleCanonicalIsaBase.isaArch_wireId_inj"
              "NobleCanonicalIsaBase.checkIsaCodeSlice_ofProof_complete"
              "NobleCanonicalIsaBase.checkIsaCodeSlice_true_parts"
              "NobleCanonicalIsaBase.isaExecWithPeak_fuel_mono"
              "NobleCanonicalIsaBase.isaExecWithPeak_deterministic"
              "NobleCanonicalIsaBase.isaExecWithPeak_valid"
              "NobleCanonicalIsaBase.CanonicalIsaBase.deterministic"
              "NobleCanonicalIsaBase.canonical_isa_bytearray_ref_sound"
              "NobleCanonicalIsaBase.canonical_cross_isa_refinement_preserves_spec"
              "NobleCanonicalIsaBase.pos_canonical_isa_x86_leaf_add"
              "NobleCanonicalIsaBase.neg_cross_isa_slice_confusion_rejected"
              "NobleCanonicalIsaBase.neg_aarch64_and_riscv64_rejected_for_x86"
              "NobleCanonicalIsaBase.neg_canonical_isa_1bit_tamper_rejected"
              "NobleCanonicalIsaBase.neg_canonical_isa_zero_stack_bypass_rejected"
              "NobleCanonicalIsaBase.neg_canonical_isa_x86_stack_drift_rejected"
              "NobleCanonicalIsaBase.neg_canonical_isa_zero_digest_rejected"
              "NobleCanonicalIsaBase.neg_canonical_isa_uninit_scratch_not_refined"
            ];
          }
        ];
      };

      lean-tk-lexical-borrow-par-split = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-lexical-borrow-par-split";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleLexicalBorrowSound (Austral/Pure-Borrow split_mut) and NobleParSplitMutSound (N-way List.Perm fork-join schedule confluence)";
        receiptName = "lean-tk-lexical-borrow-par-split.log";
        passBanner = "TRIPLE_KERNEL_LEXICAL_BORROW_PAR_SPLIT_PASS";
        modules = [
          {
            name = "NobleLexicalBorrowSound";
            minDecls = 390;
            theorems = [
              "NobleLexicalBorrowSound.splitMut_disjoint"
              "NobleLexicalBorrowSound.splitMut_nested_three_way_disjoint"
              "NobleLexicalBorrowSound.splitMut_write_left_preserves_right"
              "NobleLexicalBorrowSound.lexicalBorrow_checker_sound"
              "NobleLexicalBorrowSound.neg_overlapping_split_rejected"
              "NobleLexicalBorrowSound.neg_write_through_shared_borrow_rejected"
            ];
          }
          {
            name = "NobleParSplitMutSound";
            minDecls = 95;
            theorems = [
              "NobleParSplitMutSound.parSplitPartition_pairwise_disjoint"
              "NobleParSplitMutSound.parSplitPartition_exact_cover"
              "NobleParSplitMutSound.parSplitMut_commutes"
              "NobleParSplitMutSound.parSplitMutN_schedule_invariant"
              "NobleParSplitMutSound.concrete_4way_par_split_mut_schedule_invariant"
              "NobleParSplitMutSound.neg_overlapping_kernels_not_commutative"
            ];
          }
        ];
      };

      lean-tk-pvh-v13-byte-proof = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-pvh-v13-byte-proof";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NoblePvhV13ByteProof (25,740 B machine-byte decode, partial-correctness stack/frame ABI across all 5,773 insns, and 8 concrete behavioral traces for os_pvh_virtio_dispatch, os_pvh_net_proto, os_pvh_kv_resp_exec)";
        receiptName = "lean-tk-pvh-v13-byte-proof.log";
        passBanner = "TRIPLE_KERNEL_PVH_V13_BYTE_PROOF_PASS";
        modules = [
          {
            name = "NoblePvhV13ByteProof";
            minDecls = 6500;
            theorems = [
              "NoblePvhV13ByteProof.pvh_v13_all_three_kernels_length_and_ref_verified"
              "NoblePvhV13ByteProof.pvh_v13_bytearray_ref_binding_sound"
              "NoblePvhV13ByteProof.virtio_dispatch_decode_and_abi_verified"
              "NoblePvhV13ByteProof.virtio_dispatch_zero_bswap_canonical_x86_equiv"
              "NoblePvhV13ByteProof.net_proto_decode_and_abi_verified"
              "NoblePvhV13ByteProof.kv_resp_exec_decode_and_abi_verified"
              "NoblePvhV13ByteProof.pvh_v13_all_three_kernels_universal_abi_sound"
              "NoblePvhV13ByteProof.virtio_dispatch_exec_invalid_op_returns_neg7"
              "NoblePvhV13ByteProof.virtio_dispatch_exec_ring_layout_modern_300"
              "NoblePvhV13ByteProof.virtio_dispatch_exec_init_queues_bad_hdr_rejected"
              "NoblePvhV13ByteProof.net_proto_exec_invalid_op_returns_neg2"
              "NoblePvhV13ByteProof.net_proto_exec_short_frame_rejected"
              "NoblePvhV13ByteProof.kv_resp_exec_invalid_op_returns_neg2"
              "NoblePvhV13ByteProof.kv_resp_exec_uninit_state_returns_neg3"
              "NoblePvhV13ByteProof.kv_resp_exec_ping_tx_cap_zero_enospc"
              "NoblePvhV13ByteProof.neg_forbidden_privileged_opcodes_rejected"
              "NoblePvhV13ByteProof.neg_virtio_dispatch_1bit_tamper_rejected"
              "NoblePvhV13ByteProof.neg_net_proto_1bit_tamper_rejected"
              "NoblePvhV13ByteProof.neg_kv_resp_exec_1bit_tamper_rejected"
              "NoblePvhV13ByteProof.neg_unbalanced_epilogue_stack_tamper_rejected"
            ];
          }
        ];
      };

      lean-tk-rel-equiv-multi-isa = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-rel-equiv-multi-isa";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleRelEquivMultiIsa (verified relational equivalence + unified x86-64/AArch64/RV64 behavioral auto-prover on NobleCanonicalIsaBase)";
        receiptName = "lean-tk-rel-equiv-multi-isa.log";
        passBanner = "TRIPLE_KERNEL_REL_EQUIV_MULTI_ISA_PASS";
        modules = [
          {
            name = "NobleRelEquivMultiIsa";
            minDecls = 3800;
            theorems = [
              "NobleRelEquivMultiIsa.normRelExpr_sound"
              "NobleRelEquivMultiIsa.checkRelProgEquiv_sound"
              "NobleRelEquivMultiIsa.rel_equiv_lifts_isa_refinement"
              "NobleRelEquivMultiIsa.validateAarch64RelProg_sound"
              "NobleRelEquivMultiIsa.validateRiscv64RelProg_sound"
              "NobleRelEquivMultiIsa.validateX86RelProg_sound"
              "NobleRelEquivMultiIsa.relEquivIsaCert_of_validate"
              "NobleRelEquivMultiIsa.relEquivIsaCert_sound"
              "NobleRelEquivMultiIsa.multiIsaBehavioralCert_of_validate"
              "NobleRelEquivMultiIsa.multiIsaBehavioralCert_sound"
              "NobleRelEquivMultiIsa.multi_isa_fat_refinement_bit_identical"
              "NobleRelEquivMultiIsa.pos_rel_equiv_strength_reduce_and_xor_cancel"
              "NobleRelEquivMultiIsa.pos_rel_equiv_bounded_loop_closed_form"
              "NobleRelEquivMultiIsa.pos_fat_three_isa_bit_identical_witness"
              "NobleRelEquivMultiIsa.neg_rel_equiv_ret66_vs_dynamic_rejected"
              "NobleRelEquivMultiIsa.neg_rel_equiv_mul3_vs_shl1_rejected"
              "NobleRelEquivMultiIsa.neg_rel_equiv_wrong_loop_bound_rejected"
              "NobleRelEquivMultiIsa.neg_x86_1bit_tamper_rejected"
              "NobleRelEquivMultiIsa.neg_aarch64_1bit_tamper_rejected"
              "NobleRelEquivMultiIsa.neg_riscv64_1bit_tamper_rejected"
              "NobleRelEquivMultiIsa.neg_a64_sp_imm_clobber_and_leak_rejected"
              "NobleRelEquivMultiIsa.neg_uninit_reg_read_and_x18_rejected"
              "NobleRelEquivMultiIsa.neg_rel_equiv_arity_mismatch_rejected"
            ];
          }
        ];
      };

      lean-tk-canonical-dropin-packs = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-canonical-dropin-packs";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NobleCanonicalDropInPacks (15 real domain drop-in specs across noble-crypto, noble-parse, noble-db-kernels on NobleCanonicalIsaBase)";
        receiptName = "lean-tk-canonical-dropin-packs.log";
        passBanner = "TRIPLE_KERNEL_CANONICAL_DROPIN_PACKS_PASS";
        modules = [
          {
            name = "NobleCanonicalDropInPacks";
            minDecls = 3000;
            theorems = [
              "NobleCanonicalDropInPacks.evalSymExpr_normSymExpr"
              "NobleCanonicalDropInPacks.evalSymExpr_canonicalSpecExpr"
              "NobleCanonicalDropInPacks.validateCanonicalDropIn_sound"
              "NobleCanonicalDropInPacks.canonicalDropInBehavioralCert_of_validate"
              "NobleCanonicalDropInPacks.canonicalDropInBehavioralCert_implies_spec_and_abi"
              "NobleCanonicalDropInPacks.pos_dropin_crypto_fnv1a_verified"
              "NobleCanonicalDropInPacks.pos_dropin_parse_utf8_ascii_verified"
              "NobleCanonicalDropInPacks.pos_dropin_db_page_bounds_verified"
              "NobleCanonicalDropInPacks.neg_dropin_1bit_tamper_rejected"
              "NobleCanonicalDropInPacks.neg_dropin_wrong_spec_rejected"
              "NobleCanonicalDropInPacks.neg_dropin_uninit_scratch_rejected"
              "NobleCanonicalDropInPacks.neg_dropin_callee_saved_clobber_rejected"
            ];
          }
        ];
      };

      lean-tk-pvh-v13-functional-refine = mkLeanTripleKernelCheck {
        pname = "noble-lean-tk-pvh-v13-functional-refine";
        description = "Cold Lean 4.35 build + exhaustive axiom audit + triple independent kernel verification of NoblePvhV13FunctionalRefineProof (full .nssa-to-bytes StoreWorld functional refinement + Hoare memory safety across all 3 active v1.3 PVH kernels: 41,719 B CanonicalLinkedPcc)";
        receiptName = "lean-tk-pvh-v13-functional-refine.log";
        passBanner = "TRIPLE_KERNEL_PVH_V13_FUNCTIONAL_REFINE_PASS";
        modules = [
          {
            name = "NoblePvhV13FunctionalRefineProof";
            minDecls = 6000;
            theorems = [
              "NoblePvhV13FunctionalRefineProof.pvh_v13_virtio_dispatch_validated"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_net_proto_validated"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_kv_resp_exec_validated"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_virtio_dispatch_len"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_net_proto_len"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_kv_resp_exec_len"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_total_canonical_bytes"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_virtio_dispatch_static_stack"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_net_proto_static_stack"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_kv_resp_exec_static_stack"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_virtio_dispatch_entryPre_sat"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_net_proto_entryPre_sat"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_kv_resp_exec_entryPre_sat"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_virtio_dispatch_defInit"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_net_proto_defInit"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_kv_resp_exec_defInit"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_virtio_dispatch_sw_safe"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_net_proto_sw_safe"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_kv_resp_exec_sw_safe"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_virtio_dispatch_functional_refinement"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_net_proto_functional_refinement"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_kv_resp_exec_functional_refinement"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_all_three_kernels_functional_pcc_sound"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_virtio_dispatch_entry_nonvacuous"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_net_proto_entry_nonvacuous"
              "NoblePvhV13FunctionalRefineProof.pvh_v13_kv_resp_exec_entry_nonvacuous"
              "NoblePvhV13FunctionalRefineProof.neg_virtio_dispatch_1bit_tamper_rejected"
              "NoblePvhV13FunctionalRefineProof.neg_net_proto_1bit_tamper_rejected"
              "NoblePvhV13FunctionalRefineProof.neg_kv_resp_exec_1bit_tamper_rejected"
              "NoblePvhV13FunctionalRefineProof.neg_pvh_missing_callee_saved_rejected"
            ];
          }
        ];
      };

      fpgaToolchainPins = builtins.fromJSON (builtins.readFile ./pins/fpga-toolchain.json);
    in
    {
      inherit verifierProvenance fpgaToolchainPins;
      legacyPackages.${system} = {
        inherit leanModuleOleans;
      };
      packages = {
        ${system} = rustFleetPackagesX86 // {
          inherit
            rust
            lean
            nobleBaseOleans
            nobleSharedRegAllocOleans
            fpga-ecp5-bitstreams
            ;
          bun = pkgs.bun;
          b3sum = pkgs.b3sum;
          node = pkgs.nodejs_24;
          wasm-tools = pkgs.wasm-tools;
          binaryen = pkgs.binaryen;
          elan = pkgs.elan;
          z3 = pkgs.z3;
        };
        aarch64-linux = rustFleetPackagesAarch64 // {
          b3sum = pkgsAarch64.b3sum;
        };
      };

      checks.${system} = {
        verifier-provenance = verifierProvenanceCheck;
        noble-base-oleans = nobleBaseOleans;
        noble-shared-regalloc-oleans = nobleSharedRegAllocOleans;
        inherit
          rust-tcb-lap-and-gates
          verus-ast-audit
          tcb-hygiene-and-zero-posix
          sdk-conformance-and-workflows
          lean-triple-kernel-master
          lean-triple-kernel-universal
          lean-triple-kernel-pqc-cnsa2
          lean-triple-kernel-native-ext-aarch64
          lean-tk-native-refine-ext
          lean-tk-aarch64-lower
          lean-tk-rewrite-trace-sem
          lean-tk-rewrite-trace-ext
          lean-tk-store-linked
          lean-tk-zero-trust-auto-opt
          lean-tk-companion-link
          lean-tk-os-roles-loop
          lean-tk-affine-conservation
          lean-tk-aead-streaming
          lean-tk-full-parser-relocatable
          lean-tk-ro-pt-immutability
          lean-tk-lean-export-cic
          lean-tk-aead-streaming-native
          lean-tk-ct-composition-closed
          lean-tk-full-parser-shipped-reloc
          lean-tk-aarch64-wave50
          lean-tk-native-refine-ext2
          lean-tk-scalar-lev-complete
          lean-tk-rtl-netlist-extract
          lean-tk-core-wasm-module
          lean-tk-lap-symbolic-roundtrip
          lean-tk-protocol-universal
          lean-tk-aarch64-crypto-parse-universal
          lean-tk-corpus-modular-bridge
          lean-tk-evidence-monotonicity
          lean-tk-kernel-fuel-monotonicity
          lean-tk-rewrite-ct-monotonicity
          lean-tk-lifecycle-monotonicity
          lean-tk-standards-spec-lib
          lean-tk-aarch64-native-refine
          lean-tk-riscv64-encoding-diff
          lean-tk-riscv64-lower-refinement
          lean-tk-isa-sail-asl-correspondence
          lean-tk-nssa-vcgen
          lean-tk-fast-vc-sound
          lean-tk-native-refine-ext3
          lean-tk-zk-air-sem
          lean-tk-cfg-regalloc-valid
          lean-tk-adler32-avx512-byte-proof
          lean-tk-blake3-superopt-byte-proof
          lean-tk-levenshtein-superopt-byte-proof
          lean-tk-literal-find-avx512-byte-proof
          lean-tk-literal-find-avx2
          lean-tk-self-fixedpoint-pcc-proof
          lean-tk-self-tv-checkers-byte-proof
          lean-tk-pure-microvm-fastpath-proof
          lean-tk-sqlite-core-byte-proof
          lean-tk-pure-sqlite-nssa-byte-proof
          lean-tk-sqlite-composed-npkg-v3-proof
          lean-tk-sqlite-behavioral-refine-proof
          lean-tk-dogfood-self-scan-proof
          lean-tk-fleet-security-tcb
          lean-tk-hott-transport-twolevel
          lean-tk-kernel-check-rules-sound
          lean-tk-store-dag-composition
          lean-tk-ouroboros-dag-functor
          lean-tk-standards-npkg-v3-contracts
          lean-tk-track3-machine-byte-closure
          lean-tk-native-refine-ext4
          lean-tk-native-refine-ext5
          lean-tk-native-refine-ext6
          lean-tk-bytearray-reflect
          lean-tk-canonical-x86-sem
          lean-tk-canonical-isa-base
          lean-tk-lexical-borrow-par-split
          lean-tk-pvh-v13-byte-proof
          lean-tk-rel-equiv-multi-isa
          lean-tk-canonical-dropin-packs
          lean-tk-pvh-v13-functional-refine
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
            pkgs.z3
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
