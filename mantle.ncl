# Canonical unified Mantle repository manifest (`mantle.repo.v1`) for OnixResearch/noble-lang.
#
# Replaces ad-hoc Nix flake entrypoints with a self-contained, zero-Nix, typechecked
# Nickel source of truth unifying:
# - `devShell` (directly importing `mantle.devshell.ncl`)
# - `packages` (`noble`, `noble-pcc`, `noble-witness-check`, `noble-lower`,
#               `noble-pack`, `noble-execd`, `noble-verify-abi`)
# - `checks` (zero-Nix TCB hygiene, monotonic ratchet, Verus, zero-POSIX, Lean uniqueness, README, Mantle-native)
# - `ratchets` (zero-headroom ceilings across Nix files, lint suppressions, Verus proofs, devShell wall ms)
# - `workflows` (all 12 Lattice Nickel DAG workflows in OnixResearch/noble-lang)
#
# Validate:
#   mantle eval mantle.ncl
#   nickel typecheck mantle.ncl

let NonEmptyString =
  std.contract.from_validator (fun value =>
    if std.is_string value && std.string.length value > 0 then
      'Ok
    else
      'Error { message = "expected a non-empty string, got: %{std.serialize 'Json value}" }
  )
in

let SafeIdent =
  std.contract.from_validator (fun value =>
    if std.is_string value
      && std.string.length value > 0
      && std.string.length value <= 128
      && std.string.is_match "^[A-Za-z0-9][A-Za-z0-9_.-]*$" value
      && !(std.string.contains ".." value)
    then
      'Ok
    else
      'Error { message = "invalid identifier, got: %{std.serialize 'Json value}" }
  )
in

let RepoSlug =
  std.contract.from_validator (fun value =>
    if std.is_string value
      && std.string.is_match "^[A-Za-z0-9][A-Za-z0-9_.-]*/[A-Za-z0-9][A-Za-z0-9_.-]*$" value
      && !(std.string.contains ".." value)
    then
      'Ok
    else
      'Error { message = "expected an 'owner/repo' slug without '..', got: %{std.serialize 'Json value}" }
  )
in

let RelNickelPath =
  std.contract.from_validator (fun value =>
    if std.is_string value
      && std.string.is_match "^[A-Za-z0-9_.-]+(/[A-Za-z0-9_.-]+)*\\.ncl$" value
      && !(std.string.contains ".." value)
    then
      'Ok
    else
      'Error { message = "expected a relative '.ncl' path without '..', got: %{std.serialize 'Json value}" }
  )
in

let StorePrefix =
  std.contract.from_validator (fun value =>
    if std.is_string value
      && std.string.is_match "^/[A-Za-z0-9._+-]+(/[A-Za-z0-9._+-]+)*$" value
      && !(std.string.contains ".." value)
    then
      'Ok
    else
      'Error { message = "expected an absolute store prefix without '..', got: %{std.serialize 'Json value}" }
  )
in

let RustEdition =
  std.contract.from_validator (fun value =>
    if value == "2015" || value == "2018" || value == "2021" || value == "2024" then
      'Ok
    else
      'Error { message = "expected Rust edition '2015', '2018', '2021', or '2024', got: %{std.serialize 'Json value}" }
  )
in

let TargetArch =
  std.contract.from_validator (fun value =>
    if value == "x86_64-linux"
      || value == "aarch64-linux"
      || value == "x86_64-darwin"
      || value == "aarch64-darwin"
    then
      'Ok
    else
      'Error { message = "expected canonical target arch, got: %{std.serialize 'Json value}" }
  )
in

let NonNegInt =
  std.contract.from_validator (fun value =>
    if std.is_number value && std.number.is_integer value && value >= 0 then
      'Ok
    else
      'Error { message = "expected a non-negative integer, got: %{std.serialize 'Json value}" }
  )
in

let PositiveInt =
  std.contract.from_validator (fun value =>
    if std.is_number value && std.number.is_integer value && value > 0 then
      'Ok
    else
      'Error { message = "expected a positive integer (> 0), got: %{std.serialize 'Json value}" }
  )
in

let ZeroNixCap =
  std.contract.from_validator (fun value =>
    if std.is_number value && value == 0 then
      'Ok
    else
      'Error { message = "nix_invocations_cap must equal 0 for zero-Nix repository checks, got: %{std.serialize 'Json value}" }
  )
in

let isForbiddenNixCli = fun token =>
  let parts = std.string.split "/" token in
  let base = std.array.last parts in
  base == "nix"
    || base == "nix-build"
    || base == "nix-shell"
    || base == "nix-store"
    || base == "nix-instantiate"
    || base == "nix-develop"
    || base == "nix-env"
    || std.string.is_match
      "(^|[\\s;|&()`$'\"=<>/])(nix|nix-build|nix-shell|nix-store|nix-instantiate|nix-develop|nix-env)($|[\\s;|&()`$'\"=<>])"
      token
in

let ZeroNixCommand =
  std.contract.from_validator (fun value =>
    if !(std.is_array value) || std.array.length value == 0 then
      'Error { message = "check command must be a non-empty Array String" }
    else if !(std.array.all (fun arg => std.is_string arg && std.string.length arg > 0) value) then
      'Error { message = "every element of check command must be a non-empty String" }
    else if std.array.any isForbiddenNixCli value then
      'Error { message = "zero-Nix check command cannot reference legacy Nix CLI executables in argv" }
    else
      'Ok
  )
in

let ToolSpec = {
  bin | NonEmptyString,
  description | NonEmptyString,
  store_name_prefixes | Array NonEmptyString,
  exclude_patterns | Array NonEmptyString | default = [".drv", "-musl-", "-aarch64-", "-doc", "-man", "-nls", "-dev"],
  version_args | Array NonEmptyString | default = ["--version"],
}
in

let PkgConfigSpec = {
  package | NonEmptyString,
  pc_file | NonEmptyString,
  description | NonEmptyString,
  store_name_prefixes | Array NonEmptyString,
  required_suffix | String | default = "",
  exclude_patterns | Array NonEmptyString | default = [".drv", "-musl-", "-aarch64-"],
  subdir | NonEmptyString | default = "lib/pkgconfig",
}
in

let EnvPolicy = {
  RUSTC_WRAPPER | String | default = "",
  RUSTC_WRAPPER_OPT_IN | String | default = "mantle rust-cache cargo-accel",
  CARGO_INCREMENTAL | std.contract.Equal "0" | default = "0",
  TMPDIR | NonEmptyString | default = "/tmp",
  OPENSSL_PKG_CONFIG_AUTO | Bool | default = true,
}
in

let LinkerPolicy = {
  linker | NonEmptyString | default = "clang",
  mold_flag | NonEmptyString | default = "-fuse-ld=mold",
}
in

let DevShellSpec = {
  schema | std.contract.Equal "mantle.devshell.v1" | default = "mantle.devshell.v1",
  repo | RepoSlug | optional,
  nix_invocations_allowed | std.contract.Equal 0 | default = 0,
  store_roots | Array StorePrefix | default = ["/mantle/store", "/nix/store"],
  required_tools | { _ : ToolSpec },
  optional_tools | { _ : ToolSpec } | default = {},
  pkgconfig_deps | { _ : PkgConfigSpec } | default = {},
  env_policy | EnvPolicy | default = {},
  linker_policy | LinkerPolicy | default = {},
}
in

let RepoIdentity = {
  org | SafeIdent,
  name | SafeIdent,
  edition | RustEdition | default = "2021",
}
in

let PackageSpec = {
  bin | SafeIdent,
  crate | SafeIdent,
  arch | TargetArch | default = "x86_64-linux",
  store_prefix | StorePrefix | default = "/mantle/store",
  hermetic_sandbox | Bool | default = true,
}
in

let CheckSpec = {
  command | ZeroNixCommand,
  timeout_secs | PositiveInt,
  nix_invocations_cap | ZeroNixCap | default = 0,
  description | NonEmptyString | optional,
}
in

let RatchetSpec = {
  max_nix_files | NonNegInt,
  max_allow_suppressions | NonNegInt,
  max_remove_dir_all_sites | NonNegInt,
  min_verus_proofs | NonNegInt,
  max_devshell_wall_ms | PositiveInt,
}
in

let WorkflowRef = {
  name | SafeIdent,
  repo | RepoSlug,
  path | RelNickelPath,
}
in

let MantleRepoManifest = {
  schema | std.contract.Equal "mantle.repo.v1",
  repo | RepoIdentity,
  devShell | DevShellSpec,
  packages | { _ : PackageSpec } | default = {},
  checks | { _ : CheckSpec } | default = {},
  ratchets | RatchetSpec,
  workflows | Array WorkflowRef | default = [],
}
in

let devshell = import "mantle.devshell.ncl" in

{
  schema = "mantle.repo.v1",

  repo = {
    org = "OnixResearch",
    name = "noble-lang",
    edition = "2021",
  },

  devShell = devshell,

  packages = {
    noble = {
      bin = "noble",
      crate = "noble-tools",
      arch = "x86_64-linux",
      store_prefix = "/mantle/store",
      hermetic_sandbox = true,
    },
    noble-pcc = {
      bin = "noble-pcc",
      crate = "noble-pcc",
      arch = "x86_64-linux",
      store_prefix = "/mantle/store",
      hermetic_sandbox = true,
    },
    noble-witness-check = {
      bin = "noble-witness-check",
      crate = "noble-witness-check",
      arch = "x86_64-linux",
      store_prefix = "/mantle/store",
      hermetic_sandbox = true,
    },
    noble-lower = {
      bin = "noble-lower",
      crate = "noble-lower",
      arch = "x86_64-linux",
      store_prefix = "/mantle/store",
      hermetic_sandbox = true,
    },
    noble-pack = {
      bin = "noble-pack",
      crate = "noble-pack",
      arch = "x86_64-linux",
      store_prefix = "/mantle/store",
      hermetic_sandbox = true,
    },
    noble-execd = {
      bin = "noble-execd",
      crate = "noble-execd",
      arch = "x86_64-linux",
      store_prefix = "/mantle/store",
      hermetic_sandbox = true,
    },
    noble-verify-abi = {
      bin = "noble-verify-abi",
      crate = "noble-verify-abi",
      arch = "x86_64-linux",
      store_prefix = "/mantle/store",
      hermetic_sandbox = true,
    },
  },

  checks = {
    tcb_hygiene = {
      command = ["cargo", "xtask", "check-tcb-hygiene"],
      timeout_secs = 180,
      nix_invocations_cap = 0,
      description = "All 23 permanent static TCB hygiene, admission-binding, zero-POSIX, sprawl & monotonic ratchet gates",
    },
    ratchet_scorecard = {
      command = ["cargo", "xtask", "ratchet-scorecard", "--check-monotonic-against", "origin/main"],
      timeout_secs = 60,
      nix_invocations_cap = 0,
      description = "Gate 22 zero-headroom monotonic ratchet scorecard & git-history non-loosening check",
    },
    verify_verus = {
      command = ["cargo", "xtask", "verify-verus"],
      timeout_secs = 600,
      nix_invocations_cap = 0,
      description = "Pinned /mantle/store-first Verus --no-cheating verification closure + strict AST audit",
    },
    check_zero_posix = {
      command = ["cargo", "xtask", "check-zero-posix"],
      timeout_secs = 180,
      nix_invocations_cap = 0,
      description = "Zero-POSIX #![no_std] FCIS core compilation + 3-target freestanding C99 verification",
    },
    lean_core_uniqueness = {
      command = ["cargo", "run", "--offline", "-p", "noble-ci-gates", "--", "lean-core-uniqueness"],
      timeout_secs = 120,
      nix_invocations_cap = 0,
      description = "Single-owner Lean 4.35 core semantic uniqueness & frozen legacy type boundary gate",
    },
    readme_check = {
      command = ["cargo", "xtask", "readme", "--check"],
      timeout_secs = 60,
      nix_invocations_cap = 0,
      description = "Tree-derived README.md generated-region drift check",
    },
    mantle_native_gate = {
      command = ["cargo", "xtask", "check-mantle-native"],
      timeout_secs = 60,
      nix_invocations_cap = 0,
      description = "Canonical zero-Nix Mantle manifest, toolchain pins, polyglot DAG, SBOM & Nix-elimination ratchet gate",
    },
  },

  # Monotonic zero-headroom ceilings (TCB scope: 6 Option B TCB crates have 0
  # #[allow(...)] suppressions and 0 remove_dir_all sites; min_verus_proofs matches
  # verify_verus::MIN_VERIFIED_COUNT; max_nix_files matches docs/ratchet-ledger.json).
  ratchets = {
    max_nix_files = 3,
    max_allow_suppressions = 0,
    max_remove_dir_all_sites = 0,
    min_verus_proofs = 13406,
    max_devshell_wall_ms = 1000,
  },

  workflows = [
    {
      name = "noble-chaoscontrol-dst",
      repo = "OnixResearch/noble-lang",
      path = "workflows/noble-chaoscontrol-dst.ncl",
    },
    {
      name = "noble-ddc-bootstrap",
      repo = "OnixResearch/noble-lang",
      path = "workflows/noble-ddc-bootstrap.ncl",
    },
    {
      name = "noble-minimal-tcb",
      repo = "OnixResearch/noble-lang",
      path = "workflows/noble-minimal-tcb.ncl",
    },
    {
      name = "noble-rtl-equiv",
      repo = "OnixResearch/noble-lang",
      path = "workflows/noble-rtl-equiv.ncl",
    },
    {
      name = "noble-self-dogfood-100x-rsi",
      repo = "OnixResearch/noble-lang",
      path = "workflows/noble-self-dogfood-100x-rsi.ncl",
    },
    {
      name = "noble-stage0-verify",
      repo = "OnixResearch/noble-lang",
      path = "workflows/noble-stage0-verify.ncl",
    },
    {
      name = "noble-v1-release-gate",
      repo = "OnixResearch/noble-lang",
      path = "workflows/noble-v1-release-gate.ncl",
    },
    {
      name = "noble-v3-foundry",
      repo = "OnixResearch/noble-lang",
      path = "workflows/noble-v3-foundry.ncl",
    },
    {
      name = "noble-vein-audit",
      repo = "OnixResearch/noble-lang",
      path = "workflows/noble-vein-audit.ncl",
    },
    {
      name = "noble-vein-proof-index",
      repo = "OnixResearch/noble-lang",
      path = "workflows/noble-vein-proof-index.ncl",
    },
    {
      name = "pre-commit",
      repo = "OnixResearch/noble-lang",
      path = "workflows/pre-commit.ncl",
    },
    {
      name = "shared",
      repo = "OnixResearch/noble-lang",
      path = "workflows/shared.ncl",
    },
  ],
} | MantleRepoManifest
