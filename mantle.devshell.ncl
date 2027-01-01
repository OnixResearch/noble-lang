# Declarative zero-Nix developer shell (`mantle.devshell.v1`) for OnixResearch/noble-lang.
#
# Validated directly via `mantle eval mantle.devshell.ncl` and
# `nickel typecheck mantle.devshell.ncl` (zero `nix` binary invoked).
let NonEmptyString =
  std.contract.from_predicate (fun s => std.is_string s && std.string.length s > 0)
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

let DevShell = {
  schema | std.contract.Equal "mantle.devshell.v1",
  repo | NonEmptyString,
  nix_invocations_allowed | std.contract.Equal 0,
  store_roots | Array NonEmptyString,
  required_tools | { _ : ToolSpec },
  optional_tools | { _ : ToolSpec },
  pkgconfig_deps | { _ : PkgConfigSpec },
  env_policy | {
    RUSTC_WRAPPER | String,
    RUSTC_WRAPPER_OPT_IN | NonEmptyString,
    CARGO_INCREMENTAL | std.contract.Equal "0",
    TMPDIR | NonEmptyString,
    OPENSSL_PKG_CONFIG_AUTO | Bool,
  },
  linker_policy | {
    linker | NonEmptyString,
    mold_flag | NonEmptyString,
  },
}
in

{
  schema = "mantle.devshell.v1",
  repo = "OnixResearch/noble-lang",
  nix_invocations_allowed = 0,
  store_roots = [
    "/mantle/store",
    "/nix/store",
  ],
  required_tools = {
    rustc = {
      bin = "rustc",
      description = "Rust compiler for Noble workspace, TCB crates, and xtask",
      store_name_prefixes = ["rust-default-", "rustc-"],
    },
    cargo = {
      bin = "cargo",
      description = "Cargo workspace build and test driver",
      store_name_prefixes = ["rust-default-", "cargo-"],
    },
    clang = {
      bin = "clang",
      description = "Clang 21 C/C++ compiler and linker driver (freestanding C99 + host linking)",
      store_name_prefixes = ["clang-wrapper-", "clang-"],
    },
    mold = {
      bin = "mold",
      description = "Fast ELF linker used via -C link-arg=-fuse-ld=mold",
      store_name_prefixes = ["mold-unwrapped-wrapper-", "mold-"],
    },
    ar = {
      bin = "ar",
      description = "Static archive tool for Rust/C native dependencies",
      store_name_prefixes = ["binutils-wrapper-", "llvm-binutils-wrapper-", "binutils-"],
    },
    b3sum = {
      bin = "b3sum",
      description = "BLAKE3 content-addressed digest utility for manifests and store artifacts",
      store_name_prefixes = ["b3sum-"],
    },
    nickel = {
      bin = "nickel",
      description = "Nickel configuration evaluator and contract typechecker",
      store_name_prefixes = ["nickel-1.", "nickel-lang-1."],
    },
    mantle = {
      bin = "mantle",
      description = "Zero-Nix content-addressed store, DAG builder, SBOM generator, and Nickel evaluator",
      store_name_prefixes = ["mantle-"],
    },
    nu = {
      bin = "nu",
      description = "Nushell interpreter for structured zero-Bash DAG actions and checks",
      store_name_prefixes = ["nushell-"],
    },
  },
  optional_tools = {
    verus = {
      bin = "verus",
      description = "Pinned Verus formal verifier (--no-cheating closure for TCB cores)",
      store_name_prefixes = ["octet-production-verus-", "verus-"],
    },
    lean = {
      bin = "lean",
      description = "Pinned Lean 4.35.0 proof checker for Noble PCC refinement proofs",
      store_name_prefixes = ["noble-lean-release-", "lean-"],
    },
    leanexport = {
      bin = "leanexport",
      description = "Lean 4.35.0 kernel export serializer for Option B independent replay",
      store_name_prefixes = ["noble-lean-release-", "leanexport-"],
    },
    nanoda_bin = {
      bin = "nanoda_bin",
      description = "Independent Rust Lean 4 kernel checker (strict 8 MiB stack)",
      store_name_prefixes = ["noble-lean-release-", "nanoda-"],
    },
    con-ron = {
      bin = "con-ron",
      description = "Independent Rust Lean 4 kernel checker (--verified --jobs=1)",
      store_name_prefixes = ["noble-lean-release-", "con-ron-"],
    },
    leanchecker-paranoid = {
      bin = "leanchecker-paranoid",
      description = "Paranoid fresh-environment Lean 4 kernel checker (--fresh)",
      store_name_prefixes = ["noble-lean-release-", "leanchecker-paranoid-"],
    },
    z3 = {
      bin = "z3",
      description = "SMT solver bundled with pinned Verus verification closure",
      store_name_prefixes = ["octet-production-verus-", "z3-"],
    },
    bun = {
      bin = "bun",
      description = "JavaScript/WASM runtime for T2 portable browser unikernel tests",
      store_name_prefixes = ["bun-"],
    },
    rustfmt = {
      bin = "rustfmt",
      description = "Rust source formatter enforced by TCB hygiene and pre-commit gates",
      store_name_prefixes = ["rust-default-", "rustfmt-"],
    },
    yosys = {
      bin = "yosys",
      description = "RTL synthesis tool for T1_RTL_HARDWARE equivalence checks",
      store_name_prefixes = ["yosys-"],
    },
    nextpnr-ecp5 = {
      bin = "nextpnr-ecp5",
      description = "ECP5 FPGA place-and-route tool for verified hardware bitstreams",
      store_name_prefixes = ["nextpnr-"],
    },
    ecppack = {
      bin = "ecppack",
      description = "Project Trellis ECP5 bitstream packer",
      store_name_prefixes = ["trellis-", "prjtrellis-"],
    },
    iverilog = {
      bin = "iverilog",
      description = "Icarus Verilog simulator for RTL differential testbenches",
      store_name_prefixes = ["iverilog-"],
    },
  },
  pkgconfig_deps = {
    openssl-dev = {
      package = "openssl",
      pc_file = "openssl.pc",
      description = "OpenSSL development headers and pkg-config metadata for native TLS crates",
      store_name_prefixes = ["openssl-3.", "openssl-"],
      required_suffix = "-dev",
      subdir = "lib/pkgconfig",
    },
  },
  env_policy = {
    RUSTC_WRAPPER = "",
    RUSTC_WRAPPER_OPT_IN = "mantle rust-cache cargo-accel",
    CARGO_INCREMENTAL = "0",
    TMPDIR = "/tmp",
    OPENSSL_PKG_CONFIG_AUTO = true,
  },
  linker_policy = {
    linker = "clang",
    mold_flag = "-fuse-ld=mold",
  },
} | DevShell
