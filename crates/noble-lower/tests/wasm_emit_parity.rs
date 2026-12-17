#![forbid(unsafe_code)]
//! Live Bun 1.3.10 WebAssembly.validate + execution parity & fail-closed negative controls
//! for `noble_lower::wasm_emit` (`T2_PORTABLE_BYTECODE`).

use std::collections::BTreeMap;
use std::process::Command;

use noble_lower::wasm_emit::{
    decode_uleb128_u32, emit_guarded_i32_wrap_i64, encode_uleb128_u32,
    lower_store_world_source_to_wasm, lower_store_world_to_wasm, validate_wasm_module_bytes,
    WasmEmitOptions, WasmExportKind, WasmFuncBody, WasmFuncType, WasmImportDesc, WasmImportEntry,
    WasmImportPolicy, WasmInst, WasmMemLimits, WasmModuleBuilder, WasmResidualAssumption,
    WasmValType, WASM_MAGIC, WASM_MAX_PAGES, WASM_VERSION,
};
use noble_ssa::identity::VerificationTier;
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};

fn resolve_bun_bin() -> String {
    std::env::var("NOBLE_BUN_BIN").unwrap_or_else(|_| "bun".to_string())
}

fn hex_encode(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push_str(&format!("{b:02x}"));
    }
    out
}

fn hex_decode(hex: &str) -> Vec<u8> {
    assert!(hex.len().is_multiple_of(2), "odd hex length");
    let mut out = Vec::with_capacity(hex.len() / 2);
    let raw = hex.as_bytes();
    let mut i = 0usize;
    while i < raw.len() {
        let s = std::str::from_utf8(&raw[i..i + 2]).expect("ascii hex");
        out.push(u8::from_str_radix(s, 16).expect("valid hex byte"));
        i += 2;
    }
    out
}

/// Run Bun `WebAssembly.validate(bytes)` and return the exact boolean verdict.
fn bun_wasm_validate(bytes: &[u8]) -> bool {
    let bun = resolve_bun_bin();
    let hex = hex_encode(bytes);
    let script = r#"
const hex = process.argv[1];
const bytes = new Uint8Array(hex.length / 2);
for (let i = 0; i < bytes.length; i++) {
  bytes[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
}
console.log(WebAssembly.validate(bytes) ? "VALID" : "INVALID");
"#;
    let out = Command::new(&bun)
        .arg("-e")
        .arg(script)
        .arg(&hex)
        .output()
        .expect("bun must be available on PATH or NOBLE_BUN_BIN");
    assert!(
        out.status.success(),
        "bun validate script failed: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let verdict = String::from_utf8_lossy(&out.stdout).trim().to_string();
    match verdict.as_str() {
        "VALID" => true,
        "INVALID" => false,
        other => panic!("unexpected bun validate output: `{other}`"),
    }
}

#[derive(Debug)]
struct BunExecResult {
    trapped: bool,
    ret_u64: u64,
    mem_slice: Vec<u8>,
}

/// Validate, instantiate, initialize linear memory, invoke `fn_name(args...)`, and read back
/// `read_len` bytes starting at `read_base` inside live Bun 1.3.10.
fn bun_wasm_exec(
    bytes: &[u8],
    fn_name: &str,
    args: &[u64],
    import_env_memory: bool,
    init_writes: &[(usize, &[u8])],
    read_base: usize,
    read_len: usize,
) -> BunExecResult {
    let bun = resolve_bun_bin();
    let wasm_hex = hex_encode(bytes);
    let writes_json: Vec<serde_json::Value> = init_writes
        .iter()
        .map(|(off, data)| {
            serde_json::json!({
                "off": off,
                "hex": hex_encode(data),
            })
        })
        .collect();
    let args_strs: Vec<String> = args.iter().map(|v| v.to_string()).collect();
    let payload = serde_json::json!({
        "wasm_hex": wasm_hex,
        "fn_name": fn_name,
        "args": args_strs,
        "import_env_memory": import_env_memory,
        "writes": writes_json,
        "read_base": read_base,
        "read_len": read_len,
    })
    .to_string();

    let script = r#"
const req = JSON.parse(process.argv[1]);
const wasmHex = req.wasm_hex;
const bytes = new Uint8Array(wasmHex.length / 2);
for (let i = 0; i < bytes.length; i++) {
  bytes[i] = parseInt(wasmHex.slice(i * 2, i * 2 + 2), 16);
}
if (!WebAssembly.validate(bytes)) {
  throw new Error("WebAssembly.validate returned false");
}
const imports = {};
let mem = null;
if (req.import_env_memory) {
  mem = new WebAssembly.Memory({ initial: 1, maximum: 4 });
  imports.env = { memory: mem };
}
const mod = new WebAssembly.Module(bytes);
const inst = new WebAssembly.Instance(mod, imports);
if (!mem) {
  mem = inst.exports.memory;
}
const u8 = new Uint8Array(mem.buffer);
for (const w of req.writes) {
  const h = w.hex;
  for (let i = 0; i < h.length / 2; i++) {
    u8[w.off + i] = parseInt(h.slice(i * 2, i * 2 + 2), 16);
  }
}
const callArgs = req.args.map((s) => BigInt.asIntN(64, BigInt(s)));
const fn = inst.exports[req.fn_name];
if (typeof fn !== "function") {
  throw new Error("missing exported function: " + req.fn_name);
}
try {
  const ret = fn(...callArgs);
  const retU64 = BigInt.asUintN(64, BigInt(ret));
  let memHex = "";
  for (let i = 0; i < req.read_len; i++) {
    memHex += u8[req.read_base + i].toString(16).padStart(2, "0");
  }
  console.log(JSON.stringify({ trapped: false, ret_u64: retU64.toString(), mem_hex: memHex }));
} catch (err) {
  console.log(JSON.stringify({ trapped: true, error: String(err) }));
}
"#;

    let out = Command::new(&bun)
        .arg("-e")
        .arg(script)
        .arg(&payload)
        .output()
        .expect("bun execution must succeed");
    assert!(
        out.status.success(),
        "bun exec harness failed: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let parsed: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("valid JSON from bun harness");
    let trapped = parsed["trapped"].as_bool().expect("trapped bool");
    if trapped {
        return BunExecResult {
            trapped: true,
            ret_u64: 0,
            mem_slice: Vec::new(),
        };
    }
    let ret_u64: u64 = parsed["ret_u64"]
        .as_str()
        .expect("ret_u64 str")
        .parse()
        .expect("u64 ret");
    let mem_slice = hex_decode(parsed["mem_hex"].as_str().expect("mem_hex str"));
    BunExecResult {
        trapped: false,
        ret_u64,
        mem_slice,
    }
}

#[test]
fn live_bun_parity_scalar_all_binops_and_branches() {
    let src = r#"
fn scalar_mix_all_ops(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {
  %s0 = i64.add %a, %b
  %s1 = i64.sub %s0, %c
  %s2 = i64.mul %s1, %d
  %s3 = i64.and %s2, %a
  %s4 = i64.or %s3, %b
  %s5 = i64.xor %s4, %c
  %sh1 = i64.shl %s5, %d
  %sh2 = i64.shr %sh1, %c
  %c_eq = i64.eq %a, %b
  %c_ne = i64.ne %a, %c
  %c_ult = i64.ult %a, %b
  %c_ule = i64.ule %b, %c
  %c_slt = i64.slt %a, %d
  %c_sle = i64.sle %d, %a
  %m0 = i64.add %c_eq, %c_ne
  %m1 = i64.add %c_ult, %c_ule
  %m2 = i64.add %c_slt, %c_sle
  %m3 = i64.add %m0, %m1
  %flags = i64.add %m3, %m2
  %acc = copy %sh2
  if %c_slt {
    %acc = i64.xor %acc, %flags
  } else {
    %acc = i64.add %acc, %flags
  }
  ret %acc
}
"#;
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa(src, &reg).expect("parse scalar_mix_all_ops");
    let opts = WasmEmitOptions::defined_memory(1, Some(4)).expect("defined memory opts");
    let artifact = lower_store_world_to_wasm(&prog, &opts).expect("lower to wasm");

    assert_eq!(
        artifact.metadata.verification_tier,
        VerificationTier::T2PortableBytecode
    );
    assert!(artifact.metadata.host_wasm_jit_outside_lean_tcb);
    assert!(artifact
        .metadata
        .residual_assumptions
        .contains(&WasmResidualAssumption::HostWasmJitOutsideLeanTcb));
    assert_eq!(artifact.metadata.ssa_blake3, prog.ssa_blake3());
    assert!(bun_wasm_validate(&artifact.wasm_bytes));

    let vectors: &[[u64; 4]] = &[
        [0, 0, 0, 0],
        [1, 2, 3, 4],
        [u64::MAX, 1, 7, 3],
        [i64::MIN as u64, i64::MAX as u64, 5, 11],
        [0xdead_beef_cafe_babe, 0x0123_4567_89ab_cdef, 13, 65],
        [42, 42, 42, 42],
    ];
    for &args in vectors {
        let mut mem = BTreeMap::new();
        let expected = eval_store_world_ssa(&prog, args, &mut mem).expect("eval reference");
        let got = bun_wasm_exec(
            &artifact.wasm_bytes,
            "scalar_mix_all_ops",
            &args,
            false,
            &[],
            0,
            0,
        );
        assert!(!got.trapped, "scalar kernel must not trap for {args:?}");
        assert_eq!(
            got.ret_u64, expected,
            "WASM vs noble-ssa mismatch on scalar_mix_all_ops({args:?})"
        );
    }
}

#[test]
fn live_bun_parity_memory_le_and_be_all_widths() {
    let src = r#"
@pre readable_const 0 32
@pre writable_const 1 32
fn mem_le_be_roundtrip(buf.u8 %in_buf, buf.u8 %out_buf, %tag: i64, %unused: i64) -> i64 {
  %o0 = const 0
  %o1 = const 1
  %o3 = const 3
  %o7 = const 7
  %o15 = const 15
  %o17 = const 17
  %o21 = const 21

  %u8v = buf.load.u8 %in_buf, %o0
  %u16v = buf.load.u16 %in_buf, %o1
  %u32v = buf.load.u32 %in_buf, %o3
  %u64v = buf.load.u64 %in_buf, %o7

  %be16 = buf.load_be.u16 %in_buf, %o15
  %be32 = buf.load_be.u32 %in_buf, %o17
  %be64 = buf.load_be.u64 %in_buf, %o21

  buf.store.u8 %out_buf, %o0, %u8v
  buf.store.u16 %out_buf, %o1, %u16v
  buf.store.u32 %out_buf, %o3, %u32v
  buf.store.u64 %out_buf, %o7, %u64v
  buf.store_be.u16 %out_buf, %o15, %be16
  buf.store_be.u32 %out_buf, %o17, %be32
  buf.store_be.u64 %out_buf, %o21, %be64

  %a0 = i64.add %u8v, %u16v
  %a1 = i64.add %a0, %u32v
  %a2 = i64.xor %a1, %u64v
  %a3 = i64.add %a2, %be16
  %a4 = i64.add %a3, %be32
  %a5 = i64.xor %a4, %be64
  %res = i64.add %a5, %tag
  ret %res
}
"#;
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa(src, &reg).expect("parse mem_le_be_roundtrip");
    let opts = WasmEmitOptions::defined_memory(1, Some(2)).expect("defined memory");
    let artifact = lower_store_world_to_wasm(&prog, &opts).expect("lower mem_le_be_roundtrip");
    assert!(bun_wasm_validate(&artifact.wasm_bytes));

    let in_base = 0x0100u64;
    let out_base = 0x0200u64;
    let input_bytes: [u8; 29] = [
        0xab, // u8 @ 0
        0x34, 0x12, // u16 LE @ 1
        0xef, 0xbe, 0xad, 0xde, // u32 LE @ 3
        0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11, // u64 LE @ 7
        0xca, 0xfe, // u16 BE @ 15
        0xba, 0xbe, 0xfa, 0xce, // u32 BE @ 17
        0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef, // u64 BE @ 21
    ];
    let mut mem = BTreeMap::new();
    for (i, &b) in input_bytes.iter().enumerate() {
        mem.insert(in_base + i as u64, b);
    }
    let expected = eval_store_world_ssa(&prog, [in_base, out_base, 99, 0], &mut mem)
        .expect("eval reference");

    let got = bun_wasm_exec(
        &artifact.wasm_bytes,
        "mem_le_be_roundtrip",
        &[in_base, out_base, 99, 0],
        false,
        &[(in_base as usize, &input_bytes)],
        out_base as usize,
        input_bytes.len(),
    );
    assert!(!got.trapped);
    assert_eq!(got.ret_u64, expected);
    assert_eq!(got.mem_slice.as_slice(), &input_bytes);
    for (i, &b) in input_bytes.iter().enumerate() {
        assert_eq!(mem.get(&(out_base + i as u64)).copied(), Some(b));
    }
}

#[test]
fn live_bun_parity_for_loop_fnv1a_break_if_and_nested_loops() {
    let fnv_src = r#"
@pre readable_slice 0 1 1024
fn fnv1a_hash_wasm(buf.u8 %data, %len: i64, %seed: i64, %unused: i64) -> i64 {
  %prime = const 0x00000100000001b3
  %h = copy %seed
  for %i in 0..%len {
    %b = buf.load.u8 %data, %i
    %h = i64.xor %h, %b
    %h = i64.mul %h, %prime
  }
  ret %h
}
"#;
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let fnv_prog = parse_store_world_ssa(fnv_src, &reg).expect("parse fnv1a");
    let opts = WasmEmitOptions::imported_env_memory(1, Some(4)).expect("imported env.memory");
    let fnv_art = lower_store_world_to_wasm(&fnv_prog, &opts).expect("lower fnv1a");
    assert!(bun_wasm_validate(&fnv_art.wasm_bytes));

    let fnv_offset_basis = 0xcbf2_9ce4_8422_2325u64;
    let base = 0x0400u64;
    for payload in [
        b"".as_slice(),
        b"a".as_slice(),
        b"noble-lang-pcc-t2-wasm".as_slice(),
        &[0x00, 0xff, 0x80, 0x7f, 0x10, 0x0f, 0xaa, 0x55],
    ] {
        let mut mem = BTreeMap::new();
        for (i, &b) in payload.iter().enumerate() {
            mem.insert(base + i as u64, b);
        }
        let args = [base, payload.len() as u64, fnv_offset_basis, 0];
        let expected = eval_store_world_ssa(&fnv_prog, args, &mut mem).expect("eval fnv1a");
        let got = bun_wasm_exec(
            &fnv_art.wasm_bytes,
            "fnv1a_hash_wasm",
            &args,
            true,
            &[(base as usize, payload)],
            0,
            0,
        );
        assert!(!got.trapped);
        assert_eq!(got.ret_u64, expected, "FNV-1a parity mismatch for len={}", payload.len());
    }

    // Kernel with `break_if` inside `if` inside `for` loop
    let break_src = r#"
@pre readable_slice 0 1 1024
fn find_target_byte(buf.u8 %buf, %len: i64, %needle: i64, %unused: i64) -> i64 {
  %found = const 0xffffffffffffffff
  for %i in 0..%len {
    %b = buf.load.u8 %buf, %i
    %hit = i64.eq %b, %needle
    if %hit {
      %found = copy %i
      break_if %hit
    }
  }
  ret %found
}
"#;
    let break_prog = parse_store_world_ssa(break_src, &reg).expect("parse break_if");
    let def_opts = WasmEmitOptions::defined_memory(1, Some(2)).expect("defined memory");
    let break_art = lower_store_world_to_wasm(&break_prog, &def_opts).expect("lower break_if");
    assert!(bun_wasm_validate(&break_art.wasm_bytes));

    let haystack = b"hello_wasm_guard_world";
    let mut mem = BTreeMap::new();
    for (i, &b) in haystack.iter().enumerate() {
        mem.insert(base + i as u64, b);
    }
    for needle in [b'h', b'w', b'd', b'Z'] {
        let args = [base, haystack.len() as u64, u64::from(needle), 0];
        let expected = eval_store_world_ssa(&break_prog, args, &mut mem).expect("eval break_if");
        let got = bun_wasm_exec(
            &break_art.wasm_bytes,
            "find_target_byte",
            &args,
            false,
            &[(base as usize, haystack)],
            0,
            0,
        );
        assert!(!got.trapped);
        assert_eq!(got.ret_u64, expected, "break_if parity mismatch for needle={needle}");
    }

    // Nested `for` loop verifying independent count-snapshot locals
    let nested_src = r#"
fn nested_acc(%rows: i64, %cols: i64, %seed: i64, %unused: i64) -> i64 {
  %acc = copy %seed
  for %r in 0..%rows {
    for %c in 0..%cols {
      %p = i64.mul %r, %cols
      %q = i64.add %p, %c
      %acc = i64.add %acc, %q
    }
  }
  ret %acc
}
"#;
    let nested_prog = parse_store_world_ssa(nested_src, &reg).expect("parse nested");
    let nested_art = lower_store_world_to_wasm(&nested_prog, &def_opts).expect("lower nested");
    assert!(bun_wasm_validate(&nested_art.wasm_bytes));
    let mut empty_mem = BTreeMap::new();
    let nested_args = [5u64, 7, 100, 0];
    let expected_nested =
        eval_store_world_ssa(&nested_prog, nested_args, &mut empty_mem).expect("eval nested");
    let got_nested = bun_wasm_exec(
        &nested_art.wasm_bytes,
        "nested_acc",
        &nested_args,
        false,
        &[],
        0,
        0,
    );
    assert!(!got_nested.trapped);
    assert_eq!(got_nested.ret_u64, expected_nested);
}

#[test]
fn live_bun_traps_on_64_to_32_index_wrap_and_oob_linear_memory() {
    let src = r#"
@pre readable_const 0 8
fn load_u64_at(buf.u8 %base, %idx: i64, %u2: i64, %u3: i64) -> i64 {
  %v = buf.load.u64 %base, %idx
  ret %v
}
"#;
    let opts = WasmEmitOptions::defined_memory(1, Some(1)).expect("1-page memory");
    let art = lower_store_world_source_to_wasm(src, &opts).expect("lower load_u64_at");
    assert!(bun_wasm_validate(&art.wasm_bytes));

    let sentinel = 0x1122_3344_5566_7788u64.to_le_bytes();
    // Positive control: idx = 0 reads exact sentinel
    let ok = bun_wasm_exec(
        &art.wasm_bytes,
        "load_u64_at",
        &[0, 0, 0, 0],
        false,
        &[(0, &sentinel)],
        0,
        0,
    );
    assert!(!ok.trapped);
    assert_eq!(ok.ret_u64, 0x1122_3344_5566_7788u64);

    // Negative control A: idx = 2^32 (would alias to 0 under unguarded i32.wrap_i64!) MUST TRAP!
    let wrap_trap = bun_wasm_exec(
        &art.wasm_bytes,
        "load_u64_at",
        &[0, 1u64 << 32, 0, 0],
        false,
        &[(0, &sentinel)],
        0,
        0,
    );
    assert!(
        wrap_trap.trapped,
        "idx = 2^32 MUST trap fail-closed instead of wrapping to address 0"
    );

    // Negative control B: base = 2^32 MUST TRAP!
    let base_wrap_trap = bun_wasm_exec(
        &art.wasm_bytes,
        "load_u64_at",
        &[1u64 << 32, 0, 0, 0],
        false,
        &[(0, &sentinel)],
        0,
        0,
    );
    assert!(base_wrap_trap.trapped, "base = 2^32 MUST trap fail-closed");

    // Negative control C: 8-byte load straddling 64 KiB page boundary (65532 + 8 > 65536) MUST TRAP!
    let oob_trap = bun_wasm_exec(
        &art.wasm_bytes,
        "load_u64_at",
        &[65_532, 0, 0, 0],
        false,
        &[],
        0,
        0,
    );
    assert!(oob_trap.trapped, "OOB linear-memory access MUST trap fail-closed");
}

#[test]
fn negative_controls_reject_malformed_modules_and_unguarded_wrap() {
    let deny_all = WasmImportPolicy::deny_all();

    // Build a minimal valid baseline module via WasmModuleBuilder
    let mut b = WasmModuleBuilder::new(WasmImportPolicy::deny_all());
    let fidx = b
        .add_function(
            WasmFuncType {
                params: vec![WasmValType::I64],
                results: vec![WasmValType::I32],
            },
            WasmFuncBody {
                locals: vec![],
                instructions: {
                    let mut v = Vec::new();
                    emit_guarded_i32_wrap_i64(0, &mut v);
                    v.push(WasmInst::End);
                    v
                },
            },
        )
        .expect("guarded wrap function");
    b.add_export("guarded_wrap", WasmExportKind::Func, fidx)
        .expect("export guarded_wrap");
    let valid_bytes = b.build_bytes().expect("build valid baseline");
    assert!(bun_wasm_validate(&valid_bytes));

    // 1. 5th-byte ULEB128 overflow (`>= 0x10`) rejected by decoder, module validator, AND Bun!
    let overflow_uleb = [0x80u8, 0x80, 0x80, 0x80, 0x10];
    assert_eq!(
        decode_uleb128_u32(&overflow_uleb)
            .expect_err("5th byte 0x10 must fail")
            .code,
        "E_WASM_ULEB128_OVERFLOW"
    );
    let mut overflow_mod = Vec::new();
    overflow_mod.extend_from_slice(&WASM_MAGIC);
    overflow_mod.extend_from_slice(&WASM_VERSION);
    overflow_mod.push(1); // Type section id
    overflow_mod.extend_from_slice(&overflow_uleb); // overflowing section size
    assert_eq!(
        validate_wasm_module_bytes(&overflow_mod, &deny_all)
            .expect_err("module with 5th-byte ULEB128 overflow must fail")
            .code,
        "E_WASM_ULEB128_OVERFLOW"
    );
    assert!(!bun_wasm_validate(&overflow_mod));

    // 2. Bad magic rejected by both Rust validator and Bun
    let mut bad_magic = valid_bytes.clone();
    bad_magic[3] ^= 0x01;
    assert_eq!(
        validate_wasm_module_bytes(&bad_magic, &deny_all)
            .expect_err("bad magic must fail")
            .code,
        "E_WASM_BAD_MAGIC"
    );
    assert!(!bun_wasm_validate(&bad_magic));

    // 3. Bad version rejected by both Rust validator and Bun
    let mut bad_version = valid_bytes.clone();
    bad_version[4] = 0x02;
    assert_eq!(
        validate_wasm_module_bytes(&bad_version, &deny_all)
            .expect_err("bad version must fail")
            .code,
        "E_WASM_BAD_VERSION"
    );
    assert!(!bun_wasm_validate(&bad_version));

    // 4. Out-of-order sections (Function section 3 before Type section 1) rejected by both!
    let mut out_of_order = Vec::new();
    out_of_order.extend_from_slice(&WASM_MAGIC);
    out_of_order.extend_from_slice(&WASM_VERSION);
    out_of_order.extend_from_slice(&[3, 2, 1, 0]); // Function section first
    out_of_order.extend_from_slice(&[1, 4, 1, 0x60, 0, 0]); // Type section second
    assert_eq!(
        validate_wasm_module_bytes(&out_of_order, &deny_all)
            .expect_err("out-of-order sections must fail")
            .code,
        "E_WASM_OUT_OF_ORDER_SECTION"
    );
    assert!(!bun_wasm_validate(&out_of_order));

    // Duplicate section rejected by both!
    let mut dup_sec = Vec::new();
    dup_sec.extend_from_slice(&WASM_MAGIC);
    dup_sec.extend_from_slice(&WASM_VERSION);
    dup_sec.extend_from_slice(&[1, 4, 1, 0x60, 0, 0]);
    dup_sec.extend_from_slice(&[1, 4, 1, 0x60, 0, 0]);
    assert_eq!(
        validate_wasm_module_bytes(&dup_sec, &deny_all)
            .expect_err("duplicate section must fail")
            .code,
        "E_WASM_DUPLICATE_SECTION"
    );
    assert!(!bun_wasm_validate(&dup_sec));

    // 5. Undeclared / unauthorized import rejected fail-closed by BOTH builder and validator!
    let mut restricted_builder = WasmModuleBuilder::new(WasmImportPolicy::deny_all());
    let imp_err = restricted_builder
        .add_import(WasmImportEntry {
            module: "evil".to_string(),
            field: "syscall".to_string(),
            desc: WasmImportDesc::Memory(WasmMemLimits::new(1, Some(1)).expect("1 page")),
        })
        .expect_err("undeclared import must be rejected by builder");
    assert_eq!(imp_err.code, "E_WASM_UNDECLARED_IMPORT");

    let mut env_builder = WasmModuleBuilder::new(WasmImportPolicy::env_memory_only());
    env_builder
        .add_import(WasmImportEntry {
            module: "env".to_string(),
            field: "memory".to_string(),
            desc: WasmImportDesc::Memory(WasmMemLimits::new(1, Some(2)).expect("1..2 pages")),
        })
        .expect("allowed env.memory import");
    let imported_bytes = env_builder.build_bytes().expect("build imported module");
    assert!(bun_wasm_validate(&imported_bytes));
    assert_eq!(
        validate_wasm_module_bytes(&imported_bytes, &WasmImportPolicy::deny_all())
            .expect_err("imported module under deny_all policy must fail")
            .code,
        "E_WASM_UNDECLARED_IMPORT"
    );

    // 6. Unguarded `i32.wrap_i64` (0xA7) rejected by BOTH builder AND binary validator!
    let mut bad_wrap_builder = WasmModuleBuilder::new(WasmImportPolicy::deny_all());
    let wrap_err = bad_wrap_builder
        .add_function(
            WasmFuncType {
                params: vec![WasmValType::I64],
                results: vec![WasmValType::I32],
            },
            WasmFuncBody {
                locals: vec![],
                instructions: vec![WasmInst::LocalGet(0), WasmInst::I32WrapI64, WasmInst::End],
            },
        )
        .expect_err("unguarded i32.wrap_i64 must fail builder");
    assert_eq!(wrap_err.code, "E_WASM_UNGUARDED_I32_WRAP_I64");

    // Raw binary containing unguarded `local.get 0; i32.wrap_i64; end` (valid raw WASM 1.0,
    // MUST still be rejected by Noble's validate_wasm_module_bytes!)
    let raw_unguarded_wasm: Vec<u8> = vec![
        0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, // header
        0x01, 0x06, 0x01, 0x60, 0x01, 0x7e, 0x01, 0x7f, // type: (i64) -> i32
        0x03, 0x02, 0x01, 0x00, // func 0 -> type 0
        0x0a, 0x07, 0x01, 0x05, 0x00, 0x20, 0x00, 0xa7, 0x0b, // code: local.get 0; i32.wrap_i64; end
    ];
    assert!(
        bun_wasm_validate(&raw_unguarded_wasm),
        "raw unguarded wrap is syntactically valid WASM 1.0 (proving Noble's guard is strictly stronger)"
    );
    assert_eq!(
        validate_wasm_module_bytes(&raw_unguarded_wasm, &deny_all)
            .expect_err("Noble validator MUST reject unguarded i32.wrap_i64")
            .code,
        "E_WASM_UNGUARDED_I32_WRAP_I64"
    );

    // 7. Linear memory > 65536 pages rejected by builder, validator, AND Bun!
    let mut oob_mem_mod = Vec::new();
    oob_mem_mod.extend_from_slice(&WASM_MAGIC);
    oob_mem_mod.extend_from_slice(&WASM_VERSION);
    let mut mem_payload = vec![0x01, 0x00]; // 1 memory, min-only
    encode_uleb128_u32(WASM_MAX_PAGES + 1, &mut mem_payload);
    oob_mem_mod.push(5); // Memory section
    encode_uleb128_u32(mem_payload.len() as u32, &mut oob_mem_mod);
    oob_mem_mod.extend_from_slice(&mem_payload);
    assert_eq!(
        validate_wasm_module_bytes(&oob_mem_mod, &deny_all)
            .expect_err("65537 pages must fail closed")
            .code,
        "E_WASM_MEMORY_PAGES_EXCEEDED"
    );
    assert!(!bun_wasm_validate(&oob_mem_mod));
}
