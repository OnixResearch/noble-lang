#![forbid(unsafe_code)]
//! Comprehensive Rust WASM Module Lowering + Verus `wasm_interp_core` vs Live Bun 1.3.10
//! Bit-Exact Differential Parity & Negative Control Suite (`r[WASMCT-RUST-01]`, `r[METAAUD-WASM-01]`).
//!
//! Verifies 100% of `tools/noble-wasm-unikernel/` `.nssa` kernels:
//! 1. `kernels/bytes_eq.nssa`
//! 2. `kernels/fnv1a_hash_u8.nssa`
//! 3. `kernels/k1_resp_ctrl_scan.nssa`
//! 4. `kernels/resp_index_lf.nssa`
//! 5. `kernels/rfc1071_cksum_u8.nssa`
//! 6. Combined multi-function module (`noble-kernels.wasm`, all 5 exports)
//! 7. `join/mandelbrot.nssa` (`mandelbrot_tile`)
//! 8. `demos/game/noble_snake.nssa` (`snake_init`, `snake_tick`)
//! 9. `demos/rwkv/rwkv_tiny.nssa` (`rwkv_reset`, `rwkv_step`)
//! 10. `pure-noble-mvp/pure_unikernel.nssa` (`unikernel_init`, `unikernel_on_eth_frame`)

use std::path::PathBuf;
use std::process::Command;

use noble_lower::wasm_emit::{
    compile_nssa_module_sources_to_wasm, compile_nssa_module_to_wasm,
    compile_nssa_module_with_policy, decode_uleb128_u32, validate_wasm_module_bytes,
    WasmEmitOptions, WasmImportPolicy, WasmResidualAssumption, WASM_MAGIC, WASM_VERSION,
};
use noble_pcc_elf_core::tcb_parsers::wasm_interp_core::{
    check_guarded_i32_wrap_i64_ops, decode_uleb128_u32_core, decode_wasm_body_ops,
    exec_wasm_ops_bounded, find_exported_func_core, init_func_locals_from_body,
    lookup_code_body_span_core, skip_code_body_locals_prefix, validate_wasm_module_core,
    WasmCoreOp, WasmCoreVal, WasmCtrlFrame, WasmCtrlKind, WasmCtrlTarget,
    WasmImportAllowlistPolicy, WasmInterpError, WASM_CORE_PAGE_SIZE,
};
use noble_ssa::identity::VerificationTier;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn read_wasm_unikernel_file(rel: &str) -> String {
    let p = repo_root().join("tools/noble-wasm-unikernel").join(rel);
    std::fs::read_to_string(&p)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", p.display()))
}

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
    assert!(hex.len().is_multiple_of(2));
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
        "bun validate failed: stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim() == "VALID"
}

#[derive(Debug, Clone)]
enum JsArg {
    I32(u32),
    I64(i64),
}

impl JsArg {
    fn to_core(&self) -> WasmCoreVal {
        match *self {
            Self::I32(v) => WasmCoreVal::I32(v),
            Self::I64(v) => WasmCoreVal::I64(v as u64),
        }
    }

    fn to_json(&self) -> serde_json::Value {
        match *self {
            Self::I32(v) => serde_json::json!({ "kind": "i32", "val": v.to_string() }),
            Self::I64(v) => serde_json::json!({ "kind": "i64", "val": v.to_string() }),
        }
    }
}

#[derive(Debug)]
struct ExecOutcomePair {
    trapped: bool,
    ret_i64: i64,
    mem_slice: Vec<u8>,
}

fn run_in_bun(
    wasm_bytes: &[u8],
    fn_name: &str,
    args: &[JsArg],
    mem_pages: u32,
    import_env_memory: bool,
    init_writes: &[(usize, &[u8])],
    read_base: usize,
    read_len: usize,
) -> ExecOutcomePair {
    let bun = resolve_bun_bin();
    let payload = serde_json::json!({
        "wasm_hex": hex_encode(wasm_bytes),
        "fn_name": fn_name,
        "args": args.iter().map(JsArg::to_json).collect::<Vec<_>>(),
        "mem_pages": mem_pages,
        "import_env_memory": import_env_memory,
        "writes": init_writes.iter().map(|(off, d)| serde_json::json!({
            "off": off,
            "hex": hex_encode(d),
        })).collect::<Vec<_>>(),
        "read_base": read_base,
        "read_len": read_len,
    })
    .to_string();

    let script = r#"
const req = JSON.parse(process.argv[1]);
const hex = req.wasm_hex;
const bytes = new Uint8Array(hex.length / 2);
for (let i = 0; i < bytes.length; i++) {
  bytes[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
}
if (!WebAssembly.validate(bytes)) {
  throw new Error("WebAssembly.validate failed");
}
const imports = {};
let mem = null;
if (req.import_env_memory) {
  mem = new WebAssembly.Memory({ initial: req.mem_pages });
  imports.env = { memory: mem };
}
const inst = new WebAssembly.Instance(new WebAssembly.Module(bytes), imports);
if (!mem) mem = inst.exports.memory;
const u8 = new Uint8Array(mem.buffer);
for (const w of req.writes) {
  for (let i = 0; i < w.hex.length / 2; i++) {
    u8[w.off + i] = parseInt(w.hex.slice(i * 2, i * 2 + 2), 16);
  }
}
const callArgs = req.args.map((a) => a.kind === "i32" ? (Number(a.val) | 0) : BigInt.asIntN(64, BigInt(a.val)));
const fn = inst.exports[req.fn_name];
if (typeof fn !== "function") throw new Error("missing export " + req.fn_name);
try {
  const ret = BigInt.asIntN(64, BigInt(fn(...callArgs)));
  let memHex = "";
  for (let i = 0; i < req.read_len; i++) {
    memHex += u8[req.read_base + i].toString(16).padStart(2, "0");
  }
  console.log(JSON.stringify({ trapped: false, ret_i64: ret.toString(), mem_hex: memHex }));
} catch (err) {
  console.log(JSON.stringify({ trapped: true, error: String(err) }));
}
"#;

    let out = Command::new(&bun)
        .arg("-e")
        .arg(script)
        .arg(&payload)
        .output()
        .expect("bun exec failed");
    assert!(
        out.status.success(),
        "bun exec harness failed: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let parsed: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("valid JSON from bun");
    if parsed["trapped"].as_bool().expect("trapped bool") {
        return ExecOutcomePair {
            trapped: true,
            ret_i64: 0,
            mem_slice: Vec::new(),
        };
    }
    let ret_i64: i64 = parsed["ret_i64"]
        .as_str()
        .expect("ret_i64")
        .parse()
        .expect("i64");
    let mem_slice = hex_decode(parsed["mem_hex"].as_str().expect("mem_hex"));
    ExecOutcomePair {
        trapped: false,
        ret_i64,
        mem_slice,
    }
}

/// Execute an exported function inside the Verus-verified `#![no_std]` `wasm_interp_core`
/// with zero host JIT!
fn run_in_verus_interp(
    wasm_bytes: &[u8],
    policy: WasmImportAllowlistPolicy,
    fn_name: &str,
    args: &[JsArg],
    mem_pages: u32,
    init_writes: &[(usize, &[u8])],
    read_base: usize,
    read_len: usize,
    fuel: u64,
) -> Result<ExecOutcomePair, WasmInterpError> {
    let summary = validate_wasm_module_core(wasm_bytes, policy)?;
    // Verify EVERY code body in the module passes guarded `i32.wrap_i64`!
    for cidx in 0..(summary.code_count as usize) {
        let (cs, ce) = lookup_code_body_span_core(wasm_bytes, policy, cidx)?;
        let body_bytes = &wasm_bytes[cs..ce];
        let expr_off = skip_code_body_locals_prefix(body_bytes)?;
        let expr = &body_bytes[expr_off..];
        let cap = expr.len().saturating_add(16);
        let mut ops = vec![WasmCoreOp::Nop; cap];
        let mut tgts = vec![
            WasmCtrlTarget {
                has_else: false,
                else_pc: 0,
                end_pc: 0,
            };
            cap
        ];
        let count = decode_wasm_body_ops(expr, &mut ops, &mut tgts)?;
        check_guarded_i32_wrap_i64_ops(&ops, count)?;
    }

    let meta = find_exported_func_core(wasm_bytes, policy, fn_name.as_bytes())?;
    let body_bytes = &wasm_bytes[meta.code_body_start..meta.code_body_end];
    let core_args: Vec<WasmCoreVal> = args.iter().map(JsArg::to_core).collect();
    let mut locals = vec![WasmCoreVal::I64(0); 2048];
    let (num_locals, expr_off) = init_func_locals_from_body(&meta, body_bytes, &core_args, &mut locals)?;
    let expr = &body_bytes[expr_off..];
    let cap = expr.len().saturating_add(16);
    let mut ops = vec![WasmCoreOp::Nop; cap];
    let mut tgts = vec![
        WasmCtrlTarget {
            has_else: false,
            else_pc: 0,
            end_pc: 0,
        };
        cap
    ];
    let ops_len = decode_wasm_body_ops(expr, &mut ops, &mut tgts)?;

    let mut mem = vec![0u8; (mem_pages as usize) * (WASM_CORE_PAGE_SIZE as usize)];
    for &(off, data) in init_writes {
        mem[off..off + data.len()].copy_from_slice(data);
    }
    let mut val_stack = vec![WasmCoreVal::I64(0); 256];
    let mut ctrl_stack = vec![
        WasmCtrlFrame {
            kind: WasmCtrlKind::Block,
            start_pc: 0,
            end_pc: 0,
            stack_height: 0,
            has_result: false,
            result_is_i64: false,
        };
        128
    ];

    let outcome = exec_wasm_ops_bounded(
        &ops,
        &tgts,
        ops_len,
        &mut locals,
        num_locals,
        &mut val_stack,
        &mut ctrl_stack,
        &mut mem,
        mem_pages,
        fuel,
        true,
    )?;
    let WasmCoreVal::I64(ret_u64) = outcome.result else {
        return Err(WasmInterpError::TypeMismatch);
    };
    let mem_slice = if read_len > 0 {
        mem[read_base..read_base + read_len].to_vec()
    } else {
        Vec::new()
    };
    Ok(ExecOutcomePair {
        trapped: false,
        ret_i64: ret_u64 as i64,
        mem_slice,
    })
}

fn assert_bun_and_verus_parity(
    label: &str,
    wasm_bytes: &[u8],
    policy: WasmImportAllowlistPolicy,
    fn_name: &str,
    args: &[JsArg],
    mem_pages: u32,
    import_env_memory: bool,
    init_writes: &[(usize, &[u8])],
    read_base: usize,
    read_len: usize,
    fuel: u64,
) -> ExecOutcomePair {
    let bun_res = run_in_bun(
        wasm_bytes,
        fn_name,
        args,
        mem_pages,
        import_env_memory,
        init_writes,
        read_base,
        read_len,
    );
    let verus_res = run_in_verus_interp(
        wasm_bytes,
        policy,
        fn_name,
        args,
        mem_pages,
        init_writes,
        read_base,
        read_len,
        fuel,
    );
    match verus_res {
        Ok(v) => {
            assert!(
                !bun_res.trapped,
                "{label}: Bun trapped but Verus interpreter returned {}",
                v.ret_i64
            );
            assert_eq!(
                v.ret_i64, bun_res.ret_i64,
                "{label}: Verus interpreter vs Bun return value mismatch!"
            );
            assert_eq!(
                v.mem_slice, bun_res.mem_slice,
                "{label}: Verus interpreter vs Bun linear memory mismatch!"
            );
            v
        }
        Err(err) => {
            assert!(
                bun_res.trapped,
                "{label}: Verus interpreter returned {err:?} but Bun succeeded with {}",
                bun_res.ret_i64
            );
            ExecOutcomePair {
                trapped: true,
                ret_i64: 0,
                mem_slice: Vec::new(),
            }
        }
    }
}

#[test]
fn compile_and_parity_all_five_core_kernels_and_combined_bundle() {
    let opts = WasmEmitOptions::imported_env_memory(1, None).expect("env.memory opts");
    let kernel_files = [
        ("kernels/k1_resp_ctrl_scan.nssa", "resp_wire_ctrl_scan"),
        ("kernels/resp_index_lf.nssa", "resp_index_lf"),
        ("kernels/fnv1a_hash_u8.nssa", "fnv1a_hash_u8"),
        ("kernels/rfc1071_cksum_u8.nssa", "rfc1071_cksum_u8"),
        ("kernels/bytes_eq.nssa", "bytes_eq"),
    ];

    let mut sources = Vec::new();
    for (file, export_name) in kernel_files {
        let src = read_wasm_unikernel_file(file);
        let art = compile_nssa_module_to_wasm(&src, &opts)
            .unwrap_or_else(|e| panic!("failed compiling {file}: {e}"));
        assert_eq!(art.metadata.verification_tier, VerificationTier::T2PortableBytecode);
        assert!(art.metadata.host_wasm_jit_outside_lean_tcb);
        assert!(art
            .metadata
            .residual_assumptions
            .contains(&WasmResidualAssumption::HostWasmJitOutsideLeanTcb));
        assert_eq!(art.metadata.exports, vec![export_name.to_string()]);
        assert!(bun_wasm_validate(&art.wasm_bytes), "{file} failed Bun WebAssembly.validate");
        validate_wasm_module_core(&art.wasm_bytes, WasmImportAllowlistPolicy::EnvMemoryOnly)
            .unwrap_or_else(|e| panic!("{file} failed Verus module validator: {e:?}"));
        sources.push(src);
    }

    // Combined multi-function module (`noble-kernels.wasm`, all 5 exports)
    let src_refs: Vec<&str> = sources.iter().map(String::as_str).collect();
    let combined = compile_nssa_module_sources_to_wasm(&src_refs, &opts)
        .expect("compile combined 5-kernel module");
    assert_eq!(
        combined.metadata.exports,
        vec![
            "resp_wire_ctrl_scan",
            "resp_index_lf",
            "fnv1a_hash_u8",
            "rfc1071_cksum_u8",
            "bytes_eq",
        ]
    );
    assert!(bun_wasm_validate(&combined.wasm_bytes));

    // Bit-exact differential parity (Bun 1.3.10 == Verus wasm_interp_core) on ALL 5 exports!
    let resp_msg = b"*3\r\n$3\r\nSET\r\n$3\r\nfoo\r\n$3\r\nbar\r\n";
    let k1 = assert_bun_and_verus_parity(
        "resp_wire_ctrl_scan",
        &combined.wasm_bytes,
        WasmImportAllowlistPolicy::EnvMemoryOnly,
        "resp_wire_ctrl_scan",
        &[JsArg::I32(0x1000), JsArg::I32(0x2000), JsArg::I64(resp_msg.len() as i64)],
        1,
        true,
        &[(0x1000, resp_msg)],
        0x2000,
        8,
        500_000,
    );
    assert_eq!(k1.ret_i64, 18); // '*', 3x'$', 7x'\r', 7x'\n' = 18

    let k2 = assert_bun_and_verus_parity(
        "resp_index_lf",
        &combined.wasm_bytes,
        WasmImportAllowlistPolicy::EnvMemoryOnly,
        "resp_index_lf",
        &[
            JsArg::I32(0x1000),
            JsArg::I32(0x2000),
            JsArg::I64(resp_msg.len() as i64),
            JsArg::I64(16),
        ],
        1,
        true,
        &[(0x1000, resp_msg)],
        0x2000,
        56,
        500_000,
    );
    assert_eq!(k2.ret_i64, 7);

    let k3 = assert_bun_and_verus_parity(
        "fnv1a_hash_u8",
        &combined.wasm_bytes,
        WasmImportAllowlistPolicy::EnvMemoryOnly,
        "fnv1a_hash_u8",
        &[JsArg::I32(0x1000), JsArg::I64(resp_msg.len() as i64)],
        1,
        true,
        &[(0x1000, resp_msg)],
        0,
        0,
        500_000,
    );
    assert_ne!(k3.ret_i64, 0);

    let ip_hdr: [u8; 20] = [
        0x45, 0x00, 0x00, 0x3c, 0x1c, 0x46, 0x40, 0x00, 0x40, 0x06,
        0x00, 0x00, 0xac, 0x10, 0x0a, 0x63, 0xac, 0x10, 0x0a, 0x0c,
    ];
    let k4 = assert_bun_and_verus_parity(
        "rfc1071_cksum_u8",
        &combined.wasm_bytes,
        WasmImportAllowlistPolicy::EnvMemoryOnly,
        "rfc1071_cksum_u8",
        &[JsArg::I32(0x1000), JsArg::I64(20), JsArg::I64(0)],
        1,
        true,
        &[(0x1000, &ip_hdr)],
        0,
        0,
        500_000,
    );
    assert_eq!(k4.ret_i64, 0xb1e6);

    let k5_eq = assert_bun_and_verus_parity(
        "bytes_eq_same",
        &combined.wasm_bytes,
        WasmImportAllowlistPolicy::EnvMemoryOnly,
        "bytes_eq",
        &[JsArg::I32(0x1000), JsArg::I32(0x2000), JsArg::I64(11)],
        1,
        true,
        &[(0x1000, b"noble-pcc!!"), (0x2000, b"noble-pcc!!")],
        0,
        0,
        500_000,
    );
    assert_eq!(k5_eq.ret_i64, 1);

    let k5_ne = assert_bun_and_verus_parity(
        "bytes_eq_diff",
        &combined.wasm_bytes,
        WasmImportAllowlistPolicy::EnvMemoryOnly,
        "bytes_eq",
        &[JsArg::I32(0x1000), JsArg::I32(0x2000), JsArg::I64(11)],
        1,
        true,
        &[(0x1000, b"noble-pcc!!"), (0x2000, b"noble-pcc!?")],
        0,
        0,
        500_000,
    );
    assert_eq!(k5_ne.ret_i64, 0);
}

#[test]
fn compile_and_parity_mandelbrot_snake_rwkv_and_pure_unikernel() {
    // 1. Mandelbrot (`join/mandelbrot.nssa`)
    let mandel_src = read_wasm_unikernel_file("join/mandelbrot.nssa");
    let mandel_opts = WasmEmitOptions::imported_env_memory(2, None).expect("2-page env.memory");
    let mandel_art = compile_nssa_module_to_wasm(&mandel_src, &mandel_opts).expect("compile mandelbrot");
    assert_eq!(mandel_art.metadata.exports, vec!["mandelbrot_tile"]);
    assert!(bun_wasm_validate(&mandel_art.wasm_bytes));

    let mut mandel_params = Vec::new();
    for v in [-131072i64, -78643, 384, 491, 8, 8, 12, 0] {
        mandel_params.extend_from_slice(&v.to_le_bytes());
    }
    let m_res = assert_bun_and_verus_parity(
        "mandelbrot_tile_8x8",
        &mandel_art.wasm_bytes,
        WasmImportAllowlistPolicy::EnvMemoryOnly,
        "mandelbrot_tile",
        &[JsArg::I32(0), JsArg::I32(256)],
        2,
        true,
        &[(0, &mandel_params)],
        256,
        8 * 8 * 4,
        2_000_000,
    );
    assert!(m_res.ret_i64 > 0);

    // 2. Noble Snake (`demos/game/noble_snake.nssa`, 2 exports: snake_init + snake_tick)
    let snake_src = read_wasm_unikernel_file("demos/game/noble_snake.nssa");
    let snake_opts = WasmEmitOptions::imported_env_memory(1, None).expect("1-page env.memory");
    let snake_art = compile_nssa_module_to_wasm(&snake_src, &snake_opts).expect("compile snake");
    assert_eq!(snake_art.metadata.exports, vec!["snake_init", "snake_tick"]);
    assert!(bun_wasm_validate(&snake_art.wasm_bytes));

    let s_init = assert_bun_and_verus_parity(
        "snake_init",
        &snake_art.wasm_bytes,
        WasmImportAllowlistPolicy::EnvMemoryOnly,
        "snake_init",
        &[JsArg::I32(0), JsArg::I32(8192), JsArg::I64(42)],
        1,
        true,
        &[],
        0,
        128,
        5_000_000,
    );
    // Initial packed status: length=3 (<<16), dir=4 (<<49)
    assert_eq!(s_init.ret_i64, (3i64 << 16) | (4i64 << 49));

    // 3. Tiny RWKV (`demos/rwkv/rwkv_tiny.nssa`, 2 exports: rwkv_reset + rwkv_step)
    let rwkv_src = read_wasm_unikernel_file("demos/rwkv/rwkv_tiny.nssa");
    let rwkv_opts = WasmEmitOptions::imported_env_memory(4, None).expect("4-page env.memory");
    let rwkv_art = compile_nssa_module_to_wasm(&rwkv_src, &rwkv_opts).expect("compile rwkv");
    assert_eq!(rwkv_art.metadata.exports, vec!["rwkv_reset", "rwkv_step"]);
    assert!(bun_wasm_validate(&rwkv_art.wasm_bytes));

    let r_reset = assert_bun_and_verus_parity(
        "rwkv_reset",
        &rwkv_art.wasm_bytes,
        WasmImportAllowlistPolicy::EnvMemoryOnly,
        "rwkv_reset",
        &[JsArg::I32(0x1000), JsArg::I64(4), JsArg::I64(8)],
        4,
        true,
        &[],
        0x1000,
        40 * 8,
        1_000_000,
    );
    assert_eq!(r_reset.ret_i64, 40);

    // Run rwkv_step with small dim=4, vocab=8 and synthetic weights
    let mut weights = Vec::new();
    for idx in 0..256i64 {
        let w = ((idx * 17) % 64) - 32;
        weights.extend_from_slice(&w.to_le_bytes());
    }
    let _r_step = assert_bun_and_verus_parity(
        "rwkv_step_d4_v8",
        &rwkv_art.wasm_bytes,
        WasmImportAllowlistPolicy::EnvMemoryOnly,
        "rwkv_step",
        &[
            JsArg::I32(0x0000),
            JsArg::I32(0x4000),
            JsArg::I64(3),
            JsArg::I64(4),
            JsArg::I64(8),
        ],
        4,
        true,
        &[(0x0000, &weights)],
        0x4000,
        40 * 8,
        5_000_000,
    );

    // 4. Pure-Noble Browser WASM Unikernel (`pure-noble-mvp/pure_unikernel.nssa`)
    let uni_src = read_wasm_unikernel_file("pure-noble-mvp/pure_unikernel.nssa");
    let uni_opts = WasmEmitOptions::imported_env_memory(4, None).expect("4-page env.memory");
    let uni_art = compile_nssa_module_to_wasm(&uni_src, &uni_opts).expect("compile pure_unikernel");
    assert!(uni_art.metadata.exports.contains(&"unikernel_init".to_string()));
    assert!(uni_art
        .metadata
        .exports
        .contains(&"unikernel_on_eth_frame".to_string()));
    assert!(bun_wasm_validate(&uni_art.wasm_bytes));

    let u_init = assert_bun_and_verus_parity(
        "unikernel_init",
        &uni_art.wasm_bytes,
        WasmImportAllowlistPolicy::EnvMemoryOnly,
        "unikernel_init",
        &[JsArg::I32(0)],
        4,
        true,
        &[],
        0,
        24,
        5_000_000,
    );
    assert_eq!(u_init.ret_i64, 0);
    // Magic word[0] == "NOBLESSA" (0x4e4f424c45535341)
    assert_eq!(
        u64::from_le_bytes(u_init.mem_slice[0..8].try_into().expect("8 bytes")),
        0x4e4f_424c_4553_5341
    );

    // Also test ARP request handling through BOTH Bun and Verus interpreter!
    let mut world_mem = vec![0u8; 2112 * 8];
    world_mem[0..8].copy_from_slice(&0x4e4f_424c_4553_5341u64.to_le_bytes());
    world_mem[8..16].copy_from_slice(&0x0000_5254_004e_4f42u64.to_le_bytes());
    world_mem[16..24].copy_from_slice(&0x0a00_020fu64.to_le_bytes()); // 10.0.2.15
    // 42-byte Ethernet + ARP request for 10.0.2.15 from 10.0.2.2
    let arp_req: [u8; 42] = [
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, // dst broadcast
        0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff, // src MAC
        0x08, 0x06, // EtherType ARP
        0x00, 0x01, 0x08, 0x00, 6, 4, 0x00, 0x01, // ARP request
        0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff, // SHA
        10, 0, 2, 2, // SPA
        0, 0, 0, 0, 0, 0, // THA
        10, 0, 2, 15, // TPA = 10.0.2.15
    ];
    let arp_res = assert_bun_and_verus_parity(
        "unikernel_on_eth_frame_arp",
        &uni_art.wasm_bytes,
        WasmImportAllowlistPolicy::EnvMemoryOnly,
        "unikernel_on_eth_frame",
        &[
            JsArg::I32(0),
            JsArg::I32(0x10000),
            JsArg::I64(42),
            JsArg::I32(0x11000),
            JsArg::I64(1500),
        ],
        4,
        true,
        &[(0, &world_mem), (0x10000, &arp_req)],
        0x11000,
        42,
        5_000_000,
    );
    assert_eq!(arp_res.ret_i64, 42);
    assert_eq!(&arp_res.mem_slice[0..6], &[0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff]);
    assert_eq!(&arp_res.mem_slice[20..22], &[0x00, 0x02]); // ARP Reply
}

#[test]
fn negative_controls_64_to_32_wrap_multi_acc_uleb_overflow_rogue_import_and_fuel() {
    let opts = WasmEmitOptions::imported_env_memory(1, None).expect("1-page env.memory");

    // 1. slice.load with idx = 0x20000000 MUST return 0 (no 64->32 wrap to index 0)
    let slice_load_src = r#"
fn test_slice_wrap(buf %b, %len: i64, %idx: i64) -> i64 {
  %s = slice.view %b, 0, %len
  %v = slice.load %s, %idx
  ret %v
}
"#;
    let c1 = compile_nssa_module_to_wasm(slice_load_src, &opts).expect("compile slice_load");
    assert!(bun_wasm_validate(&c1.wasm_bytes));
    let sentinel = 0x1122_3344_5566_7788u64.to_le_bytes();
    let ok1 = assert_bun_and_verus_parity(
        "slice_load_in_bounds",
        &c1.wasm_bytes,
        WasmImportAllowlistPolicy::EnvMemoryOnly,
        "test_slice_wrap",
        &[JsArg::I32(0), JsArg::I64(0x3000_0000), JsArg::I64(0)],
        1,
        true,
        &[(0, &sentinel)],
        0,
        0,
        100_000,
    );
    assert_eq!(ok1.ret_i64 as u64, 0x1122_3344_5566_7788u64);
    let wrap1 = assert_bun_and_verus_parity(
        "slice_load_wrap_blocked",
        &c1.wasm_bytes,
        WasmImportAllowlistPolicy::EnvMemoryOnly,
        "test_slice_wrap",
        &[JsArg::I32(0), JsArg::I64(0x3000_0000), JsArg::I64(0x2000_0000)],
        1,
        true,
        &[(0, &sentinel)],
        0,
        0,
        100_000,
    );
    assert_eq!(wrap1.ret_i64, 0);

    // 2. slice.store with idx = 0x20000000 MUST NOT wrap and overwrite mem[0]
    let slice_store_src = r#"
fn test_slice_store_wrap(buf %b, %len: i64, %idx: i64, %val: i64) -> i64 {
  %s = slice.view %b, 0, %len
  slice.store %s, %idx, %val
  %v = buf.load %b, 0
  ret %v
}
"#;
    let c2 = compile_nssa_module_to_wasm(slice_store_src, &opts).expect("compile slice_store");
    let orig = 0x1234_5678_9abc_def0u64.to_le_bytes();
    let res2 = assert_bun_and_verus_parity(
        "slice_store_wrap_blocked",
        &c2.wasm_bytes,
        WasmImportAllowlistPolicy::EnvMemoryOnly,
        "test_slice_store_wrap",
        &[
            JsArg::I32(0),
            JsArg::I64(0x3000_0000),
            JsArg::I64(0x2000_0000),
            JsArg::I64(0xdead_beef),
        ],
        1,
        true,
        &[(0, &orig)],
        0,
        0,
        100_000,
    );
    assert_eq!(res2.ret_i64 as u64, 0x1234_5678_9abc_def0u64);

    // 3. slice.view with off = 0x20000000 MUST trap fail-closed in BOTH Bun and Verus!
    let slice_view_src = r#"
fn test_view_wrap(buf %b, %off: i64) -> i64 {
  %s = slice.view %b, %off, 1
  %v = slice.load %s, 0
  ret %v
}
"#;
    let c3 = compile_nssa_module_to_wasm(slice_view_src, &opts).expect("compile slice_view");
    let res3 = assert_bun_and_verus_parity(
        "slice_view_wrap_traps",
        &c3.wasm_bytes,
        WasmImportAllowlistPolicy::EnvMemoryOnly,
        "test_view_wrap",
        &[JsArg::I32(0), JsArg::I64(0x2000_0000)],
        1,
        true,
        &[(0, &sentinel)],
        0,
        0,
        100_000,
    );
    assert!(res3.trapped);

    // 4. buf.load with idx = 0x20000000 MUST trap fail-closed in BOTH Bun and Verus!
    let buf_load_src = r#"
fn test_buf_wrap(buf %b, %idx: i64) -> i64 {
  %v = buf.load %b, %idx
  ret %v
}
"#;
    let c4 = compile_nssa_module_to_wasm(buf_load_src, &opts).expect("compile buf_load");
    let res4 = assert_bun_and_verus_parity(
        "buf_load_wrap_traps",
        &c4.wasm_bytes,
        WasmImportAllowlistPolicy::EnvMemoryOnly,
        "test_buf_wrap",
        &[JsArg::I32(0), JsArg::I64(0x2000_0000)],
        1,
        true,
        &[(0, &sentinel)],
        0,
        0,
        100_000,
    );
    assert!(res4.trapped);

    // 5. Negative slice.view offset/len clamps to safe empty {off=0, len=0}
    let neg_slice_src = r#"
fn test_slice_neg(buf.u8 %b, %off: i64, %len: i64) -> i64 {
  %s = slice.view.u8 %b, %off, %len
  %n = slice.len.u8 %s
  %v = slice.load.u8 %s, 0
  slice.store.u8 %s, 0, 7
  %m = buf.load.u8 %b, 0
  %r = i64.add %n, %v
  %q = i64.add %r, %m
  ret %q
}
"#;
    let c5 = compile_nssa_module_to_wasm(neg_slice_src, &opts).expect("compile neg_slice");
    for (off, len) in [(0i64, -1i64), (-1, 4), (-1, -4)] {
        let r = assert_bun_and_verus_parity(
            "neg_slice_clamp",
            &c5.wasm_bytes,
            WasmImportAllowlistPolicy::EnvMemoryOnly,
            "test_slice_neg",
            &[JsArg::I32(0), JsArg::I64(off), JsArg::I64(len)],
            1,
            true,
            &[(0, &[9u8])],
            0,
            1,
            100_000,
        );
        assert_eq!(r.ret_i64, 9);
        assert_eq!(r.mem_slice, vec![9u8]);
    }

    // 6. Multi-accumulator iterate rejected with E_UNSUPPORTED_MULTI_ACCUMULATOR
    let multi_acc_src = r#"
fn bad_multi(%n: i64) -> i64 {
  %r = iterate %n (%i, %a = 0, %b = 1) {
    %next = i64.add %a, %b
    yield %next
  }
  ret %r
}
"#;
    let err = compile_nssa_module_to_wasm(multi_acc_src, &opts)
        .expect_err("multi-accumulator iterate must fail closed");
    assert_eq!(err.code, "E_UNSUPPORTED_MULTI_ACCUMULATOR");

    // 7. 5th-byte ULEB128 overflow (`20 80 80 80 80 10 0b`) rejected by ALL 3 layers!
    let bad_seq: [u8; 7] = [0x20, 0x80, 0x80, 0x80, 0x80, 0x10, 0x0b];
    assert_eq!(
        decode_uleb128_u32(&bad_seq[1..])
            .expect_err("wasm_emit must reject 5th byte 0x10")
            .code,
        "E_WASM_ULEB128_OVERFLOW"
    );
    assert_eq!(
        decode_uleb128_u32_core(&bad_seq, 1),
        Err(WasmInterpError::Uleb128Overflow)
    );
    let mut bad_wasm = Vec::new();
    bad_wasm.extend_from_slice(&WASM_MAGIC);
    bad_wasm.extend_from_slice(&WASM_VERSION);
    bad_wasm.push(0x02);
    bad_wasm.extend_from_slice(&bad_seq[1..]);
    assert!(!bun_wasm_validate(&bad_wasm));
    assert_eq!(
        validate_wasm_module_bytes(&bad_wasm, &WasmImportPolicy::deny_all())
            .expect_err("wasm_emit validator must reject 5th byte overflow")
            .code,
        "E_WASM_ULEB128_OVERFLOW"
    );
    assert_eq!(
        validate_wasm_module_core(&bad_wasm, WasmImportAllowlistPolicy::DenyAll),
        Err(WasmInterpError::Uleb128Overflow)
    );

    // 8. Rogue import policy rejection
    let err_imp = compile_nssa_module_with_policy(
        buf_load_src,
        &opts,
        &WasmImportPolicy::deny_all(),
    )
    .expect_err("env.memory import under deny_all policy must fail closed");
    assert_eq!(err_imp.code, "E_WASM_UNDECLARED_IMPORT");
    assert_eq!(
        validate_wasm_module_core(&c4.wasm_bytes, WasmImportAllowlistPolicy::DenyAll),
        Err(WasmInterpError::UnauthorizedImport)
    );

    // 9. Verus interpreter fuel-exhaustion trap (`OutOfFuel`)
    let fnv_src = read_wasm_unikernel_file("kernels/fnv1a_hash_u8.nssa");
    let fnv_art = compile_nssa_module_to_wasm(&fnv_src, &opts).expect("compile fnv1a");
    let oob_fuel = run_in_verus_interp(
        &fnv_art.wasm_bytes,
        WasmImportAllowlistPolicy::EnvMemoryOnly,
        "fnv1a_hash_u8",
        &[JsArg::I32(0), JsArg::I64(1000)],
        1,
        &[],
        0,
        0,
        15, // tiny fuel budget
    );
    assert_eq!(oob_fuel.expect_err("tiny fuel must trap"), WasmInterpError::OutOfFuel);
}

#[test]
fn precompiled_wasm_unikernel_artifacts_match_rust_emitter() {
    let write_mode = std::env::var("NOBLE_WRITE_PRECOMPILED_WASM").as_deref() == Ok("1");
    let base = repo_root().join("tools/noble-wasm-unikernel");

    let single_targets: &[(&str, &str, u32)] = &[
        ("kernels/k1_resp_ctrl_scan.nssa", "kernels/k1_resp_ctrl_scan.wasm", 1),
        ("kernels/resp_index_lf.nssa", "kernels/resp_index_lf.wasm", 1),
        ("kernels/fnv1a_hash_u8.nssa", "kernels/fnv1a_hash_u8.wasm", 1),
        ("kernels/rfc1071_cksum_u8.nssa", "kernels/rfc1071_cksum_u8.wasm", 1),
        ("kernels/bytes_eq.nssa", "kernels/bytes_eq.wasm", 1),
        ("join/mandelbrot.nssa", "kernels/mandelbrot.wasm", 2),
        ("demos/game/noble_snake.nssa", "demos/game/noble_snake.wasm", 1),
        ("demos/rwkv/rwkv_tiny.nssa", "demos/rwkv/rwkv_tiny.wasm", 4),
        ("pure-noble-mvp/pure_unikernel.nssa", "pure-noble-mvp/pure-noble-unikernel.wasm", 4),
    ];

    let mut kernel_sources = Vec::new();
    for &(src_rel, wasm_rel, min_pages) in single_targets {
        let src = read_wasm_unikernel_file(src_rel);
        if src_rel.starts_with("kernels/") {
            kernel_sources.push(src.clone());
        }
        let opts = WasmEmitOptions::imported_env_memory(min_pages, None).expect("env.memory opts");
        let art = compile_nssa_module_to_wasm(&src, &opts)
            .unwrap_or_else(|e| panic!("failed compiling {src_rel}: {e}"));
        assert!(bun_wasm_validate(&art.wasm_bytes), "{wasm_rel} invalid in Bun");
        let out_path = base.join(wasm_rel);
        if write_mode {
            std::fs::write(&out_path, &art.wasm_bytes)
                .unwrap_or_else(|e| panic!("failed writing {}: {e}", out_path.display()));
        } else {
            let committed = std::fs::read(&out_path)
                .unwrap_or_else(|e| panic!("missing precompiled {}: {e}", out_path.display()));
            assert_eq!(
                committed, art.wasm_bytes,
                "precompiled {wasm_rel} drifted from Rust noble_lower::wasm_emit"
            );
        }
    }

    // Combined 5-kernel bundle: noble-kernels.wasm
    let k_refs: Vec<&str> = kernel_sources.iter().map(String::as_str).collect();
    let opts1 = WasmEmitOptions::imported_env_memory(1, None).expect("1-page env.memory");
    let combined = compile_nssa_module_sources_to_wasm(&k_refs, &opts1)
        .expect("compile combined noble-kernels.wasm");
    assert!(bun_wasm_validate(&combined.wasm_bytes));
    let combined_path = base.join("noble-kernels.wasm");
    if write_mode {
        std::fs::write(&combined_path, &combined.wasm_bytes).expect("write noble-kernels.wasm");
    } else {
        let committed = std::fs::read(&combined_path).expect("read noble-kernels.wasm");
        assert_eq!(
            committed, combined.wasm_bytes,
            "noble-kernels.wasm drifted from Rust noble_lower::wasm_emit"
        );
    }
}
