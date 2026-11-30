use serde::{Deserialize, Serialize};

use crate::ir::{blake3_domain, GraphProfile, NGraph, NodeOp};

pub const X86_64_TRIPLE: &str = "x86_64-unknown-linux-gnu";
pub const X86_64_DATALAYOUT: &str =
    "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128";

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct LlvmGpuArtifacts {
    pub llvm_scalar_ir: String,
    pub llvm_scalar_blake3: String,
    pub llvm_batch4_ir: Option<String>,
    pub llvm_simd2_slp_ir: Option<String>,
    pub nvptx_kernel_ir: String,
    pub nvptx_kernel_blake3: String,
    pub amdgpu_kernel_ir: String,
    pub amdgpu_kernel_blake3: String,
    pub cuda_driver_runner_c: String,
    pub mlir_host_driver_c: String,
    pub ptx_entry_name: String,
    pub amdgpu_entry_name: String,
}

fn llvm_elem_ty(profile: GraphProfile) -> (&'static str, usize) {
    match profile {
        GraphProfile::NgraphI64 => ("i64", 8),
        GraphProfile::NgraphF32 => ("float", 4),
    }
}

fn emit_scalar_body(
    graph: &NGraph,
    input_prefix: &str,
    out_var_prefix: &str,
) -> Result<(String, String), String> {
    if graph.outputs.len() != 1 {
        return Err("LLVM GPU hardware lowering expects single scalar output".to_string());
    }
    let mut body = String::new();
    let mut names: Vec<String> = Vec::with_capacity(graph.nodes.len());
    for (id, op) in graph.nodes.iter().enumerate() {
        let v = format!("%{out_var_prefix}{id}");
        match (graph.profile, op) {
            (_, &NodeOp::Input { slot }) => {
                names.push(format!("%{input_prefix}{slot}"));
                continue;
            }
            (GraphProfile::NgraphI64, &NodeOp::ConstI64 { value }) => {
                names.push(value.to_string());
                continue;
            }
            (GraphProfile::NgraphI64, &NodeOp::I64Add { a, b }) => {
                body.push_str(&format!("  {v} = add i64 {}, {}\n", names[a], names[b]));
            }
            (GraphProfile::NgraphI64, &NodeOp::I64Sub { a, b }) => {
                body.push_str(&format!("  {v} = sub i64 {}, {}\n", names[a], names[b]));
            }
            (GraphProfile::NgraphI64, &NodeOp::I64Mul { a, b }) => {
                body.push_str(&format!("  {v} = mul i64 {}, {}\n", names[a], names[b]));
            }
            (GraphProfile::NgraphF32, &NodeOp::ConstF32 { value }) => {
                // LLVM IR specifies `float` hex literals via exact `double` IEEE-754 bit encoding.
                let hex_bits = f64::from(value).to_bits();
                names.push(format!("0x{hex_bits:016x}"));
                continue;
            }
            (GraphProfile::NgraphF32, &NodeOp::F32Add { a, b }) => {
                // Strict IEEE-754 binary32 (no `fast` / `contract` flags) to respect NGRAPH-ERR-01.
                body.push_str(&format!("  {v} = fadd float {}, {}\n", names[a], names[b]));
            }
            (GraphProfile::NgraphF32, &NodeOp::F32Sub { a, b }) => {
                body.push_str(&format!("  {v} = fsub float {}, {}\n", names[a], names[b]));
            }
            (GraphProfile::NgraphF32, &NodeOp::F32Mul { a, b }) => {
                body.push_str(&format!("  {v} = fmul float {}, {}\n", names[a], names[b]));
            }
            _ => {
                return Err(format!(
                    "unsupported op at %{id} for {:?} LLVM lowering",
                    graph.profile
                ));
            }
        }
        names.push(v);
    }
    Ok((body, names[graph.outputs[0]].clone()))
}

/// Emits pure, loop-free, memory-free, poison-free (`no nsw/nuw` / strict IEEE-754) LLVM IR.
/// For `ngraph-i64/0`, strictly conforms to `compiler-lab`'s `llvm-pair-v1` + Alive2 profile.
pub fn emit_llvm_scalar_ir(graph: &NGraph, entry_name: &str) -> Result<String, String> {
    let (ty, _) = llvm_elem_ty(graph.profile);
    let (body, ret_val) = emit_scalar_body(graph, "in_", "v")?;
    let args: Vec<String> = (0..graph.num_inputs)
        .map(|i| format!("{ty} %in_{i}"))
        .collect();
    let mut s = String::new();
    s.push_str(&format!(
        "; Noble {:?} -> LLVM IR (source_blake3={})\n",
        graph.profile, graph.source_blake3
    ));
    s.push_str(&format!("target datalayout = \"{X86_64_DATALAYOUT}\"\n"));
    s.push_str(&format!("target triple = \"{X86_64_TRIPLE}\"\n\n"));
    s.push_str(&format!(
        "define {ty} @{entry_name}({}) {{\nentry:\n{body}  ret {ty} {ret_val}\n}}\n",
        args.join(", ")
    ));
    Ok(s)
}

/// Emits a bounded 4-element disjoint-slice batch loop (`i = 0..4`) over `ngraph-i64/0`
/// using a single `ptr %buf` (`in_s` at `buf[s*4 .. s*4+4]`, `out` at `buf[K*4 .. K*4+4]`)
/// so LLVM `opt -passes='default<O3>'` proves static non-aliasing without `noalias`,
/// auto-vectorizes into `<4 x i64>` SIMD / unrolls, and `Alive2 v21.0` proves equivalence.
pub fn emit_llvm_batch4_ir(graph: &NGraph, entry_name: &str) -> Result<String, String> {
    if graph.profile != GraphProfile::NgraphI64 {
        return Err("emit_llvm_batch4_ir targets ngraph-i64/0".to_string());
    }
    let (body, ret_val) = emit_scalar_body(graph, "ld_", "v")?;
    let mut loads = String::new();
    for i in 0..graph.num_inputs {
        let base = i * 4;
        loads.push_str(&format!("  %off_in_{i} = add nuw nsw i64 %idx, {base}\n"));
        loads.push_str(&format!(
            "  %p_in_{i} = getelementptr inbounds i64, ptr %buf, i64 %off_in_{i}\n"
        ));
        loads.push_str(&format!("  %ld_{i} = load i64, ptr %p_in_{i}, align 8\n"));
    }
    let out_base = graph.num_inputs * 4;

    Ok(format!(
        "; Noble ngraph-i64/0 -> Bounded 4-lane disjoint-slice batch loop for LLVM -O3 SIMD + Alive2 (source_blake3={})\n\
target datalayout = \"{X86_64_DATALAYOUT}\"\n\
target triple = \"{X86_64_TRIPLE}\"\n\n\
define void @{entry_name}(ptr %buf) {{\n\
entry:\n\
  br label %loop\n\
loop:\n\
  %idx = phi i64 [ 0, %entry ], [ %next, %loop ]\n\
{loads}\
{body}\
  %off_out = add nuw nsw i64 %idx, {out_base}\n\
  %p_out = getelementptr inbounds i64, ptr %buf, i64 %off_out\n\
  store i64 {ret_val}, ptr %p_out, align 8\n\
  %next = add nuw nsw i64 %idx, 1\n\
  %done = icmp eq i64 %next, 4\n\
  br i1 %done, label %exit, label %loop\n\
exit:\n\
  ret void\n\
}}\n",
        graph.source_blake3
    ))
}

/// Emits a 2-lane scalar-extracted `<2 x i64>` function over `ngraph-i64/0` that LLVM
/// `opt -passes='default<O3>'` SLP-vectorizes into packed `<2 x i64>` SIMD instructions
/// (and strength-reduces power-of-2 multipliers to `shl <2 x i64>`), verifiable in <1s
/// by pinned `Alive2 v21.0` (`alive-tv`) in both directions.
pub fn emit_llvm_simd2_slp_ir(graph: &NGraph, entry_name: &str) -> Result<String, String> {
    if graph.profile != GraphProfile::NgraphI64 {
        return Err("emit_llvm_simd2_slp_ir targets ngraph-i64/0".to_string());
    }
    let (body0, ret0) = emit_scalar_body(graph, "l0_in_", "l0_v")?;
    let (body1, ret1) = emit_scalar_body(graph, "l1_in_", "l1_v")?;
    let args: Vec<String> = (0..graph.num_inputs)
        .map(|i| format!("<2 x i64> %vec_in_{i}"))
        .collect();
    let mut extracts0 = String::new();
    let mut extracts1 = String::new();
    for i in 0..graph.num_inputs {
        extracts0.push_str(&format!(
            "  %l0_in_{i} = extractelement <2 x i64> %vec_in_{i}, i64 0\n"
        ));
        extracts1.push_str(&format!(
            "  %l1_in_{i} = extractelement <2 x i64> %vec_in_{i}, i64 1\n"
        ));
    }
    Ok(format!(
        "; Noble ngraph-i64/0 -> 2-lane scalar IR for LLVM -O3 SLP <2 x i64> SIMD + Alive2 (source_blake3={})\n\
target datalayout = \"{X86_64_DATALAYOUT}\"\n\
target triple = \"{X86_64_TRIPLE}\"\n\n\
define <2 x i64> @{entry_name}({}) {{\n\
entry:\n\
{extracts0}{body0}{extracts1}{body1}\
  %pack0 = insertelement <2 x i64> poison, i64 {ret0}, i64 0\n\
  %pack1 = insertelement <2 x i64> %pack0, i64 {ret1}, i64 1\n\
  ret <2 x i64> %pack1\n\
}}\n",
        graph.source_blake3,
        args.join(", ")
    ))
}

/// Emits canonical NVPTX64 GPU kernel LLVM IR (`ptx_kernel`) using explicit 64-bit global
/// thread indexing (`zext i32 -> i64`, eliminating Wave S2 `u32`/`i32` overflow).
/// Supports both `ngraph-i64/0` and `ngraph-f32/0`.
pub fn emit_nvptx_kernel_ir(graph: &NGraph) -> Result<(String, String), String> {
    let (ty, align) = llvm_elem_ty(graph.profile);
    let entry_name = format!("noble_ptx_{}", graph.name);
    let (body, ret_val) = emit_scalar_body(graph, "ld_", "v")?;
    let mut params: Vec<String> = (0..graph.num_inputs)
        .map(|i| format!("ptr %in_{i}"))
        .collect();
    params.push("ptr %out_0".to_string());
    params.push("i64 %n".to_string());

    let mut loads = String::new();
    for i in 0..graph.num_inputs {
        loads.push_str(&format!(
            "  %p_in_{i} = getelementptr inbounds {ty}, ptr %in_{i}, i64 %idx\n"
        ));
        loads.push_str(&format!(
            "  %ld_{i} = load {ty}, ptr %p_in_{i}, align {align}\n"
        ));
    }

    let ir = format!(
        "; Noble {:?} -> NVPTX64 GPU kernel (source_blake3={})\n\
target datalayout = \"e-i64:64-i128:128-v16:16-v32:32-n16:32:64\"\n\
target triple = \"nvptx64-nvidia-cuda\"\n\n\
declare i32 @llvm.nvvm.read.ptx.sreg.ctaid.x()\n\
declare i32 @llvm.nvvm.read.ptx.sreg.ntid.x()\n\
declare i32 @llvm.nvvm.read.ptx.sreg.tid.x()\n\n\
define ptx_kernel void @{entry_name}({}) {{\n\
entry:\n\
  %bx = call i32 @llvm.nvvm.read.ptx.sreg.ctaid.x()\n\
  %bd = call i32 @llvm.nvvm.read.ptx.sreg.ntid.x()\n\
  %tx = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()\n\
  %bx64 = zext i32 %bx to i64\n\
  %bd64 = zext i32 %bd to i64\n\
  %tx64 = zext i32 %tx to i64\n\
  %mulb = mul i64 %bx64, %bd64\n\
  %idx = add i64 %mulb, %tx64\n\
  %in_bounds = icmp ult i64 %idx, %n\n\
  br i1 %in_bounds, label %body, label %exit\n\
body:\n\
{loads}\
{body}\
  %p_out = getelementptr inbounds {ty}, ptr %out_0, i64 %idx\n\
  store {ty} {ret_val}, ptr %p_out, align {align}\n\
  br label %exit\n\
exit:\n\
  ret void\n\
}}\n",
        graph.profile,
        graph.source_blake3,
        params.join(", ")
    );
    Ok((entry_name, ir))
}

/// Emits canonical AMDGPU CDNA/RDNA kernel LLVM IR (`amdgpu_kernel`) compiled via
/// `llc -march=amdgcn -mcpu=gfx90a`. Supports both `ngraph-i64/0` and `ngraph-f32/0`.
pub fn emit_amdgpu_kernel_ir(graph: &NGraph) -> Result<(String, String), String> {
    let (ty, align) = llvm_elem_ty(graph.profile);
    let entry_name = format!("noble_amdgpu_{}", graph.name);
    let (body, ret_val) = emit_scalar_body(graph, "ld_", "v")?;
    let mut params: Vec<String> = (0..graph.num_inputs)
        .map(|i| format!("ptr addrspace(1) %in_{i}"))
        .collect();
    params.push("ptr addrspace(1) %out_0".to_string());
    params.push("i64 %n".to_string());

    let mut loads = String::new();
    for i in 0..graph.num_inputs {
        loads.push_str(&format!(
            "  %p_in_{i} = getelementptr inbounds {ty}, ptr addrspace(1) %in_{i}, i64 %idx\n"
        ));
        loads.push_str(&format!(
            "  %ld_{i} = load {ty}, ptr addrspace(1) %p_in_{i}, align {align}\n"
        ));
    }

    let ir = format!(
        "; Noble {:?} -> AMDGPU CDNA2 kernel (source_blake3={})\n\
target datalayout = \"e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128:128:48-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9\"\n\
target triple = \"amdgcn-amd-amdhsa\"\n\n\
declare i32 @llvm.amdgcn.workgroup.id.x()\n\
declare i32 @llvm.amdgcn.workitem.id.x()\n\n\
define amdgpu_kernel void @{entry_name}({}) {{\n\
entry:\n\
  %wg = call i32 @llvm.amdgcn.workgroup.id.x()\n\
  %wi = call i32 @llvm.amdgcn.workitem.id.x()\n\
  %wg64 = zext i32 %wg to i64\n\
  %wi64 = zext i32 %wi to i64\n\
  %mulb = mul i64 %wg64, 128\n\
  %idx = add i64 %mulb, %wi64\n\
  %in_bounds = icmp ult i64 %idx, %n\n\
  br i1 %in_bounds, label %body, label %exit\n\
body:\n\
{loads}\
{body}\
  %p_out = getelementptr inbounds {ty}, ptr addrspace(1) %out_0, i64 %idx\n\
  store {ty} {ret_val}, ptr addrspace(1) %p_out, align {align}\n\
  br label %exit\n\
exit:\n\
  ret void\n\
}}\n",
        graph.profile,
        graph.source_blake3,
        params.join(", ")
    );
    Ok((entry_name, ir))
}

/// Emits a zero-dependency C11 CUDA Driver API runner (`dlopen("libcuda.so")`) executing a
/// compiled `.ptx` kernel on live NVIDIA GPU hardware across N vectors (`i64` or exact `f32` bits).
pub fn emit_cuda_driver_runner_c(graph: &NGraph, ptx_entry: &str) -> String {
    let k = graph.num_inputs;
    let is_f32 = graph.profile == GraphProfile::NgraphF32;
    let elem_c = if is_f32 { "float" } else { "int64_t" };
    let mut s = String::new();
    s.push_str(
        r#"#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef int CUresult;
typedef int CUdevice;
typedef void* CUcontext;
typedef void* CUmodule;
typedef void* CUfunction;
typedef uint64_t CUdeviceptr;

#define CHECK(expr) do { CUresult _r = (expr); if (_r != 0) { fprintf(stderr, "CUDA error %d at %s\n", _r, #expr); return 1; } } while(0)

static uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(int argc, char** argv) {
  if (argc < 2) return 2;
  FILE* f = fopen(argv[1], "rb");
  if (!f) { perror("fopen ptx"); return 2; }
  fseek(f, 0, SEEK_END);
  long sz = ftell(f);
  fseek(f, 0, SEEK_SET);
  char* ptx = (char*)malloc((size_t)sz + 1);
  if (!ptx || fread(ptx, 1, (size_t)sz, f) != (size_t)sz) return 2;
  ptx[sz] = '\0';
  fclose(f);

  long long count_ll = 0;
  if (scanf("%lld", &count_ll) != 1 || count_ll <= 0) return 3;
  int64_t n = (int64_t)count_ll;
"#,
    );
    s.push_str(&format!("  size_t bytes = (size_t)n * sizeof({elem_c});\n"));
    s.push_str(&format!("  {elem_c}* h_in[{k}];\n"));
    s.push_str(&format!(
        "  for (int i = 0; i < {k}; i++) h_in[i] = ({elem_c}*)malloc(bytes);\n"
    ));
    s.push_str(&format!(
        "  {elem_c}* h_out = ({elem_c}*)calloc((size_t)n, sizeof({elem_c}));\n"
    ));
    s.push_str("  for (int64_t row = 0; row < n; row++) {\n");
    if is_f32 {
        s.push_str(&format!(
            "    for (int i = 0; i < {k}; i++) {{ unsigned int bits = 0; if (scanf(\"%u\", &bits) != 1) return 4; float fv = 0.0f; memcpy(&fv, &bits, sizeof(float)); h_in[i][row] = fv; }}\n"
        ));
    } else {
        s.push_str(&format!(
            "    for (int i = 0; i < {k}; i++) {{ long long v = 0; if (scanf(\"%lld\", &v) != 1) return 4; h_in[i][row] = (int64_t)v; }}\n"
        ));
    }
    s.push_str("  }\n");
    s.push_str(
        r#"
  const char* lib_path = getenv("NOBLE_LIBCUDA_PATH");
  if (!lib_path) lib_path = "/run/opengl-driver/lib/libcuda.so";
  void* lib = dlopen(lib_path, RTLD_NOW);
  if (!lib) lib = dlopen("libcuda.so.1", RTLD_NOW);
  if (!lib) { fprintf(stderr, "dlopen libcuda failed: %s\n", dlerror()); return 5; }

  CUresult (*cuInit)(unsigned int) = dlsym(lib, "cuInit");
  CUresult (*cuDeviceGet)(CUdevice*, int) = dlsym(lib, "cuDeviceGet");
  CUresult (*cuDeviceGetName)(char*, int, CUdevice) = dlsym(lib, "cuDeviceGetName");
  CUresult (*cuCtxCreate)(CUcontext*, unsigned int, CUdevice) = dlsym(lib, "cuCtxCreate_v2");
  CUresult (*cuModuleLoadData)(CUmodule*, const void*) = dlsym(lib, "cuModuleLoadData");
  CUresult (*cuModuleGetFunction)(CUfunction*, CUmodule, const char*) = dlsym(lib, "cuModuleGetFunction");
  CUresult (*cuMemAlloc)(CUdeviceptr*, size_t) = dlsym(lib, "cuMemAlloc_v2");
  CUresult (*cuMemcpyHtoD)(CUdeviceptr, const void*, size_t) = dlsym(lib, "cuMemcpyHtoD_v2");
  CUresult (*cuMemcpyDtoH)(void*, CUdeviceptr, size_t) = dlsym(lib, "cuMemcpyDtoH_v2");
  CUresult (*cuLaunchKernel)(CUfunction, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, void*, void**, void**) = dlsym(lib, "cuLaunchKernel");
  CUresult (*cuCtxSynchronize)(void) = dlsym(lib, "cuCtxSynchronize");

  CHECK(cuInit(0));
  CUdevice dev = 0;
  CHECK(cuDeviceGet(&dev, 0));
  char gpu_name[128] = {0};
  CHECK(cuDeviceGetName(gpu_name, sizeof(gpu_name), dev));
  CUcontext ctx = NULL;
  CHECK(cuCtxCreate(&ctx, 0, dev));
  CUmodule mod = NULL;
  CHECK(cuModuleLoadData(&mod, ptx));
  CUfunction fn = NULL;
"#,
    );
    s.push_str(&format!(
        "  CHECK(cuModuleGetFunction(&fn, mod, \"{ptx_entry}\"));\n"
    ));
    s.push_str(&format!("  CUdeviceptr d_in[{k}];\n"));
    s.push_str(&format!(
        "  for (int i = 0; i < {k}; i++) {{ CHECK(cuMemAlloc(&d_in[i], bytes)); CHECK(cuMemcpyHtoD(d_in[i], h_in[i], bytes)); }}\n"
    ));
    s.push_str("  CUdeviceptr d_out = 0;\n  CHECK(cuMemAlloc(&d_out, bytes));\n");
    s.push_str(&format!("  void* args[{}];\n", k + 2));
    s.push_str(&format!(
        "  for (int i = 0; i < {k}; i++) args[i] = &d_in[i];\n"
    ));
    s.push_str(&format!("  args[{k}] = &d_out;\n  args[{}] = &n;\n", k + 1));
    s.push_str(
        r#"  unsigned block = 128;
  unsigned grid = (unsigned)((n + (int64_t)block - 1) / (int64_t)block);
  uint64_t t0 = now_ns();
  CHECK(cuLaunchKernel(fn, grid, 1, 1, block, 1, 1, 0, NULL, args, NULL));
  CHECK(cuCtxSynchronize());
  uint64_t elapsed_us = (now_ns() - t0) / 1000ULL;
  CHECK(cuMemcpyDtoH(h_out, d_out, bytes));

  uint64_t checksum = 0xcbf29ce484222325ULL;
"#,
    );
    if is_f32 {
        s.push_str(
            r#"  for (int64_t row = 0; row < n; row++) {
    uint32_t bits = 0;
    if (h_out[row] != 0.0f) memcpy(&bits, &h_out[row], sizeof(uint32_t));
    checksum ^= (uint64_t)bits;
    checksum *= 0x100000001b3ULL;
  }
  printf("{\"gpu\":\"%s\",\"vectors\":%lld,\"checksum_str\":\"%llu\",\"kernel_us\":%llu,\"outputs_u32_bits\":[",
         gpu_name, (long long)n, (unsigned long long)checksum, (unsigned long long)elapsed_us);
  for (int64_t row = 0; row < n; row++) {
    uint32_t bits = 0;
    if (h_out[row] != 0.0f) memcpy(&bits, &h_out[row], sizeof(uint32_t));
    printf("%s%u", row == 0 ? "" : ",", bits);
  }
  printf("]}\n");
  return 0;
}
"#,
        );
    } else {
        s.push_str(
            r#"  for (int64_t row = 0; row < n; row++) {
    checksum ^= (uint64_t)h_out[row];
    checksum *= 0x100000001b3ULL;
  }
  printf("{\"gpu\":\"%s\",\"vectors\":%lld,\"checksum_str\":\"%llu\",\"kernel_us\":%llu}\n",
         gpu_name, (long long)n, (unsigned long long)checksum, (unsigned long long)elapsed_us);
  return 0;
}
"#,
        );
    }
    s
}

/// Emits a tiny C11 driver linking against an object file compiled from MLIR -> LLVM IR -> `llc`
/// exposing `extern int64_t <scalar_fn>(...)` or `extern float <scalar_fn>(...)`.
pub fn emit_mlir_host_driver_c(graph: &NGraph, scalar_fn: &str) -> String {
    let k = graph.num_inputs;
    if graph.profile == GraphProfile::NgraphF32 {
        let params: Vec<String> = (0..k).map(|i| format!("float in_{i}")).collect();
        let call_args: Vec<String> = (0..k).map(|i| format!("fv[{i}]")).collect();
        format!(
            "#include <stdint.h>\n#include <stdio.h>\n#include <string.h>\n\n\
extern float {scalar_fn}({});\n\n\
int main(void) {{\n\
  uint64_t checksum = 0xcbf29ce484222325ULL;\n\
  long long count = 0;\n\
  if (scanf(\"%lld\", &count) != 1) return 2;\n\
  for (long long row = 0; row < count; row++) {{\n\
    float fv[{k}];\n\
    for (int i = 0; i < {k}; i++) {{ unsigned int bits = 0; if (scanf(\"%u\", &bits) != 1) return 3; memcpy(&fv[i], &bits, sizeof(float)); }}\n\
    float out = {scalar_fn}({});\n\
    uint32_t obits = 0;\n\
    if (out != 0.0f) memcpy(&obits, &out, sizeof(uint32_t));\n\
    checksum ^= (uint64_t)obits;\n\
    checksum *= 0x100000001b3ULL;\n\
  }}\n\
  printf(\"%llu\\n\", (unsigned long long)checksum);\n\
  return 0;\n\
}}\n",
            params.join(", "),
            call_args.join(", ")
        )
    } else {
        let params: Vec<String> = (0..k).map(|i| format!("int64_t in_{i}")).collect();
        let call_args: Vec<String> = (0..k).map(|i| format!("(int64_t)raw[{i}]")).collect();
        format!(
            "#include <stdint.h>\n#include <stdio.h>\n\n\
extern int64_t {scalar_fn}({});\n\n\
int main(void) {{\n\
  uint64_t checksum = 0xcbf29ce484222325ULL;\n\
  long long count = 0;\n\
  if (scanf(\"%lld\", &count) != 1) return 2;\n\
  for (long long row = 0; row < count; row++) {{\n\
    long long raw[{k}];\n\
    for (int i = 0; i < {k}; i++) if (scanf(\"%lld\", &raw[i]) != 1) return 3;\n\
    int64_t out = {scalar_fn}({});\n\
    checksum ^= (uint64_t)out;\n\
    checksum *= 0x100000001b3ULL;\n\
  }}\n\
  printf(\"%llu\\n\", (unsigned long long)checksum);\n\
  return 0;\n\
}}\n",
            params.join(", "),
            call_args.join(", ")
        )
    }
}

pub fn emit_all_llvm_gpu(graph: &NGraph) -> Result<LlvmGpuArtifacts, String> {
    let scalar_fn = format!("{}_scalar", graph.name);
    let llvm_scalar_ir = emit_llvm_scalar_ir(graph, &scalar_fn)?;
    let llvm_batch4_ir = if graph.profile == GraphProfile::NgraphI64 {
        Some(emit_llvm_batch4_ir(
            graph,
            &format!("{}_batch4", graph.name),
        )?)
    } else {
        None
    };
    let llvm_simd2_slp_ir = if graph.profile == GraphProfile::NgraphI64 {
        Some(emit_llvm_simd2_slp_ir(
            graph,
            &format!("{}_simd2", graph.name),
        )?)
    } else {
        None
    };
    let (ptx_entry_name, nvptx_kernel_ir) = emit_nvptx_kernel_ir(graph)?;
    let (amdgpu_entry_name, amdgpu_kernel_ir) = emit_amdgpu_kernel_ir(graph)?;
    let cuda_driver_runner_c = emit_cuda_driver_runner_c(graph, &ptx_entry_name);
    let mlir_host_driver_c = emit_mlir_host_driver_c(graph, &scalar_fn);
    Ok(LlvmGpuArtifacts {
        llvm_scalar_blake3: blake3_domain("noble-llvm-scalar/v1", llvm_scalar_ir.as_bytes()),
        llvm_scalar_ir,
        llvm_batch4_ir,
        llvm_simd2_slp_ir,
        nvptx_kernel_blake3: blake3_domain("noble-nvptx-kernel/v1", nvptx_kernel_ir.as_bytes()),
        nvptx_kernel_ir,
        amdgpu_kernel_blake3: blake3_domain("noble-amdgpu-kernel/v1", amdgpu_kernel_ir.as_bytes()),
        amdgpu_kernel_ir,
        cuda_driver_runner_c,
        mlir_host_driver_c,
        ptx_entry_name,
        amdgpu_entry_name,
    })
}

/// Builds an exact `compiler-lab-llvm-pair-request` JSON for `compiler-lab validate llvm-pair`.
pub fn build_compiler_lab_llvm_pair_request(
    source_path: &str,
    target_path: &str,
    entry: &str,
    num_inputs: usize,
    control: Option<&str>,
) -> serde_json::Value {
    let arguments: Vec<&str> = vec!["i64"; num_inputs];
    let mut obj = serde_json::json!({
        "schema": 1,
        "kind": "compiler-lab-llvm-pair-request",
        "source_module": {
            "path": source_path,
            "entry": entry,
            "triple": X86_64_TRIPLE,
            "data_layout": X86_64_DATALAYOUT,
        },
        "target_module": {
            "path": target_path,
            "entry": entry,
            "triple": X86_64_TRIPLE,
            "data_layout": X86_64_DATALAYOUT,
        },
        "relation": "equivalence",
        "direction": "both",
        "triples": {
            "source": X86_64_TRIPLE,
            "target": X86_64_TRIPLE,
        },
        "data_layouts": {
            "source": X86_64_DATALAYOUT,
            "target": X86_64_DATALAYOUT,
        },
        "arguments": arguments,
        "result": "i64",
        "calling_convention": "ccc",
        "attributes": [],
        "input_domain": "all-u64-pairs",
        "poison_policy": "exclude",
        "permitted_externals": [],
    });
    if let Some(ctrl) = control {
        obj.as_object_mut().unwrap().insert(
            "control".to_string(),
            serde_json::Value::String(ctrl.to_string()),
        );
    }
    obj
}
