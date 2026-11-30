use serde::{Deserialize, Serialize};

use crate::ir::{blake3_domain, GraphProfile, NGraph, NodeOp};

pub const X86_64_TRIPLE: &str = "x86_64-unknown-linux-gnu";
pub const X86_64_DATALAYOUT: &str =
    "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128";

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct LlvmGpuArtifacts {
    pub llvm_scalar_ir: String,
    pub llvm_scalar_blake3: String,
    pub nvptx_kernel_ir: String,
    pub nvptx_kernel_blake3: String,
    pub amdgpu_kernel_ir: String,
    pub amdgpu_kernel_blake3: String,
    pub cuda_driver_runner_c: String,
    pub mlir_host_driver_c: String,
    pub ptx_entry_name: String,
    pub amdgpu_entry_name: String,
}

fn emit_i64_body(
    graph: &NGraph,
    input_prefix: &str,
    out_var_prefix: &str,
) -> Result<(String, String), String> {
    if graph.profile != GraphProfile::NgraphI64 {
        return Err("LLVM GPU hardware lowering currently targets ngraph-i64/0".to_string());
    }
    if graph.outputs.len() != 1 {
        return Err("LLVM GPU hardware lowering expects single scalar output".to_string());
    }
    let mut body = String::new();
    let mut names: Vec<String> = Vec::with_capacity(graph.nodes.len());
    for (id, op) in graph.nodes.iter().enumerate() {
        let v = format!("%{out_var_prefix}{id}");
        match *op {
            NodeOp::Input { slot } => {
                names.push(format!("%{input_prefix}{slot}"));
                continue;
            }
            NodeOp::ConstI64 { value } => {
                // Pure wrapping constant via `add i64 0, <val>` or direct immediate
                names.push(value.to_string());
                continue;
            }
            NodeOp::I64Add { a, b } => {
                body.push_str(&format!("  {v} = add i64 {}, {}\n", names[a], names[b]));
            }
            NodeOp::I64Sub { a, b } => {
                body.push_str(&format!("  {v} = sub i64 {}, {}\n", names[a], names[b]));
            }
            NodeOp::I64Mul { a, b } => {
                body.push_str(&format!("  {v} = mul i64 {}, {}\n", names[a], names[b]));
            }
            _ => return Err(format!("unsupported op at %{id} for i64 LLVM lowering")),
        }
        names.push(v);
    }
    Ok((body, names[graph.outputs[0]].clone()))
}

/// Emits pure, loop-free, memory-free, poison-free (`no nsw/nuw`) LLVM IR strictly conforming
/// to `compiler-lab`'s `llvm-pair-v1` + Alive2 formal equivalence admission profile.
pub fn emit_llvm_scalar_ir(graph: &NGraph, entry_name: &str) -> Result<String, String> {
    let (body, ret_val) = emit_i64_body(graph, "in_", "v")?;
    let args: Vec<String> = (0..graph.num_inputs)
        .map(|i| format!("i64 %in_{i}"))
        .collect();
    let mut s = String::new();
    s.push_str(&format!(
        "; Noble ngraph-i64/0 -> LLVM IR (llvm-pair-v1 compatible, source_blake3={})\n",
        graph.source_blake3
    ));
    s.push_str(&format!("target datalayout = \"{X86_64_DATALAYOUT}\"\n"));
    s.push_str(&format!("target triple = \"{X86_64_TRIPLE}\"\n\n"));
    s.push_str(&format!(
        "define i64 @{entry_name}({}) {{\nentry:\n{body}  ret i64 {ret_val}\n}}\n",
        args.join(", ")
    ));
    Ok(s)
}

/// Emits canonical NVPTX64 GPU kernel LLVM IR (`ptx_kernel`) using explicit 64-bit global
/// thread indexing (`zext i32 -> i64`, eliminating Wave S2 `u32`/`i32` overflow).
/// Compiles via `llc -march=nvptx64 -mcpu=sm_80` into `.ptx` runnable directly on NVIDIA GPUs.
pub fn emit_nvptx_kernel_ir(graph: &NGraph) -> Result<(String, String), String> {
    let entry_name = format!("noble_ptx_{}", graph.name);
    let (body, ret_val) = emit_i64_body(graph, "ld_", "v")?;
    let mut params: Vec<String> = (0..graph.num_inputs)
        .map(|i| format!("ptr %in_{i}"))
        .collect();
    params.push("ptr %out_0".to_string());
    params.push("i64 %n".to_string());

    let mut loads = String::new();
    for i in 0..graph.num_inputs {
        loads.push_str(&format!(
            "  %p_in_{i} = getelementptr inbounds i64, ptr %in_{i}, i64 %idx\n"
        ));
        loads.push_str(&format!("  %ld_{i} = load i64, ptr %p_in_{i}, align 8\n"));
    }

    let ir = format!(
        "; Noble ngraph-i64/0 -> NVPTX64 GPU kernel (source_blake3={})\n\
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
  %p_out = getelementptr inbounds i64, ptr %out_0, i64 %idx\n\
  store i64 {ret_val}, ptr %p_out, align 8\n\
  br label %exit\n\
exit:\n\
  ret void\n\
}}\n",
        graph.source_blake3,
        params.join(", ")
    );
    Ok((entry_name, ir))
}

/// Emits canonical AMDGPU CDNA/RDNA kernel LLVM IR (`amdgpu_kernel`) compiled via
/// `llc -march=amdgcn -mcpu=gfx90a`.
pub fn emit_amdgpu_kernel_ir(graph: &NGraph) -> Result<(String, String), String> {
    let entry_name = format!("noble_amdgpu_{}", graph.name);
    let (body, ret_val) = emit_i64_body(graph, "ld_", "v")?;
    let mut params: Vec<String> = (0..graph.num_inputs)
        .map(|i| format!("ptr addrspace(1) %in_{i}"))
        .collect();
    params.push("ptr addrspace(1) %out_0".to_string());
    params.push("i64 %n".to_string());

    let mut loads = String::new();
    for i in 0..graph.num_inputs {
        loads.push_str(&format!(
            "  %p_in_{i} = getelementptr inbounds i64, ptr addrspace(1) %in_{i}, i64 %idx\n"
        ));
        loads.push_str(&format!(
            "  %ld_{i} = load i64, ptr addrspace(1) %p_in_{i}, align 8\n"
        ));
    }

    let ir = format!(
        "; Noble ngraph-i64/0 -> AMDGPU CDNA2 kernel (source_blake3={})\n\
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
  %p_out = getelementptr inbounds i64, ptr addrspace(1) %out_0, i64 %idx\n\
  store i64 {ret_val}, ptr addrspace(1) %p_out, align 8\n\
  br label %exit\n\
exit:\n\
  ret void\n\
}}\n",
        graph.source_blake3,
        params.join(", ")
    );
    Ok((entry_name, ir))
}

/// Emits a zero-dependency C11 CUDA Driver API runner (`dlopen("libcuda.so")`) that executes
/// a compiled `.ptx` kernel on live NVIDIA GPU hardware across N 64-bit boundary vectors
/// and prints a JSON report with GPU name, exact FNV-1a 64-bit checksum, and kernel µs.
pub fn emit_cuda_driver_runner_c(graph: &NGraph, ptx_entry: &str) -> String {
    let k = graph.num_inputs;
    let mut s = String::new();
    s.push_str(
        r#"#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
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
  size_t bytes = (size_t)n * sizeof(int64_t);
"#,
    );
    s.push_str(&format!("  int64_t* h_in[{k}];\n"));
    s.push_str(&format!(
        "  for (int i = 0; i < {k}; i++) h_in[i] = (int64_t*)malloc(bytes);\n"
    ));
    s.push_str("  int64_t* h_out = (int64_t*)calloc((size_t)n, sizeof(int64_t));\n");
    s.push_str("  for (int64_t row = 0; row < n; row++) {\n");
    s.push_str(&format!(
        "    for (int i = 0; i < {k}; i++) {{ long long v = 0; if (scanf(\"%lld\", &v) != 1) return 4; h_in[i][row] = (int64_t)v; }}\n"
    ));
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
  for (int64_t row = 0; row < n; row++) {
    checksum ^= (uint64_t)h_out[row];
    checksum *= 0x100000001b3ULL;
  }
  printf("{\"gpu\":\"%s\",\"vectors\":%lld,\"checksum_str\":\"%llu\",\"kernel_us\":%llu}\n",
         gpu_name, (long long)n, (unsigned long long)checksum, (unsigned long long)elapsed_us);
  return 0;
}
"#,
    );
    s
}

/// Emits a tiny C11 driver linking against an object file compiled from MLIR -> LLVM IR -> `llc`
/// exposing `extern int64_t <scalar_fn>(...)` across N stdin-supplied 64-bit test vectors.
pub fn emit_mlir_host_driver_c(graph: &NGraph, scalar_fn: &str) -> String {
    let k = graph.num_inputs;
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

pub fn emit_all_llvm_gpu(graph: &NGraph) -> Result<LlvmGpuArtifacts, String> {
    let scalar_fn = format!("{}_scalar", graph.name);
    let llvm_scalar_ir = emit_llvm_scalar_ir(graph, &scalar_fn)?;
    let (ptx_entry_name, nvptx_kernel_ir) = emit_nvptx_kernel_ir(graph)?;
    let (amdgpu_entry_name, amdgpu_kernel_ir) = emit_amdgpu_kernel_ir(graph)?;
    let cuda_driver_runner_c = emit_cuda_driver_runner_c(graph, &ptx_entry_name);
    let mlir_host_driver_c = emit_mlir_host_driver_c(graph, &scalar_fn);
    Ok(LlvmGpuArtifacts {
        llvm_scalar_blake3: blake3_domain("noble-llvm-scalar/v1", llvm_scalar_ir.as_bytes()),
        llvm_scalar_ir,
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
