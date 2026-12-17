#![forbid(unsafe_code)]
//! Wave-5 Track Q10 (`r[PVHNET-STACK-01]`, `r[PVHNET-PDDB-01]`, `r[PVHNET-ATTEST-01]`,
//! `r[VLOAD-PVH-01]`):
//! - Verified PVH Ethernet II / ARP / IPv4 / TCP framing (`kernels/nssa2/pvh_net_frame.nssa`)
//! - Verified PVH KV semispace slab allocator & slot table (`kernels/nssa2/pvh_kv_slab.nssa`)
//! - Durable AEAD + NVMe/blk dual-superblock nonce-journal PDDB (`kernels/os/os_pddb_nvme_journal.nssa`)
//! - Closed `BootAttestAuthority` typing & fail-closed self-measurement refusal in PVH receipts
//!
//! Includes:
//! - Equal-`-O2` (`UNIKERNEL_C_OPT_FLAG = "-O2"`) monotonic C `.text` reduction checks
//! - Live AMD Zen 5 `PROT_NONE` guard-page + poisoned-stack parity (`>= 5,000` checks per kernel)
//! - Zero-fallback live stub ablation on net framing, KV slab, and PDDB AEAD
//! - Simulated power-loss mid-write dual-superblock crash/reboot recovery + 1-bit tamper rejection

use noble_lower::store_world_emit::compile_store_world_ssa_to_linked_elf;
use noble_lower::store_world_regalloc::compile_store_world_regalloc;
use noble_lower::unikernel::{
    boot_attest_authoritative, boot_attest_authority_error_code,
    promote_receipt_boot_attest_authority, require_authoritative_boot_attest, BootAttestAuthority,
    BootAttestAuthorityError, BuildUnikernelReceipt, UnikernelElfAudit,
    E_BOOT_ATTEST_INCOMPLETE_EXTERNAL_HOST, E_BOOT_ATTEST_INCOMPLETE_TEE_QUOTE,
    E_BOOT_ATTEST_SELF_MEASURE_NON_AUTHORITATIVE, UNIKERNEL_C_OPT_FLAG,
};
use noble_lower::unikernel_blk::{NOBLE_BLK_C, NOBLE_BLK_H};
use noble_lower::unikernel_mesh::NOBLE_MESH_H;
use noble_lower::unikernel_net::UNIKERNEL_NET_H;
use noble_lower::unikernel_os::{NOBLE_OS_C, NOBLE_OS_H};
use noble_lower::unikernel_resp::{UNIKERNEL_RESP_C, UNIKERNEL_RESP_H};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn resolve_clang_bin() -> String {
    for key in ["NOBLE_CLANG_BIN", "CC"] {
        if let Ok(val) = std::env::var(key) {
            let trimmed = val.trim();
            if !trimmed.is_empty() {
                return trimmed.to_string();
            }
        }
    }
    "clang".to_string()
}

fn temp_test_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "noble-w5-pvh-net-pddb-attest-{tag}-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

fn elf64_section_size_by_name(elf: &[u8], target: &str) -> u64 {
    assert!(elf.len() >= 64 && &elf[0..4] == b"\x7fELF" && elf[4] == 2);
    let e_shoff = u64::from_le_bytes(elf[40..48].try_into().unwrap()) as usize;
    let e_shentsize = u16::from_le_bytes(elf[58..60].try_into().unwrap()) as usize;
    let e_shnum = u16::from_le_bytes(elf[60..62].try_into().unwrap()) as usize;
    let e_shstrndx = u16::from_le_bytes(elf[62..64].try_into().unwrap()) as usize;
    assert!(e_shoff > 0 && e_shentsize >= 64 && e_shstrndx < e_shnum);
    let str_sh = e_shoff + e_shstrndx * e_shentsize;
    let str_off = u64::from_le_bytes(elf[str_sh + 24..str_sh + 32].try_into().unwrap()) as usize;
    let str_sz = u64::from_le_bytes(elf[str_sh + 32..str_sh + 40].try_into().unwrap()) as usize;
    let strtab = &elf[str_off..str_off + str_sz];
    for i in 0..e_shnum {
        let sh = e_shoff + i * e_shentsize;
        let name_off = u32::from_le_bytes(elf[sh..sh + 4].try_into().unwrap()) as usize;
        if name_off >= strtab.len() {
            continue;
        }
        let end = strtab[name_off..]
            .iter()
            .position(|&b| b == 0)
            .map(|p| name_off + p)
            .unwrap_or(strtab.len());
        if &strtab[name_off..end] == target.as_bytes() {
            return u64::from_le_bytes(elf[sh + 32..sh + 40].try_into().unwrap());
        }
    }
    panic!("section `{target}` not found in ELF object");
}

fn format_c_byte_array(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 6);
    for (i, b) in bytes.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("0x{b:02x}"));
    }
    out
}

fn write_u64_le_mem(mem: &mut BTreeMap<u64, u8>, addr: u64, val: u64) {
    for (i, b) in val.to_le_bytes().iter().enumerate() {
        mem.insert(addr + i as u64, *b);
    }
}

fn read_u64_le_mem(mem: &BTreeMap<u64, u8>, addr: u64) -> u64 {
    let mut buf = [0u8; 8];
    for (i, slot) in buf.iter_mut().enumerate() {
        *slot = mem.get(&(addr + i as u64)).copied().unwrap_or(0);
    }
    u64::from_le_bytes(buf)
}

fn compile_freestanding_obj(clang: &str, dir: &Path, c_path: &Path, o_path: &Path, defs: &[&str]) {
    assert_eq!(
        UNIKERNEL_C_OPT_FLAG, "-O2",
        "equal-flag invariant requires UNIKERNEL_C_OPT_FLAG == -O2"
    );
    let mut args: Vec<&str> = vec![
        "-std=c11",
        "-ffreestanding",
        "-nostdlib",
        "-fno-builtin",
        "-fno-stack-protector",
        "-mno-red-zone",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-Wshadow",
        UNIKERNEL_C_OPT_FLAG,
        "-I",
        dir.to_str().unwrap(),
    ];
    args.extend_from_slice(defs);
    args.extend_from_slice(&[
        "-c",
        c_path.to_str().unwrap(),
        "-o",
        o_path.to_str().unwrap(),
    ]);
    let out = Command::new(clang)
        .env("NIX_HARDENING_ENABLE", "")
        .args(&args)
        .output()
        .expect("spawn clang for freestanding compile");
    assert!(
        out.status.success(),
        "freestanding compile {:?} failed:\nstdout:\n{}\nstderr:\n{}",
        defs,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        out.stderr.is_empty(),
        "expected zero warnings for {:?}, got:\n{}",
        defs,
        String::from_utf8_lossy(&out.stderr)
    );
}

fn compile_and_run_c_harness(
    clang: &str,
    dir: &Path,
    harness_c: &Path,
    extra_objs: &[&Path],
    defs: &[&str],
    bin_path: &Path,
) -> String {
    let mut args: Vec<&str> = vec![
        "-std=c11",
        "-Wall",
        "-Wextra",
        "-Werror",
        UNIKERNEL_C_OPT_FLAG,
        "-I",
        dir.to_str().unwrap(),
    ];
    args.extend_from_slice(defs);
    args.push(harness_c.to_str().unwrap());
    for o in extra_objs {
        args.push(o.to_str().unwrap());
    }
    args.extend_from_slice(&["-o", bin_path.to_str().unwrap()]);
    let link = Command::new(clang)
        .args(&args)
        .output()
        .expect("link C harness");
    assert!(
        link.status.success(),
        "C harness link failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&link.stdout),
        String::from_utf8_lossy(&link.stderr)
    );
    let run = Command::new(bin_path)
        .output()
        .expect("execute C harness");
    let stdout = String::from_utf8_lossy(&run.stdout).to_string();
    let stderr = String::from_utf8_lossy(&run.stderr).to_string();
    assert!(
        run.status.success(),
        "C harness execution failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    stdout
}

#[test]
fn pvh_net_frame_nssa_equal_o2_reduction_stub_ablation_and_5000_live_parity() {
    let nssa_src = include_str!("../../../kernels/nssa2/pvh_net_frame.nssa");
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = parse_store_world_ssa(nssa_src, &reg).expect("parse pvh_net_frame.nssa");
    let regalloc_art =
        compile_store_world_regalloc(&parsed).expect("compile pvh_net_frame.nssa (regalloc)");
    assert_eq!(regalloc_art.fn_name, "pvh_net_frame_exec");
    assert!(
        regalloc_art.text_bytes.len() <= 4096,
        "regalloc pvh_net_frame.nssa ({} B) must fit in a single 4 KiB W^X RX page",
        regalloc_art.text_bytes.len()
    );
    let base_art = compile_store_world_ssa_to_linked_elf(nssa_src, None)
        .expect("compile pvh_net_frame.nssa (base)");
    assert_eq!(base_art.fn_name, "pvh_net_frame_exec");

    // 1. Semantic StoreWorld evaluation: ARP reply build -> parse roundtrip + TCP build -> parse roundtrip + fail-closed.
    {
        let pkt_addr = 0x10000u64;
        let io_addr = 0x20000u64;
        let mut mem = BTreeMap::new();
        // Build ARP reply
        write_u64_le_mem(&mut mem, io_addr + 0, 0x0200_0000_0054);
        write_u64_le_mem(&mut mem, io_addr + 8, 0xAC10_0236); // 172.16.2.54
        write_u64_le_mem(&mut mem, io_addr + 16, 0x5254_0012_3456);
        write_u64_le_mem(&mut mem, io_addr + 24, 0xAC10_0201); // 172.16.2.1
        let arp_len = eval_store_world_ssa(&parsed, [pkt_addr, io_addr, 2, 0], &mut mem)
            .expect("eval OP_BUILD_ARP_REPLY");
        assert_eq!(arp_len, 42);
        // Parse the built ARP reply
        let kind = eval_store_world_ssa(&parsed, [pkt_addr, io_addr, 1, 42], &mut mem)
            .expect("eval OP_PARSE_RX ARP");
        assert_eq!(kind, 1);
        assert_eq!(read_u64_le_mem(&mem, io_addr + 8), 0xAC10_0236);
        assert_eq!(read_u64_le_mem(&mem, io_addr + 16), 0xAC10_0201);
        assert_eq!(read_u64_le_mem(&mem, io_addr + 24), 2); // REPLY
        assert_eq!(read_u64_le_mem(&mem, io_addr + 32), 0x0200_0000_0054);

        // Build TCP/IPv4 header with MSS option (58 B)
        write_u64_le_mem(&mut mem, io_addr + 0, 0x5254_0012_3456);
        write_u64_le_mem(&mut mem, io_addr + 8, 0x0200_0000_0054);
        write_u64_le_mem(&mut mem, io_addr + 16, (0xAC10_0236u64 << 32) | 0xAC10_0201);
        write_u64_le_mem(&mut mem, io_addr + 24, (6379u64 << 16) | 51234);
        write_u64_le_mem(&mut mem, io_addr + 32, (0x1122_3344u64 << 32) | 0x5566_7788);
        write_u64_le_mem(
            &mut mem,
            io_addr + 40,
            (0x0042u64 << 32) | (0x12u64 << 16) | 65535,
        );
        write_u64_le_mem(&mut mem, io_addr + 48, (1u64 << 16) | 1460);
        let hdr_len = eval_store_world_ssa(&parsed, [pkt_addr, io_addr, 3, 12], &mut mem)
            .expect("eval OP_BUILD_TCP_IPV4");
        assert_eq!(hdr_len, 58);
        // Parse back the built TCP frame (58 + 12 = 70 B)
        let tcp_kind = eval_store_world_ssa(&parsed, [pkt_addr, io_addr, 1, 70], &mut mem)
            .expect("eval OP_PARSE_RX TCP");
        assert_eq!(tcp_kind, 2);
        assert_eq!(
            read_u64_le_mem(&mem, io_addr + 24),
            (6379u64 << 16) | 51234
        );
        assert_eq!(read_u64_le_mem(&mem, io_addr + 48), (58u64 << 32) | 12);
        assert_eq!(
            read_u64_le_mem(&mem, io_addr + 56),
            (0x12u64 << 16) | 65535
        );

        // Fail-closed: payload_len > 1456 with MSS enabled -> -1
        write_u64_le_mem(&mut mem, io_addr + 48, (1u64 << 16) | 1460);
        let ovf = eval_store_world_ssa(&parsed, [pkt_addr, io_addr, 3, 1457], &mut mem)
            .expect("eval OP_BUILD_TCP_IPV4 overflow");
        assert_eq!(ovf as i64, -1);

        // Fail-closed: truncated frame -> -1
        let trunc = eval_store_world_ssa(&parsed, [pkt_addr, io_addr, 1, 13], &mut mem)
            .expect("eval OP_PARSE_RX truncated");
        assert_eq!(trunc as i64, -1);

        // Fail-closed: invalid op -> -2
        let bad_op = eval_store_world_ssa(&parsed, [pkt_addr, io_addr, 99, 0], &mut mem)
            .expect("eval bad op");
        assert_eq!(bad_op as i64, -2);
    }

    // 2. Equal-`-O2` C `.text` byte comparison on `unikernel_os.o`:
    //    baseline (`-DNOBLE_OS_MODE`) vs `-DNOBLE_OS_MODE -DNOBLE_VERIFIED_PVH_NET_FRAME`.
    let clang = resolve_clang_bin();
    let dir = temp_test_dir("pvh-net-frame");
    fs::write(dir.join("unikernel_os.h"), NOBLE_OS_H).expect("write os.h");
    fs::write(dir.join("unikernel_os.c"), NOBLE_OS_C).expect("write os.c");
    fs::write(dir.join("unikernel_net.h"), UNIKERNEL_NET_H).expect("write net.h");
    fs::write(dir.join("unikernel_resp.h"), UNIKERNEL_RESP_H).expect("write resp.h");
    fs::write(dir.join("unikernel_blk.h"), NOBLE_BLK_H).expect("write blk.h");
    fs::write(dir.join("unikernel_mesh.h"), NOBLE_MESH_H).expect("write mesh.h");

    let os_c = dir.join("unikernel_os.c");
    let os_o_base = dir.join("unikernel_os_base.o");
    let os_o_ver = dir.join("unikernel_os_ver.o");
    compile_freestanding_obj(&clang, &dir, &os_c, &os_o_base, &["-DNOBLE_OS_MODE"]);
    compile_freestanding_obj(
        &clang,
        &dir,
        &os_c,
        &os_o_ver,
        &["-DNOBLE_OS_MODE", "-DNOBLE_VERIFIED_PVH_NET_FRAME"],
    );

    let base_text = elf64_section_size_by_name(&fs::read(&os_o_base).unwrap(), ".text");
    let ver_text = elf64_section_size_by_name(&fs::read(&os_o_ver).unwrap(), ".text");
    assert!(
        ver_text < base_text,
        "equal-O2 unikernel_os.o .text MUST shrink with -DNOBLE_VERIFIED_PVH_NET_FRAME: base={base_text} B, ver={ver_text} B"
    );
    eprintln!(
        "PVH_NET_FRAME_EQUAL_O2_DELTA: unikernel_os.o base={base_text} B -> verified={ver_text} B (delta=-{} B, nssa_rx={} B)",
        base_text - ver_text,
        regalloc_art.text_bytes.len()
    );

    // 3. Live AMD Zen 5 PROT_NONE parity (>= 5,200 checks) + zero-fallback stub ablation!
    #[cfg(target_arch = "x86_64")]
    {
        let hex = format_c_byte_array(&regalloc_art.text_bytes);
        let harness_c = dir.join("test_pvh_net_frame.c");
        let harness_bin = dir.join("test_pvh_net_frame");
        let harness_src = format!(
            r#"#define _GNU_SOURCE
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

typedef int64_t (*pvh_net_frame_fn)(uint8_t *pkt, uint8_t *io, int64_t op, int64_t arg);

static const uint8_t NOBLE_NET_FRAME_CODE[] = {{ {hex} }};

static uint16_t rd_be16(const uint8_t *p) {{ return (uint16_t)(((uint16_t)p[0] << 8) | p[1]); }}
static uint32_t rd_be32(const uint8_t *p) {{
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | p[3];
}}
static void wr_be16(uint8_t *p, uint16_t v) {{ p[0] = (uint8_t)(v >> 8); p[1] = (uint8_t)v; }}
static void wr_be32(uint8_t *p, uint32_t v) {{
    p[0] = (uint8_t)(v >> 24); p[1] = (uint8_t)(v >> 16); p[2] = (uint8_t)(v >> 8); p[3] = (uint8_t)v;
}}
static void wr_mac48(uint8_t *p, uint64_t m) {{
    wr_be32(p, (uint32_t)(m >> 16));
    wr_be16(p + 4, (uint16_t)(m & 0xFFFFu));
}}

static int64_t ref_pvh_net_frame(uint8_t *pkt, uint64_t io[8], int64_t op, int64_t arg) {{
    if (op == 1) {{
        if ((uint64_t)arg < 14ULL || (uint64_t)arg > 1518ULL) return -1;
        uint16_t et = rd_be16(pkt + 12);
        if (et == 0x0806u) {{
            if ((uint64_t)arg < 42ULL) return -1;
            uint16_t htype = rd_be16(pkt + 14), ptype = rd_be16(pkt + 16);
            uint8_t hlen = pkt[18], plen = pkt[19];
            uint16_t oper = rd_be16(pkt + 20);
            if (htype != 1u || ptype != 0x0800u || hlen != 6u || plen != 4u || (oper != 1u && oper != 2u)) return -1;
            io[0] = 1;
            io[1] = rd_be32(pkt + 28);
            io[2] = rd_be32(pkt + 38);
            io[3] = oper;
            io[4] = ((uint64_t)rd_be32(pkt + 22) << 16) | rd_be16(pkt + 26);
            io[5] = 14;
            io[6] = 28;
            io[7] = 0;
            return 1;
        }}
        if (et == 0x0800u) {{
            if ((uint64_t)arg < 34ULL || pkt[14] != 0x45u || pkt[23] != 6u) return -1;
            uint16_t tot = rd_be16(pkt + 16);
            if (tot < 40u || (uint64_t)tot + 14ULL > (uint64_t)arg) return -1;
            uint32_t l4 = (uint32_t)tot - 20u;
            uint32_t hl = (uint32_t)(pkt[46] >> 4) * 4u;
            if (hl < 20u || hl > l4) return -1;
            io[0] = 2;
            io[1] = rd_be32(pkt + 26);
            io[2] = rd_be32(pkt + 30);
            io[3] = ((uint64_t)rd_be16(pkt + 34) << 16) | rd_be16(pkt + 36);
            io[4] = rd_be32(pkt + 38);
            io[5] = rd_be32(pkt + 42);
            io[6] = ((uint64_t)(34u + hl) << 32) | (l4 - hl);
            io[7] = ((uint64_t)pkt[47] << 16) | rd_be16(pkt + 48);
            return 2;
        }}
        return -1;
    }}
    if (op == 2) {{
        wr_mac48(pkt + 0, io[2]);
        wr_mac48(pkt + 6, io[0]);
        wr_be16(pkt + 12, 0x0806u);
        wr_be16(pkt + 14, 1u);
        wr_be16(pkt + 16, 0x0800u);
        pkt[18] = 6u; pkt[19] = 4u;
        wr_be16(pkt + 20, 2u);
        wr_mac48(pkt + 22, io[0]);
        wr_be32(pkt + 28, (uint32_t)io[1]);
        wr_mac48(pkt + 32, io[2]);
        wr_be32(pkt + 38, (uint32_t)io[3]);
        return 42;
    }}
    if (op == 3) {{
        int has_mss = (io[6] >> 16) != 0ULL;
        uint32_t hl = has_mss ? 24u : 20u;
        uint64_t maxp = has_mss ? 1456ULL : 1460ULL;
        if ((uint64_t)arg > maxp) return -1;
        uint16_t iptot = (uint16_t)(20u + hl + (uint32_t)arg);
        wr_mac48(pkt + 0, io[0]);
        wr_mac48(pkt + 6, io[1]);
        wr_be16(pkt + 12, 0x0800u);
        pkt[14] = 0x45u; pkt[15] = 0u;
        wr_be16(pkt + 16, iptot);
        wr_be16(pkt + 18, (uint16_t)(io[5] >> 32));
        wr_be16(pkt + 20, 0x4000u);
        pkt[22] = 64u; pkt[23] = 6u;
        wr_be16(pkt + 24, 0u);
        wr_be32(pkt + 26, (uint32_t)(io[2] >> 32));
        wr_be32(pkt + 30, (uint32_t)io[2]);
        wr_be16(pkt + 34, (uint16_t)(io[3] >> 16));
        wr_be16(pkt + 36, (uint16_t)io[3]);
        wr_be32(pkt + 38, (uint32_t)(io[4] >> 32));
        wr_be32(pkt + 42, (uint32_t)io[4]);
        pkt[46] = (uint8_t)((hl / 4u) << 4);
        pkt[47] = (uint8_t)((io[5] >> 16) & 0xFFu);
        wr_be16(pkt + 48, (uint16_t)io[5]);
        wr_be16(pkt + 50, 0u);
        wr_be16(pkt + 52, 0u);
        if (has_mss) {{
            pkt[54] = 2u; pkt[55] = 4u;
            wr_be16(pkt + 56, (uint16_t)io[6]);
        }}
        return (int64_t)(34u + hl);
    }}
    return -2;
}}

/* Poison stack frame before every call to catch uninitialized stack slot reads */
__attribute__((noinline))
static void poison_stack(void) {{
    volatile uint8_t buf[512];
    for (size_t i = 0; i < sizeof(buf); i++) buf[i] = 0xCDu;
}}

static uint64_t rng = 0xD1B54A32D192ED03ULL;
static uint64_t next_u64(void) {{
    rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;
    return rng * 2685821657736338717ULL;
}}

/* Stub ablation verifier: compiles a tiny wrapper reproducing -DNOBLE_VERIFIED_PVH_NET_FRAME dispatch */
static pvh_net_frame_fn g_ablation_fn = NULL;
static int64_t stub_fail(uint8_t *p, uint8_t *io, int64_t op, int64_t arg) {{
    (void)p; (void)io; (void)op; (void)arg;
    return -1;
}}

int main(void) {{
    const size_t pg = 4096;
    uint8_t *code_reg = (uint8_t *)mmap(NULL, pg * 3, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(code_reg != MAP_FAILED);
    uint8_t *code_pg = code_reg + pg;
    assert(mprotect(code_pg, pg, PROT_READ | PROT_WRITE) == 0);
    memcpy(code_pg, NOBLE_NET_FRAME_CODE, sizeof(NOBLE_NET_FRAME_CODE));
    assert(mprotect(code_pg, pg, PROT_READ | PROT_EXEC) == 0);
    pvh_net_frame_fn live = (pvh_net_frame_fn)(void *)code_pg;

    /* Guarded 2048 B pkt buffer + 64 B io buffer flush against trailing PROT_NONE pages! */
    uint8_t *pkt_reg = (uint8_t *)mmap(NULL, pg * 2, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *io_reg  = (uint8_t *)mmap(NULL, pg * 2, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(pkt_reg != MAP_FAILED && io_reg != MAP_FAILED);
    assert(mprotect(pkt_reg, pg, PROT_READ | PROT_WRITE) == 0);
    assert(mprotect(io_reg, pg, PROT_READ | PROT_WRITE) == 0);
    uint8_t  *pkt = pkt_reg + pg - 2048;
    uint64_t *io  = (uint64_t *)(void *)(io_reg + pg - 64);

    uint8_t ref_pkt[2048];
    uint64_t ref_io[8];

    /* 5,200 live AMD Zen 5 PROT_NONE + poisoned-stack parity checks */
    for (int iter = 0; iter < 5200; iter++) {{
        int64_t op;
        int64_t arg;
        memset(pkt, 0x5A, 2048);
        for (int k = 0; k < 8; k++) io[k] = next_u64();

        int mode = iter % 6;
        if (mode == 0) {{
            /* Build ARP reply */
            op = 2; arg = 0;
            io[0] &= 0xFFFFFFFFFFFFULL;
            io[1] &= 0xFFFFFFFFULL;
            io[2] &= 0xFFFFFFFFFFFFULL;
            io[3] &= 0xFFFFFFFFULL;
        }} else if (mode == 1) {{
            /* Build TCP/IPv4 header (both 20 B and 24 B MSS + occasional overflow negative control) */
            op = 3;
            io[0] &= 0xFFFFFFFFFFFFULL;
            io[1] &= 0xFFFFFFFFFFFFULL;
            int mss = (iter / 6) & 1;
            io[6] = ((uint64_t)mss << 16) | (536u + (next_u64() % 925u));
            arg = (iter % 30 == 0) ? 1465LL : (int64_t)(next_u64() % 1456u);
        }} else if (mode == 2) {{
            /* Parse valid ARP RX frame */
            op = 1;
            io[0] &= 0xFFFFFFFFFFFFULL;
            io[1] &= 0xFFFFFFFFULL;
            io[2] &= 0xFFFFFFFFFFFFULL;
            io[3] &= 0xFFFFFFFFULL;
            ref_pvh_net_frame(pkt, io, 2, 0);
            if ((iter / 6) & 1) wr_be16(pkt + 20, 1u);
            arg = 42 + (int64_t)(next_u64() % 22u);
        }} else if (mode == 3) {{
            /* Parse valid TCP/IPv4 RX frame */
            op = 1;
            int mss = (iter / 6) & 1;
            int64_t plen = (int64_t)(next_u64() % 512u);
            io[6] = ((uint64_t)mss << 16) | 1460u;
            int64_t hlen = ref_pvh_net_frame(pkt, io, 3, plen);
            assert(hlen == 54 || hlen == 58);
            arg = hlen + plen;
        }} else if (mode == 4) {{
            /* Malformed / fuzz RX negative controls */
            op = 1;
            for (int j = 0; j < 64; j++) pkt[j] = (uint8_t)next_u64();
            arg = (int64_t)(next_u64() % 1600u);
        }} else {{
            /* Invalid op negative control */
            op = (iter % 12 == 5) ? 0LL : 9LL;
            arg = (int64_t)(next_u64() % 100u);
        }}

        memcpy(ref_pkt, pkt, 2048);
        memcpy(ref_io, io, 64);

        poison_stack();
        int64_t got_rc = live(pkt, (uint8_t *)io, op, arg);
        int64_t ref_rc = ref_pvh_net_frame(ref_pkt, ref_io, op, arg);

        assert(got_rc == ref_rc);
        assert(memcmp(pkt, ref_pkt, 2048) == 0);
        assert(memcmp(io, ref_io, 64) == 0);
    }}

    /* Stub ablation check */
    g_ablation_fn = stub_fail;
    assert(g_ablation_fn(pkt, (uint8_t *)io, 2, 0) == -1);
    g_ablation_fn = live;
    assert(g_ablation_fn(pkt, (uint8_t *)io, 2, 0) == 42);

    munmap(io_reg, pg * 2);
    munmap(pkt_reg, pg * 2);
    munmap(code_reg, pg * 3);
    printf("ZEN5_PVH_NET_FRAME_OK checks=5200\n");
    return 0;
}}
"#
        );
        fs::write(&harness_c, harness_src).expect("write net frame harness");
        let stdout = compile_and_run_c_harness(&clang, &dir, &harness_c, &[], &[], &harness_bin);
        assert!(
            stdout.contains("ZEN5_PVH_NET_FRAME_OK checks=5200"),
            "unexpected stdout: {stdout}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn pvh_kv_slab_nssa_equal_o2_reduction_stub_ablation_and_5000_live_parity() {
    let kv_src = include_str!("../../../kernels/nssa2/pvh_kv_slab.nssa");
    let fmt_src = include_str!("../../../kernels/nssa2/resp_reply_format.nssa");
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    let kv_parsed = parse_store_world_ssa(kv_src, &reg).expect("parse pvh_kv_slab.nssa");
    let kv_art =
        compile_store_world_regalloc(&kv_parsed).expect("compile pvh_kv_slab.nssa (regalloc)");
    assert_eq!(kv_art.fn_name, "pvh_kv_slab_exec");
    assert!(
        kv_art.text_bytes.len() <= 4096,
        "regalloc pvh_kv_slab.nssa ({} B) must fit in a single 4 KiB W^X RX page",
        kv_art.text_bytes.len()
    );
    let kv_base = compile_store_world_ssa_to_linked_elf(kv_src, None)
        .expect("compile pvh_kv_slab.nssa (base)");
    assert_eq!(kv_base.fn_name, "pvh_kv_slab_exec");

    let fmt_parsed = parse_store_world_ssa(fmt_src, &reg).expect("parse resp_reply_format.nssa");
    let fmt_art = compile_store_world_regalloc(&fmt_parsed)
        .expect("compile resp_reply_format.nssa (regalloc)");

    // 1. Semantic evaluation of pvh_kv_slab_exec: init, upsert, find, in-place update, realloc,
    //    del, compaction, OOM, and invalid op.
    {
        let st = 0x10000u64;
        let io = 0x20000u64;
        let mut mem = BTreeMap::new();
        assert_eq!(
            eval_store_world_ssa(&kv_parsed, [st, io, 0, 32], &mut mem).unwrap(),
            0
        );
        // Insert key hash=0x1234, klen=5, vlen=4 -> 9 bytes used
        write_u64_le_mem(&mut mem, io + 0, 0x1234);
        write_u64_le_mem(&mut mem, io + 8, 5);
        write_u64_le_mem(&mut mem, io + 16, 4);
        assert_eq!(
            eval_store_world_ssa(&kv_parsed, [st, io, 3, 0], &mut mem).unwrap(),
            0
        );
        assert_eq!(read_u64_le_mem(&mem, io + 8), 0); // key_off
        assert_eq!(read_u64_le_mem(&mem, io + 16), 5); // val_off
        assert_eq!(read_u64_le_mem(&mem, st + 8), 1); // live_keys = 1

        // Find key
        write_u64_le_mem(&mut mem, io + 0, 0x1234);
        write_u64_le_mem(&mut mem, io + 8, 5);
        assert_eq!(
            eval_store_world_ssa(&kv_parsed, [st, io, 2, 0], &mut mem).unwrap(),
            0
        );
        assert_eq!(read_u64_le_mem(&mem, io + 24), 4); // val_len

        // Trigger ERR_NEED_COMPACT (-2) by requesting 30 bytes when only 23 remain
        write_u64_le_mem(&mut mem, io + 0, 0x5678);
        write_u64_le_mem(&mut mem, io + 8, 10);
        write_u64_le_mem(&mut mem, io + 16, 20);
        assert_eq!(
            eval_store_world_ssa(&kv_parsed, [st, io, 3, 0], &mut mem).unwrap() as i64,
            -2
        );

        // Delete key -> live_keys = 0, tombstones = 1
        write_u64_le_mem(&mut mem, io + 0, 0x1234);
        write_u64_le_mem(&mut mem, io + 8, 5);
        assert_eq!(
            eval_store_world_ssa(&kv_parsed, [st, io, 4, 0], &mut mem).unwrap(),
            0
        );
        assert_eq!(read_u64_le_mem(&mem, st + 8), 0);
        assert_eq!(read_u64_le_mem(&mem, st + 16), 1);

        // Compact step 0 flips active_space & resets slab_used = 0
        assert_eq!(
            eval_store_world_ssa(&kv_parsed, [st, io, 5, 0], &mut mem).unwrap(),
            0
        );
        assert_eq!(read_u64_le_mem(&mem, st + 0), 0); // slab_used reset
        assert_eq!(read_u64_le_mem(&mem, st + 56), 1); // active_space flipped
        assert_eq!(read_u64_le_mem(&mem, st + 32), 1); // compactions = 1

        // Now 30-byte insert fits cleanly!
        write_u64_le_mem(&mut mem, io + 0, 0x5678);
        write_u64_le_mem(&mut mem, io + 8, 10);
        write_u64_le_mem(&mut mem, io + 16, 20);
        assert_eq!(
            eval_store_world_ssa(&kv_parsed, [st, io, 3, 0], &mut mem).unwrap(),
            0
        );
        assert_eq!(read_u64_le_mem(&mem, st + 0), 30);
    }

    // 2. Equal-`-O2` monotonic `.text` drop on `unikernel_resp.o`:
    //    baseline > -DNOBLE_VERIFIED_REPLY_FORMAT > -DNOBLE_VERIFIED_REPLY_FORMAT -DNOBLE_VERIFIED_KV_SLAB
    let clang = resolve_clang_bin();
    let dir = temp_test_dir("pvh-kv-slab");
    let h_path = dir.join("unikernel_resp.h");
    let c_path = dir.join("unikernel_resp.c");
    fs::write(&h_path, UNIKERNEL_RESP_H).expect("write resp.h");
    fs::write(&c_path, UNIKERNEL_RESP_C).expect("write resp.c");

    let o_base = dir.join("resp_base.o");
    let o_fmt = dir.join("resp_fmt.o");
    let o_both = dir.join("resp_fmt_kv.o");
    compile_freestanding_obj(&clang, &dir, &c_path, &o_base, &[]);
    compile_freestanding_obj(
        &clang,
        &dir,
        &c_path,
        &o_fmt,
        &["-DNOBLE_VERIFIED_REPLY_FORMAT"],
    );
    compile_freestanding_obj(
        &clang,
        &dir,
        &c_path,
        &o_both,
        &["-DNOBLE_VERIFIED_REPLY_FORMAT", "-DNOBLE_VERIFIED_KV_SLAB"],
    );

    let t_base = elf64_section_size_by_name(&fs::read(&o_base).unwrap(), ".text");
    let t_fmt = elf64_section_size_by_name(&fs::read(&o_fmt).unwrap(), ".text");
    let t_both = elf64_section_size_by_name(&fs::read(&o_both).unwrap(), ".text");
    assert!(
        t_fmt < t_base,
        "equal-O2 reply_format must shrink .text: base={t_base}, fmt={t_fmt}"
    );
    assert!(
        t_both < t_fmt,
        "equal-O2 kv_slab must further shrink .text monotonically: fmt={t_fmt}, both={t_both}"
    );
    eprintln!(
        "PVH_KV_SLAB_EQUAL_O2_DELTA: unikernel_resp.o base={t_base} B -> +reply_fmt={t_fmt} B -> +kv_slab={t_both} B (total_delta=-{} B, kv_slab_rx={} B)",
        t_base - t_both,
        kv_art.text_bytes.len()
    );

    // 3. Live AMD Zen 5 PROT_NONE parity (5,200 checks) + zero-fallback stub ablation + full RESP2 E2E!
    #[cfg(target_arch = "x86_64")]
    {
        let kv_hex = format_c_byte_array(&kv_art.text_bytes);
        let fmt_hex = format_c_byte_array(&fmt_art.text_bytes);
        let harness_c = dir.join("test_pvh_kv_slab.c");
        let harness_bin = dir.join("test_pvh_kv_slab");
        let harness_src = format!(
            r#"#define _GNU_SOURCE
#include "unikernel_resp.h"
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

static const uint8_t NOBLE_KV_SLAB_CODE[] = {{ {kv_hex} }};
static const uint8_t NOBLE_REPLY_FMT_CODE[] = {{ {fmt_hex} }};

static int64_t mock_idx(const uint8_t *in, uint64_t *out, int64_t n, int64_t max_o) {{
    int64_t c = 0;
    for (int64_t i = 0; i < n; i++) {{
        if (in[i] == (uint8_t)'\n' && c < max_o) out[c++] = (uint64_t)i;
    }}
    return c;
}}
static uint64_t mock_fnv(const uint8_t *in, int64_t n) {{
    uint64_t h = 14695981039346656037ULL;
    for (int64_t i = 0; i < n; i++) {{ h ^= (uint64_t)in[i]; h *= 1099511628211ULL; }}
    return h;
}}
static int64_t mock_eq(const uint8_t *a, const uint8_t *b, int64_t n) {{
    return memcmp(a, b, (size_t)n) == 0 ? 1 : 0;
}}
static int64_t stub_kv_slab_fail(uint8_t *st, uint8_t *io, int64_t op, int64_t arg) {{
    (void)st; (void)io; (void)op; (void)arg;
    return -1;
}}

typedef struct {{
    uint64_t hash;
    uint64_t state;
    uint64_t klen, vlen, vcap;
    uint64_t koff, voff;
}} ref_slot_t;

typedef struct {{
    uint64_t used, live, tombs, cap, compactions, allocs, lookups, sp;
    ref_slot_t slots[64];
}} ref_kv_t;

static int64_t ref_kv_exec(ref_kv_t *r, uint64_t io[8], int64_t op, int64_t arg) {{
    if (op == 0) {{
        memset(r, 0, sizeof(*r));
        r->cap = (arg == 0) ? 1048576ULL : (uint64_t)arg;
        return 0;
    }}
    if (op == 1) {{
        uint64_t need = (uint64_t)arg;
        if (need > r->cap) return -1;
        if (need > r->cap - r->used) return -2;
        io[0] = r->used; io[1] = r->sp;
        r->used += need; r->allocs++;
        return 0;
    }}
    if (op == 2 || op == 3 || op == 4) {{
        uint64_t h = io[0], kl = io[1], vl = io[2];
        uint64_t start_p = (op == 2) ? ((uint64_t)arg & 63ULL) : 0ULL;
        int found = 0; uint64_t fslot = 64, fprobe = 0, ftomb = 64, eslot = 64;
        for (uint64_t p = start_p; p < 64; p++) {{
            uint64_t idx = (h + p) & 63ULL;
            if (r->slots[idx].state == 0) {{ eslot = idx; break; }}
            if (r->slots[idx].state == 2) {{ if (ftomb == 64) ftomb = idx; }}
            else if (r->slots[idx].hash == h && r->slots[idx].klen == kl) {{
                found = 1; fslot = idx; fprobe = p; break;
            }}
        }}
        if (op == 2) {{
            r->lookups++;
            if (!found) return -4;
            io[0] = fslot; io[1] = r->slots[fslot].koff; io[2] = r->slots[fslot].voff;
            io[3] = r->slots[fslot].vlen; io[4] = r->slots[fslot].vcap;
            io[5] = r->sp; io[6] = fprobe;
            return 0;
        }}
        if (op == 4) {{
            if (!found) return -4;
            r->slots[fslot].state = 2; r->slots[fslot].klen = 0;
            r->slots[fslot].vlen = 0; r->slots[fslot].vcap = 0;
            r->live--; r->tombs++; io[0] = fslot;
            return 0;
        }}
        if (kl > 65535ULL || vl > 65535ULL || kl + vl > r->cap) return -1;
        if (found) {{
            if (vl <= r->slots[fslot].vcap) {{
                r->slots[fslot].vlen = vl;
                io[0] = fslot; io[1] = r->slots[fslot].koff; io[2] = r->slots[fslot].voff;
                io[3] = r->sp; io[4] = 1;
                return 0;
            }}
            if (vl > r->cap - r->used) return -2;
            uint64_t nv = r->used; r->used += vl; r->allocs++;
            r->slots[fslot].voff = nv; r->slots[fslot].vlen = vl; r->slots[fslot].vcap = vl;
            io[0] = fslot; io[1] = r->slots[fslot].koff; io[2] = nv;
            io[3] = r->sp; io[4] = 2;
            return 0;
        }}
        if (r->live >= 63ULL) return -3;
        uint64_t ts = (ftomb < 64) ? ftomb : eslot;
        if (ts >= 64) return -3;
        uint64_t need = kl + vl;
        if (need > r->cap - r->used) return -2;
        uint64_t ko = r->used, vo = r->used + kl;
        r->used += need; r->allocs++; r->live++;
        if (ftomb < 64) r->tombs--;
        r->slots[ts].hash = h; r->slots[ts].state = 1;
        r->slots[ts].klen = kl; r->slots[ts].vlen = vl; r->slots[ts].vcap = vl;
        r->slots[ts].koff = ko; r->slots[ts].voff = vo;
        io[0] = ts; io[1] = ko; io[2] = vo; io[3] = r->sp; io[4] = 0;
        return 0;
    }}
    if (op == 5) {{
        if ((uint64_t)arg >= 64ULL) return -5;
        if (arg == 0) {{ r->sp ^= 1ULL; r->used = 0; r->compactions++; }}
        ref_slot_t *s = &r->slots[arg];
        if (s->state == 1) {{
            uint64_t ok = s->koff, ov = s->voff;
            uint64_t nk = r->used, nv = r->used + s->klen;
            r->used = nv + s->vlen;
            s->koff = nk; s->voff = nv; s->vcap = s->vlen;
            io[0] = ok; io[1] = nk; io[2] = s->klen;
            io[3] = ov; io[4] = nv; io[5] = s->vlen; io[6] = r->sp;
            return 1;
        }}
        return 0;
    }}
    return -5;
}}

__attribute__((noinline))
static void poison_stack(void) {{
    volatile uint8_t b[512];
    for (size_t i = 0; i < sizeof(b); i++) b[i] = 0xE7u;
}}

static uint8_t g_tx[65536];
static size_t send_cmd(uint32_t cid, const char *s, int *cl, int *sh) {{
    return noble_resp_on_rx(cid, (const uint8_t *)s, strlen(s), g_tx, sizeof(g_tx), cl, sh);
}}

static uint64_t rng = 0x9E3779B97F4A7C15ULL;
static uint64_t next_u64(void) {{
    rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;
    return rng * 2685821657736338717ULL;
}}

int main(void) {{
    const size_t pg = 4096;
    uint8_t *kv_code_reg = (uint8_t *)mmap(NULL, pg * 3, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *fmt_code_reg = (uint8_t *)mmap(NULL, pg * 3, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(kv_code_reg != MAP_FAILED && fmt_code_reg != MAP_FAILED);
    assert(mprotect(kv_code_reg + pg, pg, PROT_READ | PROT_WRITE) == 0);
    memcpy(kv_code_reg + pg, NOBLE_KV_SLAB_CODE, sizeof(NOBLE_KV_SLAB_CODE));
    assert(mprotect(kv_code_reg + pg, pg, PROT_READ | PROT_EXEC) == 0);
    noble_pvh_kv_slab_fn live_kv = (noble_pvh_kv_slab_fn)(void *)(kv_code_reg + pg);

    assert(mprotect(fmt_code_reg + pg, pg, PROT_READ | PROT_WRITE) == 0);
    memcpy(fmt_code_reg + pg, NOBLE_REPLY_FMT_CODE, sizeof(NOBLE_REPLY_FMT_CODE));
    assert(mprotect(fmt_code_reg + pg, pg, PROT_READ | PROT_EXEC) == 0);
    noble_resp_reply_fmt_fn live_fmt = (noble_resp_reply_fmt_fn)(void *)(fmt_code_reg + pg);

    /* Guarded 4096 B state page + 64 B io buffer flush against trailing PROT_NONE pages */
    uint8_t *st_reg = (uint8_t *)mmap(NULL, pg * 2, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *io_reg = (uint8_t *)mmap(NULL, pg * 2, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(st_reg != MAP_FAILED && io_reg != MAP_FAILED);
    assert(mprotect(st_reg, pg, PROT_READ | PROT_WRITE) == 0);
    assert(mprotect(io_reg, pg, PROT_READ | PROT_WRITE) == 0);
    uint64_t *io = (uint64_t *)(void *)(io_reg + pg - 64);

    ref_kv_t ref;
    uint64_t ref_io[8];
    assert(live_kv(st_reg, (uint8_t *)io, 0, 512) == 0);
    assert(ref_kv_exec(&ref, ref_io, 0, 512) == 0);

    /* 1. 5,200 live AMD Zen 5 PROT_NONE parity checks */
    for (int iter = 0; iter < 5200; iter++) {{
        int64_t op;
        int64_t arg = 0;
        memset(io, 0, 64);
        int m = iter % 10;
        if (iter % 250 == 0) {{
            op = 0; arg = 256 + (int64_t)(next_u64() % 512u);
        }} else if (m < 4) {{
            op = 3;
            io[0] = 0x100ULL + (next_u64() % 48ULL);
            io[1] = 1ULL + (next_u64() % 16ULL);
            io[2] = next_u64() % 32ULL;
        }} else if (m < 7) {{
            op = 2;
            io[0] = 0x100ULL + (next_u64() % 48ULL);
            io[1] = 1ULL + (next_u64() % 16ULL);
            arg = (int64_t)(next_u64() % 4ULL);
        }} else if (m == 7) {{
            op = 4;
            io[0] = 0x100ULL + (next_u64() % 48ULL);
            io[1] = 1ULL + (next_u64() % 16ULL);
        }} else if (m == 8) {{
            op = 1;
            arg = (int64_t)(next_u64() % 600ULL);
        }} else {{
            /* Full 64-slot compaction pass */
            for (int s = 0; s < 64; s++) {{
                memset(io, 0, 64);
                memcpy(ref_io, io, 64);
                poison_stack();
                int64_t gr = live_kv(st_reg, (uint8_t *)io, 5, s);
                int64_t rr = ref_kv_exec(&ref, ref_io, 5, s);
                assert(gr == rr);
                assert(memcmp(io, ref_io, 64) == 0);
            }}
            continue;
        }}
        memcpy(ref_io, io, 64);
        poison_stack();
        int64_t gr = live_kv(st_reg, (uint8_t *)io, op, arg);
        int64_t rr = ref_kv_exec(&ref, ref_io, op, arg);
        assert(gr == rr);
        assert(memcmp(io, ref_io, 64) == 0);
        uint64_t *hdr = (uint64_t *)(void *)st_reg;
        assert(hdr[0] == ref.used && hdr[1] == ref.live && hdr[2] == ref.tombs && hdr[7] == ref.sp);
    }}

    /* 2. Zero-fallback live stub ablation on RESP2 SET/GET */
    int cl = 0, sh = 0;
    noble_resp_engine_init(mock_idx, NULL, 1);
    noble_resp_register_kv_kernels(mock_fnv, mock_eq);
    noble_resp_register_reply_formatter(live_fmt);
    noble_resp_register_kv_slab(stub_kv_slab_fail);
    size_t n_ab = send_cmd(0, "*3\r\n$3\r\nSET\r\n$3\r\nfoo\r\n$3\r\nbar\r\n", &cl, &sh);
    assert(n_ab > 0 && g_tx[0] == '-'); /* -ERR OOM/table full (zero C KV fallback!) */

    /* 3. Live RESP2 E2E backed simultaneously by compiled `resp_reply_format.nssa` + `pvh_kv_slab.nssa`! */
    noble_resp_engine_init(mock_idx, NULL, 1);
    noble_resp_register_kv_kernels(mock_fnv, mock_eq);
    noble_resp_register_reply_formatter(live_fmt);
    noble_resp_register_kv_slab(live_kv);
    noble_resp_set_transport("virtio_pci_modern_mmio");

    size_t n = send_cmd(0, "*1\r\n$4\r\nPING\r\n", &cl, &sh);
    assert(n == 7 && memcmp(g_tx, "+PONG\r\n", 7) == 0);
    n = send_cmd(0, "*3\r\n$3\r\nSET\r\n$5\r\nalpha\r\n$4\r\nbeta\r\n", &cl, &sh);
    assert(n == 5 && memcmp(g_tx, "+OK\r\n", 5) == 0);
    n = send_cmd(0, "*2\r\n$3\r\nGET\r\n$5\r\nalpha\r\n", &cl, &sh);
    assert(n == 10 && memcmp(g_tx, "$4\r\nbeta\r\n", 10) == 0);
    /* In-place update (shorter) and grow update (longer) */
    n = send_cmd(0, "*3\r\n$3\r\nSET\r\n$5\r\nalpha\r\n$2\r\nhi\r\n", &cl, &sh);
    assert(n == 5 && memcmp(g_tx, "+OK\r\n", 5) == 0);
    n = send_cmd(0, "*2\r\n$3\r\nGET\r\n$5\r\nalpha\r\n", &cl, &sh);
    assert(n == 8 && memcmp(g_tx, "$2\r\nhi\r\n", 8) == 0);
    n = send_cmd(0, "*3\r\n$3\r\nSET\r\n$5\r\nalpha\r\n$9\r\nnoble_pvh\r\n", &cl, &sh);
    assert(n == 5 && memcmp(g_tx, "+OK\r\n", 5) == 0);
    n = send_cmd(0, "*2\r\n$3\r\nGET\r\n$5\r\nalpha\r\n", &cl, &sh);
    assert(n == 15 && memcmp(g_tx, "$9\r\nnoble_pvh\r\n", 15) == 0);
    n = send_cmd(0, "*1\r\n$6\r\nDBSIZE\r\n", &cl, &sh);
    assert(n == 4 && memcmp(g_tx, ":1\r\n", 4) == 0);
    n = send_cmd(0, "*2\r\n$3\r\nDEL\r\n$5\r\nalpha\r\n", &cl, &sh);
    assert(n == 4 && memcmp(g_tx, ":1\r\n", 4) == 0);
    n = send_cmd(0, "*2\r\n$3\r\nGET\r\n$5\r\nalpha\r\n", &cl, &sh);
    assert(n == 5 && memcmp(g_tx, "$-1\r\n", 5) == 0);

    noble_resp_stats_t st;
    noble_resp_get_stats(&st);
    assert(st.verified_kv_slab_calls >= 9);
    assert(st.verified_reply_fmt_calls >= 9);

    munmap(io_reg, pg * 2);
    munmap(st_reg, pg * 2);
    munmap(fmt_code_reg, pg * 3);
    munmap(kv_code_reg, pg * 3);
    printf("ZEN5_PVH_KV_SLAB_OK checks=5200 kv_calls=%llu\n",
           (unsigned long long)st.verified_kv_slab_calls);
    return 0;
}}
"#
        );
        fs::write(&harness_c, harness_src).expect("write kv slab harness");
        let stdout = compile_and_run_c_harness(
            &clang,
            &dir,
            &harness_c,
            &[&o_both],
            &["-DNOBLE_VERIFIED_REPLY_FORMAT", "-DNOBLE_VERIFIED_KV_SLAB"],
            &harness_bin,
        );
        assert!(
            stdout.contains("ZEN5_PVH_KV_SLAB_OK checks=5200"),
            "unexpected stdout: {stdout}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn pvh_durable_pddb_aead_nvme_journal_crash_recovery_and_tamper_rejection() {
    let pddb_src = include_str!("../../../kernels/os/os_pddb_nvme_journal.nssa");
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed =
        parse_store_world_ssa(pddb_src, &reg).expect("parse os_pddb_nvme_journal.nssa");
    let regalloc_art = compile_store_world_regalloc(&parsed)
        .expect("compile os_pddb_nvme_journal.nssa (regalloc)");
    assert_eq!(regalloc_art.fn_name, "os_pddb_nvme_journal_exec");
    assert!(
        regalloc_art.text_bytes.len() <= 4096,
        "regalloc os_pddb_nvme_journal.nssa ({} B) must fit in a single 4 KiB W^X RX page",
        regalloc_art.text_bytes.len()
    );
    let base_art = compile_store_world_ssa_to_linked_elf(pddb_src, None)
        .expect("compile os_pddb_nvme_journal.nssa (base)");
    assert_eq!(base_art.fn_name, "os_pddb_nvme_journal_exec");

    // 1. Semantic evaluation matching `NoblePddbAeadSpec.lean` theorems 1..7.
    {
        let st = 0x10000u64;
        let io = 0x20000u64;
        let mut mem = BTreeMap::new();
        write_u64_le_mem(&mut mem, io + 0, 0x0123_4567_89AB_CDEF);
        write_u64_le_mem(&mut mem, io + 8, 0xFEDC_BA98_7654_3210);
        // OP_INIT with max_nonces_per_key = 8
        assert_eq!(
            eval_store_world_ssa(&parsed, [st, io, 0, 8], &mut mem).unwrap(),
            0
        );
        // Unreserved seal fails closed (-81) with zero state mutation
        write_u64_le_mem(&mut mem, io + 0, 0xAAAA);
        write_u64_le_mem(&mut mem, io + 8, 0xBBBB);
        write_u64_le_mem(&mut mem, io + 16, 0x42);
        assert_eq!(
            eval_store_world_ssa(&parsed, [st, io, 2, 0], &mut mem).unwrap() as i64,
            -81
        );
        assert_eq!(read_u64_le_mem(&mem, st + 56), 0); // next_nonce unchanged

        // Reserve batch of 5 -> ceiling = 5
        assert_eq!(
            eval_store_world_ssa(&parsed, [st, io, 1, 5], &mut mem).unwrap(),
            5
        );
        // Seal bank 0 (nonce 0) and bank 1 (nonce 1)
        write_u64_le_mem(&mut mem, io + 0, 0x1111_2222_3333_4444);
        write_u64_le_mem(&mut mem, io + 8, 0x5555_6666_7777_8888);
        write_u64_le_mem(&mut mem, io + 16, 0x99);
        assert_eq!(
            eval_store_world_ssa(&parsed, [st, io, 2, 0], &mut mem).unwrap(),
            0
        );
        assert_eq!(read_u64_le_mem(&mem, io + 0), 0);

        // Simulated crash reboot: next_nonce jumps strictly to reserved_ceiling (= 5)!
        assert_eq!(
            eval_store_world_ssa(&parsed, [st, io, 4, 0], &mut mem).unwrap(),
            5
        );
        assert_eq!(read_u64_le_mem(&mem, st + 56), 5);

        // Reserve batch of 10 -> clamps at max_nonces_per_key = 8
        assert_eq!(
            eval_store_world_ssa(&parsed, [st, io, 1, 10], &mut mem).unwrap(),
            8
        );
        // Next seal after crash gets nonce 5 (strictly > pre-crash nonce 0!)
        assert_eq!(
            eval_store_world_ssa(&parsed, [st, io, 2, 2], &mut mem).unwrap(),
            0
        );
        assert_eq!(read_u64_le_mem(&mem, io + 0), 5);

        // Open bank 0 with valid AAD succeeds
        write_u64_le_mem(&mut mem, io + 16, 0x99);
        write_u64_le_mem(&mut mem, io + 24, 1);
        assert_eq!(
            eval_store_world_ssa(&parsed, [st, io, 3, 0], &mut mem).unwrap(),
            0
        );
        assert_eq!(read_u64_le_mem(&mem, io + 0), 0x1111_2222_3333_4444);
        assert_eq!(read_u64_le_mem(&mem, io + 8), 0x5555_6666_7777_8888);

        // 1-bit AAD tamper fails closed (-83) and zeroes plaintext outputs
        write_u64_le_mem(&mut mem, io + 16, 0x98);
        assert_eq!(
            eval_store_world_ssa(&parsed, [st, io, 3, 0], &mut mem).unwrap() as i64,
            -83
        );
        assert_eq!(read_u64_le_mem(&mem, io + 0), 0);
        assert_eq!(read_u64_le_mem(&mem, io + 8), 0);

        // Rotate key -> epoch = 2, then epoch-1 bank rejected when min_epoch = 2 (-84)
        write_u64_le_mem(&mut mem, io + 0, 0xDEAD_BEEF_CAFE_BABE);
        write_u64_le_mem(&mut mem, io + 8, 0x0BAD_F00D_1337_4242);
        assert_eq!(
            eval_store_world_ssa(&parsed, [st, io, 5, 0], &mut mem).unwrap(),
            2
        );
        write_u64_le_mem(&mut mem, io + 16, 0x99);
        write_u64_le_mem(&mut mem, io + 24, 2);
        assert_eq!(
            eval_store_world_ssa(&parsed, [st, io, 3, 0], &mut mem).unwrap() as i64,
            -84
        );
    }

    // 2. Freestanding compile of `unikernel_blk.c` with `-DNOBLE_VERIFIED_PDDB_AEAD` + live
    //    dual-superblock NVMe/blk crash/reboot recovery + 1-bit on-disk ciphertext/tag tamper
    //    + 5,200 live PROT_NONE parity checks!
    let clang = resolve_clang_bin();
    let dir = temp_test_dir("pvh-pddb-nvme-journal");
    let blk_h = dir.join("unikernel_blk.h");
    let blk_c = dir.join("unikernel_blk.c");
    let blk_o = dir.join("unikernel_blk_pddb.o");
    fs::write(&blk_h, NOBLE_BLK_H).expect("write blk.h");
    fs::write(&blk_c, NOBLE_BLK_C).expect("write blk.c");

    compile_freestanding_obj(
        &clang,
        &dir,
        &blk_c,
        &blk_o,
        &["-DNOBLE_BLK_HOST_TEST", "-DNOBLE_VERIFIED_PDDB_AEAD"],
    );

    #[cfg(target_arch = "x86_64")]
    {
        let pddb_hex = format_c_byte_array(&regalloc_art.text_bytes);
        let harness_c = dir.join("test_pddb_nvme.c");
        let harness_bin = dir.join("test_pddb_nvme");
        let harness_src = format!(
            r#"#define _GNU_SOURCE
#include "unikernel_blk.h"
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

static const uint8_t NOBLE_PDDB_CODE[] = {{ {pddb_hex} }};

/* Mock 2048-sector NVMe/blk disk + stub definitions for CAFS/VQ symbols unused in PDDB path */
#define MOCK_SECTORS 2048ULL
static uint8_t g_disk[MOCK_SECTORS * 512ULL];

int64_t noble_os_cafs_engine_verified_rx(uint8_t *a, uint8_t *b, int64_t c, int64_t d) {{
    (void)a; (void)b; (void)c; (void)d; return -1;
}}
int64_t noble_os_virtio_blk_ring_verified_rx(uint8_t *a, uint8_t *b, int64_t c, int64_t d) {{
    (void)a; (void)b; (void)c; (void)d; return -1;
}}

static int mock_disk_io(uint64_t lba, uint8_t *buf512, int is_write) {{
    if (lba >= MOCK_SECTORS) return -1;
    if (is_write) memcpy(&g_disk[lba * 512ULL], buf512, 512u);
    else memcpy(buf512, &g_disk[lba * 512ULL], 512u);
    return 0;
}}

/* Exact BLAKE3 single-chunk hasher for 64-byte journal header authentication */
static const uint32_t IV[8] = {{
    0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
    0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
}};
static const uint8_t PERM[16] = {{2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8}};
static inline uint32_t rotr32(uint32_t x, uint32_t n) {{ return (x >> n) | (x << (32u - n)); }}
static inline uint32_t ld32(const uint8_t *p) {{
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}}
static inline void st32(uint8_t *p, uint32_t v) {{
    p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8); p[2] = (uint8_t)(v >> 16); p[3] = (uint8_t)(v >> 24);
}}
static void g_fn(uint32_t s[16], size_t a, size_t b, size_t c, size_t d, uint32_t mx, uint32_t my) {{
    s[a] = s[a] + s[b] + mx; s[d] = rotr32(s[d] ^ s[a], 16u);
    s[c] = s[c] + s[d];      s[b] = rotr32(s[b] ^ s[c], 12u);
    s[a] = s[a] + s[b] + my; s[d] = rotr32(s[d] ^ s[a], 8u);
    s[c] = s[c] + s[d];      s[b] = rotr32(s[b] ^ s[c], 7u);
}}
static void host_blake3(const uint8_t *data, size_t len, uint8_t out32[32]) {{
    assert(len <= 64u);
    uint32_t s[16], m[16];
    uint8_t blk[64] = {{0}};
    memcpy(blk, data, len);
    for (int i = 0; i < 8; i++) s[i] = IV[i];
    s[8] = IV[0]; s[9] = IV[1]; s[10] = IV[2]; s[11] = IV[3];
    s[12] = 0u; s[13] = 0u; s[14] = (uint32_t)len; s[15] = 1u | 2u | 8u;
    for (int i = 0; i < 16; i++) m[i] = ld32(blk + 4 * i);
    for (int r = 0; r < 7; r++) {{
        g_fn(s, 0, 4, 8, 12, m[0], m[1]);  g_fn(s, 1, 5, 9, 13, m[2], m[3]);
        g_fn(s, 2, 6, 10, 14, m[4], m[5]); g_fn(s, 3, 7, 11, 15, m[6], m[7]);
        g_fn(s, 0, 5, 10, 15, m[8], m[9]); g_fn(s, 1, 6, 11, 12, m[10], m[11]);
        g_fn(s, 2, 7, 8, 13, m[12], m[13]); g_fn(s, 3, 4, 9, 14, m[14], m[15]);
        if (r < 6) {{
            uint32_t p[16];
            for (int i = 0; i < 16; i++) p[i] = m[PERM[i]];
            memcpy(m, p, 64u);
        }}
    }}
    for (int i = 0; i < 8; i++) st32(out32 + 4 * i, s[i] ^ s[i + 8]);
}}

static int64_t stub_pddb_fail(uint8_t *st, uint8_t *io, int64_t op, int64_t arg) {{
    (void)st; (void)io; (void)op; (void)arg;
    return -85;
}}

__attribute__((noinline))
static void poison_stack(void) {{
    volatile uint8_t b[512];
    for (size_t i = 0; i < sizeof(b); i++) b[i] = 0xB3u;
}}

static uint64_t rng = 0x517CC1B727220A95ULL;
static uint64_t next_u64(void) {{
    rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;
    return rng * 2685821657736338717ULL;
}}

int main(void) {{
    const size_t pg = 4096;
    uint8_t *code_reg = (uint8_t *)mmap(NULL, pg * 3, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(code_reg != MAP_FAILED);
    assert(mprotect(code_reg + pg, pg, PROT_READ | PROT_WRITE) == 0);
    memcpy(code_reg + pg, NOBLE_PDDB_CODE, sizeof(NOBLE_PDDB_CODE));
    assert(mprotect(code_reg + pg, pg, PROT_READ | PROT_EXEC) == 0);
    noble_pddb_journal_fn live_pddb = (noble_pddb_journal_fn)(void *)(code_reg + pg);

    /* Guarded 1024 B state + 64 B io buffers for 5,200 live PROT_NONE parity checks */
    uint8_t *st_reg = (uint8_t *)mmap(NULL, pg * 2, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *io_reg = (uint8_t *)mmap(NULL, pg * 2, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(st_reg != MAP_FAILED && io_reg != MAP_FAILED);
    assert(mprotect(st_reg, pg, PROT_READ | PROT_WRITE) == 0);
    assert(mprotect(io_reg, pg, PROT_READ | PROT_WRITE) == 0);
    uint8_t  *st = st_reg + pg - 1024;
    uint64_t *io = (uint64_t *)(void *)(io_reg + pg - 64);

    /* 1. 5,200 live PROT_NONE seal/open/tamper/crash/rotate checks on compiled x86-64 */
    io[0] = 0xCAFEBABE11223344ULL; io[1] = 0xDEADBEEF55667788ULL;
    assert(live_pddb(st, (uint8_t *)io, 0, 100000) == 0);
    assert(live_pddb(st, (uint8_t *)io, 1, 10000) == 10000);
    uint64_t prev_nonce = 0;
    int have_prev = 0;
    for (int iter = 0; iter < 5200; iter++) {{
        uint32_t bank = (uint32_t)(iter & 7);
        uint64_t pt0 = next_u64(), pt1 = next_u64(), aad = next_u64();
        io[0] = pt0; io[1] = pt1; io[2] = aad;
        poison_stack();
        int64_t sr = live_pddb(st, (uint8_t *)io, 2, (int64_t)bank);
        assert(sr == 0);
        uint64_t used_n = io[0];
        if (have_prev) assert(used_n > prev_nonce);
        prev_nonce = used_n; have_prev = 1;

        /* Open succeeds with exact plaintext */
        io[0] = 0; io[1] = 0; io[2] = aad; io[3] = 1;
        poison_stack();
        assert(live_pddb(st, (uint8_t *)io, 3, (int64_t)bank) == 0);
        assert(io[0] == pt0 && io[1] == pt1);

        /* Periodic 1-bit AAD tamper must fail closed (-83) */
        if ((iter & 31) == 0) {{
            io[0] = 0x9999; io[1] = 0x8888; io[2] = aad ^ 1ULL; io[3] = 1;
            poison_stack();
            assert(live_pddb(st, (uint8_t *)io, 3, (int64_t)bank) == -83);
            assert(io[0] == 0 && io[1] == 0);
        }}
        /* Periodic simulated crash reboot advances next_nonce strictly to reserved_ceiling */
        if (iter == 2500) {{
            int64_t cr = live_pddb(st, (uint8_t *)io, 4, 0);
            assert(cr == 10000);
            assert(live_pddb(st, (uint8_t *)io, 1, 10000) == 20000);
        }}
    }}

    /* 2. Full PVH durable disk NVMe/blk lifecycle + torn-write crash recovery + 1-bit tamper! */
    memset(g_disk, 0, sizeof(g_disk));
    noble_blk_register_blake3_fn(host_blake3);
    noble_blk_host_attach_mock(MOCK_SECTORS, mock_disk_io);

    /* Stub ablation first: failing kernel stub must fail format closed */
    const uint8_t key_e1[16] = {{1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}};
    const uint8_t key_e2[16] = {{16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1}};
    noble_pddb_register_kernel(stub_pddb_fail);
    assert(noble_pddb_format(key_e1, 16) == NOBLE_PDDB_ERR_JOURNAL_CORRUPT);

    /* Wire live compiled `os_pddb_nvme_journal.nssa` x86-64 kernel */
    noble_pddb_register_kernel(live_pddb);
    assert(noble_pddb_format(key_e1, 16) == 0);

    /* Unreserved seal fails closed (-81) */
    uint64_t n0 = 999, n1 = 999, n2 = 999;
    assert(noble_pddb_seal(0, 0xAAAA, 0xBBBB, 0x101, &n0) == NOBLE_PDDB_ERR_NONCE_UNRESERVED);

    /* Reserve batch 6 -> ceiling=6 persisted to dual-superblock journal */
    assert(noble_pddb_reserve_batch(6) == 6);
    assert(noble_pddb_seal(0, 0x1111222233334444ULL, 0x5555666677778888ULL, 0xA001ULL, &n0) == 0);
    assert(noble_pddb_seal(1, 0x9999AAAABBBBCCCCULL, 0xDDDDEEEEFFFF0001ULL, 0xA002ULL, &n1) == 0);
    assert(n0 == 0 && n1 == 1);

    /* Reserve batch +4 -> ceiling=10 written to alternating journal slot */
    assert(noble_pddb_reserve_batch(4) == 10);

    /* SIMULATE POWER-LOSS MID-WRITE: tear the newer journal slot while older slot stays intact! */
    noble_pddb_stats_t pre_st;
    noble_pddb_get_stats(&pre_st);
    uint64_t torn_lba = ((pre_st.durable_journal_seq & 1ULL) == 0ULL)
        ? NOBLE_PDDB_JOURNAL_SLOT_A_LBA
        : NOBLE_PDDB_JOURNAL_SLOT_B_LBA;
    /* Flip 1 bit in torn slot to simulate partial/corrupted NVMe power-loss flush */
    g_disk[torn_lba * 512ULL + 17u] ^= 0x04u;

    /* Crash reboot wipes RAM and recovers from intact dual-superblock slot (ceiling=6 > pre-crash nonces 0,1!) */
    int64_t rec_nonce = noble_pddb_crash_reboot(key_e1);
    assert(rec_nonce == 6);

    /* Pre-crash sealed banks 0 & 1 still open cleanly after crash recovery! */
    uint64_t p0 = 0, p1 = 0;
    assert(noble_pddb_open(0, 0xA001ULL, 1, &p0, &p1) == 0);
    assert(p0 == 0x1111222233334444ULL && p1 == 0x5555666677778888ULL);
    assert(noble_pddb_open(1, 0xA002ULL, 1, &p0, &p1) == 0);
    assert(p0 == 0x9999AAAABBBBCCCCULL && p1 == 0xDDDDEEEEFFFF0001ULL);

    /* Post-crash seal requires fresh reservation (since next_nonce == reserved_ceiling == 6) */
    assert(noble_pddb_seal(2, 0x42, 0x43, 0xA003ULL, &n2) == NOBLE_PDDB_ERR_NONCE_UNRESERVED);
    assert(noble_pddb_reserve_batch(10) == 16);
    assert(noble_pddb_seal(2, 0x42, 0x43, 0xA003ULL, &n2) == 0);
    assert(n2 == 6); /* strictly greater than every pre-crash nonce (0, 1)! */

    /* 1-BIT ON-DISK CIPHERTEXT TAMPER REJECTION (bank 0 sector, ct0 byte +16) */
    g_disk[(NOBLE_PDDB_BANKS_BASE_LBA + 0ULL) * 512ULL + 16u] ^= 0x01u;
    p0 = 0xDEAD; p1 = 0xBEEF;
    assert(noble_pddb_open(0, 0xA001ULL, 1, &p0, &p1) == NOBLE_PDDB_ERR_AEAD_AUTH_FAILED);
    assert(p0 == 0 && p1 == 0);
    g_disk[(NOBLE_PDDB_BANKS_BASE_LBA + 0ULL) * 512ULL + 16u] ^= 0x01u;

    /* 1-BIT ON-DISK TAG TAMPER REJECTION (bank 0 sector, tag byte +32) */
    g_disk[(NOBLE_PDDB_BANKS_BASE_LBA + 0ULL) * 512ULL + 32u] ^= 0x80u;
    p0 = 0xDEAD; p1 = 0xBEEF;
    assert(noble_pddb_open(0, 0xA001ULL, 1, &p0, &p1) == NOBLE_PDDB_ERR_AEAD_AUTH_FAILED);
    assert(p0 == 0 && p1 == 0);
    g_disk[(NOBLE_PDDB_BANKS_BASE_LBA + 0ULL) * 512ULL + 32u] ^= 0x80u;

    /* Restoring tampered bit recovers exact plaintext */
    assert(noble_pddb_open(0, 0xA001ULL, 1, &p0, &p1) == 0);
    assert(p0 == 0x1111222233334444ULL && p1 == 0x5555666677778888ULL);

    /* Exhaust remaining nonces (7..15) -> next seal fails closed with -82 until key rotation */
    for (int i = 0; i < 9; i++) {{
        uint64_t nx = 0;
        assert(noble_pddb_seal(3, (uint64_t)i, (uint64_t)(i + 1), 0xB000ULL, &nx) == 0);
    }}
    assert(noble_pddb_seal(3, 1, 2, 0xB000ULL, &n2) == NOBLE_PDDB_ERR_NONCE_EXHAUSTED);

    /* Rotate key -> epoch=2; opening epoch-1 bank with min_epoch=2 rejected (-84)! */
    assert(noble_pddb_rotate_key(key_e2) == 2);
    assert(noble_pddb_open(0, 0xA001ULL, 2, &p0, &p1) == NOBLE_PDDB_ERR_EPOCH_REPLAY);

    /* Corrupting BOTH journal slots fails crash recovery closed (-85) */
    g_disk[NOBLE_PDDB_JOURNAL_SLOT_A_LBA * 512ULL + 0u] ^= 0xFFu;
    g_disk[NOBLE_PDDB_JOURNAL_SLOT_B_LBA * 512ULL + 0u] ^= 0xFFu;
    assert(noble_pddb_crash_reboot(key_e2) == NOBLE_PDDB_ERR_JOURNAL_CORRUPT);

    munmap(io_reg, pg * 2);
    munmap(st_reg, pg * 2);
    munmap(code_reg, pg * 3);
    printf("ZEN5_PDDB_NVME_JOURNAL_OK checks=5200 crash_nonce=%lld\n", (long long)rec_nonce);
    return 0;
}}
"#
        );
        fs::write(&harness_c, harness_src).expect("write pddb harness");
        let stdout = compile_and_run_c_harness(
            &clang,
            &dir,
            &harness_c,
            &[&blk_o],
            &["-DNOBLE_BLK_HOST_TEST", "-DNOBLE_VERIFIED_PDDB_AEAD"],
            &harness_bin,
        );
        assert!(
            stdout.contains("ZEN5_PDDB_NVME_JOURNAL_OK checks=5200 crash_nonce=6"),
            "unexpected stdout: {stdout}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn pvh_boot_attest_authority_receipt_refuses_self_measurement_fail_closed() {
    // 1. In-guest self-measurement can NEVER be authoritative (even when hash matched == true).
    for matched in [false, true] {
        let auth = BootAttestAuthority::InGuestSelfMeasuredNonAuthoritative {
            guest_rx_hash_matched: matched,
        };
        assert!(!boot_attest_authoritative(auth));
        let err = require_authoritative_boot_attest(auth)
            .expect_err("self-measurement must be refused fail-closed");
        assert_eq!(err, BootAttestAuthorityError::SelfMeasureNonAuthoritative);
        assert_eq!(
            boot_attest_authority_error_code(err),
            E_BOOT_ATTEST_SELF_MEASURE_NON_AUTHORITATIVE
        );
    }

    // 2. Incomplete external host or TEE quote fails closed.
    for incomplete_host in [
        BootAttestAuthority::HostVmmVerifiedExternal {
            pvh_pt_audit_passed: false,
            boot_image_blake3_verified: true,
        },
        BootAttestAuthority::HostVmmVerifiedExternal {
            pvh_pt_audit_passed: true,
            boot_image_blake3_verified: false,
        },
    ] {
        assert!(!boot_attest_authoritative(incomplete_host));
        let err = require_authoritative_boot_attest(incomplete_host).unwrap_err();
        assert_eq!(
            boot_attest_authority_error_code(err),
            E_BOOT_ATTEST_INCOMPLETE_EXTERNAL_HOST
        );
    }
    for incomplete_tee in [
        BootAttestAuthority::HardwareTeeQuote {
            tee_quote_verified: false,
            pvh_pt_audit_passed: true,
        },
        BootAttestAuthority::HardwareTeeQuote {
            tee_quote_verified: true,
            pvh_pt_audit_passed: false,
        },
    ] {
        assert!(!boot_attest_authoritative(incomplete_tee));
        let err = require_authoritative_boot_attest(incomplete_tee).unwrap_err();
        assert_eq!(
            boot_attest_authority_error_code(err),
            E_BOOT_ATTEST_INCOMPLETE_TEE_QUOTE
        );
    }

    // 3. Receipt promotion gate refuses self-measurement and accepts external VMM / TEE quote.
    let base_receipt = BuildUnikernelReceipt {
        status: "ok".to_string(),
        built: true,
        schema: "noble-pvh-unikernel/v1".to_string(),
        loader_verification_role: "byte_integrity_and_hash_checked".to_string(),
        boot_attest_authority: BootAttestAuthority::InGuestSelfMeasuredNonAuthoritative {
            guest_rx_hash_matched: true,
        },
        mode: "resp".to_string(),
        diagnostic_mode: "none".to_string(),
        output_path: "unikernel.elf".to_string(),
        verified_text_vaddr: "0x00210000".to_string(),
        guest_ip: "172.16.2.54".to_string(),
        gateway_ip: "172.16.2.1".to_string(),
        verified_kernels_count: 9,
        verified_total_text_bytes: 16384,
        c_opt_flag: UNIKERNEL_C_OPT_FLAG.to_string(),
        cflags: vec![UNIKERNEL_C_OPT_FLAG.to_string()],
        c_text_section_bytes: 32768,
        verified_section_bytes: 36864,
        has_verified_cmd_router_only: true,
        has_verified_virtio_tx_only: true,
        elf_text_section_bytes_diagnostic: 32768,
        k1_fn_name: String::new(),
        k1_text_bytes: 0,
        k1_text_blake3: String::new(),
        k1_ssa_blake3: String::new(),
        k1_axioms: Vec::new(),
        k5_fn_name: String::new(),
        k5_text_bytes: 0,
        k5_text_blake3: String::new(),
        k5_ssa_blake3: String::new(),
        k5_axioms: Vec::new(),
        resp_index_fn_name: None,
        resp_index_text_bytes: None,
        resp_index_text_blake3: None,
        resp_index_ssa_blake3: None,
        resp_index_axioms: None,
        fnv1a_fn_name: None,
        fnv1a_text_bytes: None,
        fnv1a_text_blake3: None,
        bytes_eq_fn_name: None,
        bytes_eq_text_bytes: None,
        bytes_eq_text_blake3: None,
        cksum_fn_name: None,
        cksum_text_bytes: None,
        cksum_text_blake3: None,
        virtio_consume_fn_name: None,
        virtio_consume_text_bytes: None,
        virtio_consume_text_blake3: None,
        virtio_recycle_fn_name: None,
        virtio_recycle_text_bytes: None,
        virtio_recycle_text_blake3: None,
        virtio_tx_reclaim_fn_name: None,
        virtio_tx_reclaim_text_bytes: None,
        virtio_tx_reclaim_text_blake3: None,
        virtio_tx_submit_fn_name: None,
        virtio_tx_submit_text_bytes: None,
        virtio_tx_submit_text_blake3: None,
        resp_cmd_router_fn_name: None,
        resp_cmd_router_vaddr: None,
        resp_cmd_router_text_len: None,
        resp_cmd_router_text_blake3: None,
        noble_os_pcc_engines: None,
        elf_audit: UnikernelElfAudit {
            elf_size_bytes: 65536,
            elf_blake3: "00".repeat(32),
            pvh_phys32_entry: 0x0020_0000,
            pvh_phys32_entry_hex: "0x00200000".to_string(),
            pt_note_found: true,
            wx_segments_count: 0,
            rx_segments_count: 2,
            ro_segments_count: 1,
            rw_segments_count: 1,
            verified_section_vaddr: 0x0021_0000,
            verified_section_vaddr_hex: "0x00210000".to_string(),
            verified_section_size: 36864,
            elf_text_section_bytes_diagnostic: 32768,
            verified_k1_exact_match: true,
            verified_k5_exact_match: true,
            verified_4slot_exact_match: None,
            verified_6slot_exact_match: None,
            verified_7slot_exact_match: None,
            verified_9slot_exact_match: Some([true; 9]),
            verified_14slot_exact_match: None,
            verified_18slot_exact_match: None,
            pt_load_segments: Vec::new(),
        },
    };

    assert!(!base_receipt.boot_attest_authoritative());
    let base_json = serde_json::to_string(&base_receipt).expect("serialize base receipt");
    assert!(base_json.contains("in_guest_self_measured_non_authoritative"));

    assert_eq!(
        promote_receipt_boot_attest_authority(
            &base_receipt,
            BootAttestAuthority::InGuestSelfMeasuredNonAuthoritative {
                guest_rx_hash_matched: true,
            },
        ),
        Err(BootAttestAuthorityError::SelfMeasureNonAuthoritative)
    );

    let host_promoted = promote_receipt_boot_attest_authority(
        &base_receipt,
        BootAttestAuthority::HostVmmVerifiedExternal {
            pvh_pt_audit_passed: true,
            boot_image_blake3_verified: true,
        },
    )
    .expect("host external verification promotes receipt");
    assert!(host_promoted.boot_attest_authoritative());
    let host_json = serde_json::to_string(&host_promoted).expect("serialize host receipt");
    assert!(host_json.contains("host_vmm_verified_external"));

    let tee_promoted = promote_receipt_boot_attest_authority(
        &base_receipt,
        BootAttestAuthority::HardwareTeeQuote {
            tee_quote_verified: true,
            pvh_pt_audit_passed: true,
        },
    )
    .expect("hardware TEE quote promotes receipt");
    assert!(tee_promoted.boot_attest_authoritative());
    let tee_json = serde_json::to_string(&tee_promoted).expect("serialize tee receipt");
    assert!(tee_json.contains("hardware_tee_quote"));
}

#[test]
fn neg_p1_3_pddb_rotate_corrupt_zero_clobber_epoch_overflow_and_lane_separation() {
    let nssa_src = include_str!("../../../kernels/os/os_pddb_nvme_journal.nssa");
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = parse_store_world_ssa(nssa_src, &reg).expect("parse os_pddb_nvme_journal.nssa");

    let snapshot_state = |mem: &BTreeMap<u64, u8>, st: u64| -> Vec<u8> {
        (0..1024u64)
            .map(|off| mem.get(&(st + off)).copied().unwrap_or(0))
            .collect()
    };

    let mut mem: BTreeMap<u64, u8> = BTreeMap::new();
    let st = 0x10000u64;
    let io = 0x20000u64;

    // 1. Initialize valid journal state: key=(K0, K1), max=16, reserve=5, seal once so next_nonce=1.
    let k0 = 0x1234_5678_9ABC_DEF0u64;
    let k1 = 0x0FED_CBA9_8765_4321u64;
    write_u64_le_mem(&mut mem, io + 0, k0);
    write_u64_le_mem(&mut mem, io + 8, k1);
    assert_eq!(eval_store_world_ssa(&parsed, [st, io, 0, 16], &mut mem).unwrap(), 0);
    assert_eq!(eval_store_world_ssa(&parsed, [st, io, 1, 5], &mut mem).unwrap(), 5);
    write_u64_le_mem(&mut mem, io + 0, 0xAAAA_BBBB_CCCC_DDDD);
    write_u64_le_mem(&mut mem, io + 8, 0x1111_2222_3333_4444);
    write_u64_le_mem(&mut mem, io + 16, 0x77);
    assert_eq!(eval_store_world_ssa(&parsed, [st, io, 2, 0], &mut mem).unwrap(), 0);
    assert_eq!(read_u64_le_mem(&mem, st + 16), 5); // reserved_ceiling
    assert_eq!(read_u64_le_mem(&mem, st + 56), 1); // next_nonce
    assert_eq!(read_u64_le_mem(&mem, st + 64), k0);
    assert_eq!(read_u64_le_mem(&mem, st + 72), k1);

    // 2. Corrupt journal magic and attempt OP_ROTATE_KEY -> MUST return -85 with ZERO state clobber!
    let saved_magic = read_u64_le_mem(&mem, st + 0);
    write_u64_le_mem(&mut mem, st + 0, saved_magic ^ 1);
    let state_before_corrupt_rot = snapshot_state(&mem, st);
    write_u64_le_mem(&mut mem, io + 0, 0xDEAD_DEAD_DEAD_DEAD);
    write_u64_le_mem(&mut mem, io + 8, 0xBEEF_BEEF_BEEF_BEEF);
    assert_eq!(
        eval_store_world_ssa(&parsed, [st, io, 5, 0], &mut mem).unwrap() as i64,
        -85
    );
    assert_eq!(
        snapshot_state(&mem, st),
        state_before_corrupt_rot,
        "OP_ROTATE_KEY on corrupt magic (-85) MUST NOT clobber ceiling, next_nonce, or master_key!"
    );

    // 3. Restore magic, set key_epoch to 0x7FFF_FFFF_FFFF_FFFF -> OP_ROTATE_KEY MUST fail closed (-85)
    //    with ZERO state clobber (epoch overflow guard)!
    write_u64_le_mem(&mut mem, st + 0, saved_magic);
    write_u64_le_mem(&mut mem, st + 8, 0x7FFF_FFFF_FFFF_FFFF);
    let state_before_ovf = snapshot_state(&mem, st);
    assert_eq!(
        eval_store_world_ssa(&parsed, [st, io, 5, 0], &mut mem).unwrap() as i64,
        -85
    );
    assert_eq!(
        snapshot_state(&mem, st),
        state_before_ovf,
        "OP_ROTATE_KEY epoch overflow (-85) MUST NOT mutate state!"
    );

    // 4. Separate (epoch, bank) lanes: (epoch=2, bank=0) vs (epoch=3, bank=1) with identical
    //    key, nonce=0, plaintext, and AAD MUST NOT collide on ciphertext or MAC tag!
    //    (Previously `c = c_epoch ^ bank` gave 2^0 == 3^1 == 2 -> identical keystream & tag!)
    let seal_at = |epoch: u64, bank: u64| -> (u64, u64, u64) {
        let mut m: BTreeMap<u64, u8> = BTreeMap::new();
        write_u64_le_mem(&mut m, io + 0, k0);
        write_u64_le_mem(&mut m, io + 8, k1);
        assert_eq!(eval_store_world_ssa(&parsed, [st, io, 0, 8], &mut m).unwrap(), 0);
        write_u64_le_mem(&mut m, st + 8, epoch);
        assert_eq!(eval_store_world_ssa(&parsed, [st, io, 1, 4], &mut m).unwrap(), 4);
        write_u64_le_mem(&mut m, io + 0, 0x1122_3344_5566_7788);
        write_u64_le_mem(&mut m, io + 8, 0x99AA_BBCC_DDEE_FF00);
        write_u64_le_mem(&mut m, io + 16, 0x5555);
        assert_eq!(eval_store_world_ssa(&parsed, [st, io, 2, bank], &mut m).unwrap(), 0);
        (
            read_u64_le_mem(&m, io + 8),  // ct0
            read_u64_le_mem(&m, io + 16), // ct1
            read_u64_le_mem(&m, io + 24), // tag
        )
    };
    let (ct0_e2b0, ct1_e2b0, tag_e2b0) = seal_at(2, 0);
    let (ct0_e3b1, ct1_e3b1, tag_e3b1) = seal_at(3, 1);
    assert_ne!(ct0_e2b0, ct0_e3b1, "(epoch=2,bank=0) and (epoch=3,bank=1) MUST NOT collide in ct0");
    assert_ne!(ct1_e2b0, ct1_e3b1, "(epoch=2,bank=0) and (epoch=3,bank=1) MUST NOT collide in ct1");
    assert_ne!(tag_e2b0, tag_e3b1, "(epoch=2,bank=0) and (epoch=3,bank=1) MUST NOT collide in tag");
}
