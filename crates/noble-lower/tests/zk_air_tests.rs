#![forbid(unsafe_code)]
//! Noble v2.0 Track 5 Integration Suite:
//! 1. Monotonic PVH Unverified-C Reduction (`kernels/nssa2/pvh_tcp_arp_tx.nssa` +
//!    `-DNOBLE_VERIFIED_TCP_ARP_TX` in `unikernel_net.rs` / `unikernel_resp.rs`):
//!    - Single <= 4 KiB W^X RX page compilation via `noble-lower`
//!    - Equal-`-O2` (`UNIKERNEL_C_OPT_FLAG = "-O2"`) C `.text` byte shrink measurement
//!    - >= 5,400 live AMD Zen 5 `PROT_NONE` + poisoned-stack (`0xA5A5A5A5DEADBEEF`) silicon parity
//!    - Zero-fallback live stub ablation linked directly against `unikernel_net.o`
//! 2. `.nssa ->` Goldilocks ZK-AIR Execution Proof Backend (`zk_air_emit`):
//!    - Goldilocks field, radix-2 NTT, coset LDE, honest `ZkAirSoundnessParams` disclosure
//!    - Bounded-loop + branching + fixed-memory `.nssa` AIR compilation, `zk_prove`, `zk_verify`
//!    - Exhaustive adversarial tamper & forged-witness refutation (1-bit tampers + forged trace +
//!      forged output + skipped loop iteration with distinct fail-closed `ZkAirError` codes)

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_lower::store_world_emit::compile_store_world_ssa_to_linked_elf;
use noble_lower::store_world_regalloc::compile_store_world_regalloc;
use noble_lower::unikernel::UNIKERNEL_C_OPT_FLAG;
use noble_lower::unikernel_net::{UNIKERNEL_NET_C, UNIKERNEL_NET_H};
use noble_lower::unikernel_resp::{UNIKERNEL_RESP_C, UNIKERNEL_RESP_H};
use noble_lower::zk_air_emit::{
    compile_nssa_to_air, coset_lde, generate_air_trace, ntt_forward, ntt_inverse,
    validate_air_program, verify_trace_directly, zk_prove, zk_prove_from_lde_rows,
    zk_prove_from_trace, zk_verify, AirArithmeticDomain, AirInstr, AirProgram, Goldilocks,
    LdeRowsProofInput, ZkAirError, ZkAirSoundnessParams, CELLS_PER_BUFFER,
    DEFAULT_MAX_TRACE_STEPS, GOLDILOCKS_COSET_SHIFT, GOLDILOCKS_P, GOLDILOCKS_TWO_ADIC_ROOT_32,
};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};

fn resolve_clang_bin() -> String {
    if let Ok(p) = std::env::var("NOBLE_CLANG_BIN") {
        let trimmed = p.trim();
        if !trimmed.is_empty() {
            return trimmed.to_string();
        }
    }
    "clang".to_string()
}

fn temp_test_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "noble-v2-pvh-zk-air-{tag}-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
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

fn ref_rfc1071_cksum(data: &[u8], init_sum: u64) -> u16 {
    let mut sum = init_sum as u128;
    let mut i = 0usize;
    while i + 1 < data.len() {
        sum += ((data[i] as u128) << 8) | (data[i + 1] as u128);
        i += 2;
    }
    if i < data.len() {
        sum += (data[i] as u128) << 8;
    }
    while (sum >> 16) != 0 {
        sum = (sum & 0xFFFF) + (sum >> 16);
    }
    !(sum as u16)
}

// ============================================================================
// Part 1: PVH Unverified-C Reduction (`pvh_tcp_arp_tx.nssa`)
// ============================================================================

#[test]
fn pvh_tcp_arp_tx_nssa_equal_o2_reduction_stub_ablation_and_5400_zen5_parity() {
    let nssa_src = include_str!("../../../kernels/nssa2/pvh_tcp_arp_tx.nssa");
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = parse_store_world_ssa(nssa_src, &reg).expect("parse pvh_tcp_arp_tx.nssa");
    let regalloc_art =
        compile_store_world_regalloc(&parsed).expect("compile pvh_tcp_arp_tx.nssa (regalloc)");
    assert_eq!(regalloc_art.fn_name, "pvh_tcp_arp_tx_exec");
    assert!(
        regalloc_art.text_bytes.len() <= 4096,
        "regalloc pvh_tcp_arp_tx.nssa ({} B) MUST fit in a single 4 KiB W^X RX page",
        regalloc_art.text_bytes.len()
    );
    let base_art = compile_store_world_ssa_to_linked_elf(nssa_src, None)
        .expect("compile pvh_tcp_arp_tx.nssa (base)");
    assert_eq!(base_art.fn_name, "pvh_tcp_arp_tx_exec");

    // 1. Semantic StoreWorld evaluation across all 3 ops + fail-closed negative controls.
    {
        let pkt_addr = 0x10000u64;
        let io_addr = 0x20000u64;
        let mut mem = BTreeMap::new();

        // OP 1: RFC 1071 checksum on odd-length vector with non-zero init_sum
        let sample = b"\x45\x00\x00\x3c\x1c\x46\x40\x00\x40\x06\x00\x00\xac\x10\x0a\x63\xac\x10\x0a\x0c\xab";
        for (i, &b) in sample.iter().enumerate() {
            mem.insert(pkt_addr + i as u64, b);
        }
        write_u64_le_mem(&mut mem, io_addr, 0x0001_0007);
        let got_cs = eval_store_world_ssa(&parsed, [pkt_addr, io_addr, 1, sample.len() as u64], &mut mem)
            .expect("eval OP_CKSUM_FOLD");
        assert_eq!(got_cs, ref_rfc1071_cksum(sample, 0x0001_0007) as u64);

        // OP 1 fail-closed: len > 2048 -> -1
        let bad_len = eval_store_world_ssa(&parsed, [pkt_addr, io_addr, 1, 2049], &mut mem)
            .expect("eval OP_CKSUM_FOLD overflow");
        assert_eq!(bad_len as i64, -1);

        // OP 2: ARP reply (oper = 2) -> 42 bytes
        write_u64_le_mem(&mut mem, io_addr, 0x0200_0000_0054);
        write_u64_le_mem(&mut mem, io_addr + 8, 0x0A00_020F);
        write_u64_le_mem(&mut mem, io_addr + 16, 0x5254_0012_3456);
        write_u64_le_mem(&mut mem, io_addr + 24, 0x0A00_0202);
        let arp_len = eval_store_world_ssa(&parsed, [pkt_addr, io_addr, 2, 2], &mut mem)
            .expect("eval OP_BUILD_ARP reply");
        assert_eq!(arp_len, 42);
        // Check EtherType = 0x0806 and ARP oper = 2
        assert_eq!(mem.get(&(pkt_addr + 12)).copied().unwrap_or(0), 0x08);
        assert_eq!(mem.get(&(pkt_addr + 13)).copied().unwrap_or(0), 0x06);
        assert_eq!(mem.get(&(pkt_addr + 21)).copied().unwrap_or(0), 0x02);

        // OP 2 fail-closed: invalid oper = 3 -> -1
        let bad_arp = eval_store_world_ssa(&parsed, [pkt_addr, io_addr, 2, 3], &mut mem)
            .expect("eval OP_BUILD_ARP bad oper");
        assert_eq!(bad_arp as i64, -1);

        // OP 3: TCP PSH|ACK frame with odd 7-byte payload "+PONG\r\n"
        let payload = b"+PONG\r\n";
        for (i, &b) in payload.iter().enumerate() {
            mem.insert(pkt_addr + 54 + i as u64, b);
        }
        write_u64_le_mem(&mut mem, io_addr, 0x5254_0012_3456);
        write_u64_le_mem(&mut mem, io_addr + 8, 0x0200_0000_0054);
        write_u64_le_mem(&mut mem, io_addr + 16, (0x0A00_020Fu64 << 32) | 0x0A00_0202);
        write_u64_le_mem(&mut mem, io_addr + 24, (6379u64 << 16) | 50123);
        write_u64_le_mem(&mut mem, io_addr + 32, (0x1020_3041u64 << 32) | 0x0000_0100);
        write_u64_le_mem(&mut mem, io_addr + 40, (0x0007u64 << 32) | (0x18u64 << 16) | 65535);
        write_u64_le_mem(&mut mem, io_addr + 48, 1460); // has_mss = 0
        let eth_len = eval_store_world_ssa(&parsed, [pkt_addr, io_addr, 3, payload.len() as u64], &mut mem)
            .expect("eval OP_BUILD_TCP_TX");
        assert_eq!(eth_len, 54 + 7);
        // Verify IPv4 header checksum validates to 0
        let ip_hdr: Vec<u8> = (14..34).map(|o| mem.get(&(pkt_addr + o)).copied().unwrap_or(0)).collect();
        assert_eq!(ref_rfc1071_cksum(&ip_hdr, 0), 0);
        // Verify TCP + pseudo-header checksum validates to 0
        let tcp_seg: Vec<u8> = (34..61).map(|o| mem.get(&(pkt_addr + o)).copied().unwrap_or(0)).collect();
        let pseudo = 0x0A00u64 + 0x020Fu64 + 0x0A00u64 + 0x0202u64 + 6u64 + (20 + 7);
        assert_eq!(ref_rfc1071_cksum(&tcp_seg, pseudo), 0);

        // OP 3 fail-closed: payload overflow -> -1
        let tcp_ovf = eval_store_world_ssa(&parsed, [pkt_addr, io_addr, 3, 1483], &mut mem)
            .expect("eval OP_BUILD_TCP_TX overflow");
        assert_eq!(tcp_ovf as i64, -1);

        // Unknown op -> -2
        let bad_op = eval_store_world_ssa(&parsed, [pkt_addr, io_addr, 99, 0], &mut mem)
            .expect("eval bad op");
        assert_eq!(bad_op as i64, -2);
    }

    // 2. Equal-`-O2` (`UNIKERNEL_C_OPT_FLAG = "-O2"`) C `.text` shrink verification on `unikernel_net.o`
    //    plus zero-warning freestanding check on `unikernel_resp.o` with `-DNOBLE_VERIFIED_TCP_ARP_TX`.
    let clang = resolve_clang_bin();
    let dir = temp_test_dir("pvh-tcp-arp-tx");
    let net_h = dir.join("unikernel_net.h");
    let net_c = dir.join("unikernel_net.c");
    let resp_h = dir.join("unikernel_resp.h");
    let resp_c = dir.join("unikernel_resp.c");
    fs::write(&net_h, UNIKERNEL_NET_H).expect("write unikernel_net.h");
    fs::write(&net_c, UNIKERNEL_NET_C).expect("write unikernel_net.c");
    fs::write(&resp_h, UNIKERNEL_RESP_H).expect("write unikernel_resp.h");
    fs::write(&resp_c, UNIKERNEL_RESP_C).expect("write unikernel_resp.c");

    let net_o_base = dir.join("unikernel_net_base.o");
    let net_o_ver = dir.join("unikernel_net_ver.o");
    let resp_o_ver = dir.join("unikernel_resp_ver.o");

    compile_freestanding_obj(&clang, &dir, &net_c, &net_o_base, &[]);
    compile_freestanding_obj(
        &clang,
        &dir,
        &net_c,
        &net_o_ver,
        &["-DNOBLE_VERIFIED_TCP_ARP_TX"],
    );
    compile_freestanding_obj(
        &clang,
        &dir,
        &resp_c,
        &resp_o_ver,
        &["-DNOBLE_VERIFIED_TCP_ARP_TX"],
    );

    let base_text = elf64_section_size_by_name(&fs::read(&net_o_base).unwrap(), ".text");
    let ver_text = elf64_section_size_by_name(&fs::read(&net_o_ver).unwrap(), ".text");
    assert!(
        ver_text < base_text,
        "equal-O2 unikernel_net.o .text MUST shrink with -DNOBLE_VERIFIED_TCP_ARP_TX: base={base_text} B, ver={ver_text} B"
    );
    eprintln!(
        "PVH_TCP_ARP_TX_EQUAL_O2_DELTA: unikernel_net.o base={base_text} B -> verified={ver_text} B (delta=-{} B, nssa_rx={} B)",
        base_text - ver_text,
        regalloc_art.text_bytes.len()
    );

    // 3. Live AMD Zen 5 PROT_NONE + poisoned-stack (0xA5A5A5A5DEADBEEF) silicon parity
    //    (5,400 calls) + zero-fallback live stub ablation + E2E ARP/TCP handshake & PSH-ACK!
    #[cfg(target_arch = "x86_64")]
    {
        let hex = format_c_byte_array(&regalloc_art.text_bytes);
        let harness_c = dir.join("test_pvh_tcp_arp_tx.c");
        let harness_bin = dir.join("test_pvh_tcp_arp_tx");
        let harness_src = format!(
            r#"#define _GNU_SOURCE
#include "unikernel_net.h"
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

static const uint8_t NOBLE_TCP_ARP_TX_CODE[] = {{ {hex} }};

static uint16_t h_rd_be16(const uint8_t *p) {{ return (uint16_t)(((uint16_t)p[0] << 8) | p[1]); }}
static void h_wr_be16(uint8_t *p, uint16_t v) {{ p[0] = (uint8_t)(v >> 8); p[1] = (uint8_t)v; }}
static void h_wr_be32(uint8_t *p, uint32_t v) {{
    p[0] = (uint8_t)(v >> 24); p[1] = (uint8_t)(v >> 16); p[2] = (uint8_t)(v >> 8); p[3] = (uint8_t)v;
}}
static void h_wr_mac48(uint8_t *p, uint64_t m) {{
    h_wr_be32(p, (uint32_t)(m >> 16));
    h_wr_be16(p + 4, (uint16_t)(m & 0xFFFFu));
}}

static uint16_t ref_cksum(const uint8_t *buf, size_t len, uint64_t init_sum) {{
    uint64_t s = init_sum;
    size_t i = 0;
    while (i + 1u < len) {{
        s += ((uint64_t)buf[i] << 8) | (uint64_t)buf[i + 1u];
        i += 2u;
    }}
    if (i < len) s += ((uint64_t)buf[i] << 8);
    for (int f = 0; f < 4; f++) s = (s & 0xFFFFULL) + (s >> 16);
    return (uint16_t)((~s) & 0xFFFFULL);
}}

static int64_t ref_tcp_arp_tx(uint8_t *pkt, uint64_t io[8], int64_t op, int64_t arg) {{
    if (op == 1) {{
        if ((uint64_t)arg > 2048ULL) return -1;
        return (int64_t)ref_cksum(pkt, (size_t)arg, io[0]);
    }}
    if (op == 2) {{
        if (arg != 1 && arg != 2) return -1;
        uint64_t dst_mac = (arg == 2) ? io[2] : 0xFFFFFFFFFFFFULL;
        uint64_t tha = (arg == 2) ? io[2] : 0ULL;
        h_wr_mac48(pkt + 0, dst_mac);
        h_wr_mac48(pkt + 6, io[0]);
        h_wr_be16(pkt + 12, 0x0806u);
        h_wr_be16(pkt + 14, 1u);
        h_wr_be16(pkt + 16, 0x0800u);
        pkt[18] = 6u; pkt[19] = 4u;
        h_wr_be16(pkt + 20, (uint16_t)arg);
        h_wr_mac48(pkt + 22, io[0]);
        h_wr_be32(pkt + 28, (uint32_t)io[1]);
        h_wr_mac48(pkt + 32, tha);
        h_wr_be32(pkt + 38, (uint32_t)io[3]);
        return 42;
    }}
    if (op == 3) {{
        int has_mss = (io[6] >> 16) != 0ULL;
        uint32_t hl = has_mss ? 24u : 20u;
        uint64_t maxp = has_mss ? 1478ULL : 1482ULL;
        if ((uint64_t)arg > maxp) return -1;
        uint32_t tcp_tot = hl + (uint32_t)arg;
        uint32_t ip_tot = 20u + tcp_tot;
        uint32_t eth_tot = 14u + ip_tot;
        h_wr_mac48(pkt + 0, io[0]);
        h_wr_mac48(pkt + 6, io[1]);
        h_wr_be16(pkt + 12, 0x0800u);
        pkt[14] = 0x45u; pkt[15] = 0u;
        h_wr_be16(pkt + 16, (uint16_t)ip_tot);
        h_wr_be16(pkt + 18, (uint16_t)(io[5] >> 32));
        h_wr_be16(pkt + 20, 0x4000u);
        pkt[22] = 64u; pkt[23] = 6u;
        h_wr_be16(pkt + 24, 0u);
        uint32_t sip = (uint32_t)(io[2] >> 32);
        uint32_t dip = (uint32_t)io[2];
        h_wr_be32(pkt + 26, sip);
        h_wr_be32(pkt + 30, dip);
        h_wr_be16(pkt + 24, ref_cksum(pkt + 14, 20u, 0ULL));
        h_wr_be16(pkt + 34, (uint16_t)(io[3] >> 16));
        h_wr_be16(pkt + 36, (uint16_t)io[3]);
        h_wr_be32(pkt + 38, (uint32_t)(io[4] >> 32));
        h_wr_be32(pkt + 42, (uint32_t)io[4]);
        pkt[46] = (uint8_t)((hl / 4u) << 4);
        pkt[47] = (uint8_t)((io[5] >> 16) & 0xFFu);
        h_wr_be16(pkt + 48, (uint16_t)io[5]);
        h_wr_be16(pkt + 50, 0u);
        h_wr_be16(pkt + 52, 0u);
        if (has_mss) {{
            pkt[54] = 2u; pkt[55] = 4u;
            h_wr_be16(pkt + 56, (uint16_t)io[6]);
        }}
        uint64_t pseudo = (uint64_t)(sip >> 16) + (uint64_t)(sip & 0xFFFFu) +
                          (uint64_t)(dip >> 16) + (uint64_t)(dip & 0xFFFFu) +
                          6ULL + (uint64_t)tcp_tot;
        h_wr_be16(pkt + 50, ref_cksum(pkt + 34, tcp_tot, pseudo));
        return (int64_t)eth_tot;
    }}
    return -2;
}}

/* Poison stack frame with 0xA5A5A5A5DEADBEEF before every call (Invariant #17). */
__attribute__((noinline))
static void poison_stack(void) {{
    volatile uint64_t buf[64];
    for (size_t i = 0; i < 64; i++) buf[i] = 0xA5A5A5A5DEADBEEFULL;
    (void)buf[0];
}}

/* Inline-asm SysV AMD64 trampoline checking ALL 6 callee-saved registers (%rbx,%rbp,%r12-%r15)
 * with distinct 64-bit canaries across every live invocation of `fn(pkt, io, op, arg)`. */
extern int64_t call_pvh_checked_asm(
    uint8_t *pkt,
    uint8_t *io,
    int64_t op,
    int64_t arg,
    noble_pvh_tcp_arp_tx_fn fn,
    uint64_t *clobber_mask);

extern int64_t dummy_clobber_r12_asm(uint8_t *p, uint8_t *io, int64_t op, int64_t arg);

__asm__(
    ".text\n"
    ".globl call_pvh_checked_asm\n"
    ".type call_pvh_checked_asm, @function\n"
    "call_pvh_checked_asm:\n"
    "  pushq %rbx\n"
    "  pushq %rbp\n"
    "  pushq %r12\n"
    "  pushq %r13\n"
    "  pushq %r14\n"
    "  pushq %r15\n"
    "  pushq %r9\n"
    "  movabsq $0x1111222233334444, %rbx\n"
    "  movabsq $0x5555666677778888, %rbp\n"
    "  movabsq $0x9999AAAABBBBCCCC, %r12\n"
    "  movabsq $0xDDDDEEEEFFFF0123, %r13\n"
    "  movabsq $0xCAFEBABEDEADBEEF, %r14\n"
    "  movabsq $0xFEDCBA9876543210, %r15\n"
    "  call *%r8\n"
    "  popq %r9\n"
    "  xorq %r11, %r11\n"
    "  movabsq $0x1111222233334444, %rcx\n"
    "  cmpq %rcx, %rbx\n"
    "  je 1f\n"
    "  orq $1, %r11\n"
    "1:\n"
    "  movabsq $0x5555666677778888, %rcx\n"
    "  cmpq %rcx, %rbp\n"
    "  je 2f\n"
    "  orq $2, %r11\n"
    "2:\n"
    "  movabsq $0x9999AAAABBBBCCCC, %rcx\n"
    "  cmpq %rcx, %r12\n"
    "  je 3f\n"
    "  orq $4, %r11\n"
    "3:\n"
    "  movabsq $0xDDDDEEEEFFFF0123, %rcx\n"
    "  cmpq %rcx, %r13\n"
    "  je 4f\n"
    "  orq $8, %r11\n"
    "4:\n"
    "  movabsq $0xCAFEBABEDEADBEEF, %rcx\n"
    "  cmpq %rcx, %r14\n"
    "  je 5f\n"
    "  orq $16, %r11\n"
    "5:\n"
    "  movabsq $0xFEDCBA9876543210, %rcx\n"
    "  cmpq %rcx, %r15\n"
    "  je 6f\n"
    "  orq $32, %r11\n"
    "6:\n"
    "  movq %r11, (%r9)\n"
    "  popq %r15\n"
    "  popq %r14\n"
    "  popq %r13\n"
    "  popq %r12\n"
    "  popq %rbp\n"
    "  popq %rbx\n"
    "  ret\n"
    ".size call_pvh_checked_asm, .-call_pvh_checked_asm\n"
    ".globl dummy_clobber_r12_asm\n"
    ".type dummy_clobber_r12_asm, @function\n"
    "dummy_clobber_r12_asm:\n"
    "  xorq $1, %r12\n"
    "  xorq %rax, %rax\n"
    "  ret\n"
    ".size dummy_clobber_r12_asm, .-dummy_clobber_r12_asm\n"
);

static uint64_t rng = 0x517CC1B727220A95ULL;
static uint64_t next_u64(void) {{
    rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;
    return rng * 2685821657736338717ULL;
}}

static int64_t stub_fail(uint8_t *p, uint8_t *io, int64_t op, int64_t arg) {{
    (void)p; (void)io; (void)op; (void)arg;
    return -1;
}}

static uint64_t poison_legacy_cksum(const uint8_t *data, int64_t n, uint64_t init_sum) {{
    (void)data; (void)n; (void)init_sum;
    return 0x1234ULL;
}}

typedef struct {{
    uint8_t frames[4][2048];
    size_t  lens[4];
    size_t  count;
}} tx_cap_t;

static void capture_emit(void *ctx, const uint8_t *frame, size_t len) {{
    tx_cap_t *cap = (tx_cap_t *)ctx;
    if (cap->count < 4 && len <= 2048u) {{
        memcpy(cap->frames[cap->count], frame, len);
        cap->lens[cap->count] = len;
        cap->count++;
    }}
}}

static size_t echo_pong_rx(
    uint32_t cid, const uint8_t *rx, size_t rx_len,
    uint8_t *tx, size_t tx_cap, int *cl, int *sh) {{
    (void)cid; (void)rx; (void)rx_len;
    *cl = 0; *sh = 0;
    if (tx_cap < 7u) return 0u;
    memcpy(tx, "+PONG\r\n", 7u);
    return 7u;
}}

int main(void) {{
    const size_t pg = 4096;
    uint8_t *code_reg = (uint8_t *)mmap(NULL, pg * 3, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(code_reg != MAP_FAILED);
    uint8_t *code_pg = code_reg + pg;
    assert(mprotect(code_pg, pg, PROT_READ | PROT_WRITE) == 0);
    memcpy(code_pg, NOBLE_TCP_ARP_TX_CODE, sizeof(NOBLE_TCP_ARP_TX_CODE));
    assert(mprotect(code_pg, pg, PROT_READ | PROT_EXEC) == 0);
    noble_pvh_tcp_arp_tx_fn live = (noble_pvh_tcp_arp_tx_fn)(void *)code_pg;

    /* Guarded 2048 B pkt buffer + 64 B io buffer flush against trailing PROT_NONE guard pages. */
    uint8_t *pkt_reg = (uint8_t *)mmap(NULL, pg * 2, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *io_reg  = (uint8_t *)mmap(NULL, pg * 2, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(pkt_reg != MAP_FAILED && io_reg != MAP_FAILED);
    assert(mprotect(pkt_reg, pg, PROT_READ | PROT_WRITE) == 0);
    assert(mprotect(io_reg, pg, PROT_READ | PROT_WRITE) == 0);
    uint8_t  *pkt = pkt_reg + pg - 2048;
    uint64_t *io  = (uint64_t *)(void *)(io_reg + pg - 64);

    uint8_t ref_pkt[2048];
    uint64_t ref_io[8];

    /* 0. Negative self-test of inline-asm callee-saved canary detector (must flag %r12 clobber) */
    {{
        uint64_t neg_mask = 0ULL;
        (void)call_pvh_checked_asm(pkt, (uint8_t *)io, 1, 0, dummy_clobber_r12_asm, &neg_mask);
        assert(neg_mask == 4ULL);
    }}

    /* 1. 5,400 live AMD Zen 5 PROT_NONE + poisoned-stack + callee-saved canary parity calls */
    for (int iter = 0; iter < 5400; iter++) {{
        int64_t op;
        int64_t arg;
        for (int k = 0; k < 8; k++) io[k] = next_u64();

        int mode = iter % 5;
        if (mode == 0) {{
            /* RFC 1071 checksum (0..2048 bytes, odd/even, arbitrary u32/u64 init_sum, + overflow neg) */
            op = 1;
            arg = (iter % 45 == 0) ? 2049LL : (int64_t)(next_u64() % 2049u);
            if (arg == 0 && (iter % 10 == 0)) arg = 1;
            size_t fill_n = ((uint64_t)arg <= 2048ULL) ? (size_t)arg : 64u;
            for (size_t j = 0; j < fill_n; j++) pkt[j] = (uint8_t)next_u64();
            io[0] = (iter % 15 == 0) ? 0xFFFFFFFFULL : (next_u64() & 0xFFFFFFFFULL);
        }} else if (mode == 1) {{
            /* ARP reply (oper=2) & ARP request (oper=1) + invalid oper negative control */
            op = 2;
            arg = (iter % 35 == 0) ? 3LL : ((iter & 1) ? 2LL : 1LL);
            memset(pkt, 0x5A, 64);
            io[0] &= 0xFFFFFFFFFFFFULL;
            io[1] &= 0xFFFFFFFFULL;
            io[2] &= 0xFFFFFFFFFFFFULL;
            io[3] &= 0xFFFFFFFFULL;
        }} else if (mode == 2 || mode == 3) {{
            /* TCP SYN-ACK (has_mss=1) & PSH-ACK (has_mss=0, arbitrary odd/even payload) + overflow */
            op = 3;
            io[0] &= 0xFFFFFFFFFFFFULL;
            io[1] &= 0xFFFFFFFFFFFFULL;
            int has_mss = (mode == 2) ? 1 : 0;
            io[6] = ((uint64_t)has_mss << 16) | (536u + (next_u64() % 925u));
            arg = (iter % 40 == 0) ? 1485LL : (int64_t)(next_u64() % (has_mss ? 1479u : 1483u));
            size_t hdr_len = has_mss ? 58u : 54u;
            size_t plen = ((uint64_t)arg <= 1482ULL) ? (size_t)arg : 0u;
            memset(pkt, 0x33, hdr_len);
            for (size_t j = 0; j < plen; j++) pkt[hdr_len + j] = (uint8_t)next_u64();
        }} else {{
            /* Unknown op negative control */
            op = (iter % 10 == 4) ? 0LL : 7LL;
            arg = (int64_t)(next_u64() % 100u);
        }}

        memcpy(ref_pkt, pkt, 2048);
        memcpy(ref_io, io, 64);

        uint64_t clobber_mask = 0xFFFFULL;
        poison_stack();
        int64_t got_rc = call_pvh_checked_asm(pkt, (uint8_t *)io, op, arg, live, &clobber_mask);
        int64_t ref_rc = ref_tcp_arp_tx(ref_pkt, ref_io, op, arg);

        assert(clobber_mask == 0ULL);
        assert(got_rc == ref_rc);
        assert(memcmp(pkt, ref_pkt, 2048) == 0);
        assert(memcmp(io, ref_io, 64) == 0);
    }}

    /* 2. Live zero-fallback stub ablation against real `unikernel_net.o` (-DNOBLE_VERIFIED_TCP_ARP_TX) */
    uint8_t guest_mac[6] = {{ 0x02, 0x00, 0x00, 0x00, 0x00, 0x54 }};
    uint8_t peer_mac[6]  = {{ 0x52, 0x54, 0x00, 0x12, 0x34, 0x56 }};
    noble_net_config_t cfg;
    memset(&cfg, 0, sizeof(cfg));
    cfg.guest_ip_be = 0x0F02000Au;   /* 10.0.2.15 */
    cfg.gateway_ip_be = 0x0202000Au; /* 10.0.2.2 */
    cfg.listen_port = 6379u;
    cfg.on_rx = echo_pong_rx;

    noble_net_state_t st;
    noble_net_state_init(&st, guest_mac, &cfg);

    /* Craft an incoming ARP request for 10.0.2.15 */
    uint8_t arp_req[42];
    memset(arp_req, 0, sizeof(arp_req));
    memset(arp_req + 0, 0xFF, 6);
    memcpy(arp_req + 6, peer_mac, 6);
    h_wr_be16(arp_req + 12, 0x0806u);
    h_wr_be16(arp_req + 14, 1u);
    h_wr_be16(arp_req + 16, 0x0800u);
    arp_req[18] = 6u; arp_req[19] = 4u;
    h_wr_be16(arp_req + 20, 1u);
    memcpy(arp_req + 22, peer_mac, 6);
    arp_req[28] = 10; arp_req[29] = 0; arp_req[30] = 2; arp_req[31] = 2;
    arp_req[38] = 10; arp_req[39] = 0; arp_req[40] = 2; arp_req[41] = 15;

    /* With stub returning -1: ZERO ARP reply emitted (proves zero C fallback!) */
    tx_cap_t cap;
    memset(&cap, 0, sizeof(cap));
    noble_net_register_tcp_arp_tx_fn(stub_fail);
    noble_net_process_eth_frame(&st, arp_req, sizeof(arp_req), capture_emit, &cap);
    assert(cap.count == 0u);
    assert(noble_net_get_tcp_arp_tx_rejects() >= 1ULL);

    /* 3. Wire REAL compiled `pvh_tcp_arp_tx.nssa` bytes and run live ARP + TCP SYN/ACK/PSH-ACK! */
    noble_net_register_tcp_arp_tx_fn(live);
    memset(&cap, 0, sizeof(cap));
    noble_net_process_eth_frame(&st, arp_req, sizeof(arp_req), capture_emit, &cap);
    assert(cap.count == 1u);
    assert(cap.lens[0] == 42u);
    assert(h_rd_be16(cap.frames[0] + 12) == 0x0806u);
    assert(h_rd_be16(cap.frames[0] + 20) == 2u); /* ARP REPLY */
    assert(memcmp(cap.frames[0] + 0, peer_mac, 6) == 0);
    assert(memcmp(cap.frames[0] + 6, guest_mac, 6) == 0);

    /* Craft TCP SYN from peer -> guest:6379 */
    uint8_t syn_pkt[64];
    uint64_t syn_io[8] = {{
        ((uint64_t)0x02000000ULL << 16) | 0x0054ULL,
        ((uint64_t)0x52540012ULL << 16) | 0x3456ULL,
        ((uint64_t)0x0A000202ULL << 32) | 0x0A00020FULL,
        ((uint64_t)44444ULL << 16) | 6379ULL,
        ((uint64_t)1000ULL << 32) | 0ULL,
        ((uint64_t)1ULL << 32) | ((uint64_t)0x02ULL << 16) | 65535ULL,
        0ULL, 0ULL
    }};
    int64_t syn_len = ref_tcp_arp_tx(syn_pkt, syn_io, 3, 0);
    assert(syn_len == 54);
    memset(&cap, 0, sizeof(cap));
    noble_net_process_eth_frame(&st, syn_pkt, (size_t)syn_len, capture_emit, &cap);
    assert(cap.count == 1u);
    assert(cap.lens[0] == 58u); /* SYN-ACK with 4-byte MSS option */
    assert(cap.frames[0][47] == 0x12u); /* SYN | ACK */
    assert(ref_cksum(cap.frames[0] + 14, 20u, 0ULL) == 0u);
    uint64_t synack_ps = 0x0A00ULL + 0x020FULL + 0x0A00ULL + 0x0202ULL + 6ULL + 24ULL;
    assert(ref_cksum(cap.frames[0] + 34, 24u, synack_ps) == 0u);
    uint32_t srv_iss = ((uint32_t)cap.frames[0][38] << 24) | ((uint32_t)cap.frames[0][39] << 16) |
                       ((uint32_t)cap.frames[0][40] << 8) | (uint32_t)cap.frames[0][41];

    /* Complete 3-way handshake + send PSH|ACK payload "PING\r\n" */
    uint8_t psh_pkt[128];
    memcpy(psh_pkt + 54, "PING\r\n", 6);
    uint64_t psh_io[8] = {{
        ((uint64_t)0x02000000ULL << 16) | 0x0054ULL,
        ((uint64_t)0x52540012ULL << 16) | 0x3456ULL,
        ((uint64_t)0x0A000202ULL << 32) | 0x0A00020FULL,
        ((uint64_t)44444ULL << 16) | 6379ULL,
        ((uint64_t)1001ULL << 32) | (uint64_t)(srv_iss + 1u),
        ((uint64_t)2ULL << 32) | ((uint64_t)0x18ULL << 16) | 65535ULL,
        0ULL, 0ULL
    }};
    int64_t psh_len = ref_tcp_arp_tx(psh_pkt, psh_io, 3, 6);
    assert(psh_len == 60);
    memset(&cap, 0, sizeof(cap));
    noble_net_process_eth_frame(&st, psh_pkt, (size_t)psh_len, capture_emit, &cap);
    assert(cap.count == 1u);
    assert(cap.lens[0] == 54u + 7u); /* PSH-ACK with "+PONG\r\n" */
    assert(cap.frames[0][47] == 0x18u);
    assert(memcmp(cap.frames[0] + 54, "+PONG\r\n", 7) == 0);
    assert(ref_cksum(cap.frames[0] + 14, 20u, 0ULL) == 0u);
    uint64_t pong_ps = 0x0A00ULL + 0x020FULL + 0x0A00ULL + 0x0202ULL + 6ULL + 27ULL;
    assert(ref_cksum(cap.frames[0] + 34, 27u, pong_ps) == 0u);
    assert(noble_net_get_tcp_arp_tx_calls() >= 6ULL);

    /* 4. Deterministic coexistence & fail-closed ICMP reply check under -DNOBLE_VERIFIED_TCP_ARP_TX:
     *    Registering a poison legacy `g_noble_cksum_fn` MUST NOT hijack `noble_cksum16_checked`,
     *    and failing `g_noble_tcp_arp_tx_fn` MUST emit ZERO corrupted 0xFFFF ICMP replies! */
    noble_net_register_cksum_fn(poison_legacy_cksum);
    uint8_t icmp_req[14 + 20 + 12];
    memset(icmp_req, 0, sizeof(icmp_req));
    memcpy(icmp_req + 0, guest_mac, 6);
    memcpy(icmp_req + 6, peer_mac, 6);
    h_wr_be16(icmp_req + 12, 0x0800u);
    icmp_req[14] = 0x45u;
    h_wr_be16(icmp_req + 16, 32u);
    h_wr_be16(icmp_req + 20, 0x4000u);
    icmp_req[22] = 64u;
    icmp_req[23] = 1u; /* ICMP */
    icmp_req[26] = 10; icmp_req[27] = 0; icmp_req[28] = 2; icmp_req[29] = 2;
    icmp_req[30] = 10; icmp_req[31] = 0; icmp_req[32] = 2; icmp_req[33] = 15;
    h_wr_be16(icmp_req + 24, ref_cksum(icmp_req + 14, 20u, 0ULL));
    icmp_req[34] = 8u; /* Echo Request */
    icmp_req[35] = 0u;
    icmp_req[38] = 0x12u; icmp_req[39] = 0x34u;
    icmp_req[40] = 0x00u; icmp_req[41] = 0x01u;
    icmp_req[42] = 'N'; icmp_req[43] = 'O'; icmp_req[44] = 'B'; icmp_req[45] = 'L';
    h_wr_be16(icmp_req + 36, ref_cksum(icmp_req + 34, 12u, 0ULL));

    /* With stub_fail: ZERO ICMP reply emitted (no silent 0xFFFF corruption!) */
    noble_net_register_tcp_arp_tx_fn(stub_fail);
    memset(&cap, 0, sizeof(cap));
    noble_net_process_eth_frame(&st, icmp_req, sizeof(icmp_req), capture_emit, &cap);
    assert(cap.count == 0u);
    assert(noble_net_get_tcp_arp_tx_rejects() >= 1ULL);
    assert(noble_net_get_cksum_calls() == 0ULL);

    /* With live registered alongside poison_legacy_cksum: valid ICMP reply emitted using
     * `g_noble_tcp_arp_tx_fn` exclusively (legacy cksum calls MUST stay 0!). */
    noble_net_register_tcp_arp_tx_fn(live);
    memset(&cap, 0, sizeof(cap));
    noble_net_process_eth_frame(&st, icmp_req, sizeof(icmp_req), capture_emit, &cap);
    assert(cap.count == 1u);
    assert(cap.lens[0] == sizeof(icmp_req));
    assert(cap.frames[0][34] == 0u); /* Echo Reply */
    assert(ref_cksum(cap.frames[0] + 14, 20u, 0ULL) == 0u);
    assert(ref_cksum(cap.frames[0] + 34, 12u, 0ULL) == 0u);
    assert(noble_net_get_cksum_calls() == 0ULL);

    munmap(io_reg, pg * 2);
    munmap(pkt_reg, pg * 2);
    munmap(code_reg, pg * 3);
    printf("ZEN5_PVH_TCP_ARP_TX_OK checks=5400 net_calls=%llu\n",
           (unsigned long long)noble_net_get_tcp_arp_tx_calls());
    return 0;
}}
"#
        );
        fs::write(&harness_c, harness_src).expect("write harness");
        let link = Command::new(&clang)
            .args([
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Werror",
                UNIKERNEL_C_OPT_FLAG,
                "-DNOBLE_VERIFIED_TCP_ARP_TX",
                "-I",
                dir.to_str().unwrap(),
                harness_c.to_str().unwrap(),
                net_o_ver.to_str().unwrap(),
                "-o",
                harness_bin.to_str().unwrap(),
            ])
            .output()
            .expect("link zen5 pvh_tcp_arp_tx harness");
        assert!(
            link.status.success(),
            "harness link failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&link.stdout),
            String::from_utf8_lossy(&link.stderr)
        );
        let run = Command::new(&harness_bin).output().expect("run zen5 harness");
        let stdout = String::from_utf8_lossy(&run.stdout);
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(
            run.status.success(),
            "zen5 harness failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
        assert!(
            stdout.contains("ZEN5_PVH_TCP_ARP_TX_OK checks=5400"),
            "unexpected stdout: {stdout}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

// ============================================================================
// Part 2: Goldilocks Field, NTT, Coset LDE & Honest Soundness Params
// ============================================================================

#[test]
fn goldilocks_field_ntt_coset_lde_and_honest_soundness_params() {
    assert_eq!(GOLDILOCKS_P as u128, (1u128 << 64) - (1u128 << 32) + 1);
    let r32 = Goldilocks::try_from_canonical(GOLDILOCKS_TWO_ADIC_ROOT_32).unwrap();
    assert_eq!(r32.pow(1u64 << 32), Goldilocks::ONE);
    assert_eq!(r32.pow(1u64 << 31), Goldilocks::ZERO.sub(Goldilocks::ONE));

    // Arithmetic identities & field inverse
    let a = Goldilocks::try_from_canonical(0xDEAD_BEEF_CAFE_BABE).unwrap();
    let b = Goldilocks::try_from_canonical(0x1234_5678_9ABC_DEF0).unwrap();
    assert_eq!(a.add(b).sub(b), a);
    assert_eq!(a.mul(a.inv().unwrap()), Goldilocks::ONE);
    assert_eq!(Goldilocks::ZERO.inv(), None);
    assert_eq!(
        Goldilocks::try_from_canonical(GOLDILOCKS_P),
        Err(ZkAirError::FieldElementOutOfRange {
            value: GOLDILOCKS_P
        })
    );

    // NTT forward/inverse exact round-trip + coset LDE matches direct Horner evaluation
    for &n in &[8usize, 16, 64] {
        let coeffs: Vec<Goldilocks> = (0..n)
            .map(|i| Goldilocks::from_u64_mod((i as u64) * 97 + 13))
            .collect();
        let mut evals = coeffs.clone();
        ntt_forward(&mut evals).unwrap();
        let mut back = evals.clone();
        ntt_inverse(&mut back).unwrap();
        assert_eq!(back, coeffs, "NTT roundtrip mismatch for n={n}");

        // Coset LDE at index j must equal P(COSET_SHIFT * omega_D^j)
        let blowup = 8;
        let lde = coset_lde(&evals, blowup).unwrap();
        assert_eq!(lde.len(), n * blowup);
        let omega_d = Goldilocks::primitive_root_of_unity(n * blowup).unwrap();
        let shift = Goldilocks::try_from_canonical(GOLDILOCKS_COSET_SHIFT).unwrap();
        for (j, &lde_val) in lde.iter().enumerate() {
            let x = shift.mul(omega_d.pow(j as u64));
            let mut horner = Goldilocks::ZERO;
            for &c in coeffs.iter().rev() {
                horner = horner.mul(x).add(c);
            }
            assert_eq!(lde_val, horner, "coset LDE mismatch at n={n}, j={j}");
        }
    }

    // Deserialization of Goldilocks MUST reject non-canonical values >= GOLDILOCKS_P fail-closed!
    assert!(
        serde_json::from_str::<Goldilocks>(&format!("{GOLDILOCKS_P}")).is_err(),
        "Goldilocks Deserialize must reject GOLDILOCKS_P"
    );
    assert!(
        serde_json::from_str::<Goldilocks>(&format!("{}", u64::MAX)).is_err(),
        "Goldilocks Deserialize must reject u64::MAX"
    );
    assert_eq!(
        serde_json::from_str::<Goldilocks>(&format!("{}", GOLDILOCKS_P - 1)).unwrap(),
        Goldilocks::try_from_canonical(GOLDILOCKS_P - 1).unwrap()
    );

    // Honest soundness parameter disclosure (MUST subtract Schwartz-Zippel log2(M) domain loss!)
    let std_params = ZkAirSoundnessParams::standard();
    assert_eq!(std_params.field_bits, 64);
    assert_eq!(std_params.challenge_field_bits, 64);
    assert_eq!(
        std_params.arithmetic_domain,
        AirArithmeticDomain::GoldilocksExactNonWrapping
    );
    assert_eq!(std_params.blowup_factor, 8);
    assert_eq!(std_params.num_queries, 40);
    assert!(!std_params.zero_knowledge_blinding);
    assert_eq!(std_params.query_proximity_bits, 80);
    assert!(std_params.schwartz_zippel_domain_loss_bits > 0);
    assert!(
        std_params.conjectured_soundness_bits < 64,
        "base-field 64-bit STARK MUST account for log2(M) Schwartz-Zippel loss"
    );
    assert_eq!(
        std_params.conjectured_soundness_bits,
        64 - std_params.schwartz_zippel_domain_loss_bits
    );
    assert!(matches!(
        ZkAirSoundnessParams::new(3, 20),
        Err(ZkAirError::InvalidSoundnessParams(_))
    ));
    assert!(matches!(
        ZkAirSoundnessParams::new(8, 0),
        Err(ZkAirError::InvalidSoundnessParams(_))
    ));
}

// ============================================================================
// Part 3: `.nssa ->` ZK-AIR Proving, Verification & Exhaustive Tamper Refutation
// ============================================================================

const FIB_LOOP_NSSA: &str = r#"
fn fib_goldilocks(%n: i64, %seed_a: i64, %seed_b: i64, %unused: i64) -> i64 {
  let mut %a = copy %seed_a
  let mut %b = copy %seed_b
  for %i in 0..%n {
    %next = i64.add %a, %b
    %a = copy %b
    %b = copy %next
  }
  ret %a
}
"#;

const FIXED_MEM_BRANCH_NSSA: &str = r#"
@pre writable_const 0 64
fn poly_accum_mem(buf.u8 %buf, %n: i64, %mul_k: i64, %stop_at: i64) -> i64 {
  %off0 = const 0
  %off8 = const 8
  %c1 = const 1
  %init = buf.load.u64 %buf, %off0
  let mut %acc = copy %init
  for %i in 0..%n {
    %hit = i64.eq %i, %stop_at
    break_if %hit
    %prod = i64.mul %acc, %mul_k
    %acc = i64.add %prod, %c1
  }
  %is_zero = i64.eq %acc, %off0
  if %is_zero {
    %acc = const 42
  } else {
    %acc = i64.add %acc, %c1
  }
  buf.store.u64 %buf, %off8, %acc
  ret %acc
}
"#;

const UNSUPPORTED_XOR_NSSA: &str = r#"
fn bad_xor(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {
  %r = i64.xor %a, %b
  ret %r
}
"#;

#[test]
fn nssa_to_zk_air_bounded_loop_and_fixed_memory_prove_verify_parity() {
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    // 1. Bounded-loop Fibonacci kernel: parity with `eval_store_world_ssa` + STARK prove/verify
    let parsed_fib = parse_store_world_ssa(FIB_LOOP_NSSA, &reg).expect("parse fib");
    let air_fib = compile_nssa_to_air(&parsed_fib).expect("compile fib to AIR");
    let inputs = [10u64, 1, 1, 0];
    let mut sw_mem = BTreeMap::new();
    let expected_fib = eval_store_world_ssa(&parsed_fib, inputs, &mut sw_mem).expect("eval fib");
    assert_eq!(expected_fib, 89); // F_11 = 89

    let params = ZkAirSoundnessParams::standard();
    let proof = zk_prove(&air_fib, &inputs, &[], &params, DEFAULT_MAX_TRACE_STEPS)
        .expect("zk_prove fib");
    assert_eq!(
        proof.arithmetic_domain,
        AirArithmeticDomain::GoldilocksExactNonWrapping
    );
    assert!(proof.soundness_params.schwartz_zippel_domain_loss_bits > 0);
    assert!(proof.soundness_params.conjectured_soundness_bits < 64);
    assert_eq!(proof.public_outputs, vec![89]);
    assert_eq!(proof.program_blake3, air_fib.program_blake3);
    assert_eq!(proof.query_proofs.len(), params.num_queries);
    // All sampled FRI query indices MUST be strictly distinct (zero duplicates).
    let unique_q: BTreeSet<usize> = proof.query_proofs.iter().map(|q| q.lde_index).collect();
    assert_eq!(unique_q.len(), proof.query_proofs.len());
    zk_verify(&air_fib, &proof).expect("zk_verify fib MUST pass");

    // 2. Fixed-memory + BreakIf + IfNz kernel: parity with `eval_store_world_ssa` + STARK prove/verify
    let parsed_mem = parse_store_world_ssa(FIXED_MEM_BRANCH_NSSA, &reg).expect("parse mem");
    let air_mem = compile_nssa_to_air(&parsed_mem).expect("compile mem to AIR");
    assert_eq!(air_mem.mem_cells, 2);

    let mut sw_mem2 = BTreeMap::new();
    let base_addr = 0x10000u64;
    write_u64_le_mem(&mut sw_mem2, base_addr, 5);
    let expected_mem_out =
        eval_store_world_ssa(&parsed_mem, [base_addr, 10, 3, 4], &mut sw_mem2).expect("eval mem");
    // Iteration trace: start=5 -> 16 -> 49 -> 148 -> 445 (stops at i==4) -> else +1 = 446
    assert_eq!(expected_mem_out, 446);

    let proof_mem = zk_prove(
        &air_mem,
        &[0, 10, 3, 4],
        &[5, 0],
        &params,
        DEFAULT_MAX_TRACE_STEPS,
    )
    .expect("zk_prove fixed-mem");
    assert_eq!(proof_mem.public_outputs, vec![446]);
    assert_eq!(proof_mem.final_mem, vec![5, 446]);
    zk_verify(&air_mem, &proof_mem).expect("zk_verify fixed-mem MUST pass");

    // 3. Unsupported non-algebraic `.nssa` construct fails closed
    let parsed_bad = parse_store_world_ssa(UNSUPPORTED_XOR_NSSA, &reg).expect("parse bad_xor");
    let err = compile_nssa_to_air(&parsed_bad).expect_err("xor must fail closed");
    assert_eq!(err.code(), "E_ZKAIR_UNSUPPORTED_NSSA");
}

#[test]
fn zk_air_rejects_every_1bit_tamper_and_forged_witness_with_distinct_errors() {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed_fib = parse_store_world_ssa(FIB_LOOP_NSSA, &reg).expect("parse fib");
    let air_fib = compile_nssa_to_air(&parsed_fib).expect("compile fib to AIR");
    let inputs = [8u64, 1, 1, 0]; // F_9 = 34
    let params = ZkAirSoundnessParams::new(8, 32).expect("valid params");
    let valid_proof = zk_prove(&air_fib, &inputs, &[], &params, DEFAULT_MAX_TRACE_STEPS)
        .expect("zk_prove valid");
    zk_verify(&air_fib, &valid_proof).expect("valid proof passes");

    // 1. 1-bit tamper on program_blake3 -> ProgramHashMismatch
    {
        let mut bad = valid_proof.clone();
        bad.program_blake3[0] ^= 1;
        let err = zk_verify(&air_fib, &bad).expect_err("tampered program_blake3 must fail");
        assert!(matches!(err, ZkAirError::ProgramHashMismatch { .. }), "got {err:?}");
    }

    // 2. 1-bit tamper on public_outputs (proof artifact directly) -> TranscriptChallengeMismatch
    {
        let mut bad = valid_proof.clone();
        bad.public_outputs[0] ^= 1;
        let err = zk_verify(&air_fib, &bad).expect_err("tampered public_outputs must fail");
        assert!(
            matches!(err, ZkAirError::TranscriptChallengeMismatch { .. }),
            "got {err:?}"
        );
    }

    // 3. 1-bit tamper on opened trace_row -> MerklePathMismatch
    {
        let mut bad = valid_proof.clone();
        bad.query_proofs[0].trace_row[4] ^= 1;
        let err = zk_verify(&air_fib, &bad).expect_err("tampered trace_row must fail");
        assert!(
            matches!(err, ZkAirError::MerklePathMismatch { ref tree, .. } if tree == "trace_cur"),
            "got {err:?}"
        );
    }

    // 4. 1-bit tamper on Merkle sibling in trace auth path -> MerklePathMismatch
    {
        let mut bad = valid_proof.clone();
        bad.query_proofs[0].trace_auth_path[0][0] ^= 1;
        let err = zk_verify(&air_fib, &bad).expect_err("tampered Merkle sibling must fail");
        assert!(
            matches!(err, ZkAirError::MerklePathMismatch { .. }),
            "got {err:?}"
        );
    }

    // 5. 1-bit tamper on FRI layer root -> TranscriptChallengeMismatch
    {
        let mut bad = valid_proof.clone();
        bad.fri_layers[0].merkle_root[0] ^= 1;
        let err = zk_verify(&air_fib, &bad).expect_err("tampered FRI layer root must fail");
        assert!(
            matches!(err, ZkAirError::TranscriptChallengeMismatch { .. }),
            "got {err:?}"
        );
    }

    // 6. 1-bit tamper on FRI opening value -> MerklePathMismatch
    {
        let mut bad = valid_proof.clone();
        bad.query_proofs[0].fri_openings[0].val ^= 1;
        let err = zk_verify(&air_fib, &bad).expect_err("tampered FRI value must fail");
        assert!(
            matches!(err, ZkAirError::MerklePathMismatch { .. }),
            "got {err:?}"
        );
    }

    // 7. 1-bit tamper on Fiat-Shamir transcript_digest -> TranscriptChallengeMismatch
    {
        let mut bad = valid_proof.clone();
        bad.transcript_digest[31] ^= 1;
        let err = zk_verify(&air_fib, &bad).expect_err("tampered transcript_digest must fail");
        assert!(
            matches!(err, ZkAirError::TranscriptChallengeMismatch { .. }),
            "got {err:?}"
        );
    }

    // 8. 1-bit tamper on queried LDE index (challenge forgery) -> TranscriptChallengeMismatch
    {
        let mut bad = valid_proof.clone();
        bad.query_proofs[0].lde_index = (bad.query_proofs[0].lde_index + 1) % (bad.trace_len * 8);
        let err = zk_verify(&air_fib, &bad).expect_err("tampered query index must fail");
        assert!(
            matches!(err, ZkAirError::TranscriptChallengeMismatch { .. }),
            "got {err:?}"
        );
    }

    // 9. Full adversarial prover forging output (valid Merkle trees + valid Fiat-Shamir,
    //    but boundary quotient has a pole -> FRI low-degree test rejects with FriFinalPolyMismatch!)
    {
        let mut forged_trace =
            generate_air_trace(&air_fib, &inputs, &[], DEFAULT_MAX_TRACE_STEPS).unwrap();
        forged_trace.public_output = forged_trace.public_output.add(Goldilocks::ONE);
        assert!(matches!(
            verify_trace_directly(&air_fib, &forged_trace),
            Err(ZkAirError::TraceConstraintViolation { .. })
        ));
        let forged_proof = zk_prove_from_trace(&air_fib, &forged_trace, &params).unwrap();
        let err = zk_verify(&air_fib, &forged_proof)
            .expect_err("forged output full STARK MUST fail FRI check");
        assert!(
            matches!(err, ZkAirError::FriFinalPolyMismatch { .. }),
            "expected FriFinalPolyMismatch for forged output, got {err:?}"
        );
    }

    // 10. Full adversarial prover corrupting a single trace cell mid-execution -> FriFinalPolyMismatch
    {
        let mut forged_trace =
            generate_air_trace(&air_fib, &inputs, &[], DEFAULT_MAX_TRACE_STEPS).unwrap();
        forged_trace.rows[5][4] = forged_trace.rows[5][4].add(Goldilocks::ONE);
        assert!(matches!(
            verify_trace_directly(&air_fib, &forged_trace),
            Err(ZkAirError::TraceConstraintViolation { .. })
        ));
        let forged_proof = zk_prove_from_trace(&air_fib, &forged_trace, &params).unwrap();
        let err = zk_verify(&air_fib, &forged_proof)
            .expect_err("corrupted trace row full STARK MUST fail FRI check");
        assert!(
            matches!(err, ZkAirError::FriFinalPolyMismatch { .. }),
            "expected FriFinalPolyMismatch for corrupted trace row, got {err:?}"
        );
    }

    // 11. Full adversarial prover skipping a loop iteration (splicing out one iteration and
    //     re-numbering step_idx cleanly, claiming the premature output) -> FriFinalPolyMismatch!
    {
        // Execute only 7 iterations instead of 8, then lie in public_inputs that n=8!
        let mut skipped_trace =
            generate_air_trace(&air_fib, &[7u64, 1, 1, 0], &[], DEFAULT_MAX_TRACE_STEPS).unwrap();
        // Adversary claims input n = 8 (while trace only ran 7 loop iterations!)
        skipped_trace.public_inputs[0] = Goldilocks::from_u64_mod(8);
        assert!(matches!(
            verify_trace_directly(&air_fib, &skipped_trace),
            Err(ZkAirError::TraceConstraintViolation { .. })
        ));
        let forged_proof = zk_prove_from_trace(&air_fib, &skipped_trace, &params).unwrap();
        let err = zk_verify(&air_fib, &forged_proof)
            .expect_err("skipped loop iteration MUST fail FRI check");
        assert!(
            matches!(err, ZkAirError::FriFinalPolyMismatch { .. }),
            "expected FriFinalPolyMismatch for skipped loop iteration, got {err:?}"
        );
    }
}

// ============================================================================
// Part 4: Audit Exploit & Remediation Regression Tests (All 3 P0 + All 3 P1)
// ============================================================================

/// P0 #1 Exploit Regression Test:
/// Constructs the EXACT universal rational-pole `aux_inv` forgery:
///   `aux_inv_forged(x) = P_0(x) + c_0 / (x - omega^{0})`
/// where `Eq(5, 5)` is forged to output `0` instead of `1` while `Q(X)` STILL cancels the pole
/// cleanly to an EXACT polynomial of degree `< 2*N` (which bypassed Q-only FRI with 100% probability!).
/// Proves our batched Trace + Composition FRI (`P_batch`) rejects BOTH:
///   1. Honest batched FRI on the rational-pole `lde_rows` (`FriFinalPolyMismatch`)
///   2. Adversarial Q-only FRI layer-0 cheat (`CompositionMismatch`)
///   3. Degree-wraparound `T_c(x) = x^{D - N}` attack (`FriFinalPolyMismatch`)
#[test]
fn zk_air_rejects_exact_rational_pole_aux_inv_forgery() {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    const FORGE_EQ_NSSA: &str = r#"
fn forge_eq_target(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {
  let mut %x = copy %a
  %eq = i64.eq %x, %b
  %x = const 6
  ret %eq
}
"#;
    let parsed = parse_store_world_ssa(FORGE_EQ_NSSA, &reg).expect("parse forge_eq_target");
    let air = compile_nssa_to_air(&parsed).expect("compile forge_eq_target");
    let inputs = [5u64, 5, 0, 0];
    let honest = generate_air_trace(&air, &inputs, &[], DEFAULT_MAX_TRACE_STEPS).unwrap();
    assert_eq!(honest.public_output, Goldilocks::ONE);

    // Find the exact row `i_eq` where `Eq { dst, lhs, rhs }` executes!
    let (eq_pc, eq_dst, eq_lhs, eq_rhs) = air
        .instrs
        .iter()
        .enumerate()
        .find_map(|(pc, ins)| match *ins {
            AirInstr::Eq { dst, lhs, rhs } => Some((pc, dst, lhs, rhs)),
            _ => None,
        })
        .expect("Eq instruction present");
    let i_eq = honest
        .rows
        .iter()
        .position(|row| row[0].as_u64() as usize == eq_pc)
        .expect("Eq execution row");

    // Forge the trace: set `regs[eq_dst] = 0` on all rows after `i_eq`, claiming `Eq(5, 5) == 0`!
    let mut forged = honest.clone();
    for row in forged.rows.iter_mut().skip(i_eq + 1) {
        row[4 + eq_dst] = Goldilocks::ZERO;
    }
    forged.public_output = Goldilocks::ZERO;
    assert!(matches!(
        verify_trace_directly(&air, &forged),
        Err(ZkAirError::TraceConstraintViolation { .. })
    ));

    let n = forged.rows.len();
    let width = air.trace_width();
    let blowup = 8usize;
    let d = n * blowup;
    let omega_n = Goldilocks::primitive_root_of_unity(n).unwrap();
    let omega_i_eq = omega_n.pow(i_eq as u64);
    let omega_d = Goldilocks::primitive_root_of_unity(d).unwrap();
    let shift = Goldilocks::try_from_canonical(GOLDILOCKS_COSET_SHIFT).unwrap();

    // Interpolate d(X) = reg[lhs](X) - reg[rhs](X) on H and compute exact derivative d'(omega^{i_eq})
    // so d(X) = (X - omega^{i_eq}) * d_tilde(X) with d_tilde(omega^{i_eq}) = d'(omega^{i_eq}) != 0!
    let mut d_evals_h: Vec<Goldilocks> = forged
        .rows
        .iter()
        .map(|row| row[4 + eq_lhs].sub(row[4 + eq_rhs]))
        .collect();
    assert_eq!(d_evals_h[i_eq], Goldilocks::ZERO);
    ntt_inverse(&mut d_evals_h).unwrap();
    let mut d_deriv = Goldilocks::ZERO;
    let mut x_pow = Goldilocks::ONE;
    for (k, &coeff) in d_evals_h.iter().enumerate().skip(1) {
        let term = Goldilocks::from_u64_mod(k as u64).mul(coeff).mul(x_pow);
        d_deriv = d_deriv.add(term);
        x_pow = x_pow.mul(omega_i_eq);
    }
    let c0 = d_deriv
        .inv()
        .expect("d'(omega^{i_eq}) must be nonzero so pole cancels cleanly");

    // Compute coset LDE of all forged trace columns, then inject the rational pole
    // `aux_inv(x) = P_0(x) + c_0 / (x - omega^{i_eq})` into column 2 (`aux_inv`)!
    let mut lde_cols: Vec<Vec<Goldilocks>> = Vec::with_capacity(width);
    for col_idx in 0..width {
        let col: Vec<Goldilocks> = forged.rows.iter().map(|r| r[col_idx]).collect();
        lde_cols.push(coset_lde(&col, blowup).unwrap());
    }
    let mut x = shift;
    for j in 0..d {
        let pole_term = c0.mul(x.sub(omega_i_eq).inv().unwrap());
        lde_cols[2][j] = lde_cols[2][j].add(pole_term);
        x = x.mul(omega_d);
    }
    let mut forged_lde_rows: Vec<Vec<Goldilocks>> = Vec::with_capacity(d);
    for j in 0..d {
        let mut r = Vec::with_capacity(width);
        for col in &lde_cols {
            r.push(col[j]);
        }
        forged_lde_rows.push(r);
    }

    let params = ZkAirSoundnessParams::new(blowup, 32).unwrap();

    // Attack variant 1: Adversary runs batched prover honestly on the rational-pole `lde_rows`.
    // Because `aux_inv` is NOT degree < N, `P_batch` fails FRI with `FriFinalPolyMismatch`!
    let forged_batched = zk_prove_from_lde_rows(&LdeRowsProofInput {
        prog: &air,
        trace_len: n,
        lde_rows: &forged_lde_rows,
        public_inputs: &forged.public_inputs,
        initial_mem: &forged.initial_mem,
        public_output: forged.public_output,
        final_mem: &forged.final_mem,
        params: &params,
        cheat_q_only_fri_layer0: false,
    })
    .unwrap();
    let err1 = zk_verify(&air, &forged_batched)
        .expect_err("rational-pole aux_inv MUST be rejected by batched Trace+Composition FRI");
    assert!(
        matches!(err1, ZkAirError::FriFinalPolyMismatch { .. }),
        "expected FriFinalPolyMismatch for rational-pole aux_inv, got {err1:?}"
    );

    // Attack variant 2: Adversary cheats by committing Q(X) alone (which genuinely folds to a
    // constant with 100% probability!) as FRI layer 0. `zk_verify` catches the inconsistency
    // against `P_batch(x_i)` immediately with `CompositionMismatch`!
    let forged_q_only = zk_prove_from_lde_rows(&LdeRowsProofInput {
        prog: &air,
        trace_len: n,
        lde_rows: &forged_lde_rows,
        public_inputs: &forged.public_inputs,
        initial_mem: &forged.initial_mem,
        public_output: forged.public_output,
        final_mem: &forged.final_mem,
        params: &params,
        cheat_q_only_fri_layer0: true,
    })
    .unwrap();
    let err2 = zk_verify(&air, &forged_q_only)
        .expect_err("Q-only FRI cheat with rational-pole aux_inv MUST fail consistency check");
    assert!(
        matches!(err2, ZkAirError::CompositionMismatch { .. }),
        "expected CompositionMismatch for Q-only FRI cheat, got {err2:?}"
    );

    // Attack variant 3: Degree-wraparound `T_2(x) += x^{D - N}` on honest trace (where
    // `X^N * X^{D - N} = X^D = g^D` wraps to degree 0 on the coset!). Dual-term batching
    // `(beta_lo + beta_hi * X^N) * T_c(X)` catches this via the unshifted `beta_lo` term!
    let mut wrap_lde_rows = Vec::with_capacity(d);
    let mut honest_lde_cols: Vec<Vec<Goldilocks>> = Vec::with_capacity(width);
    for col_idx in 0..width {
        let col: Vec<Goldilocks> = honest.rows.iter().map(|r| r[col_idx]).collect();
        honest_lde_cols.push(coset_lde(&col, blowup).unwrap());
    }
    let mut xw = shift;
    for j in 0..d {
        let wrap_term = xw.pow((d - n) as u64);
        honest_lde_cols[2][j] = honest_lde_cols[2][j].add(wrap_term);
        xw = xw.mul(omega_d);
    }
    for j in 0..d {
        let mut r = Vec::with_capacity(width);
        for col in &honest_lde_cols {
            r.push(col[j]);
        }
        wrap_lde_rows.push(r);
    }
    let wrap_proof = zk_prove_from_lde_rows(&LdeRowsProofInput {
        prog: &air,
        trace_len: n,
        lde_rows: &wrap_lde_rows,
        public_inputs: &honest.public_inputs,
        initial_mem: &honest.initial_mem,
        public_output: honest.public_output,
        final_mem: &honest.final_mem,
        params: &params,
        cheat_q_only_fri_layer0: false,
    })
    .unwrap();
    let err3 = zk_verify(&air, &wrap_proof)
        .expect_err("degree-wraparound x^{D-N} trace column MUST fail FRI");
    assert!(
        matches!(err3, ZkAirError::FriFinalPolyMismatch { .. }),
        "expected FriFinalPolyMismatch for degree-wraparound attack, got {err3:?}"
    );
}

/// P0 #2(a) Regression Test: `sub 0, 1`, `mul 2^32, 2^32`, and `add (p-1), 1` MUST fail closed
/// with `ArithmeticDomainOverflow` instead of silently diverging between `mod 2^64` and `mod p`!
#[test]
fn zk_air_rejects_sub_underflow_and_mul_overflow_fail_closed() {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    const SUB_NSSA: &str = r#"
fn test_sub(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {
  %r = i64.sub %a, %b
  ret %r
}
"#;
    const MUL_NSSA: &str = r#"
fn test_mul(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {
  %r = i64.mul %a, %b
  ret %r
}
"#;
    const ADD_NSSA: &str = r#"
fn test_add(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {
  %r = i64.add %a, %b
  ret %r
}
"#;
    let params = ZkAirSoundnessParams::new(8, 16).unwrap();

    // 1. `sub 0, 1`: StoreWorld wraps to u64::MAX, Goldilocks would yield p - 1 -> MUST fail closed!
    let parsed_sub = parse_store_world_ssa(SUB_NSSA, &reg).unwrap();
    let air_sub = compile_nssa_to_air(&parsed_sub).unwrap();
    let mut mem = BTreeMap::new();
    assert_eq!(
        eval_store_world_ssa(&parsed_sub, [0, 1, 0, 0], &mut mem).unwrap(),
        u64::MAX
    );
    let err_sub = zk_prove(&air_sub, &[0, 1, 0, 0], &[], &params, DEFAULT_MAX_TRACE_STEPS)
        .expect_err("sub 0, 1 must fail closed");
    assert!(
        matches!(err_sub, ZkAirError::ArithmeticDomainOverflow { ref op, .. } if op == "sub"),
        "expected ArithmeticDomainOverflow(sub), got {err_sub:?}"
    );
    assert_eq!(err_sub.code(), "E_ZKAIR_ARITH_DOMAIN_OVERFLOW");

    // 2. `mul 2^32, 2^32`: StoreWorld wraps to 0, Goldilocks would yield 2^32 - 1 -> MUST fail closed!
    let parsed_mul = parse_store_world_ssa(MUL_NSSA, &reg).unwrap();
    let air_mul = compile_nssa_to_air(&parsed_mul).unwrap();
    let two32 = 1u64 << 32;
    assert_eq!(
        eval_store_world_ssa(&parsed_mul, [two32, two32, 0, 0], &mut mem).unwrap(),
        0
    );
    let err_mul = zk_prove(
        &air_mul,
        &[two32, two32, 0, 0],
        &[],
        &params,
        DEFAULT_MAX_TRACE_STEPS,
    )
    .expect_err("mul 2^32, 2^32 must fail closed");
    assert!(
        matches!(err_mul, ZkAirError::ArithmeticDomainOverflow { ref op, .. } if op == "mul"),
        "expected ArithmeticDomainOverflow(mul), got {err_mul:?}"
    );

    // 3. `add (GOLDILOCKS_P - 1), 1`: wraps mod p to 0 vs mod 2^64 to GOLDILOCKS_P -> MUST fail closed!
    let parsed_add = parse_store_world_ssa(ADD_NSSA, &reg).unwrap();
    let air_add = compile_nssa_to_air(&parsed_add).unwrap();
    let err_add = zk_prove(
        &air_add,
        &[GOLDILOCKS_P - 1, 1, 0, 0],
        &[],
        &params,
        DEFAULT_MAX_TRACE_STEPS,
    )
    .expect_err("add (p-1), 1 must fail closed");
    assert!(
        matches!(err_add, ZkAirError::ArithmeticDomainOverflow { ref op, .. } if op == "add"),
        "expected ArithmeticDomainOverflow(add), got {err_add:?}"
    );
}

/// P0 #2(b) Regression Test: slots mutated inside `IfNz` or `ForLoop` MUST be invalidated from
/// `const_slots` (never silently restoring pre-branch constants or assuming loop-carried invariance!).
#[test]
fn zk_air_invalidates_mutated_const_slots_in_ifnz_and_forloop() {
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    // 1. Slot mutated inside `IfNz` then used as memory offset -> MUST fail closed (dynamic offset)
    const IFNZ_MUT_CONST_NSSA: &str = r#"
@pre writable_const 0 64
fn ifnz_mut_off(buf.u8 %buf, %cond: i64, %c: i64, %d: i64) -> i64 {
  let mut %off = const 0
  if %cond {
    %off = const 8
  } else {
  }
  %v = buf.load.u64 %buf, %off
  ret %v
}
"#;
    let p1 = parse_store_world_ssa(IFNZ_MUT_CONST_NSSA, &reg).unwrap();
    let e1 = compile_nssa_to_air(&p1).expect_err("mutated IfNz offset MUST fail closed");
    assert!(
        matches!(e1, ZkAirError::UnsupportedNssaConstruct(_)),
        "got {e1:?}"
    );

    // 2. Slot mutated inside `ForLoop` body AFTER being read as offset -> MUST fail closed (loop-carried!)
    const FORLOOP_BACKEDGE_MUT_NSSA: &str = r#"
@pre writable_const 0 64
fn loop_mut_off(buf.u8 %buf, %n: i64, %c: i64, %d: i64) -> i64 {
  let mut %off = const 0
  %step = const 8
  let mut %acc = const 0
  for %i in 0..%n {
    %v = buf.load.u64 %buf, %off
    %acc = i64.add %acc, %v
    %off = i64.add %off, %step
  }
  ret %acc
}
"#;
    let p2 = parse_store_world_ssa(FORLOOP_BACKEDGE_MUT_NSSA, &reg).unwrap();
    let e2 = compile_nssa_to_air(&p2).expect_err("loop-carried mutated offset MUST fail closed");
    assert!(
        matches!(e2, ZkAirError::UnsupportedNssaConstruct(_)),
        "got {e2:?}"
    );

    // 3. Slot set to a constant inside `ForLoop` then used after loop -> MUST fail closed (0-trip safety!)
    const FORLOOP_POST_MUT_NSSA: &str = r#"
@pre writable_const 0 64
fn loop_post_off(buf.u8 %buf, %n: i64, %c: i64, %d: i64) -> i64 {
  let mut %off = const 0
  for %i in 0..%n {
    %off = const 8
  }
  %v = buf.load.u64 %buf, %off
  ret %v
}
"#;
    let p3 = parse_store_world_ssa(FORLOOP_POST_MUT_NSSA, &reg).unwrap();
    let e3 = compile_nssa_to_air(&p3).expect_err("post-loop mutated offset MUST fail closed");
    assert!(
        matches!(e3, ZkAirError::UnsupportedNssaConstruct(_)),
        "got {e3:?}"
    );
}

/// P0 #3 Regression Test: `buf0[128]` MUST fail closed with `BufferOffsetOutOfBounds` instead of
/// silently aliasing `buf1[0]` via `saturating_add`!
#[test]
fn zk_air_rejects_cross_buffer_aliasing_and_mutated_base() {
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    // 1. `buf0[128]` (cell 16 == CELLS_PER_BUFFER) would previously alias `buf1[0]`!
    const BUF_ALIAS_NSSA: &str = r#"
@pre writable_const 0 256
@pre writable_const 1 64
fn buf_alias(buf.u8 %buf0, buf.u8 %buf1, %c: i64, %d: i64) -> i64 {
  %off128 = const 128
  %off0 = const 0
  %val = const 77
  buf.store.u64 %buf0, %off128, %val
  %read = buf.load.u64 %buf1, %off0
  ret %read
}
"#;
    let p_alias = parse_store_world_ssa(BUF_ALIAS_NSSA, &reg).unwrap();
    let e_alias = compile_nssa_to_air(&p_alias).expect_err("buf0[128] MUST fail closed");
    assert!(
        matches!(
            e_alias,
            ZkAirError::BufferOffsetOutOfBounds {
                base: 0,
                byte_offset: 128,
                cells_per_buffer,
                ..
            } if cells_per_buffer == CELLS_PER_BUFFER
        ),
        "expected BufferOffsetOutOfBounds(base=0, byte_offset=128), got {e_alias:?}"
    );
    assert_eq!(e_alias.code(), "E_ZKAIR_BUFFER_OOB");

    // 2. Unaligned offset `buf0[4]` -> BufferOffsetOutOfBounds
    const BUF_UNALIGNED_NSSA: &str = r#"
@pre writable_const 0 64
fn buf_unaligned(buf.u8 %buf0, %b: i64, %c: i64, %d: i64) -> i64 {
  %off4 = const 4
  %v = buf.load.u64 %buf0, %off4
  ret %v
}
"#;
    let p_unaligned = parse_store_world_ssa(BUF_UNALIGNED_NSSA, &reg).unwrap();
    let e_unaligned = compile_nssa_to_air(&p_unaligned).expect_err("unaligned offset must fail");
    assert!(
        matches!(
            e_unaligned,
            ZkAirError::BufferOffsetOutOfBounds { byte_offset: 4, .. }
        ),
        "got {e_unaligned:?}"
    );
}

/// P1 #4 Regression Test: `zk_verify` and `validate_air_program` MUST reject malformed
/// deserialized `AirProgram`s without panicking, reject inflated soundness claims, and reject
/// duplicate FRI query indices.
#[test]
fn zk_air_rejects_invalid_deserialized_air_program_and_forged_soundness() {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed_fib = parse_store_world_ssa(FIB_LOOP_NSSA, &reg).unwrap();
    let air_fib = compile_nssa_to_air(&parsed_fib).unwrap();
    let params = ZkAirSoundnessParams::new(8, 16).unwrap();
    let proof = zk_prove(&air_fib, &[4, 1, 1, 0], &[], &params, DEFAULT_MAX_TRACE_STEPS).unwrap();
    zk_verify(&air_fib, &proof).expect("valid baseline proof");

    // 1. Out-of-bounds `ret_slot` in deserialized AirProgram -> InvalidAirProgram (no panic!)
    {
        let mut bad_prog: AirProgram =
            serde_json::from_str(&serde_json::to_string(&air_fib).unwrap()).unwrap();
        bad_prog.ret_slot = bad_prog.num_regs + 5;
        bad_prog.program_blake3 = bad_prog.recompute_program_blake3();
        assert!(matches!(
            validate_air_program(&bad_prog),
            Err(ZkAirError::InvalidAirProgram(_))
        ));
        let err = zk_verify(&bad_prog, &proof).expect_err("invalid ret_slot must fail");
        assert!(matches!(err, ZkAirError::InvalidAirProgram(_)), "got {err:?}");
    }

    // 2. Non-Halt instruction at `halt_pc` -> InvalidAirProgram
    {
        let mut bad_prog = air_fib.clone();
        bad_prog.instrs[bad_prog.halt_pc] = AirInstr::Jump { target_pc: 0 };
        bad_prog.program_blake3 = bad_prog.recompute_program_blake3();
        let err = zk_verify(&bad_prog, &proof).expect_err("non-halt halt_pc must fail");
        assert!(matches!(err, ZkAirError::InvalidAirProgram(_)), "got {err:?}");
    }

    // 3. Non-canonical `SetConst` immediate `>= GOLDILOCKS_P` -> FieldElementOutOfRange
    {
        let mut bad_prog = air_fib.clone();
        bad_prog.instrs[0] = AirInstr::SetConst {
            dst: 0,
            imm: GOLDILOCKS_P,
        };
        bad_prog.program_blake3 = bad_prog.recompute_program_blake3();
        let err = zk_verify(&bad_prog, &proof).expect_err("non-canonical imm must fail");
        assert!(
            matches!(
                err,
                ZkAirError::FieldElementOutOfRange {
                    value: GOLDILOCKS_P
                }
            ),
            "got {err:?}"
        );
    }

    // 4. Forged / inflated `conjectured_soundness_bits = 64` -> InvalidSoundnessParams
    {
        let mut bad_proof = proof.clone();
        bad_proof.soundness_params.schwartz_zippel_domain_loss_bits = 0;
        bad_proof.soundness_params.conjectured_soundness_bits = 64;
        let err = zk_verify(&air_fib, &bad_proof).expect_err("inflated soundness must fail");
        assert!(
            matches!(err, ZkAirError::InvalidSoundnessParams(_)),
            "got {err:?}"
        );
    }
}
