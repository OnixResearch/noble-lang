#![forbid(unsafe_code)]
//! Live AMD Zen 5 `PROT_NONE` Guard-Page + Poisoned-Stack + Callee-Saved-Canary
//! Silicon Parity Harnesses for CNSA 2.0 pure-`.nssa` PQC kernels.
//!
//! Pure-Rust port of:
//! - `tools/pqc-silicon-harness/keccak_lms_parity.py` (`run_keccak_lms_parity`)
//! - `tools/pqc-silicon-harness/run-all.sh` (`run_all`)
//! - `tools/pqc-silicon-harness/run-acvp-streaming.sh` (`run_acvp_streaming`)

use std::env;
use std::fs;
use std::io::{BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use noble_verify_core::pqc_lms::{
    encode_hex, sha3_384, sha3_512, shake256, shake256_32, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
};

use crate::util;

const PINNED_CLANG: &str =
    "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang";

// Official NIST FIPS 202 KAT vectors
const KAT_SHA3_384_EMPTY: &str = concat!(
    "0c63a75b845e4f7d01107d852e4c2485c51a50aaaa94fc61995e71bbee983a2a",
    "c3713831264adb47fb6bd1e058d5f004"
);
const KAT_SHA3_512_EMPTY: &str = concat!(
    "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a6",
    "15b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26"
);
const KAT_SHA3_512_ABC: &str = concat!(
    "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e",
    "10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0"
);
const KAT_SHAKE256_EMPTY_32: &str =
    "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f";

const D_PBLC: [u8; 2] = [0x80, 0x80];
const D_MESG: [u8; 2] = [0x81, 0x81];
const D_LEAF: [u8; 2] = [0x82, 0x82];
const D_INTR: [u8; 2] = [0x83, 0x83];

const ALL_SILICON_KERNELS: &[&str] = &[
    "keccak_f1600",
    "lms_verify",
    "lms_ct_root_eq",
    "mlkem1024_ntt",
    "mlkem1024_poly",
    "mlkem1024_ct_select",
    "ml_dsa87_ntt",
    "ml_dsa87_poly",
    "ml_dsa87_verify_gate",
    "mlkem1024_acvp_codec",
    "mldsa87_acvp_codec",
    "blake3_streaming_tree",
];

const ACVP_STREAMING_KERNELS: &[&str] = &[
    "mlkem1024_acvp_codec",
    "mldsa87_acvp_codec",
    "blake3_streaming_tree",
];

/// Thin C99 binary-framed IPC driver around `tools/pqc-silicon-harness/zen5_guard.c`
/// so `xtask` stays 100% `#![forbid(unsafe_code)]` while exercising exact `PROT_NONE`,
/// poisoned-stack, and inline-asm callee-saved register checks at native speed.
const ZEN5_GUARD_CLI_C: &str = r#"#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern void *runner_open(const char *so_path, const char *sym, size_t ctx_len, size_t io_len);
extern int64_t runner_exec(void *ptr, const uint8_t *ctx_in, uint8_t *ctx_out,
                           const uint8_t *io_in, uint8_t *io_out,
                           int64_t op, int64_t arg, int *clobber_out);
extern void runner_close(void *ptr);

static int read_exact(void *buf, size_t n) {
  uint8_t *p = (uint8_t *)buf;
  size_t off = 0;
  while (off < n) {
    size_t got = fread(p + off, 1, n - off, stdin);
    if (got == 0) return -1;
    off += got;
  }
  return 0;
}

static int write_exact(const void *buf, size_t n) {
  const uint8_t *p = (const uint8_t *)buf;
  size_t off = 0;
  while (off < n) {
    size_t put = fwrite(p + off, 1, n - off, stdout);
    if (put == 0) return -1;
    off += put;
  }
  return 0;
}

#define MAX_SLOTS 16

int main(void) {
  void *slots[MAX_SLOTS];
  size_t ctx_lens[MAX_SLOTS];
  size_t io_lens[MAX_SLOTS];
  memset(slots, 0, sizeof(slots));
  memset(ctx_lens, 0, sizeof(ctx_lens));
  memset(io_lens, 0, sizeof(io_lens));

  for (;;) {
    uint8_t cmd = 0;
    if (read_exact(&cmd, 1) != 0) break;

    if (cmd == 1) {
      uint32_t so_len = 0, sym_len = 0;
      uint64_t ctx_len = 0, io_len = 0;
      if (read_exact(&so_len, 4) != 0 || so_len == 0 || so_len > 65536) return 2;
      char *so_path = (char *)malloc((size_t)so_len + 1);
      if (!so_path) return 2;
      if (read_exact(so_path, so_len) != 0) { free(so_path); return 2; }
      so_path[so_len] = '\0';

      if (read_exact(&sym_len, 4) != 0 || sym_len == 0 || sym_len > 4096) { free(so_path); return 2; }
      char *sym = (char *)malloc((size_t)sym_len + 1);
      if (!sym) { free(so_path); return 2; }
      if (read_exact(sym, sym_len) != 0) { free(so_path); free(sym); return 2; }
      sym[sym_len] = '\0';

      if (read_exact(&ctx_len, 8) != 0 || read_exact(&io_len, 8) != 0) {
        free(so_path);
        free(sym);
        return 2;
      }

      uint32_t chosen = MAX_SLOTS;
      for (uint32_t s = 0; s < MAX_SLOTS; s++) {
        if (slots[s] == NULL) { chosen = s; break; }
      }
      uint8_t ok = 0;
      if (chosen < MAX_SLOTS) {
        void *h = runner_open(so_path, sym, (size_t)ctx_len, (size_t)io_len);
        if (h != NULL) {
          slots[chosen] = h;
          ctx_lens[chosen] = (size_t)ctx_len;
          io_lens[chosen] = (size_t)io_len;
          ok = 1;
        }
      }
      free(so_path);
      free(sym);
      if (write_exact(&ok, 1) != 0 || write_exact(&chosen, 4) != 0) return 3;
      fflush(stdout);
    } else if (cmd == 2) {
      uint32_t slot = 0, ctx_in_len = 0, io_in_len = 0;
      int64_t op = 0, arg = 0;
      uint8_t want_ctx_out = 0, want_io_out = 0;
      if (read_exact(&slot, 4) != 0 || read_exact(&op, 8) != 0 || read_exact(&arg, 8) != 0 ||
          read_exact(&ctx_in_len, 4) != 0) {
        return 2;
      }
      if (slot >= MAX_SLOTS || slots[slot] == NULL) return 2;
      if (ctx_in_len != 0 && (size_t)ctx_in_len != ctx_lens[slot]) return 2;
      uint8_t *ctx_in = NULL;
      if (ctx_in_len > 0) {
        ctx_in = (uint8_t *)malloc(ctx_in_len);
        if (!ctx_in || read_exact(ctx_in, ctx_in_len) != 0) { free(ctx_in); return 2; }
      }
      if (read_exact(&io_in_len, 4) != 0) { free(ctx_in); return 2; }
      if (io_in_len != 0 && (size_t)io_in_len != io_lens[slot]) { free(ctx_in); return 2; }
      uint8_t *io_in = NULL;
      if (io_in_len > 0) {
        io_in = (uint8_t *)malloc(io_in_len);
        if (!io_in || read_exact(io_in, io_in_len) != 0) { free(ctx_in); free(io_in); return 2; }
      }
      if (read_exact(&want_ctx_out, 1) != 0 || read_exact(&want_io_out, 1) != 0) {
        free(ctx_in);
        free(io_in);
        return 2;
      }
      uint32_t ctx_out_len = want_ctx_out ? (uint32_t)ctx_lens[slot] : 0;
      uint32_t io_out_len = want_io_out ? (uint32_t)io_lens[slot] : 0;
      uint8_t *ctx_out = ctx_out_len ? (uint8_t *)calloc(1, ctx_out_len) : NULL;
      uint8_t *io_out = io_out_len ? (uint8_t *)calloc(1, io_out_len) : NULL;

      int clobber = 0;
      int64_t rc = runner_exec(slots[slot], ctx_in, ctx_out, io_in, io_out, op, arg, &clobber);
      int32_t clobber32 = (int32_t)clobber;

      int werr = 0;
      if (write_exact(&rc, 8) != 0) werr = 1;
      if (!werr && write_exact(&clobber32, 4) != 0) werr = 1;
      if (!werr && write_exact(&ctx_out_len, 4) != 0) werr = 1;
      if (!werr && ctx_out_len > 0 && write_exact(ctx_out, ctx_out_len) != 0) werr = 1;
      if (!werr && write_exact(&io_out_len, 4) != 0) werr = 1;
      if (!werr && io_out_len > 0 && write_exact(io_out, io_out_len) != 0) werr = 1;
      fflush(stdout);

      free(ctx_in);
      free(io_in);
      free(ctx_out);
      free(io_out);
      if (werr) return 3;
    } else if (cmd == 3) {
      uint32_t slot = 0;
      if (read_exact(&slot, 4) != 0 || slot >= MAX_SLOTS) return 2;
      if (slots[slot] != NULL) {
        runner_close(slots[slot]);
        slots[slot] = NULL;
        ctx_lens[slot] = 0;
        io_lens[slot] = 0;
      }
      uint8_t ok = 1;
      if (write_exact(&ok, 1) != 0) return 3;
      fflush(stdout);
    } else if (cmd == 4) {
      break;
    } else {
      return 2;
    }
  }

  for (uint32_t s = 0; s < MAX_SLOTS; s++) {
    if (slots[s] != NULL) {
      runner_close(slots[s]);
      slots[s] = NULL;
    }
  }
  return 0;
}
"#;

// ============================================================================
// Deterministic PRNG & SP 800-208 Reference Signer (Pure Safe Rust)
// ============================================================================

struct DeterministicRng {
    state: u64,
}

impl DeterministicRng {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn gen_range(&mut self, upper: usize) -> usize {
        if upper == 0 {
            return 0;
        }
        (self.next_u64() as usize) % upper
    }

    fn gen_inclusive(&mut self, lo: usize, hi: usize) -> usize {
        lo + self.gen_range(hi.saturating_sub(lo).saturating_add(1))
    }

    fn fill_bytes(&mut self, out: &mut [u8]) {
        let mut i = 0;
        while i < out.len() {
            let w = self.next_u64().to_le_bytes();
            let take = (out.len() - i).min(8);
            out[i..i + take].copy_from_slice(&w[..take]);
            i += take;
        }
    }

    fn randbytes(&mut self, len: usize) -> Vec<u8> {
        let mut v = vec![0u8; len];
        self.fill_bytes(&mut v);
        v
    }
}

pub(crate) fn lmots_cksm(q: &[u8; 32]) -> [u8; 2] {
    let s: u16 = q.iter().map(|&b| u16::from(255u8 - b)).sum();
    s.to_be_bytes()
}

pub(crate) fn lmots_keygen(
    tree_i: &[u8; 16],
    q: u32,
    seed: &[u8; 32],
) -> ([[u8; 32]; 34], [u8; 32]) {
    let mut priv_keys = [[0u8; 32]; 34];
    let mut zs = Vec::with_capacity(16 + 4 + 2 + 34 * 32);
    let q_be = q.to_be_bytes();
    zs.extend_from_slice(tree_i);
    zs.extend_from_slice(&q_be);
    zs.extend_from_slice(&D_PBLC);

    let mut buf = Vec::with_capacity(64);
    for i in 0u16..34 {
        buf.clear();
        buf.extend_from_slice(tree_i);
        buf.extend_from_slice(&q_be);
        buf.extend_from_slice(&i.to_be_bytes());
        buf.push(0xff);
        buf.extend_from_slice(seed);
        let x_i = shake256_32(&buf);
        priv_keys[usize::from(i)] = x_i;

        let mut tmp = x_i;
        for j in 0u8..255 {
            buf.clear();
            buf.extend_from_slice(tree_i);
            buf.extend_from_slice(&q_be);
            buf.extend_from_slice(&i.to_be_bytes());
            buf.push(j);
            buf.extend_from_slice(&tmp);
            tmp = shake256_32(&buf);
        }
        zs.extend_from_slice(&tmp);
    }

    let k = shake256_32(&zs);
    (priv_keys, k)
}

pub(crate) fn lms_keygen(
    tree_i: &[u8; 16],
    seed: &[u8; 32],
) -> ([u8; 56], Vec<[[u8; 32]; 34]>, [[u8; 32]; 64]) {
    let mut ots_privs = Vec::with_capacity(32);
    let mut tree = [[0u8; 32]; 64];
    let mut buf = Vec::with_capacity(96);

    for q in 0u32..32 {
        let (priv_k, k_pub) = lmots_keygen(tree_i, q, seed);
        ots_privs.push(priv_k);
        let r = 32 + q;
        buf.clear();
        buf.extend_from_slice(tree_i);
        buf.extend_from_slice(&r.to_be_bytes());
        buf.extend_from_slice(&D_LEAF);
        buf.extend_from_slice(&k_pub);
        tree[r as usize] = shake256_32(&buf);
    }

    for r in (1u32..32).rev() {
        buf.clear();
        buf.extend_from_slice(tree_i);
        buf.extend_from_slice(&r.to_be_bytes());
        buf.extend_from_slice(&D_INTR);
        buf.extend_from_slice(&tree[(2 * r) as usize]);
        buf.extend_from_slice(&tree[(2 * r + 1) as usize]);
        tree[r as usize] = shake256_32(&buf);
    }

    let mut pub_key = [0u8; 56];
    pub_key[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
    pub_key[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
    pub_key[8..24].copy_from_slice(tree_i);
    pub_key[24..56].copy_from_slice(&tree[1]);
    (pub_key, ots_privs, tree)
}

pub(crate) fn lms_sign(
    tree_i: &[u8; 16],
    q: u32,
    ots_priv: &[[u8; 32]; 34],
    tree: &[[u8; 32]; 64],
    c_rand: &[u8; 32],
    msg: &[u8],
) -> Vec<u8> {
    let q_be = q.to_be_bytes();
    let mut q_in = Vec::with_capacity(16 + 4 + 2 + 32 + msg.len());
    q_in.extend_from_slice(tree_i);
    q_in.extend_from_slice(&q_be);
    q_in.extend_from_slice(&D_MESG);
    q_in.extend_from_slice(c_rand);
    q_in.extend_from_slice(msg);
    let q_hash = shake256_32(&q_in);
    let cksm = lmots_cksm(&q_hash);

    let mut q_cksm = [0u8; 34];
    q_cksm[0..32].copy_from_slice(&q_hash);
    q_cksm[32..34].copy_from_slice(&cksm);

    let mut sig = Vec::with_capacity(1292);
    sig.extend_from_slice(&q_be);
    sig.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
    sig.extend_from_slice(c_rand);

    let mut buf = Vec::with_capacity(64);
    for i in 0u16..34 {
        let a = q_cksm[usize::from(i)];
        let mut tmp = ots_priv[usize::from(i)];
        for j in 0u8..a {
            buf.clear();
            buf.extend_from_slice(tree_i);
            buf.extend_from_slice(&q_be);
            buf.extend_from_slice(&i.to_be_bytes());
            buf.push(j);
            buf.extend_from_slice(&tmp);
            tmp = shake256_32(&buf);
        }
        sig.extend_from_slice(&tmp);
    }

    sig.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
    let mut r = 32 + q;
    for _ in 0..5 {
        let sib = r ^ 1;
        sig.extend_from_slice(&tree[sib as usize]);
        r >>= 1;
    }
    debug_assert_eq!(sig.len(), 1292);
    sig
}

// ============================================================================
// Safe IPC Client to `zen5_guard_cli`
// ============================================================================

struct GuardClient {
    child: Child,
    stdin: BufWriter<ChildStdin>,
    stdout: BufReader<ChildStdout>,
}

impl GuardClient {
    fn spawn(cli_bin: &Path) -> Result<Self, String> {
        let mut child = Command::new(cli_bin)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .map_err(|e| format!("failed to spawn {}: {e}", cli_bin.display()))?;
        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| "zen5_guard_cli missing stdin pipe".to_string())?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| "zen5_guard_cli missing stdout pipe".to_string())?;
        Ok(Self {
            child,
            stdin: BufWriter::new(stdin),
            stdout: BufReader::new(stdout),
        })
    }

    fn open(&mut self, so_path: &Path, sym: &str, ctx_len: usize, io_len: usize) -> Result<u32, String> {
        let so_str = so_path
            .to_str()
            .ok_or_else(|| format!("non-UTF-8 path: {}", so_path.display()))?;
        let so_bytes = so_str.as_bytes();
        let sym_bytes = sym.as_bytes();
        let so_len = u32::try_from(so_bytes.len()).map_err(|_| "so_path too long".to_string())?;
        let sym_len = u32::try_from(sym_bytes.len()).map_err(|_| "sym too long".to_string())?;

        self.stdin
            .write_all(&[1u8])
            .and_then(|()| self.stdin.write_all(&so_len.to_ne_bytes()))
            .and_then(|()| self.stdin.write_all(so_bytes))
            .and_then(|()| self.stdin.write_all(&sym_len.to_ne_bytes()))
            .and_then(|()| self.stdin.write_all(sym_bytes))
            .and_then(|()| self.stdin.write_all(&(ctx_len as u64).to_ne_bytes()))
            .and_then(|()| self.stdin.write_all(&(io_len as u64).to_ne_bytes()))
            .and_then(|()| self.stdin.flush())
            .map_err(|e| format!("zen5_guard_cli write OPEN failed: {e}"))?;

        let mut ok_buf = [0u8; 1];
        let mut slot_buf = [0u8; 4];
        self.stdout
            .read_exact(&mut ok_buf)
            .and_then(|()| self.stdout.read_exact(&mut slot_buf))
            .map_err(|e| format!("zen5_guard_cli read OPEN failed: {e}"))?;
        if ok_buf[0] != 1 {
            return Err(format!(
                "runner_open failed for {} ({sym})",
                so_path.display()
            ));
        }
        Ok(u32::from_ne_bytes(slot_buf))
    }

    fn exec(
        &mut self,
        slot: u32,
        ctx_in: Option<&[u8]>,
        io_in: Option<&[u8]>,
        op: i64,
        arg: i64,
        want_ctx_out: bool,
        want_io_out: bool,
    ) -> Result<(i64, i32, Vec<u8>, Vec<u8>), String> {
        let ctx_slice = ctx_in.unwrap_or(&[]);
        let io_slice = io_in.unwrap_or(&[]);
        let ctx_len = u32::try_from(ctx_slice.len()).map_err(|_| "ctx_in too long".to_string())?;
        let io_len = u32::try_from(io_slice.len()).map_err(|_| "io_in too long".to_string())?;

        self.stdin
            .write_all(&[2u8])
            .and_then(|()| self.stdin.write_all(&slot.to_ne_bytes()))
            .and_then(|()| self.stdin.write_all(&op.to_ne_bytes()))
            .and_then(|()| self.stdin.write_all(&arg.to_ne_bytes()))
            .and_then(|()| self.stdin.write_all(&ctx_len.to_ne_bytes()))
            .and_then(|()| self.stdin.write_all(ctx_slice))
            .and_then(|()| self.stdin.write_all(&io_len.to_ne_bytes()))
            .and_then(|()| self.stdin.write_all(io_slice))
            .and_then(|()| {
                self.stdin
                    .write_all(&[u8::from(want_ctx_out), u8::from(want_io_out)])
            })
            .and_then(|()| self.stdin.flush())
            .map_err(|e| format!("zen5_guard_cli write EXEC failed: {e}"))?;

        let mut rc_buf = [0u8; 8];
        let mut clob_buf = [0u8; 4];
        let mut ctx_out_len_buf = [0u8; 4];
        self.stdout
            .read_exact(&mut rc_buf)
            .and_then(|()| self.stdout.read_exact(&mut clob_buf))
            .and_then(|()| self.stdout.read_exact(&mut ctx_out_len_buf))
            .map_err(|e| format!("zen5_guard_cli read EXEC header failed (possible SIGSEGV): {e}"))?;

        let ctx_out_len = u32::from_ne_bytes(ctx_out_len_buf) as usize;
        let mut ctx_out = vec![0u8; ctx_out_len];
        if ctx_out_len > 0 {
            self.stdout
                .read_exact(&mut ctx_out)
                .map_err(|e| format!("zen5_guard_cli read ctx_out failed: {e}"))?;
        }

        let mut io_out_len_buf = [0u8; 4];
        self.stdout
            .read_exact(&mut io_out_len_buf)
            .map_err(|e| format!("zen5_guard_cli read io_out_len failed: {e}"))?;
        let io_out_len = u32::from_ne_bytes(io_out_len_buf) as usize;
        let mut io_out = vec![0u8; io_out_len];
        if io_out_len > 0 {
            self.stdout
                .read_exact(&mut io_out)
                .map_err(|e| format!("zen5_guard_cli read io_out failed: {e}"))?;
        }

        Ok((
            i64::from_ne_bytes(rc_buf),
            i32::from_ne_bytes(clob_buf),
            ctx_out,
            io_out,
        ))
    }

    fn close(&mut self, slot: u32) -> Result<(), String> {
        self.stdin
            .write_all(&[3u8])
            .and_then(|()| self.stdin.write_all(&slot.to_ne_bytes()))
            .and_then(|()| self.stdin.flush())
            .map_err(|e| format!("zen5_guard_cli write CLOSE failed: {e}"))?;
        let mut ok_buf = [0u8; 1];
        self.stdout
            .read_exact(&mut ok_buf)
            .map_err(|e| format!("zen5_guard_cli read CLOSE failed: {e}"))?;
        Ok(())
    }

    fn finish(mut self) -> Result<(), String> {
        let _ = self.stdin.write_all(&[4u8]).and_then(|()| self.stdin.flush());
        let status = self
            .child
            .wait()
            .map_err(|e| format!("wait zen5_guard_cli failed: {e}"))?;
        if !status.success() {
            return Err(format!("zen5_guard_cli exited abnormally: {status}"));
        }
        Ok(())
    }
}

// ============================================================================
// Toolchain & Harness Compilation Helpers
// ============================================================================

fn is_executable_file(path: &Path) -> bool {
    if !path.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::metadata(path)
            .map(|m| m.permissions().mode() & 0o111 != 0)
            .unwrap_or(false)
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn resolve_noble_lower(root: &Path, explicit: Option<PathBuf>) -> Result<PathBuf, String> {
    if let Some(p) = explicit {
        if is_executable_file(&p) {
            return Ok(p);
        }
        return Err(format!("noble-lower not executable at {}", p.display()));
    }
    let rel_bin = root.join("target/release/noble-lower");
    if is_executable_file(&rel_bin) {
        return Ok(rel_bin);
    }
    if let Ok(tdir) = env::var("CARGO_TARGET_DIR") {
        let cand = PathBuf::from(tdir).join("release/noble-lower");
        if is_executable_file(&cand) {
            return Ok(cand);
        }
    }
    if let Some(found) = util::find_in_path("noble-lower") {
        return Ok(found);
    }
    Err("noble-lower not found; pass --noble-lower <PATH> or build target/release/noble-lower".to_string())
}

fn resolve_cc(explicit: Option<PathBuf>) -> Result<PathBuf, String> {
    if let Some(p) = explicit {
        return Ok(p);
    }
    if let Ok(cc) = env::var("CC") {
        if !cc.trim().is_empty() {
            return Ok(PathBuf::from(cc));
        }
    }
    let pinned = PathBuf::from(PINNED_CLANG);
    if is_executable_file(&pinned) {
        return Ok(pinned);
    }
    if let Some(clang) = util::find_in_path("clang") {
        return Ok(clang);
    }
    if let Some(cc) = util::find_in_path("cc") {
        return Ok(cc);
    }
    Err("C compiler not found; set CC or pass --cc <CC>".to_string())
}

fn compile_zen5_guard_cli(cc: &Path, harness_dir: &Path, build_dir: &Path) -> Result<PathBuf, String> {
    let cli_src = build_dir.join("zen5_guard_cli.c");
    let cli_bin = build_dir.join("zen5_guard_cli");
    fs::write(&cli_src, ZEN5_GUARD_CLI_C)
        .map_err(|e| format!("failed to write {}: {e}", cli_src.display()))?;
    let out = Command::new(cc)
        .args(["-O2", "-Wall", "-Wextra", "-o"])
        .arg(&cli_bin)
        .arg(&cli_src)
        .arg(harness_dir.join("zen5_guard.c"))
        .arg("-ldl")
        .output()
        .map_err(|e| format!("failed to invoke {} for zen5_guard_cli: {e}", cc.display()))?;
    if !out.status.success() {
        return Err(format!(
            "failed to compile zen5_guard_cli:\n{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(cli_bin)
}

fn compile_nssa_kernels(
    root: &Path,
    noble_lower: &Path,
    build_dir: &Path,
    kernels: &[&str],
) -> Result<(), String> {
    for &k in kernels {
        let ssa = root.join(format!("kernels/crypto/{k}.nssa"));
        for (subcmd, suffix) in [
            ("compile-store-world", "sw"),
            ("compile-store-world-regalloc", "ra"),
        ] {
            let out = Command::new(noble_lower)
                .arg(subcmd)
                .arg("--ssa")
                .arg(&ssa)
                .arg("--out-elf")
                .arg(build_dir.join(format!("{k}_{suffix}.so")))
                .arg("--out-bin")
                .arg(build_dir.join(format!("{k}_{suffix}.bin")))
                .arg("--out-json")
                .arg(build_dir.join(format!("{k}_{suffix}.json")))
                .output()
                .map_err(|e| format!("failed to run noble-lower {subcmd} for {k}: {e}"))?;
            if !out.status.success() {
                return Err(format!(
                    "noble-lower {subcmd} failed for {k}:\n{}",
                    String::from_utf8_lossy(&out.stderr)
                ));
            }
        }
    }
    Ok(())
}

// ============================================================================
// Track 1: Keccak/SHA-3/SHAKE256 + SP 800-208 LMS Parity Runner
// ============================================================================

fn exec_keccak(
    client: &mut GuardClient,
    slot: u32,
    op: i64,
    msg: &[u8],
    out_len: usize,
) -> Result<(i64, Vec<u8>), String> {
    let mut ctx_in = vec![0u8; 1024];
    if op == 4 && out_len > 0 {
        ctx_in[864..872].copy_from_slice(&(out_len as u64).to_le_bytes());
    }
    let mut io_in = vec![0u8; 2048];
    io_in[..msg.len()].copy_from_slice(msg);
    let (rc, clobber, _, io_out) =
        client.exec(slot, Some(&ctx_in), Some(&io_in), op, msg.len() as i64, false, true)?;
    if clobber != 0 {
        return Err(format!("keccak ABI clobber={clobber}"));
    }
    Ok((rc, io_out))
}

fn exec_lms(
    client: &mut GuardClient,
    slot: u32,
    pub_key: &[u8],
    sig: &[u8],
    msg: &[u8],
    op: i64,
    override_len: Option<i64>,
) -> Result<i64, String> {
    let ctx_in = vec![0u8; 4096];
    let mut io_in = vec![0u8; 4096];
    io_in[0..pub_key.len()].copy_from_slice(pub_key);
    io_in[64..64 + sig.len()].copy_from_slice(sig);
    io_in[1536..1536 + msg.len()].copy_from_slice(msg);
    let mlen = override_len.unwrap_or(msg.len() as i64);
    let (rc, clobber, _, io_out) =
        client.exec(slot, Some(&ctx_in), Some(&io_in), op, mlen, false, true)?;
    if clobber != 0 {
        return Err(format!("lms_verify ABI clobber={clobber}"));
    }
    if io_out != io_in {
        return Err("lms_verify mutated %io buffer!".to_string());
    }
    Ok(rc)
}

fn exec_ct_root(
    client: &mut GuardClient,
    slot: u32,
    tc: &[u8; 32],
    exp: &[u8; 32],
    tok: u64,
) -> Result<(i64, u64), String> {
    let mut roots = [0u8; 64];
    roots[0..32].copy_from_slice(tc);
    roots[32..64].copy_from_slice(exp);
    let mut out_in = [0u8; 64];
    out_in[0..8].copy_from_slice(&tok.to_le_bytes());
    let (rc, clobber, _, out_buf) =
        client.exec(slot, Some(&roots), Some(&out_in), 0, 0, false, true)?;
    if clobber != 0 {
        return Err(format!("lms_ct_root_eq ABI clobber={clobber}"));
    }
    let out_tok = u64::from_le_bytes([
        out_buf[0], out_buf[1], out_buf[2], out_buf[3], out_buf[4], out_buf[5], out_buf[6],
        out_buf[7],
    ]);
    Ok((rc, out_tok))
}

pub(crate) fn keccak_lms_parity_run(
    build_dir: &Path,
    cc_override: Option<&Path>,
) -> Result<serde_json::Value, String> {
    let root = util::repo_root()?;
    let harness_dir = root.join("tools/pqc-silicon-harness");
    let mut cli_bin = build_dir.join("zen5_guard_cli");
    if !is_executable_file(&cli_bin) {
        let cc = resolve_cc(cc_override.map(Path::to_path_buf))?;
        cli_bin = compile_zen5_guard_cli(&cc, &harness_dir, build_dir)?;
    }

    let mut client = GuardClient::spawn(&cli_bin)?;
    let mut rng = DeterministicRng::new(20261208);
    let mut total_calls: u64 = 0;

    // 1. Test keccak_f1600 (baseline + regalloc)
    let edge_lens: [usize; 15] = [
        0, 1, 71, 72, 73, 103, 104, 105, 135, 136, 137, 200, 272, 512, 1024,
    ];
    let shake_out_lens: [usize; 6] = [32, 64, 136, 200, 300, 512];

    for (name, so_file) in [
        ("baseline", "keccak_f1600_sw.so"),
        ("regalloc", "keccak_f1600_ra.so"),
    ] {
        let kr = client.open(&build_dir.join(so_file), "keccak_f1600_exec", 1024, 2048)?;
        let (rc, out) = exec_keccak(&mut client, kr, 2, b"", 0)?;
        if rc != 48 || encode_hex(&out[1024..1072]) != KAT_SHA3_384_EMPTY {
            return Err(format!("{name} SHA3-384 empty mismatch"));
        }
        let (rc, out) = exec_keccak(&mut client, kr, 3, b"", 0)?;
        if rc != 64 || encode_hex(&out[1024..1088]) != KAT_SHA3_512_EMPTY {
            return Err(format!("{name} SHA3-512 empty mismatch"));
        }
        let (rc, out) = exec_keccak(&mut client, kr, 3, b"abc", 0)?;
        if rc != 64 || encode_hex(&out[1024..1088]) != KAT_SHA3_512_ABC {
            return Err(format!("{name} SHA3-512 abc mismatch"));
        }
        let (rc, out) = exec_keccak(&mut client, kr, 4, b"", 32)?;
        if rc != 32 || encode_hex(&out[1024..1056]) != KAT_SHAKE256_EMPTY_32 {
            return Err(format!("{name} SHAKE256 empty mismatch"));
        }
        total_calls += 4;

        let (rc, _) = exec_keccak(&mut client, kr, 99, b"", 0)?;
        if rc != -44 {
            return Err(format!("{name} bad op expected -44, got {rc}"));
        }
        let max_msg = vec![b'x'; 1024];
        let (rc, _) = exec_keccak(&mut client, kr, 3, &max_msg, 0)?;
        if rc != 64 {
            return Err(format!("{name} 1024B msg expected 64, got {rc}"));
        }
        let (rc, clobber, _, _) = client.exec(
            kr,
            Some(&vec![0u8; 1024]),
            Some(&vec![0u8; 2048]),
            3,
            1025,
            false,
            true,
        )?;
        if rc != -1 || clobber != 0 {
            return Err(format!(
                "{name} len=1025 expected rc=-1/clobber=0, got rc={rc}/clobber={clobber}"
            ));
        }
        total_calls += 3;

        for i in 0usize..1500 {
            let op = ((i % 3) + 2) as i64;
            let mlen = if i < 20 {
                edge_lens[i % edge_lens.len()]
            } else {
                rng.gen_inclusive(0, 1024)
            };
            let msg = rng.randbytes(mlen);
            match op {
                2 => {
                    let exp = sha3_384(&msg);
                    let (rc, out) = exec_keccak(&mut client, kr, 2, &msg, 0)?;
                    if rc != 48 || out[1024..1072] != exp {
                        return Err(format!("{name} SHA3-384 mismatch len={mlen}"));
                    }
                }
                3 => {
                    let exp = sha3_512(&msg);
                    let (rc, out) = exec_keccak(&mut client, kr, 3, &msg, 0)?;
                    if rc != 64 || out[1024..1088] != exp {
                        return Err(format!("{name} SHA3-512 mismatch len={mlen}"));
                    }
                }
                _ => {
                    let olen = shake_out_lens[i % shake_out_lens.len()];
                    let mut exp = vec![0u8; olen];
                    shake256(&msg, &mut exp);
                    let (rc, out) = exec_keccak(&mut client, kr, 4, &msg, olen)?;
                    if rc != olen as i64 || out[1024..1024 + olen] != exp {
                        return Err(format!(
                            "{name} SHAKE256 mismatch len={mlen} olen={olen}"
                        ));
                    }
                }
            }
            total_calls += 1;
        }
        client.close(kr)?;
    }
    let keccak_calls = total_calls;

    // 2. Test lms_verify (baseline + regalloc)
    let tree_i: [u8; 16] = [
        0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f,
        0x10,
    ];
    let seed: [u8; 32] = [
        0xa0, 0xa1, 0xa2, 0xa3, 0xa4, 0xa5, 0xa6, 0xa7, 0xa8, 0xa9, 0xaa, 0xab, 0xac, 0xad, 0xae,
        0xaf, 0xb0, 0xb1, 0xb2, 0xb3, 0xb4, 0xb5, 0xb6, 0xb7, 0xb8, 0xb9, 0xba, 0xbb, 0xbc, 0xbd,
        0xbe, 0xbf,
    ];
    let (pub_key, ots_privs, tree) = lms_keygen(&tree_i, &seed);

    let mut valid_sigs: Vec<(u32, Vec<u8>, Vec<u8>)> = Vec::with_capacity(32);
    for q in 0u32..32 {
        let mut msg = format!("CNSA 2.0 firmware image leaf={q} ").into_bytes();
        let extra_len = rng.gen_inclusive(0, 200);
        msg.extend_from_slice(&rng.randbytes(extra_len));
        let mut c_rand = [0u8; 32];
        rng.fill_bytes(&mut c_rand);
        let sig = lms_sign(&tree_i, q, &ots_privs[q as usize], &tree, &c_rand, &msg);
        valid_sigs.push((q, msg, sig));
    }

    let mut lms_calls: u64 = 0;
    let mut tamper_rejected: u64 = 0;
    for (name, so_file) in [
        ("baseline", "lms_verify_sw.so"),
        ("regalloc", "lms_verify_ra.so"),
    ] {
        let kr = client.open(&build_dir.join(so_file), "lms_verify_exec", 4096, 4096)?;
        for (q, msg, sig) in &valid_sigs {
            let rc = exec_lms(&mut client, kr, &pub_key, sig, msg, 1, None)?;
            if rc != 0 {
                return Err(format!("{name} valid sig leaf {q} failed rc={rc}"));
            }
            lms_calls += 1;
        }

        let (_, ref msg0, ref sig0) = valid_sigs[0];
        if exec_lms(&mut client, kr, &pub_key, sig0, msg0, 2, None)? != -44 {
            return Err(format!("{name} op=2 did not return -44"));
        }
        if exec_lms(&mut client, kr, &pub_key, sig0, b"", 1, Some(1025))? != -1 {
            return Err(format!("{name} override_len=1025 did not return -1"));
        }
        let mut bad_pub = pub_key;
        bad_pub[3] ^= 1;
        if exec_lms(&mut client, kr, &bad_pub, sig0, msg0, 1, None)? != -2 {
            return Err(format!("{name} bad_pub did not return -2"));
        }
        let mut bad_sig_ots = sig0.clone();
        bad_sig_ots[7] ^= 1;
        if exec_lms(&mut client, kr, &pub_key, &bad_sig_ots, msg0, 1, None)? != -3 {
            return Err(format!("{name} bad_sig_ots did not return -3"));
        }
        let mut bad_sig_lms = sig0.clone();
        bad_sig_lms[1131] ^= 1;
        if exec_lms(&mut client, kr, &pub_key, &bad_sig_lms, msg0, 1, None)? != -3 {
            return Err(format!("{name} bad_sig_lms did not return -3"));
        }
        let mut bad_q = sig0.clone();
        bad_q[0..4].copy_from_slice(&32u32.to_be_bytes());
        if exec_lms(&mut client, kr, &pub_key, &bad_q, msg0, 1, None)? != -4 {
            return Err(format!("{name} bad_q=32 did not return -4"));
        }
        lms_calls += 6;
        tamper_rejected += 4;

        for i in 0usize..500 {
            let (_, ref msg, ref sig) = valid_sigs[i % 32];
            match i % 5 {
                0 => {
                    let rc = exec_lms(&mut client, kr, &pub_key, sig, msg, 1, None)?;
                    if rc != 0 {
                        return Err(format!("{name} valid trial {i} failed rc={rc}"));
                    }
                }
                1 => {
                    let mut m2 = msg.clone();
                    if m2.is_empty() {
                        m2.push(0x01);
                    } else {
                        let pos = rng.gen_range(m2.len());
                        let bit = rng.gen_range(8);
                        m2[pos] ^= 1u8 << bit;
                    }
                    let rc = exec_lms(&mut client, kr, &pub_key, sig, &m2, 1, None)?;
                    if rc != -33 {
                        return Err(format!("{name} msg tamper accepted rc={rc}"));
                    }
                    tamper_rejected += 1;
                }
                2 => {
                    let mut s2 = sig.clone();
                    let pos = 8 + rng.gen_range(1128 - 8);
                    let bit = rng.gen_range(8);
                    s2[pos] ^= 1u8 << bit;
                    let rc = exec_lms(&mut client, kr, &pub_key, &s2, msg, 1, None)?;
                    if rc != -33 {
                        return Err(format!("{name} sig OTS tamper accepted rc={rc}"));
                    }
                    tamper_rejected += 1;
                }
                3 => {
                    let mut s2 = sig.clone();
                    let pos = 1132 + rng.gen_range(1292 - 1132);
                    let bit = rng.gen_range(8);
                    s2[pos] ^= 1u8 << bit;
                    let rc = exec_lms(&mut client, kr, &pub_key, &s2, msg, 1, None)?;
                    if rc != -33 {
                        return Err(format!("{name} path tamper accepted rc={rc}"));
                    }
                    tamper_rejected += 1;
                }
                _ => {
                    let mut p2 = pub_key;
                    let pos = 24 + rng.gen_range(56 - 24);
                    let bit = rng.gen_range(8);
                    p2[pos] ^= 1u8 << bit;
                    let rc = exec_lms(&mut client, kr, &p2, sig, msg, 1, None)?;
                    if rc != -33 {
                        return Err(format!("{name} root tamper accepted rc={rc}"));
                    }
                    tamper_rejected += 1;
                }
            }
            lms_calls += 1;
        }
        client.close(kr)?;
    }
    total_calls += lms_calls;

    // 3. Test lms_ct_root_eq (baseline + regalloc)
    let mut ct_calls: u64 = 0;
    for (name, so_file) in [
        ("baseline", "lms_ct_root_eq_sw.so"),
        ("regalloc", "lms_ct_root_eq_ra.so"),
    ] {
        let kr = client.open(&build_dir.join(so_file), "lms_ct_root_eq_exec", 64, 64)?;
        for i in 0usize..600 {
            let mut root_bytes = [0u8; 32];
            rng.fill_bytes(&mut root_bytes);
            let tok: u64 = 0xDEAD_BEEF_CAFE_BABE;
            if i % 2 == 0 {
                let (rc, out_tok) = exec_ct_root(&mut client, kr, &root_bytes, &root_bytes, tok)?;
                if rc != 0 || out_tok != tok {
                    return Err(format!(
                        "{name} ct_root_eq equal mismatch rc={rc} out_tok={out_tok:#x}"
                    ));
                }
            } else {
                let mut bad = root_bytes;
                let pos = rng.gen_range(32);
                let bit = rng.gen_range(8);
                bad[pos] ^= 1u8 << bit;
                let (rc, out_tok) = exec_ct_root(&mut client, kr, &root_bytes, &bad, tok)?;
                if rc != -33 || out_tok != 0 {
                    return Err(format!(
                        "{name} ct_root_eq unequal mismatch rc={rc} out_tok={out_tok:#x}"
                    ));
                }
            }
            ct_calls += 1;
        }
        client.close(kr)?;
    }
    total_calls += ct_calls;
    client.finish()?;

    Ok(serde_json::json!({
        "track": "keccak_lms",
        "status": "PASS",
        "total_calls": total_calls,
        "keccak_calls": keccak_calls,
        "lms_verify_calls": lms_calls,
        "lms_tamper_rejected": tamper_rejected,
        "lms_ct_root_eq_calls": ct_calls,
        "mismatches": 0,
        "abi_clobbers": 0,
        "io_mutations": 0,
        "prot_none_guard_pages": true,
        "poisoned_stack": true,
    }))
}

pub fn run_keccak_lms_parity(args: &[String]) -> Result<(), String> {
    let mut build_dir: Option<PathBuf> = None;
    let mut cc: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--build-dir" => {
                let v = args
                    .get(i + 1)
                    .ok_or_else(|| "--build-dir requires a directory path".to_string())?;
                build_dir = Some(PathBuf::from(v));
                i += 2;
            }
            "--cc" => {
                let v = args
                    .get(i + 1)
                    .ok_or_else(|| "--cc requires a compiler path".to_string())?;
                cc = Some(PathBuf::from(v));
                i += 2;
            }
            "-h" | "--help" => {
                println!(
                    "Usage: cargo xtask pqc-silicon-keccak-lms-parity --build-dir <DIR> [--cc <CC>]"
                );
                return Ok(());
            }
            other => {
                return Err(format!("unknown argument: {other}"));
            }
        }
    }

    let build_dir = build_dir.ok_or_else(|| {
        "missing required --build-dir <DIR>".to_string()
    })?;
    let report = keccak_lms_parity_run(&build_dir, cc.as_deref())?;
    let serialized = serde_json::to_string(&report)
        .map_err(|e| format!("failed to serialize Track 1 JSON: {e}"))?;
    println!("{serialized}");
    Ok(())
}

// ============================================================================
// Full 4-Track Runner (`pqc-silicon-run-all`) & Track 4 (`pqc-silicon-acvp-streaming`)
// ============================================================================

struct SiliconCliArgs {
    noble_lower: Option<PathBuf>,
    cc: Option<PathBuf>,
    build_dir: Option<PathBuf>,
    help: bool,
}

fn parse_silicon_args(args: &[String]) -> Result<SiliconCliArgs, String> {
    let mut out = SiliconCliArgs {
        noble_lower: None,
        cc: None,
        build_dir: None,
        help: false,
    };
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--noble-lower" => {
                let v = args
                    .get(i + 1)
                    .ok_or_else(|| "--noble-lower requires a path".to_string())?;
                out.noble_lower = Some(PathBuf::from(v));
                i += 2;
            }
            "--cc" => {
                let v = args
                    .get(i + 1)
                    .ok_or_else(|| "--cc requires a compiler path".to_string())?;
                out.cc = Some(PathBuf::from(v));
                i += 2;
            }
            "--build-dir" => {
                let v = args
                    .get(i + 1)
                    .ok_or_else(|| "--build-dir requires a directory path".to_string())?;
                out.build_dir = Some(PathBuf::from(v));
                i += 2;
            }
            "-h" | "--help" => {
                out.help = true;
                return Ok(out);
            }
            other => return Err(format!("unknown option: {other}")),
        }
    }
    Ok(out)
}

fn compile_c_binary(cc: &Path, args: &[&str], out_path: &Path, src_path: &Path) -> Result<(), String> {
    let out = Command::new(cc)
        .args(args)
        .arg("-o")
        .arg(out_path)
        .arg(src_path)
        .arg("-ldl")
        .output()
        .map_err(|e| format!("failed to run {}: {e}", cc.display()))?;
    if !out.status.success() {
        return Err(format!(
            "compilation failed for {}:\n{}{}",
            out_path.display(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(())
}

fn run_json_harness(bin: &Path, build_dir: &Path) -> Result<serde_json::Value, String> {
    let out = Command::new(bin)
        .arg(build_dir)
        .output()
        .map_err(|e| format!("failed to run {}: {e}", bin.display()))?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    if !out.status.success() {
        return Err(format!(
            "{} failed (status={}):\nstdout: {stdout}\nstderr: {stderr}",
            bin.display(),
            out.status
        ));
    }
    let trimmed = stdout.trim();
    println!("{trimmed}");
    serde_json::from_str(trimmed).map_err(|e| {
        format!(
            "failed to parse JSON from {} ({e}): {trimmed}",
            bin.display()
        )
    })
}

pub(crate) fn aggregate_silicon_summary(
    t1: &serde_json::Value,
    t2: &serde_json::Value,
    t3: &serde_json::Value,
    t4: &serde_json::Value,
) -> Result<serde_json::Value, String> {
    for (label, doc) in [("track1", t1), ("track2", t2), ("track3", t3), ("track4", t4)] {
        if doc.get("status").and_then(serde_json::Value::as_str) != Some("PASS") {
            return Err(format!("{label} status is not PASS: {doc}"));
        }
    }
    let u64_field = |doc: &serde_json::Value, key: &str| -> Result<u64, String> {
        doc.get(key)
            .and_then(serde_json::Value::as_u64)
            .ok_or_else(|| format!("missing u64 field `{key}` in {doc}"))
    };
    let t1_calls = u64_field(t1, "total_calls")?;
    let t2_calls = u64_field(t2, "total_calls")?;
    let t3_calls = u64_field(t3, "total_calls")?;
    let t4_calls = u64_field(t4, "total_calls")?;
    let total_calls = t1_calls + t2_calls + t3_calls + t4_calls;

    let mismatches = u64_field(t1, "mismatches")?
        + u64_field(t2, "mismatches")?
        + u64_field(t3, "mismatches")?
        + u64_field(t4, "mismatches")?;
    let clobbers = u64_field(t1, "abi_clobbers")?
        + u64_field(t2, "abi_clobbers")?
        + u64_field(t3, "abi_clobbers")?
        + u64_field(t4, "abi_clobbers")?;
    if mismatches != 0 || clobbers != 0 {
        return Err(format!(
            "silicon parity failed: mismatches={mismatches}, abi_clobbers={clobbers}"
        ));
    }

    Ok(serde_json::json!({
        "status": "PASS",
        "kernels_compiled": 12,
        "elf64_binaries_tested": 24,
        "total_live_prot_none_calls": total_calls,
        "track1_keccak_lms_calls": t1_calls,
        "track2_mlkem1024_calls": t2_calls,
        "track3_mldsa87_calls": t3_calls,
        "track4_acvp_streaming_calls": t4_calls,
        "mismatches": mismatches,
        "sigsegv": 0,
        "abi_clobbers": clobbers,
        "audit_regressions": {
            "mlkem_ct_select_aliasing_calls": t2["alias_regression_calls"],
            "mlkem_decode12_scrub_calls": t2["decode12_scrub_regression_calls"],
            "mldsa_usehint_invalid_hint_calls": t3["usehint_invalid_regression_calls"],
            "mldsa_checknorm_coeff_geq_q_calls": t3["checknorm_geq_regression_calls"],
            "acvp_streaming_negative_controls": t4["negative_controls_passed"],
        },
    }))
}

pub fn run_all(args: &[String]) -> Result<(), String> {
    let parsed = parse_silicon_args(args)?;
    if parsed.help {
        println!(
            "Usage: cargo xtask pqc-silicon-run-all [--noble-lower <PATH>] [--cc <CC>] [--build-dir <DIR>]"
        );
        return Ok(());
    }
    let root = util::repo_root()?;
    let harness_dir = root.join("tools/pqc-silicon-harness");
    let noble_lower = resolve_noble_lower(&root, parsed.noble_lower)?;
    let cc_bin = resolve_cc(parsed.cc)?;

    let _temp_guard: Option<util::TempDirGuard>;
    let build_dir = match parsed.build_dir {
        Some(dir) => {
            fs::create_dir_all(&dir)
                .map_err(|e| format!("failed to create {}: {e}", dir.display()))?;
            _temp_guard = None;
            dir
        }
        None => {
            let guard = util::TempDirGuard::new("noble-pqc-silicon")?;
            let path = guard.path().to_path_buf();
            _temp_guard = Some(guard);
            path
        }
    };

    println!(
        "[pqc-silicon] Compiling {} pure .nssa kernels (SW + regalloc = 24 x86-64 ELF64 .so)...",
        ALL_SILICON_KERNELS.len()
    );
    compile_nssa_kernels(&root, &noble_lower, &build_dir, ALL_SILICON_KERNELS)?;

    println!(
        "[pqc-silicon] Building PROT_NONE + poisoned-stack silicon harnesses with {}...",
        cc_bin.display()
    );
    compile_c_binary(
        &cc_bin,
        &["-O2", "-Wall", "-Wextra", "-shared", "-fPIC"],
        &build_dir.join("libzen5_guard.so"),
        &harness_dir.join("zen5_guard.c"),
    )?;
    compile_zen5_guard_cli(&cc_bin, &harness_dir, &build_dir)?;
    compile_c_binary(
        &cc_bin,
        &["-O2", "-Wall", "-Wextra"],
        &build_dir.join("mlkem1024_parity"),
        &harness_dir.join("mlkem1024_parity.c"),
    )?;
    compile_c_binary(
        &cc_bin,
        &["-O2", "-Wall", "-Wextra"],
        &build_dir.join("mldsa87_parity"),
        &harness_dir.join("mldsa87_parity.c"),
    )?;
    compile_c_binary(
        &cc_bin,
        &["-O2", "-Wall", "-Wextra"],
        &build_dir.join("acvp_streaming_parity"),
        &harness_dir.join("acvp_streaming_parity.c"),
    )?;

    println!("[pqc-silicon] Running Track 1 (FIPS 202 Keccak/SHA-3/SHAKE256 + SP 800-208 LMS)...");
    let t1 = keccak_lms_parity_run(&build_dir, Some(&cc_bin))?;
    println!(
        "{}",
        serde_json::to_string(&t1).map_err(|e| format!("serialize t1: {e}"))?
    );

    println!("[pqc-silicon] Running Track 2 (FIPS 203 ML-KEM-1024 + aliasing/scrub regressions)...");
    let t2 = run_json_harness(&build_dir.join("mlkem1024_parity"), &build_dir)?;

    println!("[pqc-silicon] Running Track 3 (FIPS 204 ML-DSA-87 + hint/norm regressions)...");
    let t3 = run_json_harness(&build_dir.join("mldsa87_parity"), &build_dir)?;

    println!(
        "[pqc-silicon] Running Track 4 (FIPS 203/204 ACVP Codecs + Multi-Chunk Streaming BLAKE3)..."
    );
    let t4 = run_json_harness(&build_dir.join("acvp_streaming_parity"), &build_dir)?;

    let summary = aggregate_silicon_summary(&t1, &t2, &t3, &t4)?;
    let pretty = serde_json::to_string_pretty(&summary)
        .map_err(|e| format!("failed to format summary JSON: {e}"))?;
    println!("{pretty}");
    Ok(())
}

pub fn run_acvp_streaming(args: &[String]) -> Result<(), String> {
    let parsed = parse_silicon_args(args)?;
    if parsed.help {
        println!(
            "Usage: cargo xtask pqc-silicon-acvp-streaming [--noble-lower <PATH>] [--cc <CC>] [--build-dir <DIR>]"
        );
        return Ok(());
    }
    let root = util::repo_root()?;
    let harness_dir = root.join("tools/pqc-silicon-harness");
    let noble_lower = resolve_noble_lower(&root, parsed.noble_lower)?;
    let cc_bin = resolve_cc(parsed.cc)?;

    let _temp_guard: Option<util::TempDirGuard>;
    let build_dir = match parsed.build_dir {
        Some(dir) => {
            fs::create_dir_all(&dir)
                .map_err(|e| format!("failed to create {}: {e}", dir.display()))?;
            _temp_guard = None;
            dir
        }
        None => {
            let guard = util::TempDirGuard::new("noble-acvp-silicon")?;
            let path = guard.path().to_path_buf();
            _temp_guard = Some(guard);
            path
        }
    };

    println!(
        "[acvp-silicon] Compiling {} pure .nssa kernels (SW + regalloc = 6 x86-64 ELF64 .so)...",
        ACVP_STREAMING_KERNELS.len()
    );
    compile_nssa_kernels(&root, &noble_lower, &build_dir, ACVP_STREAMING_KERNELS)?;

    println!(
        "[acvp-silicon] Building PROT_NONE + poisoned-stack (0xA5A5A5A5DEADBEEF) harness with {}...",
        cc_bin.display()
    );
    let parity_bin = build_dir.join("acvp_streaming_parity");
    compile_c_binary(
        &cc_bin,
        &["-O2", "-Wall", "-Wextra"],
        &parity_bin,
        &harness_dir.join("acvp_streaming_parity.c"),
    )?;

    println!(
        "[acvp-silicon] Running Track 4 (FIPS 203/204 ACVP Codecs + Multi-Chunk Streaming BLAKE3)..."
    );
    let status = Command::new(&parity_bin)
        .arg(&build_dir)
        .stdin(Stdio::inherit())
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit())
        .status()
        .map_err(|e| format!("failed to run {}: {e}", parity_bin.display()))?;
    if !status.success() {
        return Err(format!("acvp_streaming_parity exited with {status}"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use noble_verify_core::pqc_lms::{verify_lms_signature, LmsPublicKey, LmsSignature};

    #[test]
    fn fips202_kat_vectors_match_noble_verify_core() {
        assert_eq!(encode_hex(&sha3_384(b"")), KAT_SHA3_384_EMPTY);
        assert_eq!(encode_hex(&sha3_512(b"")), KAT_SHA3_512_EMPTY);
        assert_eq!(encode_hex(&sha3_512(b"abc")), KAT_SHA3_512_ABC);
        let mut out = [0u8; 32];
        shake256(b"", &mut out);
        assert_eq!(encode_hex(&out), KAT_SHAKE256_EMPTY_32);
    }

    #[test]
    fn lms_keygen_and_sign_verify_against_noble_verify_core() {
        let tree_i: [u8; 16] = [
            0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e,
            0x0f, 0x10,
        ];
        let seed: [u8; 32] = [0x42; 32];
        let (pub_bytes, ots_privs, tree) = lms_keygen(&tree_i, &seed);
        let pub_key = LmsPublicKey::from_bytes(&pub_bytes).expect("valid LMS pubkey");

        let msg = b"CNSA 2.0 pure-Rust LMS silicon parity test message";
        let c_rand = [0x77u8; 32];
        let sig_bytes = lms_sign(&tree_i, 0, &ots_privs[0], &tree, &c_rand, msg);
        assert_eq!(sig_bytes.len(), 1292);
        let sig = LmsSignature::from_bytes(&sig_bytes).expect("valid LMS sig");
        verify_lms_signature(&pub_key, &sig, msg).expect("valid signature verifies");

        // 1-bit tamper must fail verification
        let mut tampered_msg = msg.to_vec();
        tampered_msg[0] ^= 0x01;
        assert!(verify_lms_signature(&pub_key, &sig, &tampered_msg).is_err());
    }

    #[test]
    fn aggregate_silicon_summary_enforces_zero_mismatches_and_clobbers() {
        let t1 = serde_json::json!({"status": "PASS", "total_calls": 5290, "mismatches": 0, "abi_clobbers": 0});
        let t2 = serde_json::json!({
            "status": "PASS",
            "total_calls": 1000,
            "mismatches": 0,
            "abi_clobbers": 0,
            "alias_regression_calls": 10,
            "decode12_scrub_regression_calls": 20
        });
        let t3 = serde_json::json!({
            "status": "PASS",
            "total_calls": 2000,
            "mismatches": 0,
            "abi_clobbers": 0,
            "usehint_invalid_regression_calls": 30,
            "checknorm_geq_regression_calls": 40
        });
        let t4 = serde_json::json!({
            "status": "PASS",
            "total_calls": 3000,
            "mismatches": 0,
            "abi_clobbers": 0,
            "negative_controls_passed": 5
        });
        let summary = aggregate_silicon_summary(&t1, &t2, &t3, &t4).expect("summary pass");
        assert_eq!(summary["total_live_prot_none_calls"], serde_json::json!(11290));
        assert_eq!(summary["mismatches"], serde_json::json!(0));

        let mut bad_t1 = t1;
        bad_t1["abi_clobbers"] = serde_json::json!(1);
        assert!(aggregate_silicon_summary(&bad_t1, &t2, &t3, &t4).is_err());
    }
}
