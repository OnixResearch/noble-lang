#![forbid(unsafe_code)]
//! Thin Dumb Byte-Marshal Client for `kernels/crypto/pq_tls13_record_handshake.nssa`.
//!
//! ZERO TLS 1.3 record framing, ZERO key schedule, ZERO AEAD, ZERO nonce calculation, and
//! ZERO tag verification logic in Rust! Every handshake derivation, record seal, and record open
//! executes 100% inside the `.npkg` v3-admitted pure `.nssa` binary mapped onto `PROT_NONE`-flanked
//! `RX` pages on AMD Zen 5.

use crate::sqlite_v1::{encode_sql_io_request, OP_SQL_INIT_WORLD};
use crate::{GuardedSlot, ProdStackError, Zen5GuardedHost};

pub const OP_TLS_INIT_SESSION: i64 = 1;
pub const OP_TLS_HANDSHAKE_DERIVE: i64 = 2;
pub const OP_TLS_FINISH_HANDSHAKE: i64 = 3;
pub const OP_TLS_SEAL_RECORD: i64 = 4;
pub const OP_TLS_OPEN_RECORD: i64 = 5;

pub const TLS_ROLE_CLIENT: i64 = 0;
pub const TLS_ROLE_SERVER: i64 = 1;

pub const TLS_ERR_BAD_ROLE: i64 = -400;
pub const TLS_ERR_ZERO_MLKEM: i64 = -401;
pub const TLS_ERR_ZERO_X25519: i64 = -402;
pub const TLS_ERR_BAD_RECORD_MAC: i64 = -403;
pub const TLS_ERR_WRONG_STATE: i64 = -404;
pub const TLS_ERR_BAD_LENGTH: i64 = -405;
pub const TLS_ERR_BAD_HEADER: i64 = -406;
pub const TLS_ERR_SEQ_OVERFLOW: i64 = -407;
pub const TLS_ERR_UNINIT: i64 = -408;
pub const TLS_ERR_UNKNOWN_OP: i64 = -409;

pub const TLS_MAX_PLAINTEXT_BYTES: usize = 1024;
pub const TLS_RECORD_OVERHEAD_BYTES: usize = 21; // 5 B header + 16 B Poly1305 tag

fn read_u64_le(buf: &[u8], off: usize) -> Result<u64, ProdStackError> {
    let end = off
        .checked_add(8)
        .ok_or_else(|| ProdStackError::Protocol("u64 offset overflow".to_string()))?;
    let slice = buf
        .get(off..end)
        .ok_or_else(|| ProdStackError::Protocol(format!("short u64 slice at {off}")))?;
    let arr: [u8; 8] = slice
        .try_into()
        .map_err(|_| ProdStackError::Protocol("u64 slice len != 8".to_string()))?;
    Ok(u64::from_le_bytes(arr))
}

/// Thin dumb byte-marshal handle for one TLS 1.3 endpoint (`GuardedSlot::TlsClient` or `TlsServer`).
pub struct PqTls13Endpoint;

impl PqTls13Endpoint {
    pub fn init_session(
        host: &mut Zen5GuardedHost,
        slot: GuardedSlot,
        role: i64,
    ) -> Result<i64, ProdStackError> {
        let (rc, _) = host.invoke(slot, OP_TLS_INIT_SESSION, role, 0, &[], 3072, 0)?;
        Ok(rc)
    }

    pub fn handshake_derive(
        host: &mut Zen5GuardedHost,
        slot: GuardedSlot,
        mlkem1024_ss: &[u8; 32],
        x25519_ss: &[u8; 32],
        transcript_hash: &[u8; 32],
    ) -> Result<i64, ProdStackError> {
        let mut inp = [0u8; 96];
        inp[0..32].copy_from_slice(mlkem1024_ss);
        inp[32..64].copy_from_slice(x25519_ss);
        inp[64..96].copy_from_slice(transcript_hash);
        let (rc, _) = host.invoke(slot, OP_TLS_HANDSHAKE_DERIVE, 0, 0, &inp, 3072, 0)?;
        Ok(rc)
    }

    pub fn finish_handshake(
        host: &mut Zen5GuardedHost,
        slot: GuardedSlot,
    ) -> Result<i64, ProdStackError> {
        let (rc, _) = host.invoke(slot, OP_TLS_FINISH_HANDSHAKE, 0, 0, &[], 3072, 0)?;
        Ok(rc)
    }

    /// Seal `plaintext` (`<= 1024 B`) via pure `.nssa` TLS 1.3 record layer.
    /// Returns `(rc, seq_used, wire_record_bytes)`.
    pub fn seal_record(
        host: &mut Zen5GuardedHost,
        slot: GuardedSlot,
        plaintext: &[u8],
    ) -> Result<(i64, u64, Vec<u8>), ProdStackError> {
        let arg = i64::try_from(plaintext.len())
            .map_err(|_| ProdStackError::Protocol("plaintext len exceeds i64".to_string()))?;
        let copy_len = plaintext.len().min(TLS_MAX_PLAINTEXT_BYTES);
        let (rc, out) = host.invoke(
            slot,
            OP_TLS_SEAL_RECORD,
            arg,
            0,
            &plaintext[0..copy_len],
            1024,
            2064,
        )?;
        if rc < 0 {
            return Ok((rc, 0, Vec::new()));
        }
        let wire_len = usize::try_from(rc)
            .map_err(|_| ProdStackError::Protocol("wire_len overflow".to_string()))?;
        let wire = out
            .get(0..wire_len)
            .ok_or_else(|| ProdStackError::Protocol("wire record slice out of bounds".to_string()))?
            .to_vec();
        let seq_used = read_u64_le(&out, 2056)?; // io[3080] = 1024 + 2056
        Ok((rc, seq_used, wire))
    }

    /// Open `wire_record` via pure `.nssa` TLS 1.3 record layer.
    /// Returns `(rc, seq_used, full_1024b_plaintext_buffer)` so callers can assert both decrypted
    /// payload bytes on `rc >= 0` AND complete 1024-byte zeroization on `rc < 0`!
    pub fn open_record(
        host: &mut Zen5GuardedHost,
        slot: GuardedSlot,
        wire_record: &[u8],
    ) -> Result<(i64, u64, Vec<u8>), ProdStackError> {
        let arg = i64::try_from(wire_record.len())
            .map_err(|_| ProdStackError::Protocol("wire_record len exceeds i64".to_string()))?;
        let copy_len = wire_record.len().min(TLS_MAX_PLAINTEXT_BYTES + TLS_RECORD_OVERHEAD_BYTES);
        let (rc, out) = host.invoke(
            slot,
            OP_TLS_OPEN_RECORD,
            arg,
            1024,
            &wire_record[0..copy_len],
            0,
            3088,
        )?;
        let pt_buf = out
            .get(0..TLS_MAX_PLAINTEXT_BYTES)
            .ok_or_else(|| ProdStackError::Protocol("plaintext buffer slice OOB".to_string()))?
            .to_vec();
        let seq_used = read_u64_le(&out, 3080)?;
        Ok((rc, seq_used, pt_buf))
    }
}

/// Complete client <-> server PQ-Hybrid TLS 1.3 handshake (`INIT -> HANDSHAKE_DONE -> APP_DATA`)
/// strictly inside `pq_tls13_record_exec` on slots `TlsClient` and `TlsServer`.
pub fn establish_pq_tls13_pair(
    host: &mut Zen5GuardedHost,
    mlkem1024_ss: &[u8; 32],
    x25519_ss: &[u8; 32],
    transcript_hash: &[u8; 32],
) -> Result<(), ProdStackError> {
    let rc_ci = PqTls13Endpoint::init_session(host, GuardedSlot::TlsClient, TLS_ROLE_CLIENT)?;
    let rc_si = PqTls13Endpoint::init_session(host, GuardedSlot::TlsServer, TLS_ROLE_SERVER)?;
    if rc_ci != 0 || rc_si != 0 {
        return Err(ProdStackError::Protocol(format!(
            "TLS init failed: client={rc_ci} server={rc_si}"
        )));
    }
    let rc_cd = PqTls13Endpoint::handshake_derive(
        host,
        GuardedSlot::TlsClient,
        mlkem1024_ss,
        x25519_ss,
        transcript_hash,
    )?;
    let rc_sd = PqTls13Endpoint::handshake_derive(
        host,
        GuardedSlot::TlsServer,
        mlkem1024_ss,
        x25519_ss,
        transcript_hash,
    )?;
    if rc_cd != 1 || rc_sd != 1 {
        return Err(ProdStackError::Protocol(format!(
            "TLS handshake_derive failed: client={rc_cd} server={rc_sd}"
        )));
    }
    let rc_cf = PqTls13Endpoint::finish_handshake(host, GuardedSlot::TlsClient)?;
    let rc_sf = PqTls13Endpoint::finish_handshake(host, GuardedSlot::TlsServer)?;
    if rc_cf != 2 || rc_sf != 2 {
        return Err(ProdStackError::Protocol(format!(
            "TLS finish_handshake failed: client={rc_cf} server={rc_sf}"
        )));
    }
    Ok(())
}

/// Result of one encrypted SQLite v1 RPC round-trip over the pure `.nssa` PQ-TLS 1.3 tunnel.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncryptedSqliteRpcResult {
    pub sql_rc: i64,
    pub summary_bytes: Vec<u8>,
    pub req_wire: Vec<u8>,
    pub resp_wire: Vec<u8>,
}

/// Execute ONE encrypted SQLite v1 RPC round-trip over the live pure `.nssa` PQ-TLS 1.3 tunnel:
/// 1. Client seals raw `(sql_op:i64, sql_arg:i64, io_req[176])` (`192 B`) via `TlsClient::seal_record`.
/// 2. Server opens wire record via `TlsServer::open_record`, dispatches decrypted bytes directly
///    into `GuardedSlot::SqlV1` (`sql_v1_multitable_join_exec`), and receives `(sql_rc, summary[104])`.
/// 3. Server seals raw `(sql_rc:i64, summary[104])` (`112 B`) via `TlsServer::seal_record`.
/// 4. Client opens wire record via `TlsClient::open_record` and returns [`EncryptedSqliteRpcResult`].
pub fn encrypted_sqlite_v1_rpc(
    host: &mut Zen5GuardedHost,
    sql_op: i64,
    sql_arg: i64,
    table_id: u64,
    pk_id: i64,
    col1: i64,
    col2: i64,
    text1: &[u8],
    text2: &[u8],
) -> Result<EncryptedSqliteRpcResult, ProdStackError> {
    let io_req = encode_sql_io_request(table_id, pk_id, col1, col2, text1, text2);
    let mut req_pt = [0u8; 192];
    req_pt[0..8].copy_from_slice(&sql_op.to_le_bytes());
    req_pt[8..16].copy_from_slice(&sql_arg.to_le_bytes());
    req_pt[16..192].copy_from_slice(&io_req);

    // 1. Client seals request.
    let (seal_rc, _c_seq, req_wire) =
        PqTls13Endpoint::seal_record(host, GuardedSlot::TlsClient, &req_pt)?;
    if seal_rc < 0 {
        return Err(ProdStackError::Protocol(format!(
            "client seal_record failed: {seal_rc}"
        )));
    }

    // 2. Server opens request & executes directly inside pure `.nssa` SQLite v1!
    let (open_rc, _s_seq, dec_req) =
        PqTls13Endpoint::open_record(host, GuardedSlot::TlsServer, &req_wire)?;
    if open_rc != 192 {
        return Err(ProdStackError::Protocol(format!(
            "server open_record expected 192 B, got {open_rc}"
        )));
    }
    let srv_op = i64::from_le_bytes([
        dec_req[0], dec_req[1], dec_req[2], dec_req[3], dec_req[4], dec_req[5], dec_req[6],
        dec_req[7],
    ]);
    let srv_arg = i64::from_le_bytes([
        dec_req[8], dec_req[9], dec_req[10], dec_req[11], dec_req[12], dec_req[13], dec_req[14],
        dec_req[15],
    ]);
    let in_slice = if srv_op == OP_SQL_INIT_WORLD {
        &[][..]
    } else {
        dec_req
            .get(16..192)
            .ok_or_else(|| ProdStackError::Protocol("decrypted req slice OOB".to_string()))?
    };
    let (sql_rc, sql_out) =
        host.invoke(GuardedSlot::SqlV1, srv_op, srv_arg, 0, in_slice, 256, 104)?;

    // 3. Server seals response.
    let mut resp_pt = [0u8; 112];
    resp_pt[0..8].copy_from_slice(&sql_rc.to_le_bytes());
    resp_pt[8..112].copy_from_slice(&sql_out);
    let (s_seal_rc, _s2c_seq, resp_wire) =
        PqTls13Endpoint::seal_record(host, GuardedSlot::TlsServer, &resp_pt)?;
    if s_seal_rc < 0 {
        return Err(ProdStackError::Protocol(format!(
            "server seal_record failed: {s_seal_rc}"
        )));
    }

    // 4. Client opens response.
    let (c_open_rc, _c2s_seq, dec_resp) =
        PqTls13Endpoint::open_record(host, GuardedSlot::TlsClient, &resp_wire)?;
    if c_open_rc != 112 {
        return Err(ProdStackError::Protocol(format!(
            "client open_record expected 112 B, got {c_open_rc}"
        )));
    }
    let final_rc = i64::from_le_bytes([
        dec_resp[0],
        dec_resp[1],
        dec_resp[2],
        dec_resp[3],
        dec_resp[4],
        dec_resp[5],
        dec_resp[6],
        dec_resp[7],
    ]);
    let summary = dec_resp
        .get(8..112)
        .ok_or_else(|| ProdStackError::Protocol("decrypted resp slice OOB".to_string()))?
        .to_vec();
    Ok(EncryptedSqliteRpcResult {
        sql_rc: final_rc,
        summary_bytes: summary,
        req_wire,
        resp_wire,
    })
}
