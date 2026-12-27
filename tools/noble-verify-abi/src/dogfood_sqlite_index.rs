//! Live Admitted Native `.npkg` v3 SQLite Delta/RSI Index & Zero-CVE Wire Parsers.
//!
//! Executes Noble's own proved `.nssa` kernels natively in OS-W^X sealed RX memory via
//! [`AdmittedStoreWorldRuntime`]:
//! - `sql_btree_search` (`kernels/sqlite/sql_btree_search.nssa`): sorted `u64` B-tree lookup
//! - `sql_wal_checksum` (`kernels/sqlite/sql_wal_checksum.nssa`): SQLite3 WAL cumulative checksum
//! - `sql_varint_decode` (`kernels/sqlite/sql_varint_decode.nssa`): 9-byte BE SQLite3 varint decode
//! - `noble_http1_req_parse` (`kernels/parse/http1_req_parse.nssa`): RFC 9112 anti-smuggling parser
//! - `noble_dns_wire_parse` (`kernels/parse/dns_wire_parse.nssa`): RFC 1035 anti-loop DNS parser

use std::sync::Arc;

use crate::dogfood_runtime::{AdmittedStoreWorldRuntime, DogfoodRuntimeError};

pub const SQLITE_INDEX_MAX_KEYS: usize = 8_192;
pub const E_SQLITE_INDEX_CAPACITY: &str = "E_SQLITE_INDEX_CAPACITY";
pub const E_SQLITE_WAL_CORRUPT: &str = "E_SQLITE_WAL_CORRUPT";
pub const E_SQLITE_VARINT_MISMATCH: &str = "E_SQLITE_VARINT_MISMATCH";

/// A single content-addressed `NLD1` delta / RSI record indexed by [`DogfoodSqliteDeltaIndex`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeltaIndexRecord {
    pub key: u64,
    pub payload_blake3: [u8; 32],
    pub payload_len: u64,
    pub wal_frame_seq: u64,
}

/// Encode a `u64` in exact SQLite3 1..=9 byte big-endian varint format.
pub fn encode_sqlite_varint(v: u64) -> Vec<u8> {
    if v >= (1u64 << 56) {
        let mut out = [0u8; 9];
        out[8] = (v & 0xFF) as u8;
        let mut rem = v >> 8;
        for i in (0..8).rev() {
            out[i] = ((rem & 0x7F) as u8) | 0x80;
            rem >>= 7;
        }
        return out.to_vec();
    }
    let mut rev = Vec::with_capacity(8);
    rev.push((v & 0x7F) as u8);
    let mut rem = v >> 7;
    while rem > 0 {
        rev.push(((rem & 0x7F) as u8) | 0x80);
        rem >>= 7;
    }
    rev.reverse();
    rev
}

/// Decoded HTTP/1.1 verdict returned by admitted native `noble_http1_req_parse`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Http1ParseVerdict {
    pub decision_code: i64,
    pub content_length_count: u64,
    pub transfer_encoding_count: u64,
    pub body_offset: u64,
}

/// Decoded DNS wire verdict returned by admitted native `noble_dns_wire_parse`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DnsParseVerdict {
    pub decision_code: i64,
    pub qdcount: u64,
    pub total_rrs: u64,
    pub end_offset: u64,
}

/// Content-addressed `NLD1` / RSI delta index backed directly by admitted native `.npkg` v3
/// `sql_btree_search`, `sql_wal_checksum`, and `sql_varint_decode` x86-64 kernels.
pub struct DogfoodSqliteDeltaIndex {
    runtime: Arc<AdmittedStoreWorldRuntime>,
    /// Flat little-endian sorted `u64` key page (`<= 65,536 B`, 8192 keys) searched natively
    /// by `sql_btree_search`.
    key_page: Vec<u8>,
    records: Vec<DeltaIndexRecord>,
    /// Append-only 64-byte WAL frames (`8` u32 pairs per frame) checksummed cumulatively by
    /// `sql_wal_checksum`.
    wal_frames: Vec<u8>,
    wal_s0: u32,
    wal_s1: u32,
}

impl DogfoodSqliteDeltaIndex {
    pub fn new(runtime: Arc<AdmittedStoreWorldRuntime>) -> Result<Self, DogfoodRuntimeError> {
        runtime.require_symbols(
            "DogfoodSqliteDeltaIndex",
            &["sql_btree_search", "sql_wal_checksum", "sql_varint_decode"],
        )?;
        Ok(Self {
            runtime,
            key_page: vec![0u8; 65_536],
            records: Vec::new(),
            wal_frames: Vec::new(),
            wal_s0: 0,
            wal_s1: 0,
        })
    }

    pub fn len(&self) -> usize {
        self.records.len()
    }

    pub fn is_empty(&self) -> bool {
        self.records.is_empty()
    }

    pub const fn wal_checksum(&self) -> (u32, u32) {
        (self.wal_s0, self.wal_s1)
    }

    /// Decode a SQLite3 varint at `offset` in `buf` via admitted native `sql_varint_decode`.
    pub fn decode_varint_native(
        &self,
        buf: &[u8],
        offset: usize,
    ) -> Result<(u64, usize), DogfoodRuntimeError> {
        let mut out = [0u8; 16];
        // SAFETY: `sql_varint_decode` takes `@pre readable_slice 0 2 65536`,
        // `@pre writable_const 1 16`.
        let rc = unsafe {
            self.runtime.call_symbol_ro0(
                "sql_varint_decode",
                buf,
                &mut out,
                buf.len() as i64,
                offset as i64,
            )?
        };
        if rc <= 0 {
            return Err(DogfoodRuntimeError::new(
                E_SQLITE_VARINT_MISMATCH,
                format!("native sql_varint_decode rejected input (rc={rc})"),
            ));
        }
        let val = u64::from_le_bytes(out[0..8].try_into().expect("8B"));
        let consumed = u64::from_le_bytes(out[8..16].try_into().expect("8B")) as usize;
        Ok((val, consumed))
    }

    /// Compute SQLite3 cumulative WAL checksum over `frame_bytes` (must be a multiple of 8 B,
    /// `<= 65,536 B`) starting from `(s0, s1)` using admitted native `sql_wal_checksum`.
    pub fn wal_checksum_native(
        &self,
        frame_bytes: &[u8],
        s0: u32,
        s1: u32,
        big_endian: bool,
    ) -> Result<(u32, u32), DogfoodRuntimeError> {
        if frame_bytes.len() > 65_536 || frame_bytes.len() % 8 != 0 {
            return Err(DogfoodRuntimeError::new(
                E_SQLITE_WAL_CORRUPT,
                format!("invalid WAL frame size {} B", frame_bytes.len()),
            ));
        }
        let mut padded = vec![0u8; 65_536];
        padded[..frame_bytes.len()].copy_from_slice(frame_bytes);
        let mut state = [0u8; 16];
        state[0..4].copy_from_slice(&s0.to_le_bytes());
        state[4..8].copy_from_slice(&s1.to_le_bytes());
        let num_pairs = (frame_bytes.len() / 8) as i64;
        let flags = if big_endian { 1i64 } else { 0i64 };

        // SAFETY: `sql_wal_checksum` takes `@pre readable_const 0 65536`,
        // `@pre writable_const 1 16`.
        let rc = unsafe {
            self.runtime.call_symbol_ro0(
                "sql_wal_checksum",
                &padded,
                &mut state,
                num_pairs,
                flags,
            )?
        };
        if rc == -1 {
            return Err(DogfoodRuntimeError::new(
                E_SQLITE_WAL_CORRUPT,
                "native sql_wal_checksum rejected frame bounds/flags",
            ));
        }
        let out_s0 = u32::from_le_bytes(state[0..4].try_into().expect("4B"));
        let out_s1 = u32::from_le_bytes(state[4..8].try_into().expect("4B"));
        Ok((out_s0, out_s1))
    }

    /// Search for `target_key` in the flat sorted key page via admitted native `sql_btree_search`.
    /// Returns `(lower_bound_index, found)`.
    pub fn btree_search_native(
        &self,
        target_key: u64,
    ) -> Result<(usize, bool), DogfoodRuntimeError> {
        let mut out = [0u8; 16];
        // SAFETY: `sql_btree_search` takes `@pre readable_const 0 65536`,
        // `@pre writable_const 1 16`. `self.key_page` is always 65,536 bytes.
        let rc = unsafe {
            self.runtime.call_symbol_ro0(
                "sql_btree_search",
                &self.key_page,
                &mut out,
                self.records.len() as i64,
                target_key as i64,
            )?
        };
        if rc == -9999 {
            return Err(DogfoodRuntimeError::new(
                E_SQLITE_INDEX_CAPACITY,
                "native sql_btree_search rejected num_keys > 8192",
            ));
        }
        let lo = u64::from_le_bytes(out[0..8].try_into().expect("8B")) as usize;
        let found = u64::from_le_bytes(out[8..16].try_into().expect("8B")) != 0;
        Ok((lo, found))
    }

    /// Insert or update a record:
    /// 1. Round-trips `payload_len` through SQLite3 varint encoding + native `sql_varint_decode`.
    /// 2. Locates insertion/update slot via native `sql_btree_search`.
    /// 3. Appends a 64-byte WAL frame and advances `(wal_s0, wal_s1)` via native `sql_wal_checksum`.
    pub fn insert_record(
        &mut self,
        key: u64,
        payload_blake3: [u8; 32],
        payload_len: u64,
    ) -> Result<DeltaIndexRecord, DogfoodRuntimeError> {
        let varint = encode_sqlite_varint(payload_len);
        let (decoded_len, consumed) = self.decode_varint_native(&varint, 0)?;
        if decoded_len != payload_len || consumed != varint.len() {
            return Err(DogfoodRuntimeError::new(
                E_SQLITE_VARINT_MISMATCH,
                format!(
                    "varint round-trip mismatch: expected ({payload_len}, {}), got ({decoded_len}, {consumed})",
                    varint.len()
                ),
            ));
        }

        let (slot, found) = self.btree_search_native(key)?;
        if !found && self.records.len() >= SQLITE_INDEX_MAX_KEYS {
            return Err(DogfoodRuntimeError::new(
                E_SQLITE_INDEX_CAPACITY,
                "DogfoodSqliteDeltaIndex reached 8192-key B-tree capacity",
            ));
        }

        let wal_frame_seq = (self.wal_frames.len() / 64) as u64;
        let mut frame = [0u8; 64];
        frame[0..8].copy_from_slice(&key.to_le_bytes());
        frame[8..16].copy_from_slice(&payload_len.to_le_bytes());
        frame[16..48].copy_from_slice(&payload_blake3);
        frame[48..56].copy_from_slice(&wal_frame_seq.to_le_bytes());
        frame[56..56 + varint.len().min(8)].copy_from_slice(&varint[..varint.len().min(8)]);

        let (next_s0, next_s1) =
            self.wal_checksum_native(&frame, self.wal_s0, self.wal_s1, false)?;
        self.wal_frames.extend_from_slice(&frame);
        self.wal_s0 = next_s0;
        self.wal_s1 = next_s1;

        let rec = DeltaIndexRecord {
            key,
            payload_blake3,
            payload_len,
            wal_frame_seq,
        };
        if found {
            self.records[slot] = rec;
        } else {
            self.records.insert(slot, rec);
            // Keep flat sorted key_page synchronized with `self.records`.
            for (idx, r) in self.records.iter().enumerate() {
                self.key_page[idx * 8..idx * 8 + 8].copy_from_slice(&r.key.to_le_bytes());
            }
        }
        Ok(rec)
    }

    /// Look up `key` exclusively via admitted native `sql_btree_search`.
    pub fn lookup(&self, key: u64) -> Result<Option<DeltaIndexRecord>, DogfoodRuntimeError> {
        let (idx, found) = self.btree_search_native(key)?;
        if found {
            Ok(self.records.get(idx).copied())
        } else {
            Ok(None)
        }
    }

    /// Replay the entire WAL log from genesis `(0, 0)` through admitted native `sql_wal_checksum`
    /// and verify exact cumulative checksum equality.
    pub fn verify_wal_integrity(&self) -> Result<(u32, u32), DogfoodRuntimeError> {
        let mut s0 = 0u32;
        let mut s1 = 0u32;
        for chunk in self.wal_frames.chunks(65_536) {
            let (ns0, ns1) = self.wal_checksum_native(chunk, s0, s1, false)?;
            s0 = ns0;
            s1 = ns1;
        }
        if (s0, s1) != (self.wal_s0, self.wal_s1) {
            return Err(DogfoodRuntimeError::new(
                E_SQLITE_WAL_CORRUPT,
                format!(
                    "WAL replay checksum (0x{s0:08x}, 0x{s1:08x}) != recorded (0x{:08x}, 0x{:08x})",
                    self.wal_s0, self.wal_s1
                ),
            ));
        }
        Ok((s0, s1))
    }

    /// Corrupt a single WAL byte (for fail-closed negative-control testing).
    pub fn flip_wal_byte_for_tamper_test(&mut self, byte_index: usize) {
        if let Some(b) = self.wal_frames.get_mut(byte_index) {
            *b ^= 0x01;
        }
    }

    /// Parse an untrusted HTTP/1.1 request wire frame using admitted native `noble_http1_req_parse`.
    pub fn parse_http1_request_native(
        &self,
        wire: &[u8],
    ) -> Result<Http1ParseVerdict, DogfoodRuntimeError> {
        let mut ctx = [0u8; 128];
        let mut io = [0u8; 4096];
        let copy_len = wire.len().min(4096);
        io[..copy_len].copy_from_slice(&wire[..copy_len]);
        // SAFETY: `noble_http1_req_parse` takes `@pre writable_const 0 128`,
        // `@pre writable_const 1 4096`.
        let rc = unsafe {
            self.runtime.call_symbol_rw(
                "noble_http1_req_parse",
                &mut ctx,
                &mut io,
                1,
                wire.len() as i64,
            )?
        };
        Ok(Http1ParseVerdict {
            decision_code: rc,
            content_length_count: u64::from_le_bytes(ctx[8..16].try_into().expect("8B")),
            transfer_encoding_count: u64::from_le_bytes(ctx[16..24].try_into().expect("8B")),
            body_offset: u64::from_le_bytes(ctx[24..32].try_into().expect("8B")),
        })
    }

    /// Parse an untrusted DNS UDP wire packet using admitted native `noble_dns_wire_parse`.
    pub fn parse_dns_packet_native(
        &self,
        wire: &[u8],
    ) -> Result<DnsParseVerdict, DogfoodRuntimeError> {
        let mut ctx = [0u8; 128];
        let mut io = [0u8; 512];
        let copy_len = wire.len().min(512);
        io[..copy_len].copy_from_slice(&wire[..copy_len]);
        // SAFETY: `noble_dns_wire_parse` takes `@pre writable_const 0 128`,
        // `@pre writable_const 1 512`.
        let rc = unsafe {
            self.runtime.call_symbol_rw(
                "noble_dns_wire_parse",
                &mut ctx,
                &mut io,
                1,
                wire.len() as i64,
            )?
        };
        Ok(DnsParseVerdict {
            decision_code: rc,
            qdcount: u64::from_le_bytes(ctx[8..16].try_into().expect("8B")),
            total_rrs: u64::from_le_bytes(ctx[16..24].try_into().expect("8B")),
            end_offset: u64::from_le_bytes(ctx[24..32].try_into().expect("8B")),
        })
    }
}
