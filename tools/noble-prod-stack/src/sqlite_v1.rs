#![forbid(unsafe_code)]
//! Thin Dumb Byte-Marshal Client for `kernels/sqlite/sql_v1_multitable_join.nssa` +
//! Official `sqlite3` 3.53.3 Differential Oracle Harness.
//!
//! ZERO SQL execution/index/join/sort/group-by logic in Rust: every method purely serializes
//! raw little-endian bytes into `%io` and reads raw little-endian bytes returned by the live
//! `PROT_NONE`-flanked `.nssa` binary running on AMD Zen 5.

use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use serde::{Deserialize, Serialize};

use crate::{probe_sqlite3_bin, GuardedSlot, ProdStackError, Zen5GuardedHost};

pub const OP_SQL_INIT_WORLD: i64 = 1;
pub const OP_SQL_CREATE_TABLE: i64 = 2;
pub const OP_SQL_INSERT_ROW: i64 = 3;
pub const OP_SQL_SELECT_BY_PK: i64 = 4;
pub const OP_SQL_TEXT_CMP: i64 = 5;
pub const OP_SQL_INDEX_BUILD: i64 = 6;
pub const OP_SQL_INDEX_SEEK: i64 = 7;
pub const OP_SQL_INNER_JOIN_GROUP_ORDER: i64 = 8;
pub const OP_SQL_SELECT_ORDER_BY_TEXT: i64 = 9;

pub const TABLE_USERS: u64 = 0;
pub const TABLE_ORDERS: u64 = 1;

pub const ORDER_BY_SUM_DESC_TIER_ASC: i64 = 0;
pub const ORDER_BY_TIER_ASC: i64 = 1;
pub const ORDER_BY_COUNT_DESC_TIER_ASC: i64 = 2;
pub const SQL_V1_MAX_ROWS_PER_TABLE: usize = 256;

static ORACLE_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SqlV1Row {
    pub pk_id: i64,
    pub col1: i64,
    pub col2: i64,
    pub text: Vec<u8>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SqlV1IndexSeekRow {
    pub order_pk_id: i64,
    pub user_id: i64,
    pub amount: i64,
    pub order_row_idx: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SqlV1JoinGroupRow {
    pub tier: i64,
    pub order_count: i64,
    pub sum_amount: i64,
    pub min_user_id: i64,
}

fn read_i64_le(buf: &[u8], off: usize) -> Result<i64, ProdStackError> {
    let end = off
        .checked_add(8)
        .ok_or_else(|| ProdStackError::Protocol("i64 offset overflow".to_string()))?;
    let slice = buf
        .get(off..end)
        .ok_or_else(|| ProdStackError::Protocol(format!("short i64 slice at {off}")))?;
    let arr: [u8; 8] = slice
        .try_into()
        .map_err(|_| ProdStackError::Protocol("i64 slice len != 8".to_string()))?;
    Ok(i64::from_le_bytes(arr))
}

fn read_u64_le(buf: &[u8], off: usize) -> Result<u64, ProdStackError> {
    Ok(read_i64_le(buf, off)? as u64)
}

/// Build raw 176-byte `%io[0..176)` request slice for `sql_v1_multitable_join_exec`.
pub fn encode_sql_io_request(
    table_id: u64,
    pk_id: i64,
    col1: i64,
    col2: i64,
    text1: &[u8],
    text2: &[u8],
) -> [u8; 176] {
    let mut buf = [0u8; 176];
    buf[0..8].copy_from_slice(&table_id.to_le_bytes());
    buf[8..16].copy_from_slice(&pk_id.to_le_bytes());
    buf[16..24].copy_from_slice(&col1.to_le_bytes());
    buf[24..32].copy_from_slice(&col2.to_le_bytes());
    buf[32..40].copy_from_slice(&(text1.len() as u64).to_le_bytes());
    let copy1 = text1.len().min(64);
    buf[40..40 + copy1].copy_from_slice(&text1[0..copy1]);
    buf[104..112].copy_from_slice(&(text2.len() as u64).to_le_bytes());
    let copy2 = text2.len().min(64);
    buf[112..112 + copy2].copy_from_slice(&text2[0..copy2]);
    buf
}

/// Thin dumb byte-marshal wrappers over `Zen5GuardedHost` slot 0 (`sql_v1_multitable_join_exec`).
pub struct SqliteV1Client;

impl SqliteV1Client {
    pub fn init_world(host: &mut Zen5GuardedHost) -> Result<i64, ProdStackError> {
        let (rc, _) = host.invoke(GuardedSlot::SqlV1, OP_SQL_INIT_WORLD, 0, 0, &[], 256, 0)?;
        Ok(rc)
    }

    pub fn create_table(
        host: &mut Zen5GuardedHost,
        table_id: u64,
        schema_kind: i64,
        name: &[u8],
    ) -> Result<i64, ProdStackError> {
        let req = encode_sql_io_request(table_id, 0, schema_kind, 0, name, &[]);
        let (rc, _) = host.invoke(GuardedSlot::SqlV1, OP_SQL_CREATE_TABLE, 0, 0, &req, 256, 8)?;
        Ok(rc)
    }

    pub fn insert_row(
        host: &mut Zen5GuardedHost,
        table_id: u64,
        pk_id: i64,
        col1: i64,
        col2: i64,
        text: &[u8],
    ) -> Result<i64, ProdStackError> {
        let req = encode_sql_io_request(table_id, pk_id, col1, col2, text, &[]);
        let (rc, _) = host.invoke(GuardedSlot::SqlV1, OP_SQL_INSERT_ROW, 0, 0, &req, 256, 8)?;
        Ok(rc)
    }

    pub fn select_by_pk(
        host: &mut Zen5GuardedHost,
        table_id: u64,
        pk_id: i64,
    ) -> Result<(i64, Option<SqlV1Row>), ProdStackError> {
        let req = encode_sql_io_request(table_id, pk_id, 0, 0, &[], &[]);
        let (rc, out) =
            host.invoke(GuardedSlot::SqlV1, OP_SQL_SELECT_BY_PK, 0, 0, &req, 256, 104)?;
        if rc <= 0 {
            return Ok((rc, None));
        }
        let found = read_i64_le(&out, 0)?;
        if found == 0 {
            return Ok((rc, None));
        }
        let r_pk = read_i64_le(&out, 8)?;
        let r_c1 = read_i64_le(&out, 16)?;
        let r_c2 = read_i64_le(&out, 24)?;
        let r_tlen = usize::try_from(read_u64_le(&out, 32)?)
            .map_err(|_| ProdStackError::Protocol("text_len usize overflow".to_string()))?
            .min(64);
        let text = out
            .get(40..40 + r_tlen)
            .ok_or_else(|| ProdStackError::Protocol("short text output".to_string()))?
            .to_vec();
        Ok((
            rc,
            Some(SqlV1Row {
                pk_id: r_pk,
                col1: r_c1,
                col2: r_c2,
                text,
            }),
        ))
    }

    pub fn text_cmp(
        host: &mut Zen5GuardedHost,
        lhs: &[u8],
        rhs: &[u8],
    ) -> Result<(i64, i64), ProdStackError> {
        let req = encode_sql_io_request(0, 0, 0, 0, lhs, rhs);
        let (rc, out) = host.invoke(GuardedSlot::SqlV1, OP_SQL_TEXT_CMP, 0, 0, &req, 256, 8)?;
        let cmp_val = read_i64_le(&out, 0)?;
        Ok((rc, cmp_val))
    }

    pub fn index_build(host: &mut Zen5GuardedHost, table_id: u64) -> Result<i64, ProdStackError> {
        let req = encode_sql_io_request(table_id, 0, 0, 0, &[], &[]);
        let (rc, _) = host.invoke(GuardedSlot::SqlV1, OP_SQL_INDEX_BUILD, 0, 0, &req, 256, 8)?;
        Ok(rc)
    }

    pub fn index_seek(
        host: &mut Zen5GuardedHost,
        target_user_id: i64,
    ) -> Result<(i64, i64, i64, Vec<SqlV1IndexSeekRow>), ProdStackError> {
        let req = encode_sql_io_request(TABLE_ORDERS, 0, target_user_id, 0, &[], &[]);
        let (rc, out) = host.invoke(
            GuardedSlot::SqlV1,
            OP_SQL_INDEX_SEEK,
            0,
            0,
            &req,
            256,
            256 + 256 * 32,
        )?;
        if rc < 0 {
            return Ok((rc, 0, 0, Vec::new()));
        }
        let match_cnt = usize::try_from(read_u64_le(&out, 0)?)
            .map_err(|_| ProdStackError::Protocol("match_cnt overflow".to_string()))?;
        if match_cnt > SQL_V1_MAX_ROWS_PER_TABLE {
            return Err(ProdStackError::Protocol(format!(
                "match_cnt {match_cnt} exceeds bounded cap {SQL_V1_MAX_ROWS_PER_TABLE}"
            )));
        }
        let sum_amt = read_i64_le(&out, 8)?;
        let bsearch_steps = read_i64_le(&out, 16)?;
        let mut rows = Vec::with_capacity(match_cnt);
        for i in 0..match_cnt {
            let base = 256 + i * 32;
            rows.push(SqlV1IndexSeekRow {
                order_pk_id: read_i64_le(&out, base)?,
                user_id: read_i64_le(&out, base + 8)?,
                amount: read_i64_le(&out, base + 16)?,
                order_row_idx: read_u64_le(&out, base + 24)?,
            });
        }
        Ok((rc, sum_amt, bsearch_steps, rows))
    }

    pub fn inner_join_group_order(
        host: &mut Zen5GuardedHost,
        order_mode: i64,
    ) -> Result<(i64, i64, Vec<SqlV1JoinGroupRow>), ProdStackError> {
        let (rc, out) = host.invoke(
            GuardedSlot::SqlV1,
            OP_SQL_INNER_JOIN_GROUP_ORDER,
            order_mode,
            0,
            &[],
            256,
            256 + 256 * 32,
        )?;
        if rc < 0 {
            return Ok((rc, 0, Vec::new()));
        }
        let group_cnt = usize::try_from(read_u64_le(&out, 0)?)
            .map_err(|_| ProdStackError::Protocol("group_cnt overflow".to_string()))?;
        if group_cnt > SQL_V1_MAX_ROWS_PER_TABLE {
            return Err(ProdStackError::Protocol(format!(
                "group_cnt {group_cnt} exceeds bounded cap {SQL_V1_MAX_ROWS_PER_TABLE}"
            )));
        }
        let total_joined = read_i64_le(&out, 16)?;
        let mut groups = Vec::with_capacity(group_cnt);
        for i in 0..group_cnt {
            let base = 256 + i * 32;
            groups.push(SqlV1JoinGroupRow {
                tier: read_i64_le(&out, base)?,
                order_count: read_i64_le(&out, base + 8)?,
                sum_amount: read_i64_le(&out, base + 16)?,
                min_user_id: read_i64_le(&out, base + 24)?,
            });
        }
        Ok((rc, total_joined, groups))
    }

    pub fn select_order_by_text(
        host: &mut Zen5GuardedHost,
        table_id: u64,
    ) -> Result<(i64, Vec<SqlV1Row>), ProdStackError> {
        let req = encode_sql_io_request(table_id, 0, 0, 0, &[], &[]);
        let (rc, out) = host.invoke(
            GuardedSlot::SqlV1,
            OP_SQL_SELECT_ORDER_BY_TEXT,
            0,
            0,
            &req,
            256,
            256 + 256 * 96,
        )?;
        if rc < 0 {
            return Ok((rc, Vec::new()));
        }
        let cnt = usize::try_from(read_u64_le(&out, 0)?)
            .map_err(|_| ProdStackError::Protocol("sorted row count overflow".to_string()))?;
        if cnt > SQL_V1_MAX_ROWS_PER_TABLE {
            return Err(ProdStackError::Protocol(format!(
                "sorted row count {cnt} exceeds bounded cap {SQL_V1_MAX_ROWS_PER_TABLE}"
            )));
        }
        let mut rows = Vec::with_capacity(cnt);
        for i in 0..cnt {
            let base = 256 + i * 96;
            let pk_id = read_i64_le(&out, base)?;
            let col1 = read_i64_le(&out, base + 8)?;
            let col2 = read_i64_le(&out, base + 16)?;
            let tlen = usize::try_from(read_u64_le(&out, base + 24)?)
                .map_err(|_| ProdStackError::Protocol("row text_len overflow".to_string()))?
                .min(64);
            let text = out
                .get(base + 32..base + 32 + tlen)
                .ok_or_else(|| ProdStackError::Protocol("short sorted row text".to_string()))?
                .to_vec();
            rows.push(SqlV1Row {
                pk_id,
                col1,
                col2,
                text,
            });
        }
        Ok((rc, rows))
    }
}

/// Official `sqlite3` 3.53.3 differential oracle running real SQL queries in a temporary database.
pub struct Sqlite3Oracle {
    sqlite3_bin: PathBuf,
    db_path: PathBuf,
}

impl Sqlite3Oracle {
    pub fn new() -> Result<Self, ProdStackError> {
        let sqlite3_bin = probe_sqlite3_bin()?;
        let seq = ORACLE_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let db_path = std::env::temp_dir().join(format!("noble_prod_oracle_{pid}_{seq}.db"));
        if db_path.exists() {
            let _ = fs::remove_file(&db_path);
        }
        Ok(Self {
            sqlite3_bin,
            db_path,
        })
    }

    pub fn exec_sql(&self, sql: &str) -> Result<String, ProdStackError> {
        let mut child = Command::new(&self.sqlite3_bin)
            .arg("-batch")
            .arg("-noheader")
            .arg("-separator")
            .arg("|")
            .arg(&self.db_path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| ProdStackError::Oracle(format!("spawn sqlite3: {e}")))?;
        if let Some(mut stdin) = child.stdin.take() {
            stdin
                .write_all(sql.as_bytes())
                .map_err(|e| ProdStackError::Oracle(format!("write sqlite3 stdin: {e}")))?;
        }
        let out = child
            .wait_with_output()
            .map_err(|e| ProdStackError::Oracle(format!("wait sqlite3: {e}")))?;
        if !out.status.success() {
            return Err(ProdStackError::Oracle(format!(
                "sqlite3 exited non-zero:\nstderr: {}",
                String::from_utf8_lossy(&out.stderr)
            )));
        }
        String::from_utf8(out.stdout)
            .map_err(|e| ProdStackError::Oracle(format!("sqlite3 stdout utf8: {e}")))
    }

    pub fn version(&self) -> Result<String, ProdStackError> {
        let out = Command::new(&self.sqlite3_bin)
            .arg("--version")
            .output()
            .map_err(|e| ProdStackError::Oracle(format!("sqlite3 --version: {e}")))?;
        Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
    }
}

impl Drop for Sqlite3Oracle {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.db_path);
    }
}
