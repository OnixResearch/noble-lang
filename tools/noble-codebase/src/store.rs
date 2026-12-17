use std::collections::BTreeMap;
use std::path::Path;

use redb::{Database, ReadableTable, TableDefinition};
use rusqlite::{params, Connection, OptionalExtension};
use serde::{Deserialize, Serialize};

use crate::identity::{blake3_hex, DeclRecord};

const REDB_DEFS: TableDefinition<&str, &str> = TableDefinition::new("definitions");
const REDB_NAMES: TableDefinition<&str, &str> = TableDefinition::new("name_index");
const REDB_EVIDENCE: TableDefinition<&str, &str> = TableDefinition::new("evidence");
const REDB_CHUNKS: TableDefinition<&str, &[u8]> = TableDefinition::new("chunks");
const REDB_LOG: TableDefinition<u64, &str> = TableDefinition::new("aspen_log");
const REDB_META: TableDefinition<&str, &str> = TableDefinition::new("meta_kv");

/// Content-addressed verified proof/optimization evidence record (`UCB-CACHE-01`).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct EvidenceRecord {
    pub evidence_key: String,
    pub closure_hash: String,
    pub checker_pin: String,
    pub outcome: String,
    pub independent_recheck: bool,
    pub producer: String,
    pub proof_lean: String,
    pub proof_blake3: String,
}

/// Canonical evidence cache key binding a proof record to its contract closure
/// hash and checker pin (`noble-evidence/v1` domain-separated BLAKE3).
pub fn compute_evidence_key(closure_hash: &str, checker_pin: &str) -> String {
    blake3_hex(
        "noble-evidence/v1",
        format!("{closure_hash}::{checker_pin}").as_bytes(),
    )
}

/// Validate all self-contained bindings of an [`EvidenceRecord`]. This does not
/// prove the theorem; it prevents key/closure/pin/proof-digest laundering and
/// rejects non-proved or non-rechecked records.
pub fn validate_evidence_record(
    ev: &EvidenceRecord,
    expected_map_key: Option<&str>,
) -> Result<(), String> {
    if !ev.independent_recheck || ev.outcome != "proved" {
        return Err("refusing unverified evidence record".to_string());
    }
    let expected_key = compute_evidence_key(&ev.closure_hash, &ev.checker_pin);
    if ev.evidence_key != expected_key {
        return Err(format!(
            "evidence record key `{}` does not match closure/checker binding `{expected_key}`",
            ev.evidence_key
        ));
    }
    if let Some(map_key) = expected_map_key {
        if map_key != ev.evidence_key {
            return Err(format!(
                "evidence map key `{map_key}` does not match record evidence_key `{}`",
                ev.evidence_key
            ));
        }
    }
    let actual_proof = blake3_hex("noble-proof/v1", ev.proof_lean.as_bytes());
    if actual_proof != ev.proof_blake3 {
        return Err(format!(
            "tampered proof_blake3 in evidence `{}`",
            ev.evidence_key
        ));
    }
    Ok(())
}

/// Aspen/Molten-compatible BLAKE3-verified snapshot envelope (`aspen-codebase-snapshot/v1`).
/// Enables lossless cross-backend migration (`redb <-> AspenSnapshot <-> sqlite`) and
/// content-addressed replication across Aspen peers.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct AspenSnapshot {
    pub schema: String,
    pub definitions: BTreeMap<String, DeclRecord>,
    pub name_index: BTreeMap<String, String>,
    pub evidence: BTreeMap<String, EvidenceRecord>,
    /// BLAKE3 hex hash -> UTF-8 or base16 chunk payload.
    pub chunks_hex: BTreeMap<String, String>,
    pub log_entries: Vec<String>,
    #[serde(default)]
    pub meta_kv: BTreeMap<String, String>,
    pub root_blake3: String,
}

impl AspenSnapshot {
    pub fn compute_root(&self) -> String {
        let mut h = blake3::Hasher::new();
        h.update(b"aspen-codebase-snapshot/v1\0");
        for (k, v) in &self.definitions {
            h.update(k.as_bytes());
            h.update(b"=");
            h.update(serde_json::to_string(v).unwrap_or_default().as_bytes());
            h.update(b"\n");
        }
        for (k, v) in &self.name_index {
            h.update(k.as_bytes());
            h.update(b"->");
            h.update(v.as_bytes());
            h.update(b"\n");
        }
        for (k, v) in &self.evidence {
            h.update(k.as_bytes());
            h.update(b"=");
            h.update(serde_json::to_string(v).unwrap_or_default().as_bytes());
            h.update(b"\n");
        }
        for (k, v) in &self.chunks_hex {
            h.update(k.as_bytes());
            h.update(b":");
            h.update(v.as_bytes());
            h.update(b"\n");
        }
        for entry in &self.log_entries {
            h.update(entry.as_bytes());
            h.update(b"\n");
        }
        for (k, v) in &self.meta_kv {
            h.update(b"meta:");
            h.update(k.as_bytes());
            h.update(b"=");
            h.update(v.as_bytes());
            h.update(b"\n");
        }
        h.finalize().to_hex().to_string()
    }

    pub fn verify(&self) -> Result<(), String> {
        if self.schema != "aspen-codebase-snapshot/v1" {
            return Err(format!("unsupported snapshot schema `{}`", self.schema));
        }
        for (expected_hash, hex_bytes) in &self.chunks_hex {
            let bytes = decode_hex(hex_bytes)?;
            let actual = blake3_hex("aspen-chunk/v1", &bytes);
            if &actual != expected_hash {
                return Err(format!(
                    "chunk hash mismatch: expected {expected_hash}, got {actual}"
                ));
            }
        }
        for (k, ev) in &self.evidence {
            validate_evidence_record(ev, Some(k))
                .map_err(|e| format!("invalid evidence entry `{k}`: {e}"))?;
            if !self.definitions.contains_key(&ev.closure_hash) {
                return Err(format!(
                    "evidence entry `{k}` references closure_hash `{}` absent from snapshot definitions",
                    ev.closure_hash
                ));
            }
        }
        let actual_root = self.compute_root();
        if actual_root != self.root_blake3 {
            return Err(format!(
                "snapshot root_blake3 mismatch: expected {}, got {actual_root}",
                self.root_blake3
            ));
        }
        Ok(())
    }
}

pub fn encode_hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

pub fn decode_hex(s: &str) -> Result<Vec<u8>, String> {
    if !s.len().is_multiple_of(2) {
        return Err("odd-length hex string".to_string());
    }
    let mut out = Vec::with_capacity(s.len() / 2);
    let bytes = s.as_bytes();
    for i in (0..bytes.len()).step_by(2) {
        let pair = std::str::from_utf8(&bytes[i..i + 2]).map_err(|e| e.to_string())?;
        let val = u8::from_str_radix(pair, 16).map_err(|e| format!("invalid hex `{pair}`: {e}"))?;
        out.push(val);
    }
    Ok(out)
}

/// Pluggable transactional codebase & evidence store (`UCB-STORE-01`).
pub trait CodebaseStore {
    fn backend_name(&self) -> &'static str;
    fn put_decl(&mut self, decl: &DeclRecord) -> Result<(), String>;
    fn get_decl_by_hash(&self, closure_hash: &str) -> Result<Option<DeclRecord>, String>;
    fn get_hash_by_name(&self, fq_name: &str) -> Result<Option<String>, String>;
    fn list_decls(&self) -> Result<Vec<DeclRecord>, String>;
    fn list_name_index(&self) -> Result<BTreeMap<String, String>, String>;
    fn put_evidence(&mut self, ev: &EvidenceRecord) -> Result<(), String>;
    fn get_evidence(&self, evidence_key: &str) -> Result<Option<EvidenceRecord>, String>;
    fn list_evidence(&self) -> Result<BTreeMap<String, EvidenceRecord>, String>;
    fn put_chunk(&mut self, bytes: &[u8]) -> Result<String, String>;
    #[allow(dead_code)]
    fn get_chunk(&self, hash: &str) -> Result<Option<Vec<u8>>, String>;
    fn list_chunks(&self) -> Result<BTreeMap<String, Vec<u8>>, String>;
    fn append_log(&mut self, entry: &str) -> Result<u64, String>;
    fn list_log(&self) -> Result<Vec<String>, String>;
    fn put_meta(&mut self, key: &str, value: &str) -> Result<(), String>;
    fn get_meta(&self, key: &str) -> Result<Option<String>, String>;
    fn list_meta(&self) -> Result<BTreeMap<String, String>, String>;

    fn export_snapshot(&self) -> Result<AspenSnapshot, String> {
        let mut definitions = BTreeMap::new();
        for d in self.list_decls()? {
            definitions.insert(d.closure_hash.clone(), d);
        }
        let name_index = self.list_name_index()?;
        let evidence = self.list_evidence()?;
        let mut chunks_hex = BTreeMap::new();
        for (h, bytes) in self.list_chunks()? {
            chunks_hex.insert(h, encode_hex(&bytes));
        }
        let log_entries = self.list_log()?;
        let meta_kv = self.list_meta()?;
        let mut snap = AspenSnapshot {
            schema: "aspen-codebase-snapshot/v1".to_string(),
            definitions,
            name_index,
            evidence,
            chunks_hex,
            log_entries,
            meta_kv,
            root_blake3: String::new(),
        };
        snap.root_blake3 = snap.compute_root();
        Ok(snap)
    }

    fn import_snapshot(&mut self, snap: &AspenSnapshot) -> Result<(), String> {
        snap.verify()?;
        if !snap.evidence.is_empty() {
            return Err(format!(
                "refusing to import {} unauthenticated snapshot evidence record(s); re-run verify-cached locally to populate proof evidence",
                snap.evidence.len()
            ));
        }
        for (expected_hash, hex_bytes) in &snap.chunks_hex {
            let bytes = decode_hex(hex_bytes)?;
            let actual = self.put_chunk(&bytes)?;
            if &actual != expected_hash {
                return Err("imported chunk hash mismatch".to_string());
            }
        }
        for decl in snap.definitions.values() {
            self.put_decl(decl)?;
        }
        for (k, v) in &snap.meta_kv {
            self.put_meta(k, v)?;
        }
        self.append_log(&format!("import_snapshot:{}", snap.root_blake3))?;
        Ok(())
    }

    /// Exports all indexed declarations back to plain `.noble` / `.noble-contract` files
    /// so Git review and Nix hermetic builds remain cleanly supported.
    fn export_files(&self, out_dir: &Path) -> Result<Vec<String>, String> {
        std::fs::create_dir_all(out_dir)
            .map_err(|e| format!("cannot create export dir {}: {e}", out_dir.display()))?;
        let mut by_file: BTreeMap<String, Vec<DeclRecord>> = BTreeMap::new();
        let name_index = self.list_name_index()?;
        for hash in name_index.values() {
            if let Some(d) = self.get_decl_by_hash(hash)? {
                let fname = Path::new(&d.source_path)
                    .file_name()
                    .and_then(|n| n.to_str())
                    .unwrap_or("exported.noble")
                    .to_string();
                by_file.entry(fname).or_default().push(d);
            }
        }
        let mut written = Vec::new();
        for (fname, decls) in by_file {
            let dest = out_dir.join(&fname);
            let content = if fname.ends_with(".noble-contract") {
                decls[0].raw_source.clone()
            } else {
                let first = &decls[0];
                let mut s = format!("module {}@{} [\n", first.module, first.version);
                for d in &decls {
                    s.push_str("  ");
                    s.push_str(&d.raw_source);
                    s.push('\n');
                }
                s.push_str("]\n");
                s
            };
            std::fs::write(&dest, content)
                .map_err(|e| format!("failed writing {}: {e}", dest.display()))?;
            written.push(dest.to_string_lossy().into_owned());
        }
        Ok(written)
    }
}

/// Pure-Rust ACID `redb` store (aligned with Aspen/Molten's local storage layer).
pub struct RedbStore {
    db: Database,
}

impl RedbStore {
    pub fn open(path: &Path) -> Result<Self, String> {
        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                std::fs::create_dir_all(parent)
                    .map_err(|e| format!("failed creating parent dir: {e}"))?;
            }
        }
        let db = Database::create(path).map_err(|e| format!("redb open failed: {e}"))?;
        let w = db
            .begin_write()
            .map_err(|e| format!("redb init tx failed: {e}"))?;
        {
            let _ = w.open_table(REDB_DEFS);
            let _ = w.open_table(REDB_NAMES);
            let _ = w.open_table(REDB_EVIDENCE);
            let _ = w.open_table(REDB_CHUNKS);
            let _ = w.open_table(REDB_LOG);
            let _ = w.open_table(REDB_META);
        }
        w.commit().map_err(|e| format!("redb commit failed: {e}"))?;
        Ok(Self { db })
    }
}

impl CodebaseStore for RedbStore {
    fn backend_name(&self) -> &'static str {
        "redb"
    }

    fn put_decl(&mut self, decl: &DeclRecord) -> Result<(), String> {
        let json = serde_json::to_string(decl).map_err(|e| e.to_string())?;
        let w = self.db.begin_write().map_err(|e| e.to_string())?;
        {
            let mut defs = w.open_table(REDB_DEFS).map_err(|e| e.to_string())?;
            defs.insert(decl.closure_hash.as_str(), json.as_str())
                .map_err(|e| e.to_string())?;
            let mut names = w.open_table(REDB_NAMES).map_err(|e| e.to_string())?;
            let fq = decl.fq_name();
            names
                .insert(fq.as_str(), decl.closure_hash.as_str())
                .map_err(|e| e.to_string())?;
            let mut chunks = w.open_table(REDB_CHUNKS).map_err(|e| e.to_string())?;
            let chunk_h = blake3_hex("aspen-chunk/v1", decl.raw_source.as_bytes());
            chunks
                .insert(chunk_h.as_str(), decl.raw_source.as_bytes())
                .map_err(|e| e.to_string())?;
        }
        w.commit().map_err(|e| e.to_string())?;
        Ok(())
    }

    fn get_decl_by_hash(&self, closure_hash: &str) -> Result<Option<DeclRecord>, String> {
        let r = self.db.begin_read().map_err(|e| e.to_string())?;
        let tbl = r.open_table(REDB_DEFS).map_err(|e| e.to_string())?;
        match tbl.get(closure_hash).map_err(|e| e.to_string())? {
            Some(v) => Ok(Some(
                serde_json::from_str(v.value()).map_err(|e| e.to_string())?,
            )),
            None => Ok(None),
        }
    }

    fn get_hash_by_name(&self, fq_name: &str) -> Result<Option<String>, String> {
        let r = self.db.begin_read().map_err(|e| e.to_string())?;
        let tbl = r.open_table(REDB_NAMES).map_err(|e| e.to_string())?;
        Ok(tbl
            .get(fq_name)
            .map_err(|e| e.to_string())?
            .map(|v| v.value().to_string()))
    }

    fn list_decls(&self) -> Result<Vec<DeclRecord>, String> {
        let r = self.db.begin_read().map_err(|e| e.to_string())?;
        let tbl = r.open_table(REDB_DEFS).map_err(|e| e.to_string())?;
        let mut out = Vec::new();
        for item in tbl.iter().map_err(|e| e.to_string())? {
            let (_, v) = item.map_err(|e| e.to_string())?;
            out.push(serde_json::from_str(v.value()).map_err(|e| e.to_string())?);
        }
        Ok(out)
    }

    fn list_name_index(&self) -> Result<BTreeMap<String, String>, String> {
        let r = self.db.begin_read().map_err(|e| e.to_string())?;
        let tbl = r.open_table(REDB_NAMES).map_err(|e| e.to_string())?;
        let mut out = BTreeMap::new();
        for item in tbl.iter().map_err(|e| e.to_string())? {
            let (k, v) = item.map_err(|e| e.to_string())?;
            out.insert(k.value().to_string(), v.value().to_string());
        }
        Ok(out)
    }

    fn put_evidence(&mut self, ev: &EvidenceRecord) -> Result<(), String> {
        validate_evidence_record(ev, None)?;
        let json = serde_json::to_string(ev).map_err(|e| e.to_string())?;
        let w = self.db.begin_write().map_err(|e| e.to_string())?;
        {
            let mut tbl = w.open_table(REDB_EVIDENCE).map_err(|e| e.to_string())?;
            tbl.insert(ev.evidence_key.as_str(), json.as_str())
                .map_err(|e| e.to_string())?;
        }
        w.commit().map_err(|e| e.to_string())?;
        Ok(())
    }

    fn get_evidence(&self, evidence_key: &str) -> Result<Option<EvidenceRecord>, String> {
        let r = self.db.begin_read().map_err(|e| e.to_string())?;
        let tbl = r.open_table(REDB_EVIDENCE).map_err(|e| e.to_string())?;
        match tbl.get(evidence_key).map_err(|e| e.to_string())? {
            Some(v) => {
                let ev: EvidenceRecord =
                    serde_json::from_str(v.value()).map_err(|e| e.to_string())?;
                validate_evidence_record(&ev, Some(evidence_key))
                    .map_err(|e| format!("corrupted cached evidence refused: {e}"))?;
                Ok(Some(ev))
            }
            None => Ok(None),
        }
    }

    fn list_evidence(&self) -> Result<BTreeMap<String, EvidenceRecord>, String> {
        let r = self.db.begin_read().map_err(|e| e.to_string())?;
        let tbl = r.open_table(REDB_EVIDENCE).map_err(|e| e.to_string())?;
        let mut out = BTreeMap::new();
        for item in tbl.iter().map_err(|e| e.to_string())? {
            let (k, v) = item.map_err(|e| e.to_string())?;
            out.insert(
                k.value().to_string(),
                serde_json::from_str(v.value()).map_err(|e| e.to_string())?,
            );
        }
        Ok(out)
    }

    fn put_chunk(&mut self, bytes: &[u8]) -> Result<String, String> {
        let h = blake3_hex("aspen-chunk/v1", bytes);
        let w = self.db.begin_write().map_err(|e| e.to_string())?;
        {
            let mut tbl = w.open_table(REDB_CHUNKS).map_err(|e| e.to_string())?;
            tbl.insert(h.as_str(), bytes).map_err(|e| e.to_string())?;
        }
        w.commit().map_err(|e| e.to_string())?;
        Ok(h)
    }

    fn get_chunk(&self, hash: &str) -> Result<Option<Vec<u8>>, String> {
        let r = self.db.begin_read().map_err(|e| e.to_string())?;
        let tbl = r.open_table(REDB_CHUNKS).map_err(|e| e.to_string())?;
        match tbl.get(hash).map_err(|e| e.to_string())? {
            Some(v) => {
                let bytes = v.value().to_vec();
                let actual = blake3_hex("aspen-chunk/v1", &bytes);
                if actual != hash {
                    return Err("corrupted redb chunk".to_string());
                }
                Ok(Some(bytes))
            }
            None => Ok(None),
        }
    }

    fn list_chunks(&self) -> Result<BTreeMap<String, Vec<u8>>, String> {
        let r = self.db.begin_read().map_err(|e| e.to_string())?;
        let tbl = r.open_table(REDB_CHUNKS).map_err(|e| e.to_string())?;
        let mut out = BTreeMap::new();
        for item in tbl.iter().map_err(|e| e.to_string())? {
            let (k, v) = item.map_err(|e| e.to_string())?;
            out.insert(k.value().to_string(), v.value().to_vec());
        }
        Ok(out)
    }

    fn append_log(&mut self, entry: &str) -> Result<u64, String> {
        let w = self.db.begin_write().map_err(|e| e.to_string())?;
        let next_seq = {
            let mut tbl = w.open_table(REDB_LOG).map_err(|e| e.to_string())?;
            let seq = tbl
                .last()
                .map_err(|e| e.to_string())?
                .map(|(k, _)| k.value() + 1)
                .unwrap_or(0);
            tbl.insert(seq, entry).map_err(|e| e.to_string())?;
            seq
        };
        w.commit().map_err(|e| e.to_string())?;
        Ok(next_seq)
    }

    fn list_log(&self) -> Result<Vec<String>, String> {
        let r = self.db.begin_read().map_err(|e| e.to_string())?;
        let tbl = r.open_table(REDB_LOG).map_err(|e| e.to_string())?;
        let mut out = Vec::new();
        for item in tbl.iter().map_err(|e| e.to_string())? {
            let (_, v) = item.map_err(|e| e.to_string())?;
            out.push(v.value().to_string());
        }
        Ok(out)
    }

    fn put_meta(&mut self, key: &str, value: &str) -> Result<(), String> {
        let w = self.db.begin_write().map_err(|e| e.to_string())?;
        {
            let mut tbl = w.open_table(REDB_META).map_err(|e| e.to_string())?;
            tbl.insert(key, value).map_err(|e| e.to_string())?;
        }
        w.commit().map_err(|e| e.to_string())?;
        Ok(())
    }

    fn get_meta(&self, key: &str) -> Result<Option<String>, String> {
        let r = self.db.begin_read().map_err(|e| e.to_string())?;
        let tbl = r.open_table(REDB_META).map_err(|e| e.to_string())?;
        Ok(tbl
            .get(key)
            .map_err(|e| e.to_string())?
            .map(|v| v.value().to_string()))
    }

    fn list_meta(&self) -> Result<BTreeMap<String, String>, String> {
        let r = self.db.begin_read().map_err(|e| e.to_string())?;
        let tbl = r.open_table(REDB_META).map_err(|e| e.to_string())?;
        let mut out = BTreeMap::new();
        for item in tbl.iter().map_err(|e| e.to_string())? {
            let (k, v) = item.map_err(|e| e.to_string())?;
            out.insert(k.value().to_string(), v.value().to_string());
        }
        Ok(out)
    }
}

/// Embedded SQLite WAL codebase & evidence store (queryable relational backend).
pub struct SqliteStore {
    conn: Connection,
}

impl SqliteStore {
    pub fn open(path: &Path) -> Result<Self, String> {
        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                std::fs::create_dir_all(parent)
                    .map_err(|e| format!("failed creating parent dir: {e}"))?;
            }
        }
        let conn = Connection::open(path).map_err(|e| format!("sqlite open failed: {e}"))?;
        conn.execute_batch(
            "PRAGMA journal_mode=WAL;
             PRAGMA synchronous=NORMAL;
             CREATE TABLE IF NOT EXISTS definitions (
               closure_hash TEXT PRIMARY KEY,
               fq_name TEXT NOT NULL,
               kind TEXT NOT NULL,
               structural_hash TEXT NOT NULL,
               nominal_hash TEXT NOT NULL,
               normalized_sig TEXT NOT NULL,
               json TEXT NOT NULL
             );
             CREATE INDEX IF NOT EXISTS idx_defs_sig ON definitions(normalized_sig);
             CREATE TABLE IF NOT EXISTS name_index (
               fq_name TEXT PRIMARY KEY,
               closure_hash TEXT NOT NULL
             );
             CREATE TABLE IF NOT EXISTS evidence (
               evidence_key TEXT PRIMARY KEY,
               closure_hash TEXT NOT NULL,
               checker_pin TEXT NOT NULL,
               json TEXT NOT NULL
             );
             CREATE TABLE IF NOT EXISTS chunks (
               chunk_hash TEXT PRIMARY KEY,
               data BLOB NOT NULL
             );
             CREATE TABLE IF NOT EXISTS aspen_log (
               seq INTEGER PRIMARY KEY AUTOINCREMENT,
               entry TEXT NOT NULL
             );
             CREATE TABLE IF NOT EXISTS meta_kv (
               k TEXT PRIMARY KEY,
               v TEXT NOT NULL
             );",
        )
        .map_err(|e| format!("sqlite schema init failed: {e}"))?;
        Ok(Self { conn })
    }
}

impl CodebaseStore for SqliteStore {
    fn backend_name(&self) -> &'static str {
        "sqlite"
    }

    fn put_decl(&mut self, decl: &DeclRecord) -> Result<(), String> {
        let json = serde_json::to_string(decl).map_err(|e| e.to_string())?;
        let fq = decl.fq_name();
        let kind_s = serde_json::to_string(&decl.kind).map_err(|e| e.to_string())?;
        let tx = self.conn.transaction().map_err(|e| e.to_string())?;
        tx.execute(
            "INSERT OR REPLACE INTO definitions
               (closure_hash, fq_name, kind, structural_hash, nominal_hash, normalized_sig, json)
             VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7)",
            params![
                decl.closure_hash,
                fq,
                kind_s,
                decl.structural_hash,
                decl.nominal_hash,
                decl.normalized_sig,
                json
            ],
        )
        .map_err(|e| e.to_string())?;
        tx.execute(
            "INSERT OR REPLACE INTO name_index (fq_name, closure_hash) VALUES (?1, ?2)",
            params![fq, decl.closure_hash],
        )
        .map_err(|e| e.to_string())?;
        let chunk_h = blake3_hex("aspen-chunk/v1", decl.raw_source.as_bytes());
        tx.execute(
            "INSERT OR REPLACE INTO chunks (chunk_hash, data) VALUES (?1, ?2)",
            params![chunk_h, decl.raw_source.as_bytes()],
        )
        .map_err(|e| e.to_string())?;
        tx.commit().map_err(|e| e.to_string())?;
        Ok(())
    }

    fn get_decl_by_hash(&self, closure_hash: &str) -> Result<Option<DeclRecord>, String> {
        let raw: Option<String> = self
            .conn
            .query_row(
                "SELECT json FROM definitions WHERE closure_hash = ?1",
                params![closure_hash],
                |row| row.get(0),
            )
            .optional()
            .map_err(|e| e.to_string())?;
        match raw {
            Some(s) => Ok(Some(serde_json::from_str(&s).map_err(|e| e.to_string())?)),
            None => Ok(None),
        }
    }

    fn get_hash_by_name(&self, fq_name: &str) -> Result<Option<String>, String> {
        self.conn
            .query_row(
                "SELECT closure_hash FROM name_index WHERE fq_name = ?1",
                params![fq_name],
                |row| row.get(0),
            )
            .optional()
            .map_err(|e| e.to_string())
    }

    fn list_decls(&self) -> Result<Vec<DeclRecord>, String> {
        let mut stmt = self
            .conn
            .prepare("SELECT json FROM definitions ORDER BY closure_hash")
            .map_err(|e| e.to_string())?;
        let rows = stmt
            .query_map([], |row| row.get::<_, String>(0))
            .map_err(|e| e.to_string())?;
        let mut out = Vec::new();
        for r in rows {
            let s = r.map_err(|e| e.to_string())?;
            out.push(serde_json::from_str(&s).map_err(|e| e.to_string())?);
        }
        Ok(out)
    }

    fn list_name_index(&self) -> Result<BTreeMap<String, String>, String> {
        let mut stmt = self
            .conn
            .prepare("SELECT fq_name, closure_hash FROM name_index ORDER BY fq_name")
            .map_err(|e| e.to_string())?;
        let rows = stmt
            .query_map([], |row| {
                Ok((row.get::<_, String>(0)?, row.get::<_, String>(1)?))
            })
            .map_err(|e| e.to_string())?;
        let mut out = BTreeMap::new();
        for r in rows {
            let (k, v) = r.map_err(|e| e.to_string())?;
            out.insert(k, v);
        }
        Ok(out)
    }

    fn put_evidence(&mut self, ev: &EvidenceRecord) -> Result<(), String> {
        validate_evidence_record(ev, None)?;
        let json = serde_json::to_string(ev).map_err(|e| e.to_string())?;
        self.conn
            .execute(
                "INSERT OR REPLACE INTO evidence (evidence_key, closure_hash, checker_pin, json)
                 VALUES (?1, ?2, ?3, ?4)",
                params![ev.evidence_key, ev.closure_hash, ev.checker_pin, json],
            )
            .map_err(|e| e.to_string())?;
        Ok(())
    }

    fn get_evidence(&self, evidence_key: &str) -> Result<Option<EvidenceRecord>, String> {
        let raw: Option<String> = self
            .conn
            .query_row(
                "SELECT json FROM evidence WHERE evidence_key = ?1",
                params![evidence_key],
                |row| row.get(0),
            )
            .optional()
            .map_err(|e| e.to_string())?;
        match raw {
            Some(s) => {
                let ev: EvidenceRecord = serde_json::from_str(&s).map_err(|e| e.to_string())?;
                validate_evidence_record(&ev, Some(evidence_key))
                    .map_err(|e| format!("corrupted cached evidence refused: {e}"))?;
                Ok(Some(ev))
            }
            None => Ok(None),
        }
    }

    fn list_evidence(&self) -> Result<BTreeMap<String, EvidenceRecord>, String> {
        let mut stmt = self
            .conn
            .prepare("SELECT evidence_key, json FROM evidence ORDER BY evidence_key")
            .map_err(|e| e.to_string())?;
        let rows = stmt
            .query_map([], |row| {
                Ok((row.get::<_, String>(0)?, row.get::<_, String>(1)?))
            })
            .map_err(|e| e.to_string())?;
        let mut out = BTreeMap::new();
        for r in rows {
            let (k, v) = r.map_err(|e| e.to_string())?;
            out.insert(k, serde_json::from_str(&v).map_err(|e| e.to_string())?);
        }
        Ok(out)
    }

    fn put_chunk(&mut self, bytes: &[u8]) -> Result<String, String> {
        let h = blake3_hex("aspen-chunk/v1", bytes);
        self.conn
            .execute(
                "INSERT OR REPLACE INTO chunks (chunk_hash, data) VALUES (?1, ?2)",
                params![h, bytes],
            )
            .map_err(|e| e.to_string())?;
        Ok(h)
    }

    fn get_chunk(&self, hash: &str) -> Result<Option<Vec<u8>>, String> {
        let raw: Option<Vec<u8>> = self
            .conn
            .query_row(
                "SELECT data FROM chunks WHERE chunk_hash = ?1",
                params![hash],
                |row| row.get(0),
            )
            .optional()
            .map_err(|e| e.to_string())?;
        match raw {
            Some(bytes) => {
                let actual = blake3_hex("aspen-chunk/v1", &bytes);
                if actual != hash {
                    return Err("corrupted sqlite chunk".to_string());
                }
                Ok(Some(bytes))
            }
            None => Ok(None),
        }
    }

    fn list_chunks(&self) -> Result<BTreeMap<String, Vec<u8>>, String> {
        let mut stmt = self
            .conn
            .prepare("SELECT chunk_hash, data FROM chunks ORDER BY chunk_hash")
            .map_err(|e| e.to_string())?;
        let rows = stmt
            .query_map([], |row| {
                Ok((row.get::<_, String>(0)?, row.get::<_, Vec<u8>>(1)?))
            })
            .map_err(|e| e.to_string())?;
        let mut out = BTreeMap::new();
        for r in rows {
            let (k, v) = r.map_err(|e| e.to_string())?;
            out.insert(k, v);
        }
        Ok(out)
    }

    fn append_log(&mut self, entry: &str) -> Result<u64, String> {
        self.conn
            .execute("INSERT INTO aspen_log (entry) VALUES (?1)", params![entry])
            .map_err(|e| e.to_string())?;
        Ok(self.conn.last_insert_rowid() as u64)
    }

    fn list_log(&self) -> Result<Vec<String>, String> {
        let mut stmt = self
            .conn
            .prepare("SELECT entry FROM aspen_log ORDER BY seq")
            .map_err(|e| e.to_string())?;
        let rows = stmt
            .query_map([], |row| row.get::<_, String>(0))
            .map_err(|e| e.to_string())?;
        let mut out = Vec::new();
        for r in rows {
            out.push(r.map_err(|e| e.to_string())?);
        }
        Ok(out)
    }

    fn put_meta(&mut self, key: &str, value: &str) -> Result<(), String> {
        self.conn
            .execute(
                "INSERT OR REPLACE INTO meta_kv (k, v) VALUES (?1, ?2)",
                params![key, value],
            )
            .map_err(|e| e.to_string())?;
        Ok(())
    }

    fn get_meta(&self, key: &str) -> Result<Option<String>, String> {
        self.conn
            .query_row("SELECT v FROM meta_kv WHERE k = ?1", params![key], |row| {
                row.get(0)
            })
            .optional()
            .map_err(|e| e.to_string())
    }

    fn list_meta(&self) -> Result<BTreeMap<String, String>, String> {
        let mut stmt = self
            .conn
            .prepare("SELECT k, v FROM meta_kv ORDER BY k")
            .map_err(|e| e.to_string())?;
        let rows = stmt
            .query_map([], |row| {
                Ok((row.get::<_, String>(0)?, row.get::<_, String>(1)?))
            })
            .map_err(|e| e.to_string())?;
        let mut out = BTreeMap::new();
        for r in rows {
            let (k, v) = r.map_err(|e| e.to_string())?;
            out.insert(k, v);
        }
        Ok(out)
    }
}

pub fn open_store(backend: &str, path: &Path) -> Result<Box<dyn CodebaseStore>, String> {
    match backend {
        "redb" => Ok(Box::new(RedbStore::open(path)?)),
        "sqlite" => Ok(Box::new(SqliteStore::open(path)?)),
        other => Err(format!(
            "unsupported backend `{other}`; expected `redb` or `sqlite`"
        )),
    }
}
