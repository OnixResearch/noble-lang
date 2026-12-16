//! Universal Merkle-DAG & Tarjan SCC `.nssa` Hashing (`noble-merkle-ssa/v1` — `GPU-HW-38`).
//!
//! Implements the frozen canonical byte encoding for content-addressed `.nssa` programs:
//! 1. Version-tagged (`"noble-merkle-ssa/v1"`), alpha-normalized (`%0, %1, ...`) canonical bytes
//!    preserving explicit instruction order and effect/ownership edges (NO unsafe schedule
//!    reordering), excluding DWARF, comments, whitespace, and human variable/function names
//!    (all human metadata lives in `metadata_side_table`).
//! 2. Callee calls hash by the callee's 32-byte Merkle hash (or intra-SCC `scc_ref(idx)`).
//! 3. Mutual recursion via Tarjan SCC decomposition: each SCC is hashed as ONE canonical unit
//!    with deterministic member ordering (`scc_ref(0)`, `scc_ref(1)`, ...), addressing each
//!    member by `(scc_hash, member_idx)`.
//! 4. Opt-in nominal identity (`unique struct` / `unique enum` / `unique "salt"`) using
//!    `blake3_domain("noble-unique-type/v1", name_or_salt)` vs pure structural hashing.
//! 5. Capture-free `slice.map` instance hashing: `H("noble-merkle-ssa/v1:slice.map", H(f), types)`.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::nssa_module::{
    parse_nssa_module, BufKind, ElemKind, EnumDef, FnDef, MatchArm, NssaModule, NssaTy, Operand,
    SpannedStmt, StmtKind, StructDef,
};

pub const MERKLE_SCHEMA: &str = "noble-merkle-ssa/v1";
pub const UNIQUE_TYPE_DOMAIN: &str = "noble-unique-type/v1";
pub const SCC_MEMBER_DOMAIN: &str = "noble-merkle-ssa/v1:scc-member";
pub const SLICE_MAP_DOMAIN: &str = "noble-merkle-ssa/v1:slice.map";

const MAGIC_HEADER: &[u8] = b"noble-merkle-ssa/v1\0";

// Frozen canonical node/type/stmt tags for `noble-merkle-ssa/v1`.
const TAG_NODE_STRUCT: u8 = 0x53; // 'S'
const TAG_NODE_ENUM: u8 = 0x45; // 'E'
const TAG_NODE_SCC: u8 = 0x43; // 'C'

const TAG_TY_I64: u8 = 0x01;
const TAG_TY_F64: u8 = 0x02;
const TAG_TY_SUM: u8 = 0x03;
const TAG_TY_PAIR: u8 = 0x04;
const TAG_TY_STRUCT: u8 = 0x05;
const TAG_TY_ENUM: u8 = 0x06;

const TAG_BUF_WORD64: u8 = 0x10;
const TAG_BUF_BYTE8: u8 = 0x11;

const TAG_ELEM_I64: u8 = 0x20;
const TAG_ELEM_F64: u8 = 0x21;
const TAG_ELEM_U8: u8 = 0x22;

const TAG_OP_VAR: u8 = 0x30;
const TAG_OP_INT: u8 = 0x31;
const TAG_OP_FLOAT: u8 = 0x32;

const TAG_CALLEE_MERKLE: u8 = 0x41;
const TAG_CALLEE_SCC_REF: u8 = 0x42;
const TAG_CALLEE_SCC_SELF_ANON: u8 = 0x43;
const TAG_CALLEE_SCC_PEER_ANON: u8 = 0x44;

const TAG_STMT_ASSIGN: u8 = 0x60;
const TAG_STMT_CALL: u8 = 0x61;
const TAG_STMT_STRUCT_NEW: u8 = 0x62;
const TAG_STMT_STRUCT_GET: u8 = 0x63;
const TAG_STMT_ENUM_NEW: u8 = 0x64;
const TAG_STMT_MATCH: u8 = 0x65;
const TAG_STMT_SLICE_VIEW: u8 = 0x66;
const TAG_STMT_SLICE_LOAD: u8 = 0x67;
const TAG_STMT_SLICE_STORE: u8 = 0x68;
const TAG_STMT_SLICE_LEN: u8 = 0x69;
const TAG_STMT_BUF_LOAD: u8 = 0x6A;
const TAG_STMT_BUF_STORE: u8 = 0x6B;
const TAG_STMT_UNPAIR: u8 = 0x6C;
const TAG_STMT_IF: u8 = 0x6D;
const TAG_STMT_CASE: u8 = 0x6E;
const TAG_STMT_ITERATE: u8 = 0x6F;
const TAG_STMT_SLICE_MAP: u8 = 0x70;
const TAG_STMT_RET: u8 = 0x71;

// ---------------------------------------------------------------------------
// Public Report Types
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct MerkleTypeEntry {
    pub name: String,
    pub kind: String,
    pub nominal_unique: bool,
    pub nominal_salt: Option<String>,
    pub type_hash: String,
    pub canonical_bytes_hex: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct MerkleSccEntry {
    pub scc_hash: String,
    pub size: usize,
    pub is_recursive: bool,
    pub members: Vec<String>,
    pub canonical_bytes_hex: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct MerkleSliceMapInstance {
    pub callee_merkle_hash: String,
    pub instance_hash: String,
    pub elem_in: String,
    pub elem_out: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct MerkleFnEntry {
    pub name: String,
    pub merkle_hash: String,
    pub scc_hash: String,
    pub member_idx: usize,
    pub canonical_bytes_hex: String,
    pub alpha_normalized_ir: String,
    pub slice_map_instances: Vec<MerkleSliceMapInstance>,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct MerkleTypeMeta {
    pub name: String,
    pub kind: String,
    pub line: u32,
    pub member_names: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct MerkleFnMeta {
    pub name: String,
    pub line: u32,
    pub buf_param_names: Vec<String>,
    pub value_param_names: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct MerkleMetadataSideTable {
    pub types: Vec<MerkleTypeMeta>,
    pub functions: Vec<MerkleFnMeta>,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct MerkleModuleReport {
    pub status: String,
    pub schema: String,
    pub sccs: Vec<MerkleSccEntry>,
    pub functions: Vec<MerkleFnEntry>,
    pub types: Vec<MerkleTypeEntry>,
    pub metadata_side_table: MerkleMetadataSideTable,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct CanonicalTestVector {
    pub label: String,
    pub nssa_source: String,
    pub target_name: String,
    pub expected_canonical_bytes_hex: String,
    pub expected_merkle_hash: String,
}

// ---------------------------------------------------------------------------
// Low-Level Domain Hashing & Hex Helpers
// ---------------------------------------------------------------------------

pub(crate) fn blake3_domain_raw(domain: &str, data: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(domain.as_bytes());
    h.update(b"\0");
    h.update(data);
    *h.finalize().as_bytes()
}

pub fn hex_encode(bytes: &[u8]) -> String {
    const LUT: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity((bytes.len()).saturating_mul(2));
    for &b in bytes {
        out.push(LUT[(b >> 4) as usize] as char);
        out.push(LUT[(b & 0x0F) as usize] as char);
    }
    out
}

/// Computes the deterministic instance hash for `slice.map #f, %in, %out`:
/// `H("noble-merkle-ssa/v1:slice.map", callee_merkle_hash, elem_in, elem_out)`.
pub fn compute_slice_map_instance_hash(
    callee_merkle_hash: &str,
    elem_in: &str,
    elem_out: &str,
) -> String {
    let mut buf = Vec::with_capacity(64);
    buf.extend_from_slice(MAGIC_HEADER);
    buf.extend_from_slice(b"slice.map\0");
    push_usize_as_u32_clamped(&mut buf, callee_merkle_hash.len());
    buf.extend_from_slice(callee_merkle_hash.as_bytes());
    push_usize_as_u32_clamped(&mut buf, elem_in.len());
    buf.extend_from_slice(elem_in.as_bytes());
    push_usize_as_u32_clamped(&mut buf, elem_out.len());
    buf.extend_from_slice(elem_out.as_bytes());
    hex_encode(&blake3_domain_raw(SLICE_MAP_DOMAIN, &buf))
}

fn push_u16(out: &mut Vec<u8>, v: u16) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn push_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn push_usize_as_u32_clamped(out: &mut Vec<u8>, v: usize) {
    let b = v.min(u32::MAX as usize).to_le_bytes();
    push_u32(out, u32::from_le_bytes([b[0], b[1], b[2], b[3]]));
}

fn try_usize_u32(v: usize, label: &str) -> Result<u32, String> {
    u32::try_from(v).map_err(|_| format!("E_MERKLE_LEN_OVERFLOW: {label} ({v}) exceeds u32"))
}

fn try_usize_u16(v: usize, label: &str) -> Result<u16, String> {
    u16::try_from(v).map_err(|_| format!("E_MERKLE_LEN_OVERFLOW: {label} ({v}) exceeds u16"))
}

fn push_i64(out: &mut Vec<u8>, v: i64) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn push_str_u16(out: &mut Vec<u8>, s: &str) -> Result<(), String> {
    push_u16(out, try_usize_u16(s.len(), "string")?);
    out.extend_from_slice(s.as_bytes());
    Ok(())
}

fn encode_buf_kind(out: &mut Vec<u8>, kind: BufKind) {
    match kind {
        BufKind::Word64 => out.push(TAG_BUF_WORD64),
        BufKind::Byte8 => out.push(TAG_BUF_BYTE8),
    }
}

fn encode_elem_kind(out: &mut Vec<u8>, elem: ElemKind) {
    match elem {
        ElemKind::I64 => out.push(TAG_ELEM_I64),
        ElemKind::F64 => out.push(TAG_ELEM_F64),
        ElemKind::U8 => out.push(TAG_ELEM_U8),
    }
}

fn encode_ty(
    out: &mut Vec<u8>,
    ty: &NssaTy,
    type_hashes_raw: &BTreeMap<String, [u8; 32]>,
) -> Result<(), String> {
    match ty {
        NssaTy::I64 => out.push(TAG_TY_I64),
        NssaTy::F64 => out.push(TAG_TY_F64),
        NssaTy::Sum => out.push(TAG_TY_SUM),
        NssaTy::Pair(a, b) => {
            out.push(TAG_TY_PAIR);
            encode_ty(out, a, type_hashes_raw)?;
            encode_ty(out, b, type_hashes_raw)?;
        }
        NssaTy::Struct(name) => {
            let h = type_hashes_raw
                .get(name)
                .ok_or_else(|| format!("E_STRUCT_UNKNOWN: unknown struct `{name}`"))?;
            out.push(TAG_TY_STRUCT);
            out.extend_from_slice(h);
        }
        NssaTy::Enum(name) => {
            let h = type_hashes_raw
                .get(name)
                .ok_or_else(|| format!("E_ENUM_UNKNOWN: unknown enum `{name}`"))?;
            out.push(TAG_TY_ENUM);
            out.extend_from_slice(h);
        }
    }
    Ok(())
}

fn fmt_ty_canonical(ty: &NssaTy, type_hashes_hex: &BTreeMap<String, String>) -> String {
    match ty {
        NssaTy::I64 => "i64".into(),
        NssaTy::F64 => "f64".into(),
        NssaTy::Sum => "sum".into(),
        NssaTy::Pair(a, b) => format!(
            "pair({},{})",
            fmt_ty_canonical(a, type_hashes_hex),
            fmt_ty_canonical(b, type_hashes_hex)
        ),
        NssaTy::Struct(s) => {
            let h = type_hashes_hex
                .get(s)
                .map(|x| &x[..16])
                .unwrap_or("unknown");
            format!("struct#{h}")
        }
        NssaTy::Enum(e) => {
            let h = type_hashes_hex
                .get(e)
                .map(|x| &x[..16])
                .unwrap_or("unknown");
            format!("enum#{h}")
        }
    }
}

// ---------------------------------------------------------------------------
// Type Hashing (Structural vs Opt-In Nominal `unique`)
// ---------------------------------------------------------------------------

fn ty_deps_ready(ty: &NssaTy, ready: &BTreeMap<String, [u8; 32]>) -> bool {
    match ty {
        NssaTy::I64 | NssaTy::F64 | NssaTy::Sum => true,
        NssaTy::Pair(a, b) => ty_deps_ready(a, ready) && ty_deps_ready(b, ready),
        NssaTy::Struct(s) => ready.contains_key(s),
        NssaTy::Enum(e) => ready.contains_key(e),
    }
}

fn encode_struct_canonical(
    s: &StructDef,
    type_hashes_raw: &BTreeMap<String, [u8; 32]>,
) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    bytes.extend_from_slice(MAGIC_HEADER);
    bytes.push(TAG_NODE_STRUCT);
    match &s.nominal_salt {
        None => bytes.push(0x00),
        Some(salt) => {
            bytes.push(0x01);
            let salt_hash = blake3_domain_raw(UNIQUE_TYPE_DOMAIN, salt.as_bytes());
            bytes.extend_from_slice(&salt_hash);
        }
    }
    push_u32(&mut bytes, try_usize_u32(s.fields.len(), "struct fields")?);
    // Strict structural encoding: field types and order ONLY (field names excluded!).
    for (_, fty) in &s.fields {
        encode_ty(&mut bytes, fty, type_hashes_raw)?;
    }
    Ok(bytes)
}

fn encode_enum_canonical(
    e: &EnumDef,
    type_hashes_raw: &BTreeMap<String, [u8; 32]>,
) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::with_capacity(e.variants.len().saturating_mul(12).saturating_add(48));
    bytes.extend_from_slice(MAGIC_HEADER);
    bytes.push(TAG_NODE_ENUM);
    match &e.nominal_salt {
        None => bytes.push(0x00),
        Some(salt) => {
            bytes.push(0x01);
            let salt_hash = blake3_domain_raw(UNIQUE_TYPE_DOMAIN, salt.as_bytes());
            bytes.extend_from_slice(&salt_hash);
        }
    }
    push_u32(&mut bytes, try_usize_u32(e.variants.len(), "enum variants")?);
    // Strict structural encoding: discriminants & payload types ONLY (variant names excluded!).
    for v in &e.variants {
        push_i64(&mut bytes, v.tag);
        match &v.payload_ty {
            None => bytes.push(0x00),
            Some(pty) => {
                bytes.push(0x01);
                encode_ty(&mut bytes, pty, type_hashes_raw)?;
            }
        }
    }
    Ok(bytes)
}

struct ComputedTypes {
    entries: Vec<MerkleTypeEntry>,
    raw_map: BTreeMap<String, [u8; 32]>,
    hex_map: BTreeMap<String, String>,
}

fn compute_all_types(module: &NssaModule) -> Result<ComputedTypes, String> {
    let mut raw_map: BTreeMap<String, [u8; 32]> = BTreeMap::new();
    let mut hex_map: BTreeMap<String, String> = BTreeMap::new();
    let mut entry_map: BTreeMap<String, MerkleTypeEntry> = BTreeMap::new();
    let total = (module.structs.len()).saturating_add(module.enums.len());

    while entry_map.len() < total {
        let mut progressed = false;
        for s in &module.structs {
            if entry_map.contains_key(&s.name) {
                continue;
            }
            if s.fields.iter().all(|(_, t)| ty_deps_ready(t, &raw_map)) {
                let bytes = encode_struct_canonical(s, &raw_map)?;
                let raw = blake3_domain_raw(MERKLE_SCHEMA, &bytes);
                let hex = hex_encode(&raw);
                if raw_map.len() < total {
                    raw_map.insert(s.name.clone(), raw);
                }
                if hex_map.len() < total {
                    hex_map.insert(s.name.clone(), hex.clone());
                }
                entry_map.insert(
                    s.name.clone(),
                    MerkleTypeEntry {
                        name: s.name.clone(),
                        kind: "struct".into(),
                        nominal_unique: s.nominal_salt.is_some(),
                        nominal_salt: s.nominal_salt.clone(),
                        type_hash: hex,
                        canonical_bytes_hex: hex_encode(&bytes),
                    },
                );
                progressed = true;
            }
        }
        for e in &module.enums {
            if entry_map.contains_key(&e.name) {
                continue;
            }
            if e.variants.iter().all(|v| {
                v.payload_ty
                    .as_ref()
                    .is_none_or(|t| ty_deps_ready(t, &raw_map))
            }) {
                let bytes = encode_enum_canonical(e, &raw_map)?;
                let raw = blake3_domain_raw(MERKLE_SCHEMA, &bytes);
                let hex = hex_encode(&raw);
                if raw_map.len() < total {
                    raw_map.insert(e.name.clone(), raw);
                }
                if hex_map.len() < total {
                    hex_map.insert(e.name.clone(), hex.clone());
                }
                entry_map.insert(
                    e.name.clone(),
                    MerkleTypeEntry {
                        name: e.name.clone(),
                        kind: "enum".into(),
                        nominal_unique: e.nominal_salt.is_some(),
                        nominal_salt: e.nominal_salt.clone(),
                        type_hash: hex,
                        canonical_bytes_hex: hex_encode(&bytes),
                    },
                );
                progressed = true;
            }
        }
        if !progressed {
            return Err("E_TYPE_CYCLE: cyclic struct/enum definition cannot be hashed".into());
        }
    }

    // Preserve deterministic declaration order (structs then enums).
    let mut entries = Vec::with_capacity(total);
    for s in &module.structs {
        if let Some(ent) = entry_map.remove(&s.name) {
            entries.push(ent);
        }
    }
    for e in &module.enums {
        if let Some(ent) = entry_map.remove(&e.name) {
            entries.push(ent);
        }
    }

    Ok(ComputedTypes {
        entries,
        raw_map,
        hex_map,
    })
}

/// Computes `type_name -> 64-hex type_hash` for every struct and enum in a parsed `.nssa` module.
pub(crate) fn compute_module_type_hashes(
    module: &NssaModule,
) -> Result<BTreeMap<String, String>, String> {
    Ok(compute_all_types(module)?.hex_map)
}

// ---------------------------------------------------------------------------
// Call Graph & Tarjan SCC Decomposition
// ---------------------------------------------------------------------------

fn collect_callees_in_stmts(stmts: &[SpannedStmt], out: &mut Vec<(String, u32)>) {
    for st in stmts {
        match &st.kind {
            StmtKind::Call { callee, .. } | StmtKind::SliceMap { callee, .. } => {
                out.push((callee.clone(), st.loc.line));
            }
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                collect_callees_in_stmts(then_body, out);
                collect_callees_in_stmts(else_body, out);
            }
            StmtKind::Case {
                inl_body, inr_body, ..
            } => {
                collect_callees_in_stmts(inl_body, out);
                collect_callees_in_stmts(inr_body, out);
            }
            StmtKind::Match { arms, .. } => {
                for arm in arms {
                    collect_callees_in_stmts(&arm.body, out);
                }
            }
            StmtKind::Iterate { body, .. } => {
                collect_callees_in_stmts(body, out);
            }
            _ => {}
        }
    }
}

struct TarjanState {
    index: usize,
    indices: Vec<Option<usize>>,
    lowlink: Vec<usize>,
    on_stack: Vec<bool>,
    stack: Vec<usize>,
    sccs: Vec<Vec<usize>>,
}

fn tarjan_scc(adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let n = adj.len();
    let mut st = TarjanState {
        index: 0,
        indices: vec![None; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        sccs: Vec::new(),
    };
    fn strongconnect(v: usize, adj: &[Vec<usize>], st: &mut TarjanState) {
        st.indices[v] = Some(st.index);
        st.lowlink[v] = st.index;
        st.index = st.index.saturating_add(1);
        st.stack.push(v);
        st.on_stack[v] = true;

        for &w in &adj[v] {
            if st.indices[w].is_none() {
                strongconnect(w, adj, st);
                st.lowlink[v] = st.lowlink[v].min(st.lowlink[w]);
            } else if st.on_stack[w] {
                if let Some(idx_w) = st.indices[w] {
                    st.lowlink[v] = st.lowlink[v].min(idx_w);
                }
            }
        }

        if st.indices[v] == Some(st.lowlink[v]) {
            let mut comp = Vec::with_capacity(st.stack.len());
            while let Some(w) = st.stack.pop() {
                st.on_stack[w] = false;
                comp.push(w);
                if w == v {
                    break;
                }
            }
            st.sccs.push(comp);
        }
    }

    for v in 0..n {
        if st.indices[v].is_none() {
            strongconnect(v, adj, &mut st);
        }
    }
    st.sccs
}

// ---------------------------------------------------------------------------
// Alpha-Normalized Canonical Function Encoder
// ---------------------------------------------------------------------------

enum CalleeEncodingMode<'a> {
    /// Anonymous SCC member tie-break key: self -> `0x43`, peer-in-SCC -> `0x44`.
    AnonScc {
        self_name: &'a str,
        scc_members: &'a BTreeSet<String>,
    },
    /// Final SCC canonical encoding: member in SCC -> `scc_ref(idx)` (`0x42 || idx`).
    IndexedScc {
        scc_member_idx: &'a BTreeMap<String, u32>,
    },
}

struct AlphaEncoder<'a> {
    module: &'a NssaModule,
    type_hashes_raw: &'a BTreeMap<String, [u8; 32]>,
    type_hashes_hex: &'a BTreeMap<String, String>,
    fn_ret_tys: &'a BTreeMap<String, NssaTy>,
    resolved_fn_raw: &'a BTreeMap<String, [u8; 32]>,
    resolved_fn_hex: &'a BTreeMap<String, String>,
    hash_prefix_map: &'a BTreeMap<String, String>,
    mode: CalleeEncodingMode<'a>,
    next_id: u32,
    bytes: Vec<u8>,
    ir: String,
    slice_map_instances: Vec<MerkleSliceMapInstance>,
}

impl<'a> AlphaEncoder<'a> {
    fn define(&mut self, name: &str, var_map: &mut BTreeMap<String, u32>) -> u32 {
        let id = self.next_id;
        self.next_id = self.next_id.saturating_add(1);
        var_map.insert(name.to_string(), id);
        id
    }

    fn lookup_var(
        &self,
        name: &str,
        var_map: &BTreeMap<String, u32>,
        line: u32,
    ) -> Result<u32, String> {
        var_map
            .get(name)
            .copied()
            .ok_or_else(|| format!("E_SSA_UNDEF (line {line}): undefined SSA value `{name}`"))
    }

    fn resolve_callee_name(&self, callee: &str, line: u32) -> Result<String, String> {
        if let Some(hex_raw) = callee.strip_prefix('#') {
            let key = format!("#{}", hex_raw.to_ascii_lowercase());
            self.hash_prefix_map.get(&key).cloned().ok_or_else(|| {
                format!("E_HASH_UNRESOLVED (line {line}): unresolved Merkle hash callee `{callee}`")
            })
        } else {
            if !self.fn_ret_tys.contains_key(callee) {
                return Err(format!(
                    "E_UNKNOWN_FN (line {line}): undefined callee `{callee}`"
                ));
            }
            Ok(callee.to_string())
        }
    }

    fn encode_callee(&mut self, target_name: &str, line: u32) -> Result<String, String> {
        match &self.mode {
            CalleeEncodingMode::AnonScc {
                self_name,
                scc_members,
            } => {
                if target_name == *self_name {
                    self.bytes.push(TAG_CALLEE_SCC_SELF_ANON);
                    return Ok("scc_self".into());
                }
                if scc_members.contains(target_name) {
                    self.bytes.push(TAG_CALLEE_SCC_PEER_ANON);
                    return Ok("scc_peer".into());
                }
            }
            CalleeEncodingMode::IndexedScc { scc_member_idx } => {
                if let Some(&idx) = scc_member_idx.get(target_name) {
                    self.bytes.push(TAG_CALLEE_SCC_REF);
                    push_u32(&mut self.bytes, idx);
                    return Ok(format!("scc_ref({idx})"));
                }
            }
        }
        let raw = self.resolved_fn_raw.get(target_name).ok_or_else(|| {
            format!(
                "E_MERKLE_ORDER (line {line}): callee `{target_name}` not yet hashed before caller"
            )
        })?;
        let hex = self
            .resolved_fn_hex
            .get(target_name)
            .cloned()
            .unwrap_or_else(|| hex_encode(raw));
        self.bytes.push(TAG_CALLEE_MERKLE);
        self.bytes.extend_from_slice(raw);
        Ok(format!("#{}", &hex[..16]))
    }

    fn encode_operand(
        &mut self,
        op: &Operand,
        var_map: &BTreeMap<String, u32>,
        line: u32,
    ) -> Result<String, String> {
        match op {
            Operand::Var(v) => {
                let id = self.lookup_var(v, var_map, line)?;
                self.bytes.push(TAG_OP_VAR);
                push_u32(&mut self.bytes, id);
                Ok(format!("%{id}"))
            }
            Operand::Int(c) => {
                self.bytes.push(TAG_OP_INT);
                push_i64(&mut self.bytes, *c);
                Ok(c.to_string())
            }
            Operand::Float(f) => {
                self.bytes.push(TAG_OP_FLOAT);
                let bits = f.to_bits();
                self.bytes.extend_from_slice(&bits.to_le_bytes());
                Ok(format!("f64:0x{bits:016x}"))
            }
        }
    }

    fn infer_operand_ty(&self, op: &Operand, ty_map: &BTreeMap<String, NssaTy>) -> Option<NssaTy> {
        match op {
            Operand::Var(v) => ty_map.get(v).cloned(),
            Operand::Int(_) => Some(NssaTy::I64),
            Operand::Float(_) => Some(NssaTy::F64),
        }
    }

    fn encode_fn(&mut self, f: &FnDef) -> Result<(), String> {
        let mut var_map: BTreeMap<String, u32> = BTreeMap::new();
        let mut ty_map: BTreeMap<String, NssaTy> = BTreeMap::new();

        // Canonical signature encoding: buf param kinds, value param types, return type.
        push_u32(&mut self.bytes, try_usize_u32(f.buf_params.len(), "buf_params")?);
        let mut params_ir = Vec::with_capacity(f.buf_params.len().saturating_add(f.value_params.len()));
        for (bname, bkind) in &f.buf_params {
            let id = self.define(bname, &mut var_map);
            encode_buf_kind(&mut self.bytes, *bkind);
            let kstr = match bkind {
                BufKind::Word64 => "buf",
                BufKind::Byte8 => "buf.u8",
            };
            params_ir.push(format!("{kstr} %{id}"));
        }
        push_u32(&mut self.bytes, try_usize_u32(f.value_params.len(), "value_params")?);
        for (pname, pty) in &f.value_params {
            let id = self.define(pname, &mut var_map);
            encode_ty(&mut self.bytes, pty, self.type_hashes_raw)?;
            if ty_map.len() < f.value_params.len() {
                ty_map.insert(pname.clone(), pty.clone());
            }
            params_ir.push(format!(
                "%{id}: {}",
                fmt_ty_canonical(pty, self.type_hashes_hex)
            ));
        }
        encode_ty(&mut self.bytes, &f.ret_ty, self.type_hashes_raw)?;

        self.ir.push_str(&format!(
            "fn ({}) -> {} {{\n",
            params_ir.join(", "),
            fmt_ty_canonical(&f.ret_ty, self.type_hashes_hex)
        ));
        self.encode_block(&f.stmts, &mut var_map, &mut ty_map, 1)?;
        self.ir.push('}');
        Ok(())
    }

    fn encode_block(
        &mut self,
        stmts: &[SpannedStmt],
        var_map: &mut BTreeMap<String, u32>,
        ty_map: &mut BTreeMap<String, NssaTy>,
        indent: usize,
    ) -> Result<(), String> {
        let pad = "  ".repeat(indent);
        push_u32(&mut self.bytes, try_usize_u32(stmts.len(), "stmts")?);
        for st in stmts {
            let line = st.loc.line;
            match &st.kind {
                StmtKind::Assign { dst, op, args } => {
                    self.bytes.push(TAG_STMT_ASSIGN);
                    push_str_u16(&mut self.bytes, op)?;
                    push_u16(&mut self.bytes, try_usize_u16(args.len(), "assign args")?);
                    let mut args_ir = Vec::with_capacity(args.len());
                    for a in args {
                        args_ir.push(self.encode_operand(a, var_map, line)?);
                    }
                    let dst_id = self.define(dst, var_map);
                    push_u32(&mut self.bytes, dst_id);
                    let inferred = match op.as_str() {
                        "f64.add" | "f64.sub" | "f64.mul" | "f64.div" | "f64.neg" | "f64.abs"
                        | "i64.to_f64" => Some(NssaTy::F64),
                        "inl" | "inr" => Some(NssaTy::Sum),
                        "pair" if args.len() == 2 => {
                            if let (Some(ta), Some(tb)) = (
                                self.infer_operand_ty(&args[0], ty_map),
                                self.infer_operand_ty(&args[1], ty_map),
                            ) {
                                Some(NssaTy::Pair(Box::new(ta), Box::new(tb)))
                            } else {
                                None
                            }
                        }
                        _ => Some(NssaTy::I64),
                    };
                    if let Some(t) = inferred {
                        ty_map.insert(dst.clone(), t);
                    }
                    self.ir
                        .push_str(&format!("{pad}%{dst_id} = {op} {}\n", args_ir.join(", ")));
                }
                StmtKind::Call { dst, callee, args } => {
                    let target_name = self.resolve_callee_name(callee, line)?;
                    self.bytes.push(TAG_STMT_CALL);
                    let callee_ir = self.encode_callee(&target_name, line)?;
                    push_u16(&mut self.bytes, try_usize_u16(args.len(), "call args")?);
                    let mut args_ir = Vec::with_capacity(args.len());
                    for a in args {
                        args_ir.push(self.encode_operand(a, var_map, line)?);
                    }
                    let dst_id = self.define(dst, var_map);
                    push_u32(&mut self.bytes, dst_id);
                    if let Some(rty) = self.fn_ret_tys.get(&target_name) {
                        ty_map.insert(dst.clone(), rty.clone());
                    }
                    self.ir.push_str(&format!(
                        "{pad}%{dst_id} = call {callee_ir}({})\n",
                        args_ir.join(", ")
                    ));
                }
                StmtKind::StructNew {
                    dst,
                    struct_name,
                    field_inits,
                } => {
                    let sdef = self.module.struct_map.get(struct_name).ok_or_else(|| {
                        format!("E_STRUCT_UNKNOWN (line {line}): unknown struct `{struct_name}`")
                    })?;
                    let shash = self.type_hashes_raw.get(struct_name).ok_or_else(|| {
                        format!("E_STRUCT_UNKNOWN (line {line}): unknown struct `{struct_name}`")
                    })?;
                    let mut init_map: BTreeMap<&str, &Operand> = BTreeMap::new();
                    for (fname, fop) in field_inits {
                        if !sdef.fields.iter().any(|(n, _)| n == fname) {
                            return Err(format!(
                                "E_STRUCT_UNKNOWN_FIELD (line {line}): struct `{struct_name}` has no field `{fname}`"
                            ));
                        }
                        if init_map.insert(fname.as_str(), fop).is_some() {
                            return Err(format!(
                                "E_STRUCT_DUP_FIELD (line {line}): duplicate field `{fname}` in struct `{struct_name}`"
                            ));
                        }
                    }
                    self.bytes.push(TAG_STMT_STRUCT_NEW);
                    self.bytes.extend_from_slice(shash);
                    push_u32(&mut self.bytes, try_usize_u32(sdef.fields.len(), "struct_new fields")?);
                    let mut fields_ir = Vec::with_capacity(sdef.fields.len());
                    // Canonical field index order (independent of field names!).
                    for (idx, (fname, _)) in sdef.fields.iter().enumerate() {
                        let fop = init_map.get(fname.as_str()).ok_or_else(|| {
                            format!(
                                "E_STRUCT_MISSING_FIELD (line {line}): missing field `{fname}` in `struct.new {struct_name}`"
                            )
                        })?;
                        let op_ir = self.encode_operand(fop, var_map, line)?;
                        fields_ir.push(format!("{idx}: {op_ir}"));
                    }
                    let dst_id = self.define(dst, var_map);
                    push_u32(&mut self.bytes, dst_id);
                    ty_map.insert(dst.clone(), NssaTy::Struct(struct_name.clone()));
                    let shex = &self.type_hashes_hex[struct_name][..16];
                    self.ir.push_str(&format!(
                        "{pad}%{dst_id} = struct.new #{shex} {{ {} }}\n",
                        fields_ir.join(", ")
                    ));
                }
                StmtKind::StructGet { dst, src, field } => {
                    let src_id = self.lookup_var(src, var_map, line)?;
                    let sname = match ty_map.get(src) {
                        Some(NssaTy::Struct(sn)) => sn.clone(),
                        other => {
                            return Err(format!(
                                "E_STRUCT_EXPECTED (line {line}): `struct.get` on `{src}` expects struct, got {other:?}"
                            ))
                        }
                    };
                    let sdef = self.module.struct_map.get(&sname).ok_or_else(|| {
                        format!("E_STRUCT_UNKNOWN (line {line}): unknown struct `{sname}`")
                    })?;
                    let shash = self.type_hashes_raw.get(&sname).ok_or_else(|| {
                        format!("E_STRUCT_UNKNOWN (line {line}): unknown struct `{sname}`")
                    })?;
                    let (fidx, (_, fty)) = sdef
                        .fields
                        .iter()
                        .enumerate()
                        .find(|(_, (n, _))| n == field)
                        .ok_or_else(|| {
                            format!(
                                "E_STRUCT_UNKNOWN_FIELD (line {line}): struct `{sname}` has no field `{field}`"
                            )
                        })?;
                    self.bytes.push(TAG_STMT_STRUCT_GET);
                    push_u32(&mut self.bytes, src_id);
                    self.bytes.extend_from_slice(shash);
                    push_u32(&mut self.bytes, try_usize_u32(fidx, "struct_get field idx")?);
                    let dst_id = self.define(dst, var_map);
                    push_u32(&mut self.bytes, dst_id);
                    ty_map.insert(dst.clone(), fty.clone());
                    self.ir
                        .push_str(&format!("{pad}%{dst_id} = struct.get %{src_id}, .{fidx}\n"));
                }
                StmtKind::EnumNew {
                    dst,
                    enum_name,
                    variant,
                    payload,
                } => {
                    let edef = self.module.enum_map.get(enum_name).ok_or_else(|| {
                        format!("E_ENUM_UNKNOWN (line {line}): unknown enum `{enum_name}`")
                    })?;
                    let ehash = self.type_hashes_raw.get(enum_name).ok_or_else(|| {
                        format!("E_ENUM_UNKNOWN (line {line}): unknown enum `{enum_name}`")
                    })?;
                    let vdef = edef
                        .variants
                        .iter()
                        .find(|v| &v.name == variant)
                        .ok_or_else(|| {
                            format!(
                                "E_ENUM_UNKNOWN_VARIANT (line {line}): enum `{enum_name}` has no variant `{variant}`"
                            )
                        })?;
                    self.bytes.push(TAG_STMT_ENUM_NEW);
                    self.bytes.extend_from_slice(ehash);
                    push_i64(&mut self.bytes, vdef.tag);
                    let pay_ir = match payload {
                        None => {
                            self.bytes.push(0x00);
                            String::new()
                        }
                        Some(op) => {
                            self.bytes.push(0x01);
                            let s = self.encode_operand(op, var_map, line)?;
                            format!("({s})")
                        }
                    };
                    let dst_id = self.define(dst, var_map);
                    push_u32(&mut self.bytes, dst_id);
                    ty_map.insert(dst.clone(), NssaTy::Enum(enum_name.clone()));
                    let ehex = &self.type_hashes_hex[enum_name][..16];
                    self.ir.push_str(&format!(
                        "{pad}%{dst_id} = enum.new #{ehex}::tag{}{pay_ir}\n",
                        vdef.tag
                    ));
                }
                StmtKind::Match {
                    dst,
                    scrutinee,
                    arms,
                } => {
                    let scr_id = self.lookup_var(scrutinee, var_map, line)?;
                    let ename = match ty_map.get(scrutinee) {
                        Some(NssaTy::Enum(en)) => en.clone(),
                        other => {
                            return Err(format!(
                                "E_ENUM_EXPECTED (line {line}): `match` on `{scrutinee}` expects enum, got {other:?}"
                            ))
                        }
                    };
                    let edef = self.module.enum_map.get(&ename).ok_or_else(|| {
                        format!("E_ENUM_UNKNOWN (line {line}): unknown enum `{ename}`")
                    })?;
                    let ehash = self.type_hashes_raw.get(&ename).ok_or_else(|| {
                        format!("E_ENUM_UNKNOWN (line {line}): unknown enum `{ename}`")
                    })?;
                    let mut tagged_arms: Vec<(i64, Option<NssaTy>, &MatchArm)> =
                        Vec::with_capacity(arms.len());
                    for arm in arms {
                        if arm.enum_name != ename {
                            return Err(format!(
                                "E_TYPE_MISMATCH (line {}): match arm enum `{}` != `{ename}`",
                                arm.loc.line, arm.enum_name
                            ));
                        }
                        let vdef = edef
                            .variants
                            .iter()
                            .find(|v| v.name == arm.variant)
                            .ok_or_else(|| {
                                format!(
                                    "E_ENUM_UNKNOWN_VARIANT (line {}): enum `{ename}` has no variant `{}`",
                                    arm.loc.line, arm.variant
                                )
                            })?;
                        tagged_arms.push((vdef.tag, vdef.payload_ty.clone(), arm));
                    }
                    // Canonicalize arm order by discriminant tag (pure exhaustive dispatch).
                    tagged_arms.sort_by_key(|(tag, _, _)| *tag);

                    self.bytes.push(TAG_STMT_MATCH);
                    push_u32(&mut self.bytes, scr_id);
                    self.bytes.extend_from_slice(ehash);
                    push_u32(&mut self.bytes, try_usize_u32(tagged_arms.len(), "match arms")?);

                    let mut arm_yield_ty = None;
                    let mut arms_ir = String::new();
                    let arm_pad = "  ".repeat(indent.saturating_add(1));
                    for (tag, payload_ty, arm) in tagged_arms {
                        push_i64(&mut self.bytes, tag);
                        let mut a_vars = var_map.clone();
                        let mut a_tys = ty_map.clone();
                        let bind_ir = match &arm.bind_var {
                            None => {
                                self.bytes.push(0x00);
                                String::new()
                            }
                            Some(bv) => {
                                let bid = self.define(bv, &mut a_vars);
                                let bind_ty = payload_ty.clone().unwrap_or(NssaTy::I64);
                                a_tys.insert(bv.clone(), bind_ty.clone());
                                self.bytes.push(0x01);
                                push_u32(&mut self.bytes, bid);
                                encode_ty(&mut self.bytes, &bind_ty, self.type_hashes_raw)?;
                                format!(
                                    "(%{bid}: {})",
                                    fmt_ty_canonical(&bind_ty, self.type_hashes_hex)
                                )
                            }
                        };
                        let saved_ir = std::mem::take(&mut self.ir);
                        self.encode_block(&arm.body, &mut a_vars, &mut a_tys, indent.saturating_add(2))?;
                        let y_ir = self.encode_operand(&arm.yield_op, &a_vars, arm.loc.line)?;
                        if arm_yield_ty.is_none() {
                            arm_yield_ty = self.infer_operand_ty(&arm.yield_op, &a_tys);
                        }
                        let arm_body_ir = std::mem::replace(&mut self.ir, saved_ir);
                        arms_ir.push_str(&format!(
                            "{arm_pad}tag{tag}{bind_ir} => {{\n{arm_body_ir}{}  yield {y_ir}\n{arm_pad}}}\n",
                            "  ".repeat(indent.saturating_add(1))
                        ));
                    }
                    let dst_id = self.define(dst, var_map);
                    push_u32(&mut self.bytes, dst_id);
                    if let Some(t) = arm_yield_ty {
                        ty_map.insert(dst.clone(), t);
                    }
                    self.ir.push_str(&format!(
                        "{pad}%{dst_id} = match %{scr_id} {{\n{arms_ir}{pad}}}\n"
                    ));
                }
                StmtKind::SliceView {
                    dst,
                    source,
                    offset,
                    len,
                    buf_kind,
                } => {
                    let src_id = self.lookup_var(source, var_map, line)?;
                    self.bytes.push(TAG_STMT_SLICE_VIEW);
                    push_u32(&mut self.bytes, src_id);
                    let off_ir = self.encode_operand(offset, var_map, line)?;
                    let len_ir = self.encode_operand(len, var_map, line)?;
                    encode_buf_kind(&mut self.bytes, *buf_kind);
                    let dst_id = self.define(dst, var_map);
                    push_u32(&mut self.bytes, dst_id);
                    let op = match buf_kind {
                        BufKind::Word64 => "slice.view",
                        BufKind::Byte8 => "slice.view.u8",
                    };
                    self.ir.push_str(&format!(
                        "{pad}%{dst_id} = {op} %{src_id}, {off_ir}, {len_ir}\n"
                    ));
                }
                StmtKind::SliceLoad {
                    dst,
                    slice,
                    idx,
                    elem,
                } => {
                    let sl_id = self.lookup_var(slice, var_map, line)?;
                    self.bytes.push(TAG_STMT_SLICE_LOAD);
                    push_u32(&mut self.bytes, sl_id);
                    let idx_ir = self.encode_operand(idx, var_map, line)?;
                    encode_elem_kind(&mut self.bytes, *elem);
                    let dst_id = self.define(dst, var_map);
                    push_u32(&mut self.bytes, dst_id);
                    ty_map.insert(
                        dst.clone(),
                        match elem {
                            ElemKind::F64 => NssaTy::F64,
                            ElemKind::I64 | ElemKind::U8 => NssaTy::I64,
                        },
                    );
                    let op = match elem {
                        ElemKind::I64 => "slice.load",
                        ElemKind::F64 => "fslice.load",
                        ElemKind::U8 => "slice.load.u8",
                    };
                    self.ir
                        .push_str(&format!("{pad}%{dst_id} = {op} %{sl_id}, {idx_ir}\n"));
                }
                StmtKind::SliceStore {
                    slice,
                    idx,
                    val,
                    elem,
                } => {
                    let sl_id = self.lookup_var(slice, var_map, line)?;
                    self.bytes.push(TAG_STMT_SLICE_STORE);
                    push_u32(&mut self.bytes, sl_id);
                    let idx_ir = self.encode_operand(idx, var_map, line)?;
                    let val_ir = self.encode_operand(val, var_map, line)?;
                    encode_elem_kind(&mut self.bytes, *elem);
                    let op = match elem {
                        ElemKind::I64 => "slice.store",
                        ElemKind::F64 => "fslice.store",
                        ElemKind::U8 => "slice.store.u8",
                    };
                    self.ir
                        .push_str(&format!("{pad}{op} %{sl_id}, {idx_ir}, {val_ir}\n"));
                }
                StmtKind::SliceLen {
                    dst,
                    slice,
                    buf_kind,
                } => {
                    let sl_id = self.lookup_var(slice, var_map, line)?;
                    self.bytes.push(TAG_STMT_SLICE_LEN);
                    push_u32(&mut self.bytes, sl_id);
                    encode_buf_kind(&mut self.bytes, *buf_kind);
                    let dst_id = self.define(dst, var_map);
                    push_u32(&mut self.bytes, dst_id);
                    ty_map.insert(dst.clone(), NssaTy::I64);
                    let op = match buf_kind {
                        BufKind::Word64 => "slice.len",
                        BufKind::Byte8 => "slice.len.u8",
                    };
                    self.ir
                        .push_str(&format!("{pad}%{dst_id} = {op} %{sl_id}\n"));
                }
                StmtKind::SliceMap {
                    dst,
                    callee,
                    in_slice,
                    out_slice,
                } => {
                    let target_name = self.resolve_callee_name(callee, line)?;
                    let in_id = self.lookup_var(in_slice, var_map, line)?;
                    let out_id = self.lookup_var(out_slice, var_map, line)?;
                    self.bytes.push(TAG_STMT_SLICE_MAP);
                    let callee_ir = self.encode_callee(&target_name, line)?;
                    push_u32(&mut self.bytes, in_id);
                    push_u32(&mut self.bytes, out_id);
                    let callee_fn = self.module.functions.iter().find(|f| f.name == target_name);
                    let elem_in_ty = callee_fn
                        .and_then(|f| f.value_params.first().map(|(_, ty)| ty.clone()))
                        .unwrap_or(NssaTy::I64);
                    let elem_out_ty = callee_fn
                        .map(|f| f.ret_ty.clone())
                        .unwrap_or(NssaTy::I64);
                    encode_ty(&mut self.bytes, &elem_in_ty, self.type_hashes_raw)?;
                    encode_ty(&mut self.bytes, &elem_out_ty, self.type_hashes_raw)?;
                    let elem_in_str = fmt_ty_canonical(&elem_in_ty, self.type_hashes_hex);
                    let elem_out_str = fmt_ty_canonical(&elem_out_ty, self.type_hashes_hex);
                    if let Some(callee_hex) = self.resolved_fn_hex.get(&target_name) {
                        let instance_hash = compute_slice_map_instance_hash(
                            callee_hex,
                            &elem_in_str,
                            &elem_out_str,
                        );
                        self.slice_map_instances.push(MerkleSliceMapInstance {
                            callee_merkle_hash: callee_hex.clone(),
                            instance_hash,
                            elem_in: elem_in_str,
                            elem_out: elem_out_str,
                        });
                    }
                    match dst {
                        None => {
                            self.bytes.push(0x00);
                            self.ir.push_str(&format!(
                                "{pad}slice.map {callee_ir}, %{in_id}, %{out_id}\n"
                            ));
                        }
                        Some(d) => {
                            let dst_id = self.define(d, var_map);
                            ty_map.insert(d.clone(), NssaTy::I64);
                            self.bytes.push(0x01);
                            push_u32(&mut self.bytes, dst_id);
                            self.ir.push_str(&format!(
                                "{pad}%{dst_id} = slice.map {callee_ir}, %{in_id}, %{out_id}\n"
                            ));
                        }
                    }
                }
                StmtKind::BufLoad {
                    dst,
                    buf,
                    idx,
                    elem,
                } => {
                    let b_id = self.lookup_var(buf, var_map, line)?;
                    self.bytes.push(TAG_STMT_BUF_LOAD);
                    push_u32(&mut self.bytes, b_id);
                    let idx_ir = self.encode_operand(idx, var_map, line)?;
                    encode_elem_kind(&mut self.bytes, *elem);
                    let dst_id = self.define(dst, var_map);
                    push_u32(&mut self.bytes, dst_id);
                    ty_map.insert(
                        dst.clone(),
                        match elem {
                            ElemKind::F64 => NssaTy::F64,
                            ElemKind::I64 | ElemKind::U8 => NssaTy::I64,
                        },
                    );
                    let op = match elem {
                        ElemKind::I64 => "buf.load",
                        ElemKind::F64 => "fbuf.load",
                        ElemKind::U8 => "buf.load.u8",
                    };
                    self.ir
                        .push_str(&format!("{pad}%{dst_id} = {op} %{b_id}, {idx_ir}\n"));
                }
                StmtKind::BufStore {
                    buf,
                    idx,
                    val,
                    elem,
                } => {
                    let b_id = self.lookup_var(buf, var_map, line)?;
                    self.bytes.push(TAG_STMT_BUF_STORE);
                    push_u32(&mut self.bytes, b_id);
                    let idx_ir = self.encode_operand(idx, var_map, line)?;
                    let val_ir = self.encode_operand(val, var_map, line)?;
                    encode_elem_kind(&mut self.bytes, *elem);
                    let op = match elem {
                        ElemKind::I64 => "buf.store",
                        ElemKind::F64 => "fbuf.store",
                        ElemKind::U8 => "buf.store.u8",
                    };
                    self.ir
                        .push_str(&format!("{pad}{op} %{b_id}, {idx_ir}, {val_ir}\n"));
                }
                StmtKind::Unpair { left, right, src } => {
                    let src_id = self.lookup_var(src, var_map, line)?;
                    let l_id = self.define(left, var_map);
                    let r_id = self.define(right, var_map);
                    self.bytes.push(TAG_STMT_UNPAIR);
                    push_u32(&mut self.bytes, src_id);
                    push_u32(&mut self.bytes, l_id);
                    push_u32(&mut self.bytes, r_id);
                    if let Some(NssaTy::Pair(ta, tb)) = ty_map.get(src).cloned() {
                        ty_map.insert(left.clone(), *ta);
                        ty_map.insert(right.clone(), *tb);
                    }
                    self.ir
                        .push_str(&format!("{pad}(%{l_id}, %{r_id}) = unpair %{src_id}\n"));
                }
                StmtKind::If {
                    dst,
                    cond,
                    then_body,
                    then_yield,
                    else_body,
                    else_yield,
                } => {
                    self.bytes.push(TAG_STMT_IF);
                    let cond_ir = self.encode_operand(cond, var_map, line)?;

                    let mut t_vars = var_map.clone();
                    let mut t_tys = ty_map.clone();
                    let saved_ir = std::mem::take(&mut self.ir);
                    self.encode_block(then_body, &mut t_vars, &mut t_tys, indent.saturating_add(1))?;
                    let ty_ir = self.encode_operand(then_yield, &t_vars, line)?;
                    let yield_ty = self.infer_operand_ty(then_yield, &t_tys);
                    let then_ir = std::mem::replace(&mut self.ir, saved_ir);

                    let mut e_vars = var_map.clone();
                    let mut e_tys = ty_map.clone();
                    let saved_ir2 = std::mem::take(&mut self.ir);
                    self.encode_block(else_body, &mut e_vars, &mut e_tys, indent.saturating_add(1))?;
                    let ey_ir = self.encode_operand(else_yield, &e_vars, line)?;
                    let else_ir = std::mem::replace(&mut self.ir, saved_ir2);

                    let dst_id = self.define(dst, var_map);
                    push_u32(&mut self.bytes, dst_id);
                    if let Some(t) = yield_ty {
                        ty_map.insert(dst.clone(), t);
                    }
                    let inner_pad = "  ".repeat(indent.saturating_add(1));
                    self.ir.push_str(&format!(
                        "{pad}%{dst_id} = if {cond_ir} {{\n{then_ir}{inner_pad}yield {ty_ir}\n{pad}}} else {{\n{else_ir}{inner_pad}yield {ey_ir}\n{pad}}}\n"
                    ));
                }
                StmtKind::Case {
                    dst,
                    scrutinee,
                    inl_var,
                    inl_body,
                    inl_yield,
                    inr_var,
                    inr_body,
                    inr_yield,
                } => {
                    let scr_id = self.lookup_var(scrutinee, var_map, line)?;
                    self.bytes.push(TAG_STMT_CASE);
                    push_u32(&mut self.bytes, scr_id);

                    let mut l_vars = var_map.clone();
                    let mut l_tys = ty_map.clone();
                    let l_id = self.define(inl_var, &mut l_vars);
                    l_tys.insert(inl_var.clone(), NssaTy::I64);
                    push_u32(&mut self.bytes, l_id);
                    let saved_ir = std::mem::take(&mut self.ir);
                    self.encode_block(inl_body, &mut l_vars, &mut l_tys, indent.saturating_add(2))?;
                    let ly_ir = self.encode_operand(inl_yield, &l_vars, line)?;
                    let yield_ty = self.infer_operand_ty(inl_yield, &l_tys);
                    let inl_ir = std::mem::replace(&mut self.ir, saved_ir);

                    let mut r_vars = var_map.clone();
                    let mut r_tys = ty_map.clone();
                    let r_id = self.define(inr_var, &mut r_vars);
                    r_tys.insert(inr_var.clone(), NssaTy::I64);
                    push_u32(&mut self.bytes, r_id);
                    let saved_ir2 = std::mem::take(&mut self.ir);
                    self.encode_block(inr_body, &mut r_vars, &mut r_tys, indent.saturating_add(2))?;
                    let ry_ir = self.encode_operand(inr_yield, &r_vars, line)?;
                    let inr_ir = std::mem::replace(&mut self.ir, saved_ir2);

                    let dst_id = self.define(dst, var_map);
                    push_u32(&mut self.bytes, dst_id);
                    if let Some(t) = yield_ty {
                        ty_map.insert(dst.clone(), t);
                    }
                    let arm_pad = "  ".repeat(indent.saturating_add(1));
                    let body_pad = "  ".repeat(indent.saturating_add(2));
                    self.ir.push_str(&format!(
                        "{pad}%{dst_id} = case %{scr_id} {{\n{arm_pad}inl(%{l_id}) => {{\n{inl_ir}{body_pad}yield {ly_ir}\n{arm_pad}}}\n{arm_pad}inr(%{r_id}) => {{\n{inr_ir}{body_pad}yield {ry_ir}\n{arm_pad}}}\n{pad}}}\n"
                    ));
                }
                StmtKind::Iterate {
                    dst,
                    count,
                    idx_var,
                    acc_init,
                    body,
                    acc_yield,
                } => {
                    self.bytes.push(TAG_STMT_ITERATE);
                    let cnt_ir = self.encode_operand(count, var_map, line)?;
                    let mut b_vars = var_map.clone();
                    let mut b_tys = ty_map.clone();
                    let idx_id = self.define(idx_var, &mut b_vars);
                    b_tys.insert(idx_var.clone(), NssaTy::I64);
                    push_u32(&mut self.bytes, idx_id);

                    let mut acc_ty = None;
                    let acc_hdr_ir = match acc_init {
                        None => {
                            self.bytes.push(0x00);
                            String::new()
                        }
                        Some((acc_name, init_op)) => {
                            let acc_id = self.define(acc_name, &mut b_vars);
                            let init_ir = self.encode_operand(init_op, var_map, line)?;
                            acc_ty = self.infer_operand_ty(init_op, ty_map);
                            if let Some(t) = &acc_ty {
                                b_tys.insert(acc_name.clone(), t.clone());
                            }
                            self.bytes.push(0x01);
                            push_u32(&mut self.bytes, acc_id);
                            format!(", %{acc_id} = {init_ir}")
                        }
                    };
                    let saved_ir = std::mem::take(&mut self.ir);
                    self.encode_block(body, &mut b_vars, &mut b_tys, indent.saturating_add(1))?;
                    let body_ir = std::mem::replace(&mut self.ir, saved_ir);

                    let yield_ir = match acc_yield {
                        None => {
                            self.bytes.push(0x00);
                            String::new()
                        }
                        Some(yop) => {
                            self.bytes.push(0x01);
                            let y = self.encode_operand(yop, &b_vars, line)?;
                            format!("{}yield {y}\n", "  ".repeat(indent.saturating_add(1)))
                        }
                    };
                    let lhs_ir = match dst {
                        None => {
                            self.bytes.push(0x00);
                            String::new()
                        }
                        Some(d) => {
                            let dst_id = self.define(d, var_map);
                            if let Some(t) = acc_ty {
                                ty_map.insert(d.clone(), t);
                            }
                            self.bytes.push(0x01);
                            push_u32(&mut self.bytes, dst_id);
                            format!("%{dst_id} = ")
                        }
                    };
                    self.ir.push_str(&format!(
                        "{pad}{lhs_ir}iterate {cnt_ir} (%{idx_id}{acc_hdr_ir}) {{\n{body_ir}{yield_ir}{pad}}}\n"
                    ));
                }
                StmtKind::Ret(op) => {
                    self.bytes.push(TAG_STMT_RET);
                    let op_ir = self.encode_operand(op, var_map, line)?;
                    self.ir.push_str(&format!("{pad}ret {op_ir}\n"));
                }
            }
        }
        Ok(())
    }
}

fn encode_scc_unit(member_bytes: &[Vec<u8>]) -> Vec<u8> {
    let mut scc_bytes = Vec::with_capacity(
        member_bytes
            .iter()
            .map(|mb| mb.len().saturating_add(4))
            .sum::<usize>()
            .saturating_add(32),
    );
    scc_bytes.extend_from_slice(MAGIC_HEADER);
    scc_bytes.push(TAG_NODE_SCC);
    push_usize_as_u32_clamped(&mut scc_bytes, member_bytes.len());
    for mb in member_bytes {
        push_usize_as_u32_clamped(&mut scc_bytes, mb.len());
        scc_bytes.extend_from_slice(mb);
    }
    scc_bytes
}

fn generate_permutations(items: &[usize], out: &mut Vec<Vec<usize>>) {
    let mut cur = items.to_vec();
    fn heap_perm(k: usize, arr: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if k == 1 {
            out.push(arr.clone());
            return;
        }
        heap_perm(k.saturating_sub(1), arr, out);
        for i in 0..k.saturating_sub(1) {
            if k.is_multiple_of(2) {
                arr.swap(i, k.saturating_sub(1));
            } else {
                arr.swap(0, k.saturating_sub(1));
            }
            heap_perm(k.saturating_sub(1), arr, out);
        }
    }
    if !cur.is_empty() {
        heap_perm(cur.len(), &mut cur, out);
    }
}

// ---------------------------------------------------------------------------
// Main Module Merkle-DAG + Tarjan SCC Hasher
// ---------------------------------------------------------------------------

pub(crate) fn hash_parsed_module(module: &NssaModule) -> Result<MerkleModuleReport, String> {
    let computed_types = compute_all_types(module)?;

    let fn_defs: BTreeMap<String, &FnDef> = module
        .functions
        .iter()
        .map(|f| (f.name.clone(), f))
        .collect();
    let fn_ret_tys: BTreeMap<String, NssaTy> = module
        .functions
        .iter()
        .map(|f| (f.name.clone(), f.ret_ty.clone()))
        .collect();
    let fn_decl_idx: BTreeMap<String, usize> = module
        .functions
        .iter()
        .enumerate()
        .map(|(idx, f)| (f.name.clone(), idx))
        .collect();

    let mut resolved_fn_raw: BTreeMap<String, [u8; 32]> = BTreeMap::new();
    let mut resolved_fn_hex: BTreeMap<String, String> = BTreeMap::new();
    let mut fn_entries_map: BTreeMap<String, MerkleFnEntry> = BTreeMap::new();
    let mut scc_entries: Vec<MerkleSccEntry> = Vec::with_capacity(module.functions.len());
    let mut hash_prefix_map: BTreeMap<String, String> = BTreeMap::new();

    while resolved_fn_raw.len() < module.functions.len() {
        let mut ready_set: BTreeSet<String> = BTreeSet::new();
        let mut fn_callees: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut first_unresolved_hash: Option<(String, u32)> = None;

        for f in &module.functions {
            if resolved_fn_raw.contains_key(&f.name) {
                continue;
            }
            let mut raw_callees = Vec::new();
            collect_callees_in_stmts(&f.stmts, &mut raw_callees);
            let mut has_unresolved_hash = false;
            let mut edges = Vec::with_capacity(raw_callees.len());
            for (c, line) in raw_callees {
                if let Some(hex_raw) = c.strip_prefix('#') {
                    let hex = hex_raw.to_ascii_lowercase();
                    if hex.len() < 8
                        || hex.len() > 64
                        || !hex.bytes().all(|b| b.is_ascii_hexdigit())
                    {
                        return Err(format!(
                            "E_HASH_PREFIX_TOO_SHORT (line {line}): Merkle hash callee `{c}` must have 8..=64 hex characters"
                        ));
                    }
                    let matches: Vec<(&String, &String)> = resolved_fn_hex
                        .iter()
                        .filter(|(_, h)| h.starts_with(&hex))
                        .collect();
                    let distinct_hashes: BTreeSet<&str> =
                        matches.iter().map(|(_, h)| h.as_str()).collect();
                    match distinct_hashes.len() {
                        0 => {
                            has_unresolved_hash = true;
                            if first_unresolved_hash.is_none() {
                                first_unresolved_hash = Some((c, line));
                            }
                        }
                        1 => {
                            let target = matches[0].0.clone();
                            let key = format!("#{hex}");
                            let max_prefix_entries = module.functions.len().saturating_mul(64).max(64);
                            if hash_prefix_map.len() < max_prefix_entries {
                                hash_prefix_map.insert(key, target.clone());
                            }
                            edges.push(target);
                        }
                        _ => {
                            let names: Vec<&str> =
                                matches.iter().map(|(n, _)| n.as_str()).collect();
                            return Err(format!(
                                "E_HASH_AMBIGUOUS (line {line}): Merkle hash prefix `{c}` matches multiple distinct functions: {names:?}"
                            ));
                        }
                    }
                } else {
                    if !fn_defs.contains_key(&c) {
                        return Err(format!(
                            "E_UNKNOWN_FN (line {line}): undefined callee `{c}`"
                        ));
                    }
                    edges.push(c);
                }
            }
            if !has_unresolved_hash {
                ready_set.insert(f.name.clone());
                if fn_callees.len() < module.functions.len() {
                    fn_callees.insert(f.name.clone(), edges);
                }
            }
        }

        // Prune any function that calls (by name) an unhashed function not in `ready_set`.
        loop {
            let mut to_remove = Vec::with_capacity(ready_set.len());
            for name in &ready_set {
                if let Some(edges) = fn_callees.get(name) {
                    for e in edges {
                        if !resolved_fn_raw.contains_key(e) && !ready_set.contains(e) {
                            to_remove.push(name.clone());
                            break;
                        }
                    }
                }
            }
            if to_remove.is_empty() {
                break;
            }
            for r in to_remove {
                ready_set.remove(&r);
            }
        }

        if ready_set.is_empty() {
            if let Some((h, line)) = first_unresolved_hash {
                return Err(format!(
                    "E_HASH_UNRESOLVED (line {line}): no function in module matches Merkle hash `{h}`"
                ));
            }
            return Err("E_MERKLE_STUCK: unable to resolve function call graph".into());
        }

        let ready_list: Vec<String> = ready_set.iter().cloned().collect();
        let ready_idx: BTreeMap<String, usize> = ready_list
            .iter()
            .enumerate()
            .map(|(i, n)| (n.clone(), i))
            .collect();
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); ready_list.len()];
        for (u, name) in ready_list.iter().enumerate() {
            if let Some(edges) = fn_callees.get(name) {
                for target in edges {
                    if let Some(&v) = ready_idx.get(target) {
                        if !adj[u].contains(&v) {
                            adj[u].push(v);
                        }
                    }
                }
            }
        }

        // Tarjan SCC outputs components in reverse topological order (callees first).
        let sccs = tarjan_scc(&adj);
        for comp_idxs in sccs {
            let comp_names: Vec<String> =
                comp_idxs.iter().map(|&i| ready_list[i].clone()).collect();
            let comp_set: BTreeSet<String> = comp_names.iter().cloned().collect();

            // Determine canonical deterministic member ordering inside this SCC.
            let ordered_names: Vec<String> = if comp_names.len() == 1 {
                comp_names
            } else {
                let mut anon_keys: Vec<(Vec<u8>, usize, String)> =
                    Vec::with_capacity(comp_names.len());
                for name in &comp_names {
                    let f = fn_defs[name];
                    let mut enc = AlphaEncoder {
                        module,
                        type_hashes_raw: &computed_types.raw_map,
                        type_hashes_hex: &computed_types.hex_map,
                        fn_ret_tys: &fn_ret_tys,
                        resolved_fn_raw: &resolved_fn_raw,
                        resolved_fn_hex: &resolved_fn_hex,
                        hash_prefix_map: &hash_prefix_map,
                        mode: CalleeEncodingMode::AnonScc {
                            self_name: name,
                            scc_members: &comp_set,
                        },
                        next_id: 0,
                        bytes: Vec::new(),
                        ir: String::new(),
                        slice_map_instances: Vec::new(),
                    };
                    enc.encode_fn(f)?;
                    anon_keys.push((enc.bytes, fn_decl_idx[name], name.clone()));
                }
                anon_keys.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));

                // Check for ties in anonymous canonical keys; for small tied SCCs (<= 6),
                // select the permutation producing the lexicographically smallest SCC encoding.
                let has_ties = anon_keys.windows(2).any(|w| w[0].0 == w[1].0);
                if !has_ties || comp_names.len() > 6 {
                    anon_keys.into_iter().map(|(_, _, n)| n).collect()
                } else {
                    let base: Vec<String> = anon_keys.into_iter().map(|(_, _, n)| n).collect();
                    let idxs: Vec<usize> = (0..base.len()).collect();
                    let mut perms = Vec::new();
                    generate_permutations(&idxs, &mut perms);
                    let mut best: Option<(Vec<u8>, Vec<String>)> = None;
                    for perm in perms {
                        let cand: Vec<String> = perm.iter().map(|&i| base[i].clone()).collect();
                        let scc_idx_map: BTreeMap<String, u32> = cand
                            .iter()
                            .enumerate()
                            .map(|(i, n)| Ok((n.clone(), try_usize_u32(i, "scc idx")?)))
                            .collect::<Result<_, String>>()?;
                        let mut mbytes = Vec::with_capacity(cand.len());
                        for mname in &cand {
                            let f = fn_defs[mname];
                            let mut enc = AlphaEncoder {
                                module,
                                type_hashes_raw: &computed_types.raw_map,
                                type_hashes_hex: &computed_types.hex_map,
                                fn_ret_tys: &fn_ret_tys,
                                resolved_fn_raw: &resolved_fn_raw,
                                resolved_fn_hex: &resolved_fn_hex,
                                hash_prefix_map: &hash_prefix_map,
                                mode: CalleeEncodingMode::IndexedScc {
                                    scc_member_idx: &scc_idx_map,
                                },
                                next_id: 0,
                                bytes: Vec::new(),
                                ir: String::new(),
                                slice_map_instances: Vec::new(),
                            };
                            enc.encode_fn(f)?;
                            mbytes.push(enc.bytes);
                        }
                        let scc_b = encode_scc_unit(&mbytes);
                        let replace = match &best {
                            None => true,
                            Some((best_b, _)) => scc_b < *best_b,
                        };
                        if replace {
                            best = Some((scc_b, cand));
                        }
                    }
                    best.map(|(_, c)| c).unwrap_or(base)
                }
            };

            let scc_idx_map: BTreeMap<String, u32> = ordered_names
                .iter()
                .enumerate()
                .map(|(i, n)| Ok((n.clone(), try_usize_u32(i, "scc idx")?)))
                .collect::<Result<_, String>>()?;

            let mut member_bytes_list: Vec<Vec<u8>> = Vec::with_capacity(ordered_names.len());
            let mut member_irs: Vec<String> = Vec::with_capacity(ordered_names.len());
            let mut member_smaps: Vec<Vec<MerkleSliceMapInstance>> =
                Vec::with_capacity(ordered_names.len());

            for mname in &ordered_names {
                let f = fn_defs[mname];
                let mut enc = AlphaEncoder {
                    module,
                    type_hashes_raw: &computed_types.raw_map,
                    type_hashes_hex: &computed_types.hex_map,
                    fn_ret_tys: &fn_ret_tys,
                    resolved_fn_raw: &resolved_fn_raw,
                    resolved_fn_hex: &resolved_fn_hex,
                    hash_prefix_map: &hash_prefix_map,
                    mode: CalleeEncodingMode::IndexedScc {
                        scc_member_idx: &scc_idx_map,
                    },
                    next_id: 0,
                    bytes: Vec::new(),
                    ir: String::new(),
                    slice_map_instances: Vec::new(),
                };
                enc.encode_fn(f)?;
                member_bytes_list.push(enc.bytes);
                member_irs.push(enc.ir);
                member_smaps.push(enc.slice_map_instances);
            }

            let scc_bytes = encode_scc_unit(&member_bytes_list);
            let scc_hash_raw = blake3_domain_raw(MERKLE_SCHEMA, &scc_bytes);
            let scc_hash_hex = hex_encode(&scc_hash_raw);
            let scc_bytes_hex = hex_encode(&scc_bytes);

            let is_recursive = if ordered_names.len() > 1 {
                true
            } else {
                let only = &ordered_names[0];
                fn_callees
                    .get(only)
                    .is_some_and(|edges| edges.iter().any(|e| e == only))
            };

            for (member_idx, mname) in ordered_names.iter().enumerate() {
                let (fn_hash_raw, fn_bytes_hex) = if ordered_names.len() == 1 {
                    (scc_hash_raw, scc_bytes_hex.clone())
                } else {
                    let mut payload = Vec::with_capacity(36);
                    payload.extend_from_slice(&scc_hash_raw);
                    push_u32(&mut payload, try_usize_u32(member_idx, "scc member idx")?);
                    let raw = blake3_domain_raw(SCC_MEMBER_DOMAIN, &payload);
                    (raw, hex_encode(&member_bytes_list[member_idx]))
                };
                let fn_hash_hex = hex_encode(&fn_hash_raw);
                if resolved_fn_raw.len() < module.functions.len() {
                    resolved_fn_raw.insert(mname.clone(), fn_hash_raw);
                }
                if resolved_fn_hex.len() < module.functions.len() {
                    resolved_fn_hex.insert(mname.clone(), fn_hash_hex.clone());
                }
                if fn_entries_map.len() < module.functions.len() {
                    fn_entries_map.insert(
                        mname.clone(),
                        MerkleFnEntry {
                            name: mname.clone(),
                            merkle_hash: fn_hash_hex,
                            scc_hash: scc_hash_hex.clone(),
                            member_idx,
                            canonical_bytes_hex: fn_bytes_hex,
                            alpha_normalized_ir: member_irs[member_idx].clone(),
                            slice_map_instances: member_smaps[member_idx].clone(),
                        },
                    );
                }
            }

            scc_entries.push(MerkleSccEntry {
                scc_hash: scc_hash_hex,
                size: ordered_names.len(),
                is_recursive,
                members: ordered_names,
                canonical_bytes_hex: scc_bytes_hex,
            });
        }
    }

    // Build output function list in module declaration order.
    let mut functions = Vec::with_capacity(module.functions.len());
    for f in &module.functions {
        if let Some(ent) = fn_entries_map.remove(&f.name) {
            functions.push(ent);
        }
    }

    // Build metadata side table (completely excluded from canonical bytes!).
    let mut type_meta = Vec::with_capacity((module.structs.len()).saturating_add(module.enums.len()));
    for s in &module.structs {
        type_meta.push(MerkleTypeMeta {
            name: s.name.clone(),
            kind: "struct".into(),
            line: s.line,
            member_names: s.fields.iter().map(|(n, _)| n.clone()).collect(),
        });
    }
    for e in &module.enums {
        type_meta.push(MerkleTypeMeta {
            name: e.name.clone(),
            kind: "enum".into(),
            line: e.line,
            member_names: e.variants.iter().map(|v| v.name.clone()).collect(),
        });
    }
    let fn_meta: Vec<MerkleFnMeta> = module
        .functions
        .iter()
        .map(|f| MerkleFnMeta {
            name: f.name.clone(),
            line: f.line,
            buf_param_names: f.buf_params.iter().map(|(n, _)| n.clone()).collect(),
            value_param_names: f.value_params.iter().map(|(n, _)| n.clone()).collect(),
        })
        .collect();

    Ok(MerkleModuleReport {
        status: "ok".into(),
        schema: MERKLE_SCHEMA.into(),
        sccs: scc_entries,
        functions,
        types: computed_types.entries,
        metadata_side_table: MerkleMetadataSideTable {
            types: type_meta,
            functions: fn_meta,
        },
    })
}

/// Parses and hashes a `.nssa` source string under `noble-merkle-ssa/v1`.
pub fn hash_nssa_source(nssa_source: &str) -> Result<MerkleModuleReport, String> {
    let module = parse_nssa_module(nssa_source)?;
    hash_parsed_module(&module)
}

/// Returns deterministic cross-implementation canonical byte test vectors for `noble-merkle-ssa/v1`.
pub fn canonical_test_vectors() -> Vec<CanonicalTestVector> {
    let cases = [
        (
            "pure_i64_add_mul",
            "fn f(%a: i64, %b: i64) -> i64 {\n  %t0 = i64.add %a, %b\n  %t1 = i64.mul %t0, 3\n  ret %t1\n}\n",
            "f",
        ),
        (
            "structural_struct_i64",
            "struct A { x: i64 }\nfn get_x(%s: A) -> i64 {\n  %v = struct.get %s, x\n  ret %v\n}\n",
            "get_x",
        ),
        (
            "unique_nominal_meters",
            "unique struct Meters { v: i64 }\nfn unwrap_m(%m: Meters) -> i64 {\n  %x = struct.get %m, v\n  ret %x\n}\n",
            "unwrap_m",
        ),
    ];

    let mut out = Vec::with_capacity(cases.len());
    for (label, src, target) in cases {
        if let Ok(rep) = hash_nssa_source(src) {
            if let Some(f) = rep.functions.iter().find(|x| x.name == target) {
                out.push(CanonicalTestVector {
                    label: label.into(),
                    nssa_source: src.into(),
                    target_name: target.into(),
                    expected_canonical_bytes_hex: f.canonical_bytes_hex.clone(),
                    expected_merkle_hash: f.merkle_hash.clone(),
                });
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::nssa_module::lower_nssa_module_to_llvm;

    #[test]
    fn structural_vs_unique_nominal_type_hashes_and_enforcement() {
        let src = r#"
struct A { x: i64 }
struct B { y: i64 }
unique struct Meters { v: i64 }
unique struct Seconds { v: i64 }
unique "si:distance" struct Dist1 { raw: i64 }
unique "si:distance" struct Dist2 { val: i64 }
enum E1 { Empty, Val(i64) }
enum E2 { NoneTag, SomeTag(i64) }
unique enum U1 { Ok(i64), Err(i64) }
unique enum U2 { Ok(i64), Err(i64) }

fn id_m(%m: Meters) -> Meters { ret %m }
"#;
        let rep = hash_nssa_source(src).unwrap();
        let tmap: BTreeMap<&str, &MerkleTypeEntry> =
            rep.types.iter().map(|t| (t.name.as_str(), t)).collect();

        // Structural types: IDENTICAL hash despite different struct/field/variant names!
        assert_eq!(tmap["A"].type_hash, tmap["B"].type_hash);
        assert_eq!(tmap["A"].canonical_bytes_hex, tmap["B"].canonical_bytes_hex);
        assert!(!tmap["A"].nominal_unique);
        assert_eq!(tmap["E1"].type_hash, tmap["E2"].type_hash);

        // Opt-in `unique` nominal types: PROVABLY DISTINCT hashes!
        assert!(tmap["Meters"].nominal_unique);
        assert!(tmap["Seconds"].nominal_unique);
        assert_ne!(tmap["Meters"].type_hash, tmap["Seconds"].type_hash);
        assert_ne!(tmap["Meters"].type_hash, tmap["A"].type_hash);
        assert_ne!(tmap["U1"].type_hash, tmap["U2"].type_hash);
        assert_ne!(tmap["U1"].type_hash, tmap["E1"].type_hash);

        // Explicit identical salt + identical layout -> identical nominal hash!
        assert_eq!(tmap["Dist1"].type_hash, tmap["Dist2"].type_hash);
        assert_ne!(tmap["Dist1"].type_hash, tmap["Meters"].type_hash);

        // Passing Meters where Seconds is expected MUST fail closed with E_TYPE_MISMATCH!
        let bad_nominal = r#"
unique struct Meters { v: i64 }
unique struct Seconds { v: i64 }
fn take_seconds(%s: Seconds) -> i64 {
  %x = struct.get %s, v
  ret %x
}
fn caller(%x: i64) -> i64 {
  %m = struct.new Meters { v: %x }
  %r = call take_seconds(%m)
  ret %r
}
"#;
        let err =
            lower_nssa_module_to_llvm(bad_nominal, "caller", "bad.nssa", ".", false).unwrap_err();
        assert!(
            err.contains("E_TYPE_MISMATCH"),
            "expected E_TYPE_MISMATCH, got: {err}"
        );

        // Passing structural A to structural B (same structural hash) lowers cleanly!
        let ok_structural = r#"
struct A { x: i64 }
struct B { y: i64 }
fn take_b(%b: B) -> i64 {
  %v = struct.get %b, y
  ret %v
}
fn caller(%x: i64) -> i64 {
  %a = struct.new A { x: %x }
  %r = call take_b(%a)
  ret %r
}
"#;
        let art = lower_nssa_module_to_llvm(ok_structural, "caller", "ok.nssa", ".", false)
            .expect("structural structs with identical hash should compose cleanly");
        assert!(art.zero_alloca_verified);
    }

    #[test]
    fn alpha_invariance_and_instruction_order_sensitivity() {
        let m1 = r#"
// Comment alpha
struct Pair { left: i64, right: i64 }
fn helper_one(%x: i64) -> i64 {
  %a = i64.add %x, 7
  %b = i64.mul %a, 3
  ret %b
}
fn main_one(%p: i64, %q: i64) -> i64 {
  %s = struct.new Pair { left: %p, right: %q }
  %l = struct.get %s, left
  %r = struct.get %s, right
  %h = call helper_one(%l)
  %out = i64.xor %h, %r
  ret %out
}
"#;
        let m2 = r#"
# Different comment style & totally renamed identifiers + whitespace!
struct RenamedStruct { alpha_field: i64, beta_field: i64 }

fn completely_different_helper(%zzz: i64) -> i64 {
  %u0 = i64.add %zzz, 7
  %u1 = i64.mul %u0, 3
  ret %u1
}

fn entry_renamed(%v_first: i64, %v_second: i64) -> i64 {
  %rec = struct.new RenamedStruct { beta_field: %v_second, alpha_field: %v_first }
  %x0 = struct.get %rec, alpha_field
  %x1 = struct.get %rec, beta_field
  %y0 = call completely_different_helper(%x0)
  %res = i64.xor %y0, %x1
  ret %res
}
"#;
        let r1 = hash_nssa_source(m1).unwrap();
        let r2 = hash_nssa_source(m2).unwrap();
        assert_eq!(r1.functions[0].merkle_hash, r2.functions[0].merkle_hash);
        assert_eq!(r1.functions[1].merkle_hash, r2.functions[1].merkle_hash);
        assert_eq!(
            r1.functions[1].canonical_bytes_hex,
            r2.functions[1].canonical_bytes_hex
        );

        // Instruction order MUST be preserved (NO unsafe schedule reordering)!
        let m_reordered = r#"
fn f(%a: i64, %b: i64) -> i64 {
  %t0 = i64.add %a, 1
  %t1 = i64.mul %b, 2
  %r = i64.xor %t0, %t1
  ret %r
}
"#;
        let m_reordered2 = r#"
fn f(%a: i64, %b: i64) -> i64 {
  %t1 = i64.mul %b, 2
  %t0 = i64.add %a, 1
  %r = i64.xor %t0, %t1
  ret %r
}
"#;
        let o1 = hash_nssa_source(m_reordered).unwrap();
        let o2 = hash_nssa_source(m_reordered2).unwrap();
        assert_ne!(o1.functions[0].merkle_hash, o2.functions[0].merkle_hash);
    }

    #[test]
    fn mutual_recursion_tarjan_scc_invariance() {
        let mut1 = r#"
fn is_even(%n: i64) -> i64 {
  %z = i64.eq %n, 0
  %r = if %z {
    yield 1
  } else {
    %m = i64.sub %n, 1
    %c = call is_odd(%m)
    yield %c
  }
  ret %r
}

fn is_odd(%n: i64) -> i64 {
  %z = i64.eq %n, 0
  %r = if %z {
    yield 0
  } else {
    %m = i64.sub %n, 1
    %c = call is_even(%m)
    yield %c
  }
  ret %r
}
"#;
        // Renamed AND swapped declaration order!
        let mut2 = r#"
fn beta_fn(%k: i64) -> i64 {
  %is0 = i64.eq %k, 0
  %ans = if %is0 {
    yield 0
  } else {
    %prev = i64.sub %k, 1
    %sub = call alpha_fn(%prev)
    yield %sub
  }
  ret %ans
}

fn alpha_fn(%k: i64) -> i64 {
  %is0 = i64.eq %k, 0
  %ans = if %is0 {
    yield 1
  } else {
    %prev = i64.sub %k, 1
    %sub = call beta_fn(%prev)
    yield %sub
  }
  ret %ans
}
"#;
        let r1 = hash_nssa_source(mut1).unwrap();
        let r2 = hash_nssa_source(mut2).unwrap();

        assert_eq!(r1.sccs.len(), 1);
        assert_eq!(r1.sccs[0].size, 2);
        assert!(r1.sccs[0].is_recursive);
        assert_eq!(r2.sccs.len(), 1);
        assert_eq!(r2.sccs[0].size, 2);
        assert!(r2.sccs[0].is_recursive);

        // Exact same SCC hash!
        assert_eq!(r1.sccs[0].scc_hash, r2.sccs[0].scc_hash);

        let f1_even = r1.functions.iter().find(|f| f.name == "is_even").unwrap();
        let f1_odd = r1.functions.iter().find(|f| f.name == "is_odd").unwrap();
        let f2_even = r2.functions.iter().find(|f| f.name == "alpha_fn").unwrap();
        let f2_odd = r2.functions.iter().find(|f| f.name == "beta_fn").unwrap();

        assert_eq!(f1_even.scc_hash, f1_odd.scc_hash);
        assert_ne!(f1_even.member_idx, f1_odd.member_idx);
        assert_ne!(f1_even.merkle_hash, f1_odd.merkle_hash);
        assert_eq!(f1_even.merkle_hash, f2_even.merkle_hash);
        assert_eq!(f1_odd.merkle_hash, f2_odd.merkle_hash);
        assert_eq!(f1_even.member_idx, f2_even.member_idx);
        assert_eq!(f1_odd.member_idx, f2_odd.member_idx);
        assert!(f1_even.alpha_normalized_ir.contains("scc_ref("));
    }

    #[test]
    fn call_by_hash_pipe_sugar_and_slice_map_monomorphization() {
        let base = r#"
fn step1(%x: i64) -> i64 {
  %a = i64.xor %x, 165
  %b = i64.mul %a, 3
  ret %b
}
fn step2(%x: i64) -> i64 {
  %c = i64.add %x, 17
  ret %c
}
"#;
        let rep = hash_nssa_source(base).unwrap();
        let h1 = &rep.functions[0].merkle_hash;
        let h2 = &rep.functions[1].merkle_hash;
        let p1 = &h1[..12];
        let p2 = &h2[..12];

        // Pipe sugar + hash-pinned calls MUST hash bit-exact identically to explicit SSA calls!
        let mod_pipe = format!(
            r#"{base}
fn combo(%x: i64) -> i64 {{
  %y = %x |> #{p1} |> #{p2}
  ret %y
}}
"#
        );
        let mod_explicit = format!(
            r#"{base}
fn combo(%x: i64) -> i64 {{
  %t = call step1(%x)
  %y = call step2(%t)
  ret %y
}}
"#
        );
        let rp = hash_nssa_source(&mod_pipe).unwrap();
        let re = hash_nssa_source(&mod_explicit).unwrap();
        assert_eq!(rp.functions[2].merkle_hash, re.functions[2].merkle_hash);

        // Now test slice.map #combo_hash lowering to zero-alloca inline loop!
        let h_combo = &rp.functions[2].merkle_hash[..16];
        let mod_map = format!(
            r#"{mod_pipe}
fn run_map(buf %in_b, buf %out_b, %n: i64) -> i64 {{
  %in_s = slice.view %in_b, 0, %n
  %out_s = slice.view %out_b, 0, %n
  slice.map #{h_combo}, %in_s, %out_s
  %sum = iterate %n (%i, %acc = 0) {{
    %v = slice.load %out_s, %i
    %nx = i64.xor %acc, %v
    yield %nx
  }}
  ret %sum
}}
"#
        );
        let art = lower_nssa_module_to_llvm(&mod_map, "run_map", "map.nssa", ".", false)
            .expect("slice.map #hash + pipe sugar should lower cleanly");
        assert!(art.zero_alloca_verified);
        assert!(art.llvm_audit.passed);
        assert_eq!(art.slice_map_instances.len(), 1);
        assert_eq!(art.slice_map_instances[0].callee, "combo");
        assert!(!art.llvm_x86_64_ir.contains("= alloca "));
        // Verify monomorphized run_map has NO indirect calls and NO call to @combo inside the loop!
        let run_map_def = art
            .llvm_x86_64_ir
            .split("define i64 @run_map(")
            .nth(1)
            .unwrap();
        assert!(!run_map_def.contains("call i64 @combo"));
        assert!(!run_map_def.contains("call i64 @step1"));
        assert!(!run_map_def.contains("call i64 @step2"));

        // Negative control 1: aliasing slice.map MUST fail closed!
        let bad_alias = format!(
            r#"{mod_pipe}
fn bad_map(buf %b0, %n: i64) -> i64 {{
  %s1 = slice.view %b0, 0, %n
  %s2 = slice.view %b0, 0, %n
  slice.map #{h_combo}, %s1, %s2
  ret 0
}}
"#
        );
        assert!(
            lower_nssa_module_to_llvm(&bad_alias, "bad_map", "bad.nssa", ".", false)
                .unwrap_err()
                .contains("E_AFFINE_ALIAS_VIOLATION")
        );

        // Negative control 2: piping linear buffer into pure i64 fn MUST fail closed!
        let bad_pipe_buf = format!(
            r#"{base}
fn bad_pipe(buf %b0) -> i64 {{
  %r = %b0 |> #{p1}
  ret %r
}}
"#
        );
        assert!(
            lower_nssa_module_to_llvm(&bad_pipe_buf, "bad_pipe", "bad.nssa", ".", false)
                .unwrap_err()
                .contains("E_TYPE_MISMATCH")
        );

        // Negative control 3: non-capture-free callee (takes buf) in slice.map MUST fail closed!
        let bad_capture = r#"
fn impure(buf %b, %x: i64) -> i64 {
  %v = buf.load %b, 0
  %r = i64.add %v, %x
  ret %r
}
fn bad_map(buf %a, buf %b, %n: i64) -> i64 {
  %s1 = slice.view %a, 0, %n
  %s2 = slice.view %b, 0, %n
  slice.map impure, %s1, %s2
  ret 0
}
"#;
        assert!(
            lower_nssa_module_to_llvm(bad_capture, "bad_map", "bad.nssa", ".", false)
                .unwrap_err()
                .contains("E_TYPE_MISMATCH")
        );
    }

    #[test]
    fn canonical_vectors_verify_blake3_domain_directly() {
        let vecs = canonical_test_vectors();
        assert_eq!(vecs.len(), 3);
        for v in vecs {
            // Decode hex back to raw bytes and verify BLAKE3("noble-merkle-ssa/v1\0" || bytes)
            assert_eq!(v.expected_canonical_bytes_hex.len() % 2, 0);
            let mut raw = Vec::with_capacity(v.expected_canonical_bytes_hex.len() / 2);
            let hbytes = v.expected_canonical_bytes_hex.as_bytes();
            for pair in hbytes.chunks_exact(2) {
                let s = std::str::from_utf8(pair).unwrap();
                raw.push(u8::from_str_radix(s, 16).unwrap());
            }
            assert!(raw.starts_with(MAGIC_HEADER));
            let recomputed = hex_encode(&blake3_domain_raw(MERKLE_SCHEMA, &raw));
            assert_eq!(
                recomputed, v.expected_merkle_hash,
                "canonical vector `{}` hash mismatch",
                v.label
            );
        }
    }
}
