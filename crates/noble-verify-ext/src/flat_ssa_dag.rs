#![forbid(unsafe_code)]
//! Store-native Flat Hash-Consed Binary SSA DAG (`NFD1` / [`FlatDagArena`]).
//!
//! Strictly `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, ZERO heap `Box` trees inside the
//! flat DAG representation, ZERO `#[allow(...)]`, ZERO `#[cfg(test)]`, ZERO `..` struct
//! wildcards.
//!
//! Covers BOTH:
//! - Canonical first-order refinement expressions, predicates, and [`CanonicalRefinedType`]s
//!   (`refinement_types`).
//! - Canonical StoreWorld SSA statements, entry preconditions, callees, and programs
//!   (`noble_ssa_ast`).
//!
//! Every node is structurally hash-consed via the Verus-verified `#![no_std]` BLAKE3 core
//! (`noble_pcc_elf_core::blake3_core::blake3_hash_domain_nul_payload`) under domain
//! [`FLAT_DAG_NODE_DOMAIN`]. Every child edge enforces strict topological ordering
//! (`child.index() < self_index`) during both arena construction and `NFD1` wire decoding,
//! making cycles structurally unrepresentable.
//!
//! Note: `NFD1` is strictly an IR/store DAG encoding, NOT an executable container format
//! (executable containers remain `.npkg` v3 only).

use alloc::{
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::fmt;

use noble_pcc_elf_core::blake3_core::blake3_hash_domain_nul_payload;
use noble_ssa_ast::{
    ast::{
        Blake3Hex, BuiltinCalleeKind, LoadWidth, MemRegionClass, ResolvedBuiltinCallee,
        ResolvedSwCallee, ResolvedSwImport, ScalarBinOp, StoreWidth, StoreWorldEntryPre,
        StoreWorldSsaProgram, StoreWorldStmt, WritableTableExtent,
    },
    merkle::{compute_store_world_ssa_blake3, StoreWorldHashInputs},
};

use crate::refinement_types::{
    canonicalize_pred_with_binder, CanonCmpOp, CanonFieldBase, CanonRefineExpr, CanonRefinePred,
    CanonicalRefinedType, RefineArithOp, RefineCmpOp, RefineExpr, RefinePred, RefinePrimType,
};

/// Canonical 8-byte wire magic + version prefix for `NFD1` flat hash-consed SSA DAGs
/// (`b"NFD1"` + `1u32` little-endian).
pub const FLAT_DAG_WIRE_MAGIC: &[u8; 8] = b"NFD1\x01\x00\x00\x00";

/// Domain separator for structural hash-consing node digests:
/// `digest(node) = BLAKE3("noble-flat-dag-node/v1" || 0x00 || canonical_node_payload)`.
pub const FLAT_DAG_NODE_DOMAIN: &str = "noble-flat-dag-node/v1";

/// Maximum node count accepted in a single [`FlatDagArena`].
pub const MAX_FLAT_DAG_NODES: usize = 65_536;

/// Maximum serialized `NFD1` payload size in bytes (`4 MiB`).
pub const MAX_FLAT_DAG_BYTES: usize = 4 * 1024 * 1024;

/// Maximum list arity per flat DAG node (e.g., conjuncts, call args, entry-pre entries).
pub const MAX_FLAT_DAG_ARITY: usize = 4_096;

/// Maximum UTF-8 string byte length per flat DAG string leaf.
pub const MAX_FLAT_DAG_STRING_BYTES: usize = 4_096;

/// Maximum recursion depth for refinement expression/predicate AST conversion.
pub const MAX_FLAT_DAG_DEPTH: usize = 256;

/// Maximum expanded tree node count when lifting a shared DAG back to a tree AST
/// (prevents exponential DAG-expansion memory exhaustion).
pub const MAX_FLAT_DAG_TREE_NODES: usize = 262_144;

/// Fail-closed machine-checkable error codes.
pub const E_FLAT_DAG_MAGIC: &str = "E_FLAT_DAG_MAGIC";
pub const E_FLAT_DAG_VERSION: &str = "E_FLAT_DAG_VERSION";
pub const E_FLAT_DAG_CYCLE: &str = "E_FLAT_DAG_CYCLE";
pub const E_FLAT_DAG_TRUNCATED: &str = "E_FLAT_DAG_TRUNCATED";
pub const E_FLAT_DAG_TRAILING_BYTES: &str = "E_FLAT_DAG_TRAILING_BYTES";
pub const E_FLAT_DAG_DIGEST_MISMATCH: &str = "E_FLAT_DAG_DIGEST_MISMATCH";
pub const E_FLAT_DAG_CAPACITY_EXCEEDED: &str = "E_FLAT_DAG_CAPACITY_EXCEEDED";
pub const E_FLAT_DAG_INVALID_TAG: &str = "E_FLAT_DAG_INVALID_TAG";
pub const E_FLAT_DAG_EMPTY: &str = "E_FLAT_DAG_EMPTY";
pub const E_FLAT_DAG_ROOT_TYPE_MISMATCH: &str = "E_FLAT_DAG_ROOT_TYPE_MISMATCH";
pub const E_FLAT_DAG_DUPLICATE_NODE: &str = "E_FLAT_DAG_DUPLICATE_NODE";

const NFD1_MAGIC_PREFIX: &[u8; 4] = b"NFD1";
const NFD1_VERSION_BYTES: &[u8; 4] = b"\x01\x00\x00\x00";

const TAG_EXPR_DEBRUIJN: u8 = 0x01;
const TAG_EXPR_IMM: u8 = 0x02;
const TAG_EXPR_VAR: u8 = 0x03;
const TAG_EXPR_FIELD_REF: u8 = 0x04;
const TAG_EXPR_BINOP: u8 = 0x05;
const TAG_EXPR_BITNOT: u8 = 0x06;
const TAG_PRED_BOOL: u8 = 0x07;
const TAG_PRED_CMP: u8 = 0x08;
const TAG_PRED_NOT: u8 = 0x09;
const TAG_PRED_AND: u8 = 0x0A;
const TAG_PRED_OR: u8 = 0x0B;
const TAG_REFINED_TYPE_ROOT: u8 = 0x0C;

const TAG_SW_NOP: u8 = 0x20;
const TAG_SW_SET_CONST: u8 = 0x21;
const TAG_SW_COPY: u8 = 0x22;
const TAG_SW_BINOP: u8 = 0x23;
const TAG_SW_LOAD: u8 = 0x24;
const TAG_SW_LOAD_BE: u8 = 0x25;
const TAG_SW_STORE: u8 = 0x26;
const TAG_SW_STORE_BE: u8 = 0x27;
const TAG_SW_CALL: u8 = 0x28;
const TAG_SW_CALL_SW: u8 = 0x29;
const TAG_SW_IF_NZ: u8 = 0x2A;
const TAG_SW_FOR_LOOP: u8 = 0x2B;
const TAG_SW_BREAK_IF: u8 = 0x2C;
const TAG_SW_PAIR: u8 = 0x2D;

const TAG_SW_ENTRY_PRE: u8 = 0x30;
const TAG_SW_BUILTIN_CALLEE: u8 = 0x31;
const TAG_SW_CALLEE: u8 = 0x32;
const TAG_SW_IMPORT: u8 = 0x33;
const TAG_SW_PROG_ROOT: u8 = 0x34;

/// Fail-closed error returned by flat DAG construction, wire decoding, and AST reconstruction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlatDagError {
    pub code: &'static str,
    pub message: String,
}

impl FlatDagError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for FlatDagError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for FlatDagError {}

/// Unforgeable private-field arena node index (`0..node_count`).
///
/// ```compile_fail,E0451
/// use noble_verify_ext::flat_ssa_dag::DagNodeId;
/// let _forged = DagNodeId { 0: 0 };
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DagNodeId(u32);

impl DagNodeId {
    #[must_use]
    pub const fn index(self) -> u32 {
        self.0
    }
}

/// Unforgeable private-field 32-byte BLAKE3 structural digest of a [`FlatDagNode`].
///
/// ```compile_fail,E0451
/// use noble_verify_ext::flat_ssa_dag::DagDigest;
/// let _forged = DagDigest { 0: [0u8; 32] };
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DagDigest([u8; 32]);

impl DagDigest {
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    #[must_use]
    pub fn to_hex(&self) -> String {
        Blake3Hex::from_digest_bytes(&self.0).as_str().to_string()
    }
}

impl fmt::Display for DagDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_hex())
    }
}

/// Flat POD writable-table extent descriptor mirroring [`WritableTableExtent`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FlatWritableTableExtent {
    pub ptr_arg: u32,
    pub cap_arg: u32,
    pub elem_stride: u64,
    pub max_cap: u64,
}

/// Flat, `Box`-free DAG node covering canonical refinement types AND StoreWorld SSA programs.
///
/// Every child link is a topologically-ordered [`DagNodeId`] (`child.index() < self_index`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FlatDagNode {
    // --- Canonical refinement expressions, predicates, and root ---
    ExprDeBruijn(u32),
    ExprImm(u64),
    ExprVar(String),
    ExprFieldRef {
        base: CanonFieldBase,
        field: String,
    },
    ExprBinOp {
        op: RefineArithOp,
        lhs: DagNodeId,
        rhs: DagNodeId,
    },
    ExprBitNot(DagNodeId),
    PredBool(bool),
    PredCmp {
        op: CanonCmpOp,
        lhs: DagNodeId,
        rhs: DagNodeId,
    },
    PredNot(DagNodeId),
    PredAnd(Vec<DagNodeId>),
    PredOr(Vec<DagNodeId>),
    RefinedTypeRoot {
        base_prim: RefinePrimType,
        pred: DagNodeId,
    },

    // --- StoreWorld SSA statements (all 14 variants of `StoreWorldStmt`, zero `Box`) ---
    SwNop,
    SwSetConst {
        dst: u32,
        imm: u64,
    },
    SwCopy {
        dst: u32,
        src: u32,
    },
    SwBinOp {
        op: ScalarBinOp,
        dst: u32,
        lhs: u32,
        rhs: u32,
    },
    SwLoad {
        rc: MemRegionClass,
        width: LoadWidth,
        dst: u32,
        base: u32,
        idx: u32,
    },
    SwLoadBE {
        rc: MemRegionClass,
        width: LoadWidth,
        dst: u32,
        base: u32,
        idx: u32,
    },
    SwStore {
        rc: MemRegionClass,
        width: StoreWidth,
        base: u32,
        idx: u32,
        val: u32,
    },
    SwStoreBE {
        rc: MemRegionClass,
        width: StoreWidth,
        base: u32,
        idx: u32,
        val: u32,
    },
    SwCall {
        dst: u32,
        callee_idx: u32,
        callee_hash: [u8; 32],
        args: Vec<u32>,
    },
    SwCallSW {
        dst: u32,
        callee_idx: u32,
        callee_hash: [u8; 32],
        args: Vec<u32>,
    },
    SwIfNz {
        cond: u32,
        then_body: DagNodeId,
        else_body: DagNodeId,
    },
    SwForLoop {
        count_slot: u32,
        iter_slot: u32,
        body: DagNodeId,
    },
    SwBreakIf {
        cond_slot: u32,
    },
    SwPair {
        first: DagNodeId,
        second: DagNodeId,
    },

    // --- StoreWorld preconditions, callees, imports, and alpha-canonical program root ---
    SwEntryPre {
        readable_const: Vec<(u32, u64)>,
        writable_const: Vec<(u32, u64)>,
        readable_slices: Vec<(u32, u32, u64)>,
        writable_tables: Vec<FlatWritableTableExtent>,
        arg_bounds: Vec<(u32, u64, u64)>,
        has_world_token: bool,
    },
    SwBuiltinCallee {
        callee_idx: u32,
        arity: u32,
        static_stack_bytes: u32,
        builtin_kind: BuiltinCalleeKind,
        ssa_blake3: [u8; 32],
        raw_text_blake3: [u8; 32],
    },
    SwCallee {
        callee_idx: u32,
        depth: u32,
        arity: u32,
        static_stack_bytes: u32,
        ssa_blake3: [u8; 32],
        raw_text_blake3: [u8; 32],
        entry_pre: DagNodeId,
    },
    SwImport {
        callee_idx: u32,
        depth: u32,
        arity: u32,
        static_stack_bytes: u32,
        import_id: [u8; 32],
        entry_pre: DagNodeId,
    },
    StoreWorldProgRoot {
        arity: u32,
        num_slots: u32,
        frame_bytes: u32,
        ret_slot: u32,
        body: DagNodeId,
        entry_pre: DagNodeId,
        callees: Vec<DagNodeId>,
        sw_callees: Vec<DagNodeId>,
        sw_imports: Vec<DagNodeId>,
    },
}

/// Losslessly reconstructed alpha-canonical StoreWorld SSA program lifted from [`FlatDagArena`].
///
/// Mirrors every canonical semantic field of [`StoreWorldSsaProgram`] hashed by
/// [`compute_store_world_ssa_blake3`], preserving exact `body`, `entry_pre`, callees, and
/// bit-identical `canonical_ssa_blake3`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReconstructedStoreWorldProg {
    pub arity: usize,
    pub num_slots: usize,
    pub frame_bytes: usize,
    pub ret_slot: usize,
    pub body: StoreWorldStmt,
    pub entry_pre: StoreWorldEntryPre,
    pub callees: Vec<ResolvedBuiltinCallee>,
    pub sw_callees: Vec<ResolvedSwCallee>,
    pub sw_imports: Vec<ResolvedSwImport>,
}

impl ReconstructedStoreWorldProg {
    #[must_use]
    pub fn hash_inputs(&self) -> StoreWorldHashInputs<'_> {
        StoreWorldHashInputs {
            arity: self.arity,
            num_slots: self.num_slots,
            frame_bytes: self.frame_bytes,
            ret_slot: self.ret_slot,
            body: &self.body,
            entry_pre: &self.entry_pre,
            callees: self.callees.as_slice(),
            sw_callees: self.sw_callees.as_slice(),
            sw_imports: self.sw_imports.as_slice(),
        }
    }

    pub fn canonical_ssa_blake3(&self) -> Result<Blake3Hex, FlatDagError> {
        compute_store_world_ssa_blake3(self.hash_inputs())
            .map_err(|e| FlatDagError::new(E_FLAT_DAG_DIGEST_MISMATCH, e.to_string()))
    }
}

/// Unforgeable structurally hash-consed, topologically acyclic flat DAG arena (`NFD1`).
///
/// ```compile_fail,E0451
/// use std::collections::BTreeMap;
/// use noble_verify_ext::flat_ssa_dag::{DagDigest, DagNodeId, FlatDagArena};
/// fn forge(root: DagNodeId, root_digest: DagDigest) -> FlatDagArena {
///     FlatDagArena {
///         nodes: Vec::new(),
///         digests: Vec::new(),
///         intern: BTreeMap::new(),
///         root,
///         root_digest,
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlatDagArena {
    nodes: Vec<FlatDagNode>,
    digests: Vec<DagDigest>,
    intern: BTreeMap<DagDigest, DagNodeId>,
    root: DagNodeId,
    root_digest: DagDigest,
}

impl FlatDagArena {
    #[must_use]
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    #[must_use]
    pub fn nodes(&self) -> &[FlatDagNode] {
        self.nodes.as_slice()
    }

    #[must_use]
    pub fn node(&self, id: DagNodeId) -> Option<&FlatDagNode> {
        self.nodes.get(id.0 as usize)
    }

    #[must_use]
    pub fn digest_of(&self, id: DagNodeId) -> Option<DagDigest> {
        self.digests.get(id.0 as usize).copied()
    }

    #[must_use]
    pub const fn root(&self) -> DagNodeId {
        self.root
    }

    #[must_use]
    pub const fn root_digest(&self) -> DagDigest {
        self.root_digest
    }

    /// Lower a [`CanonicalRefinedType`] into a structurally hash-consed [`FlatDagArena`].
    pub fn from_canonical_refined_type(ty: &CanonicalRefinedType) -> Result<Self, FlatDagError> {
        let mut builder = DagBuilder::new();
        let pred = builder.intern_canon_pred(ty.canon_pred(), 0)?;
        let root = builder.intern_node(FlatDagNode::RefinedTypeRoot {
            base_prim: ty.base_prim(),
            pred,
        })?;
        builder.finish(root)
    }

    /// Lower a standalone [`CanonRefinePred`] into a structurally hash-consed [`FlatDagArena`].
    pub fn from_canon_refine_pred(pred: &CanonRefinePred) -> Result<Self, FlatDagError> {
        let mut builder = DagBuilder::new();
        let root = builder.intern_canon_pred(pred, 0)?;
        builder.finish(root)
    }

    /// Lower a [`StoreWorldSsaProgram`] into an alpha-canonical, structurally hash-consed
    /// [`FlatDagArena`] (zero `Box` trees, iterative post-order traversal).
    pub fn from_store_world_prog(prog: &StoreWorldSsaProgram) -> Result<Self, FlatDagError> {
        let mut builder = DagBuilder::new();
        let body = builder.intern_sw_stmt(prog.body())?;
        let entry_pre = builder.intern_sw_entry_pre(prog.entry_pre())?;

        let mut callees = Vec::with_capacity(prog.callees().len());
        for c in prog.callees() {
            let id = builder.intern_node(FlatDagNode::SwBuiltinCallee {
                callee_idx: checked_u32(c.callee_idx, "callee_idx")?,
                arity: checked_u32(c.arity, "callee_arity")?,
                static_stack_bytes: checked_u32(c.static_stack_bytes, "static_stack_bytes")?,
                builtin_kind: c.builtin_kind,
                ssa_blake3: hex_to_bytes32(&c.ssa_blake3)?,
                raw_text_blake3: hex_to_bytes32(&c.raw_text_blake3)?,
            })?;
            callees.push(id);
        }

        let mut sw_callees = Vec::with_capacity(prog.sw_callees().len());
        for c in prog.sw_callees() {
            let cep = builder.intern_sw_entry_pre(&c.entry_pre)?;
            let id = builder.intern_node(FlatDagNode::SwCallee {
                callee_idx: checked_u32(c.callee_idx, "sw_callee_idx")?,
                depth: checked_u32(c.depth, "sw_callee_depth")?,
                arity: checked_u32(c.arity, "sw_callee_arity")?,
                static_stack_bytes: checked_u32(c.static_stack_bytes, "sw_callee_stack")?,
                ssa_blake3: hex_to_bytes32(&c.ssa_blake3)?,
                raw_text_blake3: hex_to_bytes32(&c.raw_text_blake3)?,
                entry_pre: cep,
            })?;
            sw_callees.push(id);
        }

        let mut sw_imports = Vec::with_capacity(prog.sw_imports().len());
        for imp in prog.sw_imports() {
            let iep = builder.intern_sw_entry_pre(&imp.entry_pre)?;
            let id = builder.intern_node(FlatDagNode::SwImport {
                callee_idx: checked_u32(imp.callee_idx, "sw_import_idx")?,
                depth: checked_u32(imp.depth, "sw_import_depth")?,
                arity: checked_u32(imp.arity, "sw_import_arity")?,
                static_stack_bytes: checked_u32(imp.static_stack_bytes, "sw_import_stack")?,
                import_id: hex_to_bytes32(&imp.import_id_hex)?,
                entry_pre: iep,
            })?;
            sw_imports.push(id);
        }

        check_cap(callees.len(), MAX_FLAT_DAG_ARITY, "callees")?;
        check_cap(sw_callees.len(), MAX_FLAT_DAG_ARITY, "sw_callees")?;
        check_cap(sw_imports.len(), MAX_FLAT_DAG_ARITY, "sw_imports")?;

        let root = builder.intern_node(FlatDagNode::StoreWorldProgRoot {
            arity: checked_u32(prog.arity(), "arity")?,
            num_slots: checked_u32(prog.num_slots(), "num_slots")?,
            frame_bytes: checked_u32(prog.frame_bytes(), "frame_bytes")?,
            ret_slot: checked_u32(prog.ret_slot(), "ret_slot")?,
            body,
            entry_pre,
            callees,
            sw_callees,
            sw_imports,
        })?;
        builder.finish(root)
    }

    /// Lower a standalone [`StoreWorldStmt`] into a structurally hash-consed [`FlatDagArena`].
    pub fn from_store_world_stmt(stmt: &StoreWorldStmt) -> Result<Self, FlatDagError> {
        let mut builder = DagBuilder::new();
        let root = builder.intern_sw_stmt(stmt)?;
        builder.finish(root)
    }

    /// Reconstruct the [`CanonicalRefinedType`] rooted in this arena (lossless round-trip with
    /// bit-identical `refine_type_id()`).
    pub fn to_canonical_refined_type(&self) -> Result<CanonicalRefinedType, FlatDagError> {
        let FlatDagNode::RefinedTypeRoot { base_prim, pred } = self.node_at(self.root)? else {
            return Err(mismatch_err("arena root is not a RefinedTypeRoot node"));
        };
        let mut budget = MAX_FLAT_DAG_TREE_NODES;
        let canon_pred = self.lift_canon_pred(*pred, 0, &mut budget)?;
        let mut allowed_vars = BTreeSet::new();
        let surface_pred = canon_pred_to_surface(&canon_pred, &mut allowed_vars)?;
        let rebuilt = canonicalize_pred_with_binder(*base_prim, &surface_pred, None, &allowed_vars)
            .map_err(|e| FlatDagError::new(E_FLAT_DAG_ROOT_TYPE_MISMATCH, e.to_string()))?;
        if rebuilt.canon_pred() != &canon_pred {
            return Err(mismatch_err(
                "RefinedTypeRoot predicate is not in canonical normal form",
            ));
        }
        Ok(rebuilt)
    }

    /// Reconstruct a standalone [`CanonRefinePred`] rooted in this arena.
    pub fn to_canon_refine_pred(&self) -> Result<CanonRefinePred, FlatDagError> {
        let mut budget = MAX_FLAT_DAG_TREE_NODES;
        self.lift_canon_pred(self.root, 0, &mut budget)
    }

    /// Reconstruct a standalone [`StoreWorldStmt`] rooted in this arena.
    pub fn to_store_world_stmt(&self) -> Result<StoreWorldStmt, FlatDagError> {
        let mut budget = MAX_FLAT_DAG_TREE_NODES;
        self.lift_sw_stmt(self.root, &mut budget)
    }

    /// Reconstruct the [`ReconstructedStoreWorldProg`] rooted in this arena (lossless round-trip
    /// with bit-identical `canonical_ssa_blake3`).
    pub fn to_store_world_prog(&self) -> Result<ReconstructedStoreWorldProg, FlatDagError> {
        let FlatDagNode::StoreWorldProgRoot {
            arity,
            num_slots,
            frame_bytes,
            ret_slot,
            body,
            entry_pre,
            callees,
            sw_callees,
            sw_imports,
        } = self.node_at(self.root)?
        else {
            return Err(mismatch_err("arena root is not a StoreWorldProgRoot node"));
        };

        let mut budget = MAX_FLAT_DAG_TREE_NODES;
        let stmt = self.lift_sw_stmt(*body, &mut budget)?;
        let ep = self.lift_sw_entry_pre(*entry_pre)?;

        let mut out_callees = Vec::with_capacity(callees.len());
        for &cid in callees {
            let FlatDagNode::SwBuiltinCallee {
                callee_idx,
                arity: c_arity,
                static_stack_bytes,
                builtin_kind,
                ssa_blake3,
                raw_text_blake3,
            } = self.node_at(cid)?
            else {
                return Err(mismatch_err("callee child is not SwBuiltinCallee"));
            };
            out_callees.push(ResolvedBuiltinCallee {
                callee_idx: *callee_idx as usize,
                arity: *c_arity as usize,
                static_stack_bytes: *static_stack_bytes as usize,
                builtin_kind: *builtin_kind,
                canonical_name: builtin_kind_canonical_name(*builtin_kind).to_string(),
                ssa_blake3: Blake3Hex::from_digest_bytes(ssa_blake3),
                raw_text_blake3: Blake3Hex::from_digest_bytes(raw_text_blake3),
            });
        }

        let mut out_sw_callees = Vec::with_capacity(sw_callees.len());
        for &cid in sw_callees {
            let FlatDagNode::SwCallee {
                callee_idx,
                depth,
                arity: c_arity,
                static_stack_bytes,
                ssa_blake3,
                raw_text_blake3,
                entry_pre: cep_id,
            } = self.node_at(cid)?
            else {
                return Err(mismatch_err("sw_callee child is not SwCallee"));
            };
            let cep = self.lift_sw_entry_pre(*cep_id)?;
            out_sw_callees.push(ResolvedSwCallee {
                callee_idx: *callee_idx as usize,
                depth: *depth as usize,
                arity: *c_arity as usize,
                static_stack_bytes: *static_stack_bytes as usize,
                canonical_name: String::new(),
                ssa_blake3: Blake3Hex::from_digest_bytes(ssa_blake3),
                raw_text_blake3: Blake3Hex::from_digest_bytes(raw_text_blake3),
                entry_pre: cep,
            });
        }

        let mut out_sw_imports = Vec::with_capacity(sw_imports.len());
        for &cid in sw_imports {
            let FlatDagNode::SwImport {
                callee_idx,
                depth,
                arity: c_arity,
                static_stack_bytes,
                import_id,
                entry_pre: iep_id,
            } = self.node_at(cid)?
            else {
                return Err(mismatch_err("sw_import child is not SwImport"));
            };
            let iep = self.lift_sw_entry_pre(*iep_id)?;
            out_sw_imports.push(ResolvedSwImport {
                callee_idx: *callee_idx as usize,
                depth: *depth as usize,
                arity: *c_arity as usize,
                static_stack_bytes: *static_stack_bytes as usize,
                diagnostic_label: String::new(),
                import_id_hex: Blake3Hex::from_digest_bytes(import_id),
                entry_pre: iep,
            });
        }

        Ok(ReconstructedStoreWorldProg {
            arity: *arity as usize,
            num_slots: *num_slots as usize,
            frame_bytes: *frame_bytes as usize,
            ret_slot: *ret_slot as usize,
            body: stmt,
            entry_pre: ep,
            callees: out_callees,
            sw_callees: out_sw_callees,
            sw_imports: out_sw_imports,
        })
    }

    /// Encode this arena into canonical `NFD1` binary wire format.
    pub fn encode_nfd1(&self) -> Result<Vec<u8>, FlatDagError> {
        check_non_empty(self.nodes.len(), "encode FlatDagArena")?;
        check_cap(self.nodes.len(), MAX_FLAT_DAG_NODES, "node_count")?;
        let node_count = checked_u32(self.nodes.len(), "node_count")?;
        let cap = 48usize.saturating_add(self.nodes.len().saturating_mul(16));
        let mut out = Vec::with_capacity(cap);
        out.extend_from_slice(FLAT_DAG_WIRE_MAGIC);
        write_u32(&mut out, node_count);
        write_u32(&mut out, self.root.0);
        out.extend_from_slice(&self.root_digest.0);

        for (idx, node) in self.nodes.iter().enumerate() {
            let self_idx = checked_u32(idx, "node_idx")?;
            write_node_body(node, ChildEncodeMode::WireIds(self_idx), &mut out)?;
            check_cap(out.len(), MAX_FLAT_DAG_BYTES, "nfd1_bytes")?;
        }
        Ok(out)
    }

    /// Decode and cryptographically verify an `NFD1` binary wire payload fail-closed.
    ///
    /// Enforces exact magic/version, bounded capacities, strict topological acyclicity
    /// (`child_id < self_index`), canonical hash-consed uniqueness, zero trailing bytes,
    /// bottom-up BLAKE3 root digest parity, and full reachability from `root`.
    pub fn decode_nfd1(bytes: &[u8]) -> Result<Self, FlatDagError> {
        check_cap(bytes.len(), MAX_FLAT_DAG_BYTES, "nfd1_input_bytes")?;
        let mut cur = Cursor::new(bytes);
        if &cur.read_array::<4>()? != NFD1_MAGIC_PREFIX {
            return Err(FlatDagError::new(
                E_FLAT_DAG_MAGIC,
                "invalid NFD1 magic prefix",
            ));
        }
        if &cur.read_array::<4>()? != NFD1_VERSION_BYTES {
            return Err(FlatDagError::new(
                E_FLAT_DAG_VERSION,
                "unsupported NFD1 wire version",
            ));
        }
        let node_count_u32 = cur.read_u32()?;
        let root_raw = cur.read_u32()?;
        let declared_root_digest = cur.read_array::<32>()?;

        let node_count = node_count_u32 as usize;
        check_non_empty(node_count, "NFD1 node_count")?;
        check_cap(node_count, MAX_FLAT_DAG_NODES, "NFD1 node_count")?;
        check_topological_index(root_raw, node_count_u32, "root")?;

        let initial_cap = node_count.min(cur.remaining());
        let mut nodes: Vec<FlatDagNode> = Vec::with_capacity(initial_cap);
        let mut digests: Vec<DagDigest> = Vec::with_capacity(initial_cap);
        let mut intern: BTreeMap<DagDigest, DagNodeId> = BTreeMap::new();

        for idx in 0..node_count_u32 {
            let node = read_node_body(&mut cur, idx)?;
            let digest = compute_node_digest(&node, digests.as_slice(), idx)?;
            if intern.contains_key(&digest) {
                return Err(FlatDagError::new(
                    E_FLAT_DAG_DUPLICATE_NODE,
                    format!("non-canonical duplicate hash-consed node at index {idx}"),
                ));
            }
            nodes.push(node);
            digests.push(digest);
            intern.insert(digest, DagNodeId(idx));
        }

        if cur.remaining() != 0 {
            return Err(FlatDagError::new(
                E_FLAT_DAG_TRAILING_BYTES,
                format!("NFD1 payload has {} trailing bytes", cur.remaining()),
            ));
        }

        let root = DagNodeId(root_raw);
        let computed_root_digest = digests[root_raw as usize];
        if computed_root_digest.0 != declared_root_digest {
            return Err(FlatDagError::new(
                E_FLAT_DAG_DIGEST_MISMATCH,
                "NFD1 declared root digest does not match bottom-up BLAKE3 computation",
            ));
        }

        verify_all_nodes_reachable(nodes.as_slice(), root_raw)?;

        Ok(Self {
            nodes,
            digests,
            intern,
            root,
            root_digest: computed_root_digest,
        })
    }

    fn node_at(&self, id: DagNodeId) -> Result<&FlatDagNode, FlatDagError> {
        self.nodes.get(id.0 as usize).ok_or_else(|| {
            FlatDagError::new(
                E_FLAT_DAG_CYCLE,
                format!("node index {} out of arena bounds", id.0),
            )
        })
    }

    fn lift_canon_expr(
        &self,
        id: DagNodeId,
        depth: usize,
        budget: &mut usize,
    ) -> Result<CanonRefineExpr, FlatDagError> {
        consume_tree_budget(budget)?;
        check_cap(depth, MAX_FLAT_DAG_DEPTH, "refine_expr_depth")?;
        let next_d = depth.saturating_add(1);
        match self.node_at(id)? {
            FlatDagNode::ExprDeBruijn(k) => Ok(CanonRefineExpr::DeBruijn(*k)),
            FlatDagNode::ExprImm(v) => Ok(CanonRefineExpr::Imm(*v)),
            FlatDagNode::ExprVar(name) => Ok(CanonRefineExpr::Var(name.clone())),
            FlatDagNode::ExprFieldRef { base, field } => Ok(CanonRefineExpr::FieldRef {
                base: base.clone(),
                field: field.clone(),
            }),
            FlatDagNode::ExprBinOp { op, lhs, rhs } => Ok(CanonRefineExpr::BinOp {
                op: *op,
                lhs: Box::new(self.lift_canon_expr(*lhs, next_d, budget)?),
                rhs: Box::new(self.lift_canon_expr(*rhs, next_d, budget)?),
            }),
            FlatDagNode::ExprBitNot(inner) => Ok(CanonRefineExpr::BitNot(Box::new(
                self.lift_canon_expr(*inner, next_d, budget)?,
            ))),
            _ => Err(mismatch_err("node is not a refinement expression node")),
        }
    }

    fn lift_canon_pred(
        &self,
        id: DagNodeId,
        depth: usize,
        budget: &mut usize,
    ) -> Result<CanonRefinePred, FlatDagError> {
        consume_tree_budget(budget)?;
        check_cap(depth, MAX_FLAT_DAG_DEPTH, "refine_pred_depth")?;
        let next_d = depth.saturating_add(1);
        match self.node_at(id)? {
            FlatDagNode::PredBool(b) => Ok(CanonRefinePred::BoolLit(*b)),
            FlatDagNode::PredCmp { op, lhs, rhs } => Ok(CanonRefinePred::Cmp {
                op: *op,
                lhs: self.lift_canon_expr(*lhs, next_d, budget)?,
                rhs: self.lift_canon_expr(*rhs, next_d, budget)?,
            }),
            FlatDagNode::PredNot(inner) => Ok(CanonRefinePred::Not(Box::new(
                self.lift_canon_pred(*inner, next_d, budget)?,
            ))),
            FlatDagNode::PredAnd(items) => {
                let lifted = self.lift_pred_list(items, next_d, budget)?;
                Ok(CanonRefinePred::And(lifted))
            }
            FlatDagNode::PredOr(items) => {
                let lifted = self.lift_pred_list(items, next_d, budget)?;
                Ok(CanonRefinePred::Or(lifted))
            }
            _ => Err(mismatch_err("node is not a refinement predicate node")),
        }
    }

    fn lift_pred_list(
        &self,
        items: &[DagNodeId],
        next_d: usize,
        budget: &mut usize,
    ) -> Result<Vec<CanonRefinePred>, FlatDagError> {
        let mut out = Vec::with_capacity(items.len());
        for &child in items {
            out.push(self.lift_canon_pred(child, next_d, budget)?);
        }
        Ok(out)
    }

    fn lift_sw_entry_pre(&self, id: DagNodeId) -> Result<StoreWorldEntryPre, FlatDagError> {
        let FlatDagNode::SwEntryPre {
            readable_const,
            writable_const,
            readable_slices,
            writable_tables,
            arg_bounds,
            has_world_token,
        } = self.node_at(id)?
        else {
            return Err(mismatch_err("node is not a SwEntryPre node"));
        };
        Ok(StoreWorldEntryPre {
            readable_const: readable_const
                .iter()
                .map(|&(a, n)| (a as usize, n))
                .collect(),
            writable_const: writable_const
                .iter()
                .map(|&(a, n)| (a as usize, n))
                .collect(),
            readable_slices: readable_slices
                .iter()
                .map(|&(p, l, m)| (p as usize, l as usize, m))
                .collect(),
            writable_tables: writable_tables
                .iter()
                .map(|t| WritableTableExtent {
                    ptr_arg: t.ptr_arg as usize,
                    cap_arg: t.cap_arg as usize,
                    elem_stride: t.elem_stride,
                    max_cap: t.max_cap,
                })
                .collect(),
            arg_bounds: arg_bounds
                .iter()
                .map(|&(a, lo, hi)| (a as usize, lo, hi))
                .collect(),
            has_world_token: *has_world_token,
        })
    }

    fn lift_sw_stmt(
        &self,
        root_id: DagNodeId,
        budget: &mut usize,
    ) -> Result<StoreWorldStmt, FlatDagError> {
        enum LiftFrame {
            Visit(DagNodeId),
            BuildIfNz(usize),
            BuildForLoop(usize, usize),
            BuildPair,
        }

        let mut stack: Vec<LiftFrame> = vec![LiftFrame::Visit(root_id)];
        let mut values: Vec<StoreWorldStmt> = Vec::new();

        while let Some(frame) = stack.pop() {
            match frame {
                LiftFrame::Visit(id) => {
                    consume_tree_budget(budget)?;
                    match self.node_at(id)? {
                        FlatDagNode::SwIfNz {
                            cond,
                            then_body,
                            else_body,
                        } => {
                            stack.push(LiftFrame::BuildIfNz(*cond as usize));
                            stack.push(LiftFrame::Visit(*else_body));
                            stack.push(LiftFrame::Visit(*then_body));
                        }
                        FlatDagNode::SwForLoop {
                            count_slot,
                            iter_slot,
                            body,
                        } => {
                            stack.push(LiftFrame::BuildForLoop(
                                *count_slot as usize,
                                *iter_slot as usize,
                            ));
                            stack.push(LiftFrame::Visit(*body));
                        }
                        FlatDagNode::SwPair { first, second } => {
                            stack.push(LiftFrame::BuildPair);
                            stack.push(LiftFrame::Visit(*second));
                            stack.push(LiftFrame::Visit(*first));
                        }
                        leaf => values.push(lift_leaf_sw_stmt(leaf)?),
                    }
                }
                LiftFrame::BuildIfNz(cond) => {
                    let else_body = pop_value(&mut values, "IfNz else")?;
                    let then_body = pop_value(&mut values, "IfNz then")?;
                    values.push(StoreWorldStmt::IfNz {
                        cond,
                        then_body: Box::new(then_body),
                        else_body: Box::new(else_body),
                    });
                }
                LiftFrame::BuildForLoop(count_slot, iter_slot) => {
                    let body = pop_value(&mut values, "ForLoop body")?;
                    values.push(StoreWorldStmt::ForLoop {
                        count_slot,
                        iter_slot,
                        body: Box::new(body),
                    });
                }
                LiftFrame::BuildPair => {
                    let second = pop_value(&mut values, "Pair second")?;
                    let first = pop_value(&mut values, "Pair first")?;
                    values.push(StoreWorldStmt::Pair(Box::new(first), Box::new(second)));
                }
            }
        }

        pop_single_root(&mut values, "StoreWorldStmt lift")
    }
}

fn lift_leaf_sw_stmt(node: &FlatDagNode) -> Result<StoreWorldStmt, FlatDagError> {
    match node {
        FlatDagNode::SwNop => Ok(StoreWorldStmt::Nop),
        FlatDagNode::SwSetConst { dst, imm } => Ok(StoreWorldStmt::SetConst {
            dst: *dst as usize,
            imm: *imm,
        }),
        FlatDagNode::SwCopy { dst, src } => Ok(StoreWorldStmt::Copy {
            dst: *dst as usize,
            src: *src as usize,
        }),
        FlatDagNode::SwBinOp { op, dst, lhs, rhs } => Ok(StoreWorldStmt::BinOp {
            op: *op,
            dst: *dst as usize,
            lhs: *lhs as usize,
            rhs: *rhs as usize,
        }),
        FlatDagNode::SwLoad {
            rc,
            width,
            dst,
            base,
            idx,
        } => Ok(build_sw_load(
            false,
            *rc,
            *width,
            [*dst as usize, *base as usize, *idx as usize],
        )),
        FlatDagNode::SwLoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => Ok(build_sw_load(
            true,
            *rc,
            *width,
            [*dst as usize, *base as usize, *idx as usize],
        )),
        FlatDagNode::SwStore {
            rc,
            width,
            base,
            idx,
            val,
        } => Ok(build_sw_store(
            false,
            *rc,
            *width,
            [*base as usize, *idx as usize, *val as usize],
        )),
        FlatDagNode::SwStoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => Ok(build_sw_store(
            true,
            *rc,
            *width,
            [*base as usize, *idx as usize, *val as usize],
        )),
        FlatDagNode::SwCall {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => Ok(build_sw_call(
            false,
            *dst as usize,
            *callee_idx as usize,
            Blake3Hex::from_digest_bytes(callee_hash),
            args.iter().map(|&a| a as usize).collect(),
        )),
        FlatDagNode::SwCallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => Ok(build_sw_call(
            true,
            *dst as usize,
            *callee_idx as usize,
            Blake3Hex::from_digest_bytes(callee_hash),
            args.iter().map(|&a| a as usize).collect(),
        )),
        FlatDagNode::SwBreakIf { cond_slot } => Ok(StoreWorldStmt::BreakIf {
            cond_slot: *cond_slot as usize,
        }),
        _ => Err(mismatch_err("node is not a StoreWorldStmt leaf")),
    }
}

fn build_sw_load(
    is_be: bool,
    rc: MemRegionClass,
    width: LoadWidth,
    s: [usize; 3],
) -> StoreWorldStmt {
    if is_be {
        StoreWorldStmt::LoadBE {
            rc,
            width,
            dst: s[0],
            base: s[1],
            idx: s[2],
        }
    } else {
        StoreWorldStmt::Load {
            rc,
            width,
            dst: s[0],
            base: s[1],
            idx: s[2],
        }
    }
}

fn build_sw_store(
    is_be: bool,
    rc: MemRegionClass,
    width: StoreWidth,
    s: [usize; 3],
) -> StoreWorldStmt {
    if is_be {
        StoreWorldStmt::StoreBE {
            rc,
            width,
            base: s[0],
            idx: s[1],
            val: s[2],
        }
    } else {
        StoreWorldStmt::Store {
            rc,
            width,
            base: s[0],
            idx: s[1],
            val: s[2],
        }
    }
}

fn build_sw_call(
    is_sw: bool,
    dst: usize,
    callee_idx: usize,
    callee_hash: Blake3Hex,
    args: Vec<usize>,
) -> StoreWorldStmt {
    if is_sw {
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        }
    } else {
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        }
    }
}

/// Count tree AST nodes in a [`CanonRefinePred`] (for comparing against deduplicated DAG node count).
#[must_use]
pub fn count_canon_pred_tree_nodes(pred: &CanonRefinePred) -> usize {
    fn count_expr(expr: &CanonRefineExpr) -> usize {
        match expr {
            CanonRefineExpr::DeBruijn(_)
            | CanonRefineExpr::Imm(_)
            | CanonRefineExpr::Var(_)
            | CanonRefineExpr::FieldRef { base: _, field: _ } => 1,
            CanonRefineExpr::BinOp { op: _, lhs, rhs } => 1usize
                .saturating_add(count_expr(lhs))
                .saturating_add(count_expr(rhs)),
            CanonRefineExpr::BitNot(inner) => 1usize.saturating_add(count_expr(inner)),
        }
    }
    match pred {
        CanonRefinePred::BoolLit(_) => 1,
        CanonRefinePred::Cmp { op: _, lhs, rhs } => 1usize
            .saturating_add(count_expr(lhs))
            .saturating_add(count_expr(rhs)),
        CanonRefinePred::Not(inner) => 1usize.saturating_add(count_canon_pred_tree_nodes(inner)),
        CanonRefinePred::And(items) | CanonRefinePred::Or(items) => {
            items.iter().fold(1usize, |acc, item| {
                acc.saturating_add(count_canon_pred_tree_nodes(item))
            })
        }
    }
}

/// Count tree AST nodes in a [`StoreWorldStmt`] iteratively (zero recursion).
#[must_use]
pub fn count_store_world_stmt_tree_nodes(stmt: &StoreWorldStmt) -> usize {
    let mut stack: Vec<&StoreWorldStmt> = vec![stmt];
    let mut count = 0usize;
    while let Some(cur) = stack.pop() {
        count = count.saturating_add(1);
        match cur {
            StoreWorldStmt::IfNz {
                cond: _,
                then_body,
                else_body,
            } => {
                stack.push(then_body);
                stack.push(else_body);
            }
            StoreWorldStmt::ForLoop {
                count_slot: _,
                iter_slot: _,
                body,
            } => {
                stack.push(body);
            }
            StoreWorldStmt::Pair(a, b) => {
                stack.push(a);
                stack.push(b);
            }
            StoreWorldStmt::Nop
            | StoreWorldStmt::SetConst { dst: _, imm: _ }
            | StoreWorldStmt::Copy { dst: _, src: _ }
            | StoreWorldStmt::BinOp {
                op: _,
                dst: _,
                lhs: _,
                rhs: _,
            }
            | StoreWorldStmt::Load {
                rc: _,
                width: _,
                dst: _,
                base: _,
                idx: _,
            }
            | StoreWorldStmt::LoadBE {
                rc: _,
                width: _,
                dst: _,
                base: _,
                idx: _,
            }
            | StoreWorldStmt::Store {
                rc: _,
                width: _,
                base: _,
                idx: _,
                val: _,
            }
            | StoreWorldStmt::StoreBE {
                rc: _,
                width: _,
                base: _,
                idx: _,
                val: _,
            }
            | StoreWorldStmt::Call {
                dst: _,
                callee_idx: _,
                callee_hash: _,
                args: _,
            }
            | StoreWorldStmt::CallSW {
                dst: _,
                callee_idx: _,
                callee_hash: _,
                args: _,
            }
            | StoreWorldStmt::BreakIf { cond_slot: _ } => {}
        }
    }
    count
}

// ============================================================================
// Private Arena Builder (Structural Hash-Consing)
// ============================================================================

struct DagBuilder {
    nodes: Vec<FlatDagNode>,
    digests: Vec<DagDigest>,
    intern: BTreeMap<DagDigest, DagNodeId>,
}

impl DagBuilder {
    fn new() -> Self {
        Self {
            nodes: Vec::new(),
            digests: Vec::new(),
            intern: BTreeMap::new(),
        }
    }

    fn intern_node(&mut self, node: FlatDagNode) -> Result<DagNodeId, FlatDagError> {
        let next_idx = checked_u32(self.nodes.len(), "arena_len")?;
        let digest = compute_node_digest(&node, self.digests.as_slice(), next_idx)?;
        if let Some(&existing) = self.intern.get(&digest) {
            return Ok(existing);
        }
        if self.nodes.len() >= MAX_FLAT_DAG_NODES {
            return Err(FlatDagError::new(
                E_FLAT_DAG_CAPACITY_EXCEEDED,
                format!("flat DAG exceeded MAX_FLAT_DAG_NODES ({MAX_FLAT_DAG_NODES})"),
            ));
        }
        let id = DagNodeId(next_idx);
        self.nodes.push(node);
        self.digests.push(digest);
        self.intern.insert(digest, id);
        Ok(id)
    }

    fn finish(self, root: DagNodeId) -> Result<FlatDagArena, FlatDagError> {
        check_non_empty(self.nodes.len(), "finalize FlatDagArena")?;
        let root_digest = *self
            .digests
            .get(root.0 as usize)
            .ok_or_else(|| FlatDagError::new(E_FLAT_DAG_CYCLE, "root node index out of bounds"))?;
        verify_all_nodes_reachable(self.nodes.as_slice(), root.0)?;
        Ok(FlatDagArena {
            nodes: self.nodes,
            digests: self.digests,
            intern: self.intern,
            root,
            root_digest,
        })
    }

    fn intern_canon_expr(
        &mut self,
        expr: &CanonRefineExpr,
        depth: usize,
    ) -> Result<DagNodeId, FlatDagError> {
        check_cap(depth, MAX_FLAT_DAG_DEPTH, "refine_expr_depth")?;
        let next_d = depth.saturating_add(1);
        match expr {
            CanonRefineExpr::DeBruijn(k) => self.intern_node(FlatDagNode::ExprDeBruijn(*k)),
            CanonRefineExpr::Imm(v) => self.intern_node(FlatDagNode::ExprImm(*v)),
            CanonRefineExpr::Var(name) => {
                check_cap(name.len(), MAX_FLAT_DAG_STRING_BYTES, "expr_var")?;
                self.intern_node(FlatDagNode::ExprVar(name.clone()))
            }
            CanonRefineExpr::FieldRef { base, field } => {
                if let CanonFieldBase::Var(bname) = base {
                    check_cap(bname.len(), MAX_FLAT_DAG_STRING_BYTES, "field_base")?;
                }
                check_cap(field.len(), MAX_FLAT_DAG_STRING_BYTES, "field_name")?;
                self.intern_node(FlatDagNode::ExprFieldRef {
                    base: base.clone(),
                    field: field.clone(),
                })
            }
            CanonRefineExpr::BinOp { op, lhs, rhs } => {
                let lhs_id = self.intern_canon_expr(lhs, next_d)?;
                let rhs_id = self.intern_canon_expr(rhs, next_d)?;
                self.intern_node(FlatDagNode::ExprBinOp {
                    op: *op,
                    lhs: lhs_id,
                    rhs: rhs_id,
                })
            }
            CanonRefineExpr::BitNot(inner) => {
                let inner_id = self.intern_canon_expr(inner, next_d)?;
                self.intern_node(FlatDagNode::ExprBitNot(inner_id))
            }
        }
    }

    fn intern_canon_pred(
        &mut self,
        pred: &CanonRefinePred,
        depth: usize,
    ) -> Result<DagNodeId, FlatDagError> {
        check_cap(depth, MAX_FLAT_DAG_DEPTH, "refine_pred_depth")?;
        let next_d = depth.saturating_add(1);
        match pred {
            CanonRefinePred::BoolLit(b) => self.intern_node(FlatDagNode::PredBool(*b)),
            CanonRefinePred::Cmp { op, lhs, rhs } => {
                let lhs_id = self.intern_canon_expr(lhs, next_d)?;
                let rhs_id = self.intern_canon_expr(rhs, next_d)?;
                self.intern_node(FlatDagNode::PredCmp {
                    op: *op,
                    lhs: lhs_id,
                    rhs: rhs_id,
                })
            }
            CanonRefinePred::Not(inner) => {
                let inner_id = self.intern_canon_pred(inner, next_d)?;
                self.intern_node(FlatDagNode::PredNot(inner_id))
            }
            CanonRefinePred::And(items) => {
                let ids = self.intern_pred_list(items, next_d)?;
                self.intern_node(FlatDagNode::PredAnd(ids))
            }
            CanonRefinePred::Or(items) => {
                let ids = self.intern_pred_list(items, next_d)?;
                self.intern_node(FlatDagNode::PredOr(ids))
            }
        }
    }

    fn intern_pred_list(
        &mut self,
        items: &[CanonRefinePred],
        next_d: usize,
    ) -> Result<Vec<DagNodeId>, FlatDagError> {
        check_cap(items.len(), MAX_FLAT_DAG_ARITY, "pred_list")?;
        let mut ids = Vec::with_capacity(items.len());
        for item in items {
            ids.push(self.intern_canon_pred(item, next_d)?);
        }
        Ok(ids)
    }

    fn intern_sw_entry_pre(&mut self, ep: &StoreWorldEntryPre) -> Result<DagNodeId, FlatDagError> {
        check_cap(
            ep.readable_const.len(),
            MAX_FLAT_DAG_ARITY,
            "readable_const",
        )?;
        check_cap(
            ep.writable_const.len(),
            MAX_FLAT_DAG_ARITY,
            "writable_const",
        )?;
        check_cap(
            ep.readable_slices.len(),
            MAX_FLAT_DAG_ARITY,
            "readable_slices",
        )?;
        check_cap(
            ep.writable_tables.len(),
            MAX_FLAT_DAG_ARITY,
            "writable_tables",
        )?;
        check_cap(ep.arg_bounds.len(), MAX_FLAT_DAG_ARITY, "arg_bounds")?;

        let readable_const = convert_usize_u64_pairs(&ep.readable_const, "readable_const")?;
        let writable_const = convert_usize_u64_pairs(&ep.writable_const, "writable_const")?;
        let mut readable_slices = Vec::with_capacity(ep.readable_slices.len());
        for &(p, l, m) in &ep.readable_slices {
            readable_slices.push((
                checked_u32(p, "slice_ptr_arg")?,
                checked_u32(l, "slice_len_arg")?,
                m,
            ));
        }
        let mut writable_tables = Vec::with_capacity(ep.writable_tables.len());
        for t in &ep.writable_tables {
            writable_tables.push(FlatWritableTableExtent {
                ptr_arg: checked_u32(t.ptr_arg, "table_ptr_arg")?,
                cap_arg: checked_u32(t.cap_arg, "table_cap_arg")?,
                elem_stride: t.elem_stride,
                max_cap: t.max_cap,
            });
        }
        let mut arg_bounds = Vec::with_capacity(ep.arg_bounds.len());
        for &(a, lo, hi) in &ep.arg_bounds {
            arg_bounds.push((checked_u32(a, "arg_bound_idx")?, lo, hi));
        }

        self.intern_node(FlatDagNode::SwEntryPre {
            readable_const,
            writable_const,
            readable_slices,
            writable_tables,
            arg_bounds,
            has_world_token: ep.has_world_token,
        })
    }

    fn intern_sw_stmt(&mut self, root_stmt: &StoreWorldStmt) -> Result<DagNodeId, FlatDagError> {
        enum LowerFrame<'a> {
            Visit(&'a StoreWorldStmt),
            BuildIfNz(u32),
            BuildForLoop(u32, u32),
            BuildPair,
        }

        let mut stack: Vec<LowerFrame<'_>> = vec![LowerFrame::Visit(root_stmt)];
        let mut ids: Vec<DagNodeId> = Vec::new();

        while let Some(frame) = stack.pop() {
            match frame {
                LowerFrame::Visit(stmt) => match stmt {
                    StoreWorldStmt::IfNz {
                        cond,
                        then_body,
                        else_body,
                    } => {
                        stack.push(LowerFrame::BuildIfNz(checked_u32(*cond, "cond")?));
                        stack.push(LowerFrame::Visit(else_body));
                        stack.push(LowerFrame::Visit(then_body));
                    }
                    StoreWorldStmt::ForLoop {
                        count_slot,
                        iter_slot,
                        body,
                    } => {
                        stack.push(LowerFrame::BuildForLoop(
                            checked_u32(*count_slot, "count_slot")?,
                            checked_u32(*iter_slot, "iter_slot")?,
                        ));
                        stack.push(LowerFrame::Visit(body));
                    }
                    StoreWorldStmt::Pair(a, b) => {
                        stack.push(LowerFrame::BuildPair);
                        stack.push(LowerFrame::Visit(b));
                        stack.push(LowerFrame::Visit(a));
                    }
                    leaf => {
                        let node = lower_leaf_sw_stmt(leaf)?;
                        ids.push(self.intern_node(node)?);
                    }
                },
                LowerFrame::BuildIfNz(cond) => {
                    let else_body = pop_value(&mut ids, "IfNz else")?;
                    let then_body = pop_value(&mut ids, "IfNz then")?;
                    ids.push(self.intern_node(FlatDagNode::SwIfNz {
                        cond,
                        then_body,
                        else_body,
                    })?);
                }
                LowerFrame::BuildForLoop(count_slot, iter_slot) => {
                    let body = pop_value(&mut ids, "ForLoop body")?;
                    ids.push(self.intern_node(FlatDagNode::SwForLoop {
                        count_slot,
                        iter_slot,
                        body,
                    })?);
                }
                LowerFrame::BuildPair => {
                    let second = pop_value(&mut ids, "Pair second")?;
                    let first = pop_value(&mut ids, "Pair first")?;
                    ids.push(self.intern_node(FlatDagNode::SwPair { first, second })?);
                }
            }
        }

        pop_single_root(&mut ids, "StoreWorldStmt lower")
    }
}

fn lower_leaf_sw_stmt(stmt: &StoreWorldStmt) -> Result<FlatDagNode, FlatDagError> {
    match stmt {
        StoreWorldStmt::Nop => Ok(FlatDagNode::SwNop),
        StoreWorldStmt::SetConst { dst, imm } => Ok(FlatDagNode::SwSetConst {
            dst: checked_u32(*dst, "dst")?,
            imm: *imm,
        }),
        StoreWorldStmt::Copy { dst, src } => Ok(FlatDagNode::SwCopy {
            dst: checked_u32(*dst, "dst")?,
            src: checked_u32(*src, "src")?,
        }),
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            let [d, l, r] = convert_slots3([*dst, *lhs, *rhs])?;
            Ok(FlatDagNode::SwBinOp {
                op: *op,
                dst: d,
                lhs: l,
                rhs: r,
            })
        }
        StoreWorldStmt::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            let s = convert_slots3([*dst, *base, *idx])?;
            Ok(build_flat_load(false, *rc, *width, s))
        }
        StoreWorldStmt::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            let s = convert_slots3([*dst, *base, *idx])?;
            Ok(build_flat_load(true, *rc, *width, s))
        }
        StoreWorldStmt::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            let s = convert_slots3([*base, *idx, *val])?;
            Ok(build_flat_store(false, *rc, *width, s))
        }
        StoreWorldStmt::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            let s = convert_slots3([*base, *idx, *val])?;
            Ok(build_flat_store(true, *rc, *width, s))
        }
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => build_flat_call(false, *dst, *callee_idx, callee_hash, args),
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => build_flat_call(true, *dst, *callee_idx, callee_hash, args),
        StoreWorldStmt::BreakIf { cond_slot } => Ok(FlatDagNode::SwBreakIf {
            cond_slot: checked_u32(*cond_slot, "cond_slot")?,
        }),
        StoreWorldStmt::IfNz {
            cond: _,
            then_body: _,
            else_body: _,
        }
        | StoreWorldStmt::ForLoop {
            count_slot: _,
            iter_slot: _,
            body: _,
        }
        | StoreWorldStmt::Pair(_, _) => Err(mismatch_err("non-leaf StoreWorldStmt")),
    }
}

fn build_flat_load(is_be: bool, rc: MemRegionClass, width: LoadWidth, s: [u32; 3]) -> FlatDagNode {
    if is_be {
        FlatDagNode::SwLoadBE {
            rc,
            width,
            dst: s[0],
            base: s[1],
            idx: s[2],
        }
    } else {
        FlatDagNode::SwLoad {
            rc,
            width,
            dst: s[0],
            base: s[1],
            idx: s[2],
        }
    }
}

fn build_flat_store(
    is_be: bool,
    rc: MemRegionClass,
    width: StoreWidth,
    s: [u32; 3],
) -> FlatDagNode {
    if is_be {
        FlatDagNode::SwStoreBE {
            rc,
            width,
            base: s[0],
            idx: s[1],
            val: s[2],
        }
    } else {
        FlatDagNode::SwStore {
            rc,
            width,
            base: s[0],
            idx: s[1],
            val: s[2],
        }
    }
}

fn build_flat_call(
    is_sw: bool,
    dst: usize,
    callee_idx: usize,
    callee_hash: &Blake3Hex,
    args: &[usize],
) -> Result<FlatDagNode, FlatDagError> {
    check_cap(args.len(), MAX_FLAT_DAG_ARITY, "call_args")?;
    let hash32 = hex_to_bytes32(callee_hash)?;
    let d = checked_u32(dst, "dst")?;
    let ci = checked_u32(callee_idx, "callee_idx")?;
    let u32_args = convert_usize_vec(args, "call_arg")?;
    if is_sw {
        Ok(FlatDagNode::SwCallSW {
            dst: d,
            callee_idx: ci,
            callee_hash: hash32,
            args: u32_args,
        })
    } else {
        Ok(FlatDagNode::SwCall {
            dst: d,
            callee_idx: ci,
            callee_hash: hash32,
            args: u32_args,
        })
    }
}

// ============================================================================
// Unified Canonical Encoding, Digesting, Reachability & Wire Decoding
// ============================================================================

#[derive(Clone, Copy)]
enum ChildEncodeMode<'a> {
    WireIds(u32),
    Digests(&'a [DagDigest], u32),
}

fn write_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn write_u64(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn write_child(
    child: DagNodeId,
    mode: ChildEncodeMode<'_>,
    out: &mut Vec<u8>,
) -> Result<(), FlatDagError> {
    let self_idx = match mode {
        ChildEncodeMode::WireIds(idx) | ChildEncodeMode::Digests(_, idx) => idx,
    };
    check_topological_index(child.0, self_idx, "child")?;
    match mode {
        ChildEncodeMode::WireIds(_) => {
            write_u32(out, child.0);
            Ok(())
        }
        ChildEncodeMode::Digests(digests, _) => {
            let d = digests.get(child.0 as usize).ok_or_else(|| {
                FlatDagError::new(
                    E_FLAT_DAG_CYCLE,
                    format!("child digest index {} out of bounds", child.0),
                )
            })?;
            out.extend_from_slice(&d.0);
            Ok(())
        }
    }
}

fn write_child_vec(
    children: &[DagNodeId],
    mode: ChildEncodeMode<'_>,
    out: &mut Vec<u8>,
) -> Result<(), FlatDagError> {
    check_cap(children.len(), MAX_FLAT_DAG_ARITY, "child_list")?;
    write_u32(out, checked_u32(children.len(), "child_list")?);
    for &c in children {
        write_child(c, mode, out)?;
    }
    Ok(())
}

fn write_string(s: &str, out: &mut Vec<u8>) -> Result<(), FlatDagError> {
    check_cap(s.len(), MAX_FLAT_DAG_STRING_BYTES, "string")?;
    write_u32(out, checked_u32(s.len(), "string_len")?);
    out.extend_from_slice(s.as_bytes());
    Ok(())
}

fn write_u32_vec(items: &[u32], out: &mut Vec<u8>) -> Result<(), FlatDagError> {
    check_cap(items.len(), MAX_FLAT_DAG_ARITY, "u32_list")?;
    write_u32(out, checked_u32(items.len(), "u32_list")?);
    for &v in items {
        write_u32(out, v);
    }
    Ok(())
}

fn write_u32_u64_vec(items: &[(u32, u64)], out: &mut Vec<u8>) -> Result<(), FlatDagError> {
    check_cap(items.len(), MAX_FLAT_DAG_ARITY, "u32_u64_list")?;
    write_u32(out, checked_u32(items.len(), "u32_u64_list")?);
    for &(a, b) in items {
        write_u32(out, a);
        write_u64(out, b);
    }
    Ok(())
}

fn write_bin_child_op(
    tag: u8,
    op_tag: u8,
    lhs: DagNodeId,
    rhs: DagNodeId,
    mode: ChildEncodeMode<'_>,
    out: &mut Vec<u8>,
) -> Result<(), FlatDagError> {
    out.push(tag);
    out.push(op_tag);
    write_child(lhs, mode, out)?;
    write_child(rhs, mode, out)
}

fn write_mem_op(tag: u8, rc: MemRegionClass, width_tag: u8, slots: [u32; 3], out: &mut Vec<u8>) {
    out.push(tag);
    out.push(rc.canonical_tag());
    out.push(width_tag);
    for s in slots {
        write_u32(out, s);
    }
}

fn write_call_op(
    tag: u8,
    dst: u32,
    callee_idx: u32,
    callee_hash: &[u8; 32],
    args: &[u32],
    out: &mut Vec<u8>,
) -> Result<(), FlatDagError> {
    out.push(tag);
    write_u32(out, dst);
    write_u32(out, callee_idx);
    out.extend_from_slice(callee_hash);
    write_u32_vec(args, out)
}

fn write_node_body(
    node: &FlatDagNode,
    mode: ChildEncodeMode<'_>,
    out: &mut Vec<u8>,
) -> Result<(), FlatDagError> {
    match node {
        FlatDagNode::ExprDeBruijn(k) => {
            out.push(TAG_EXPR_DEBRUIJN);
            write_u32(out, *k);
        }
        FlatDagNode::ExprImm(v) => {
            out.push(TAG_EXPR_IMM);
            write_u64(out, *v);
        }
        FlatDagNode::ExprVar(name) => {
            out.push(TAG_EXPR_VAR);
            write_string(name, out)?;
        }
        FlatDagNode::ExprFieldRef { base, field } => {
            out.push(TAG_EXPR_FIELD_REF);
            match base {
                CanonFieldBase::DeBruijn(k) => {
                    out.push(1);
                    write_u32(out, *k);
                }
                CanonFieldBase::Var(v) => {
                    out.push(2);
                    write_string(v, out)?;
                }
            }
            write_string(field, out)?;
        }
        FlatDagNode::ExprBinOp { op, lhs, rhs } => {
            write_bin_child_op(TAG_EXPR_BINOP, op.canonical_tag(), *lhs, *rhs, mode, out)?;
        }
        FlatDagNode::ExprBitNot(inner) => {
            out.push(TAG_EXPR_BITNOT);
            write_child(*inner, mode, out)?;
        }
        FlatDagNode::PredBool(b) => {
            out.push(TAG_PRED_BOOL);
            out.push(u8::from(*b));
        }
        FlatDagNode::PredCmp { op, lhs, rhs } => {
            write_bin_child_op(TAG_PRED_CMP, op.canonical_tag(), *lhs, *rhs, mode, out)?;
        }
        FlatDagNode::PredNot(inner) => {
            out.push(TAG_PRED_NOT);
            write_child(*inner, mode, out)?;
        }
        FlatDagNode::PredAnd(items) => {
            out.push(TAG_PRED_AND);
            write_child_vec(items, mode, out)?;
        }
        FlatDagNode::PredOr(items) => {
            out.push(TAG_PRED_OR);
            write_child_vec(items, mode, out)?;
        }
        FlatDagNode::RefinedTypeRoot { base_prim, pred } => {
            out.push(TAG_REFINED_TYPE_ROOT);
            out.push(base_prim.canonical_tag());
            write_child(*pred, mode, out)?;
        }
        FlatDagNode::SwNop => out.push(TAG_SW_NOP),
        FlatDagNode::SwSetConst { dst, imm } => {
            out.push(TAG_SW_SET_CONST);
            write_u32(out, *dst);
            write_u64(out, *imm);
        }
        FlatDagNode::SwCopy { dst, src } => {
            out.push(TAG_SW_COPY);
            write_u32(out, *dst);
            write_u32(out, *src);
        }
        FlatDagNode::SwBinOp { op, dst, lhs, rhs } => {
            out.push(TAG_SW_BINOP);
            out.push(op.canonical_tag());
            for s in [*dst, *lhs, *rhs] {
                write_u32(out, s);
            }
        }
        FlatDagNode::SwLoad {
            rc,
            width,
            dst,
            base,
            idx,
        } => write_mem_op(
            TAG_SW_LOAD,
            *rc,
            width.canonical_tag(),
            [*dst, *base, *idx],
            out,
        ),
        FlatDagNode::SwLoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => write_mem_op(
            TAG_SW_LOAD_BE,
            *rc,
            width.canonical_tag(),
            [*dst, *base, *idx],
            out,
        ),
        FlatDagNode::SwStore {
            rc,
            width,
            base,
            idx,
            val,
        } => write_mem_op(
            TAG_SW_STORE,
            *rc,
            width.canonical_tag(),
            [*base, *idx, *val],
            out,
        ),
        FlatDagNode::SwStoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => write_mem_op(
            TAG_SW_STORE_BE,
            *rc,
            width.canonical_tag(),
            [*base, *idx, *val],
            out,
        ),
        FlatDagNode::SwCall {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => write_call_op(TAG_SW_CALL, *dst, *callee_idx, callee_hash, args, out)?,
        FlatDagNode::SwCallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => write_call_op(TAG_SW_CALL_SW, *dst, *callee_idx, callee_hash, args, out)?,
        FlatDagNode::SwIfNz {
            cond,
            then_body,
            else_body,
        } => {
            out.push(TAG_SW_IF_NZ);
            write_u32(out, *cond);
            write_child(*then_body, mode, out)?;
            write_child(*else_body, mode, out)?;
        }
        FlatDagNode::SwForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            out.push(TAG_SW_FOR_LOOP);
            write_u32(out, *count_slot);
            write_u32(out, *iter_slot);
            write_child(*body, mode, out)?;
        }
        FlatDagNode::SwBreakIf { cond_slot } => {
            out.push(TAG_SW_BREAK_IF);
            write_u32(out, *cond_slot);
        }
        FlatDagNode::SwPair { first, second } => {
            out.push(TAG_SW_PAIR);
            write_child(*first, mode, out)?;
            write_child(*second, mode, out)?;
        }
        FlatDagNode::SwEntryPre {
            readable_const,
            writable_const,
            readable_slices,
            writable_tables,
            arg_bounds,
            has_world_token,
        } => {
            out.push(TAG_SW_ENTRY_PRE);
            out.push(u8::from(*has_world_token));
            write_u32_u64_vec(readable_const, out)?;
            write_u32_u64_vec(writable_const, out)?;
            write_len_prefixed(
                readable_slices,
                "readable_slices",
                out,
                |&(p, l, m), buf| {
                    write_u32(buf, p);
                    write_u32(buf, l);
                    write_u64(buf, m);
                },
            )?;
            write_len_prefixed(writable_tables, "writable_tables", out, |t, buf| {
                write_u32(buf, t.ptr_arg);
                write_u32(buf, t.cap_arg);
                write_u64(buf, t.elem_stride);
                write_u64(buf, t.max_cap);
            })?;
            write_len_prefixed(arg_bounds, "arg_bounds", out, |&(a, lo, hi), buf| {
                write_u32(buf, a);
                write_u64(buf, lo);
                write_u64(buf, hi);
            })?;
        }
        FlatDagNode::SwBuiltinCallee {
            callee_idx,
            arity,
            static_stack_bytes,
            builtin_kind,
            ssa_blake3,
            raw_text_blake3,
        } => {
            out.push(TAG_SW_BUILTIN_CALLEE);
            for v in [*callee_idx, *arity, *static_stack_bytes] {
                write_u32(out, v);
            }
            out.push(builtin_kind.canonical_tag());
            out.extend_from_slice(ssa_blake3);
            out.extend_from_slice(raw_text_blake3);
        }
        FlatDagNode::SwCallee {
            callee_idx,
            depth,
            arity,
            static_stack_bytes,
            ssa_blake3,
            raw_text_blake3,
            entry_pre,
        } => {
            out.push(TAG_SW_CALLEE);
            for v in [*callee_idx, *depth, *arity, *static_stack_bytes] {
                write_u32(out, v);
            }
            out.extend_from_slice(ssa_blake3);
            out.extend_from_slice(raw_text_blake3);
            write_child(*entry_pre, mode, out)?;
        }
        FlatDagNode::SwImport {
            callee_idx,
            depth,
            arity,
            static_stack_bytes,
            import_id,
            entry_pre,
        } => {
            out.push(TAG_SW_IMPORT);
            for v in [*callee_idx, *depth, *arity, *static_stack_bytes] {
                write_u32(out, v);
            }
            out.extend_from_slice(import_id);
            write_child(*entry_pre, mode, out)?;
        }
        FlatDagNode::StoreWorldProgRoot {
            arity,
            num_slots,
            frame_bytes,
            ret_slot,
            body,
            entry_pre,
            callees,
            sw_callees,
            sw_imports,
        } => {
            out.push(TAG_SW_PROG_ROOT);
            for v in [*arity, *num_slots, *frame_bytes, *ret_slot] {
                write_u32(out, v);
            }
            write_child(*body, mode, out)?;
            write_child(*entry_pre, mode, out)?;
            write_child_vec(callees, mode, out)?;
            write_child_vec(sw_callees, mode, out)?;
            write_child_vec(sw_imports, mode, out)?;
        }
    }
    Ok(())
}

fn write_len_prefixed<T>(
    items: &[T],
    label: &str,
    out: &mut Vec<u8>,
    mut emit: impl FnMut(&T, &mut Vec<u8>),
) -> Result<(), FlatDagError> {
    check_cap(items.len(), MAX_FLAT_DAG_ARITY, label)?;
    write_u32(out, checked_u32(items.len(), label)?);
    for item in items {
        emit(item, out);
    }
    Ok(())
}

fn compute_node_digest(
    node: &FlatDagNode,
    digests: &[DagDigest],
    self_idx: u32,
) -> Result<DagDigest, FlatDagError> {
    let mut payload = Vec::with_capacity(96);
    write_node_body(
        node,
        ChildEncodeMode::Digests(digests, self_idx),
        &mut payload,
    )?;
    let hash = blake3_hash_domain_nul_payload(FLAT_DAG_NODE_DOMAIN.as_bytes(), payload.as_slice());
    Ok(DagDigest(hash))
}

fn verify_all_nodes_reachable(nodes: &[FlatDagNode], root_idx: u32) -> Result<(), FlatDagError> {
    let n = nodes.len();
    let mut reachable = vec![false; n];
    reachable[root_idx as usize] = true;
    for idx in (0..n).rev() {
        if !reachable[idx] {
            continue;
        }
        visit_node_children(&nodes[idx], |child| {
            reachable[child.0 as usize] = true;
        });
    }
    if let Some((dead_idx, _)) = reachable.iter().enumerate().find(|(_, &r)| !r) {
        return Err(FlatDagError::new(
            E_FLAT_DAG_DIGEST_MISMATCH,
            format!("NFD1 contains unreachable dead node at index {dead_idx}"),
        ));
    }
    Ok(())
}

fn visit_node_children(node: &FlatDagNode, mut f: impl FnMut(DagNodeId)) {
    match node {
        FlatDagNode::ExprBinOp { op: _, lhs, rhs } | FlatDagNode::PredCmp { op: _, lhs, rhs } => {
            f(*lhs);
            f(*rhs);
        }
        FlatDagNode::ExprBitNot(c)
        | FlatDagNode::PredNot(c)
        | FlatDagNode::RefinedTypeRoot {
            base_prim: _,
            pred: c,
        }
        | FlatDagNode::SwForLoop {
            count_slot: _,
            iter_slot: _,
            body: c,
        }
        | FlatDagNode::SwCallee {
            callee_idx: _,
            depth: _,
            arity: _,
            static_stack_bytes: _,
            ssa_blake3: _,
            raw_text_blake3: _,
            entry_pre: c,
        }
        | FlatDagNode::SwImport {
            callee_idx: _,
            depth: _,
            arity: _,
            static_stack_bytes: _,
            import_id: _,
            entry_pre: c,
        } => {
            f(*c);
        }
        FlatDagNode::PredAnd(items) | FlatDagNode::PredOr(items) => {
            for &c in items {
                f(c);
            }
        }
        FlatDagNode::SwIfNz {
            cond: _,
            then_body,
            else_body,
        } => {
            f(*then_body);
            f(*else_body);
        }
        FlatDagNode::SwPair { first, second } => {
            f(*first);
            f(*second);
        }
        FlatDagNode::StoreWorldProgRoot {
            arity: _,
            num_slots: _,
            frame_bytes: _,
            ret_slot: _,
            body,
            entry_pre,
            callees,
            sw_callees,
            sw_imports,
        } => {
            f(*body);
            f(*entry_pre);
            for &c in callees
                .iter()
                .chain(sw_callees.iter())
                .chain(sw_imports.iter())
            {
                f(c);
            }
        }
        FlatDagNode::ExprDeBruijn(_)
        | FlatDagNode::ExprImm(_)
        | FlatDagNode::ExprVar(_)
        | FlatDagNode::ExprFieldRef { base: _, field: _ }
        | FlatDagNode::PredBool(_)
        | FlatDagNode::SwNop
        | FlatDagNode::SwSetConst { dst: _, imm: _ }
        | FlatDagNode::SwCopy { dst: _, src: _ }
        | FlatDagNode::SwBinOp {
            op: _,
            dst: _,
            lhs: _,
            rhs: _,
        }
        | FlatDagNode::SwLoad {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | FlatDagNode::SwLoadBE {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | FlatDagNode::SwStore {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        }
        | FlatDagNode::SwStoreBE {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        }
        | FlatDagNode::SwCall {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        }
        | FlatDagNode::SwCallSW {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        }
        | FlatDagNode::SwBreakIf { cond_slot: _ }
        | FlatDagNode::SwEntryPre {
            readable_const: _,
            writable_const: _,
            readable_slices: _,
            writable_tables: _,
            arg_bounds: _,
            has_world_token: _,
        }
        | FlatDagNode::SwBuiltinCallee {
            callee_idx: _,
            arity: _,
            static_stack_bytes: _,
            builtin_kind: _,
            ssa_blake3: _,
            raw_text_blake3: _,
        } => {}
    }
}

struct Cursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }

    fn read_slice(&mut self, len: usize) -> Result<&'a [u8], FlatDagError> {
        let end = self
            .pos
            .checked_add(len)
            .ok_or_else(|| FlatDagError::new(E_FLAT_DAG_TRUNCATED, "cursor offset overflow"))?;
        if end > self.bytes.len() {
            return Err(FlatDagError::new(
                E_FLAT_DAG_TRUNCATED,
                format!(
                    "unexpected EOF: need {len} bytes at offset {}, only {} remain",
                    self.pos,
                    self.remaining()
                ),
            ));
        }
        let slice = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    fn read_array<const N: usize>(&mut self) -> Result<[u8; N], FlatDagError> {
        let slice = self.read_slice(N)?;
        let mut out = [0u8; N];
        out.copy_from_slice(slice);
        Ok(out)
    }

    fn read_u8(&mut self) -> Result<u8, FlatDagError> {
        Ok(self.read_array::<1>()?[0])
    }

    fn read_bool(&mut self) -> Result<bool, FlatDagError> {
        match self.read_u8()? {
            0 => Ok(false),
            1 => Ok(true),
            other => Err(FlatDagError::new(
                E_FLAT_DAG_INVALID_TAG,
                format!("invalid bool tag {other}"),
            )),
        }
    }

    fn read_u32(&mut self) -> Result<u32, FlatDagError> {
        Ok(u32::from_le_bytes(self.read_array::<4>()?))
    }

    fn read_u64(&mut self) -> Result<u64, FlatDagError> {
        Ok(u64::from_le_bytes(self.read_array::<8>()?))
    }

    fn read_string(&mut self) -> Result<String, FlatDagError> {
        let len = self.read_u32()? as usize;
        check_cap(len, MAX_FLAT_DAG_STRING_BYTES, "string")?;
        let raw = self.read_slice(len)?;
        let text = core::str::from_utf8(raw).map_err(|_| {
            FlatDagError::new(E_FLAT_DAG_INVALID_TAG, "invalid UTF-8 string in NFD1 node")
        })?;
        Ok(text.to_string())
    }

    fn read_child_id(&mut self, self_idx: u32) -> Result<DagNodeId, FlatDagError> {
        let raw = self.read_u32()?;
        check_topological_index(raw, self_idx, "child")?;
        Ok(DagNodeId(raw))
    }

    fn read_list<T>(
        &mut self,
        label: &str,
        min_item_bytes: usize,
        mut parse_item: impl FnMut(&mut Self) -> Result<T, FlatDagError>,
    ) -> Result<Vec<T>, FlatDagError> {
        let count = self.read_u32()? as usize;
        check_cap(count, MAX_FLAT_DAG_ARITY, label)?;
        let cap = count.min(self.remaining() / min_item_bytes.max(1));
        let mut out = Vec::with_capacity(cap);
        for _ in 0..count {
            out.push(parse_item(self)?);
        }
        Ok(out)
    }

    fn read_child_vec(&mut self, self_idx: u32) -> Result<Vec<DagNodeId>, FlatDagError> {
        self.read_list("child_list", 4, |c| c.read_child_id(self_idx))
    }
}

fn read_node_body(cur: &mut Cursor<'_>, self_idx: u32) -> Result<FlatDagNode, FlatDagError> {
    let tag = cur.read_u8()?;
    match tag {
        TAG_EXPR_DEBRUIJN => Ok(FlatDagNode::ExprDeBruijn(cur.read_u32()?)),
        TAG_EXPR_IMM => Ok(FlatDagNode::ExprImm(cur.read_u64()?)),
        TAG_EXPR_VAR => Ok(FlatDagNode::ExprVar(cur.read_string()?)),
        TAG_EXPR_FIELD_REF => {
            let base = match cur.read_u8()? {
                1 => CanonFieldBase::DeBruijn(cur.read_u32()?),
                2 => CanonFieldBase::Var(cur.read_string()?),
                other => {
                    return Err(FlatDagError::new(
                        E_FLAT_DAG_INVALID_TAG,
                        format!("invalid CanonFieldBase tag {other}"),
                    ));
                }
            };
            Ok(FlatDagNode::ExprFieldRef {
                base,
                field: cur.read_string()?,
            })
        }
        TAG_EXPR_BINOP => Ok(FlatDagNode::ExprBinOp {
            op: decode_refine_arith_op(cur.read_u8()?)?,
            lhs: cur.read_child_id(self_idx)?,
            rhs: cur.read_child_id(self_idx)?,
        }),
        TAG_EXPR_BITNOT => Ok(FlatDagNode::ExprBitNot(cur.read_child_id(self_idx)?)),
        TAG_PRED_BOOL => Ok(FlatDagNode::PredBool(cur.read_bool()?)),
        TAG_PRED_CMP => Ok(FlatDagNode::PredCmp {
            op: decode_canon_cmp_op(cur.read_u8()?)?,
            lhs: cur.read_child_id(self_idx)?,
            rhs: cur.read_child_id(self_idx)?,
        }),
        TAG_PRED_NOT => Ok(FlatDagNode::PredNot(cur.read_child_id(self_idx)?)),
        TAG_PRED_AND => Ok(FlatDagNode::PredAnd(cur.read_child_vec(self_idx)?)),
        TAG_PRED_OR => Ok(FlatDagNode::PredOr(cur.read_child_vec(self_idx)?)),
        TAG_REFINED_TYPE_ROOT => Ok(FlatDagNode::RefinedTypeRoot {
            base_prim: decode_refine_prim_type(cur.read_u8()?)?,
            pred: cur.read_child_id(self_idx)?,
        }),
        TAG_SW_NOP => Ok(FlatDagNode::SwNop),
        TAG_SW_SET_CONST => Ok(FlatDagNode::SwSetConst {
            dst: cur.read_u32()?,
            imm: cur.read_u64()?,
        }),
        TAG_SW_COPY => Ok(FlatDagNode::SwCopy {
            dst: cur.read_u32()?,
            src: cur.read_u32()?,
        }),
        TAG_SW_BINOP => Ok(FlatDagNode::SwBinOp {
            op: decode_scalar_bin_op(cur.read_u8()?)?,
            dst: cur.read_u32()?,
            lhs: cur.read_u32()?,
            rhs: cur.read_u32()?,
        }),
        TAG_SW_LOAD | TAG_SW_LOAD_BE => {
            let (rc, wt, s) = read_mem_fields(cur)?;
            let width = LoadWidth::from_tag(wt)
                .map_err(|_| FlatDagError::new(E_FLAT_DAG_INVALID_TAG, "invalid LoadWidth tag"))?;
            Ok(build_flat_load(tag == TAG_SW_LOAD_BE, rc, width, s))
        }
        TAG_SW_STORE | TAG_SW_STORE_BE => {
            let (rc, wt, s) = read_mem_fields(cur)?;
            let width = StoreWidth::from_tag(wt)
                .map_err(|_| FlatDagError::new(E_FLAT_DAG_INVALID_TAG, "invalid StoreWidth tag"))?;
            Ok(build_flat_store(tag == TAG_SW_STORE_BE, rc, width, s))
        }
        TAG_SW_CALL | TAG_SW_CALL_SW => {
            let dst = cur.read_u32()?;
            let callee_idx = cur.read_u32()?;
            let callee_hash = cur.read_array::<32>()?;
            let args = cur.read_list("u32_list", 4, |c| c.read_u32())?;
            if tag == TAG_SW_CALL_SW {
                Ok(FlatDagNode::SwCallSW {
                    dst,
                    callee_idx,
                    callee_hash,
                    args,
                })
            } else {
                Ok(FlatDagNode::SwCall {
                    dst,
                    callee_idx,
                    callee_hash,
                    args,
                })
            }
        }
        TAG_SW_IF_NZ => Ok(FlatDagNode::SwIfNz {
            cond: cur.read_u32()?,
            then_body: cur.read_child_id(self_idx)?,
            else_body: cur.read_child_id(self_idx)?,
        }),
        TAG_SW_FOR_LOOP => Ok(FlatDagNode::SwForLoop {
            count_slot: cur.read_u32()?,
            iter_slot: cur.read_u32()?,
            body: cur.read_child_id(self_idx)?,
        }),
        TAG_SW_BREAK_IF => Ok(FlatDagNode::SwBreakIf {
            cond_slot: cur.read_u32()?,
        }),
        TAG_SW_PAIR => Ok(FlatDagNode::SwPair {
            first: cur.read_child_id(self_idx)?,
            second: cur.read_child_id(self_idx)?,
        }),
        TAG_SW_ENTRY_PRE => read_sw_entry_pre_node(cur),
        TAG_SW_BUILTIN_CALLEE => Ok(FlatDagNode::SwBuiltinCallee {
            callee_idx: cur.read_u32()?,
            arity: cur.read_u32()?,
            static_stack_bytes: cur.read_u32()?,
            builtin_kind: decode_builtin_callee_kind(cur.read_u8()?)?,
            ssa_blake3: cur.read_array::<32>()?,
            raw_text_blake3: cur.read_array::<32>()?,
        }),
        TAG_SW_CALLEE => Ok(FlatDagNode::SwCallee {
            callee_idx: cur.read_u32()?,
            depth: cur.read_u32()?,
            arity: cur.read_u32()?,
            static_stack_bytes: cur.read_u32()?,
            ssa_blake3: cur.read_array::<32>()?,
            raw_text_blake3: cur.read_array::<32>()?,
            entry_pre: cur.read_child_id(self_idx)?,
        }),
        TAG_SW_IMPORT => Ok(FlatDagNode::SwImport {
            callee_idx: cur.read_u32()?,
            depth: cur.read_u32()?,
            arity: cur.read_u32()?,
            static_stack_bytes: cur.read_u32()?,
            import_id: cur.read_array::<32>()?,
            entry_pre: cur.read_child_id(self_idx)?,
        }),
        TAG_SW_PROG_ROOT => Ok(FlatDagNode::StoreWorldProgRoot {
            arity: cur.read_u32()?,
            num_slots: cur.read_u32()?,
            frame_bytes: cur.read_u32()?,
            ret_slot: cur.read_u32()?,
            body: cur.read_child_id(self_idx)?,
            entry_pre: cur.read_child_id(self_idx)?,
            callees: cur.read_child_vec(self_idx)?,
            sw_callees: cur.read_child_vec(self_idx)?,
            sw_imports: cur.read_child_vec(self_idx)?,
        }),
        other => Err(FlatDagError::new(
            E_FLAT_DAG_INVALID_TAG,
            format!("unknown FlatDagNode tag 0x{other:02x}"),
        )),
    }
}

fn read_mem_fields(cur: &mut Cursor<'_>) -> Result<(MemRegionClass, u8, [u32; 3]), FlatDagError> {
    let rc = decode_mem_region_class(cur.read_u8()?)?;
    let wt = cur.read_u8()?;
    let slots = [cur.read_u32()?, cur.read_u32()?, cur.read_u32()?];
    Ok((rc, wt, slots))
}

fn read_sw_entry_pre_node(cur: &mut Cursor<'_>) -> Result<FlatDagNode, FlatDagError> {
    let has_world_token = cur.read_bool()?;
    let readable_const =
        cur.read_list("readable_const", 12, |c| Ok((c.read_u32()?, c.read_u64()?)))?;
    let writable_const =
        cur.read_list("writable_const", 12, |c| Ok((c.read_u32()?, c.read_u64()?)))?;
    let readable_slices = cur.read_list("readable_slices", 16, |c| {
        Ok((c.read_u32()?, c.read_u32()?, c.read_u64()?))
    })?;
    let writable_tables = cur.read_list("writable_tables", 24, |c| {
        Ok(FlatWritableTableExtent {
            ptr_arg: c.read_u32()?,
            cap_arg: c.read_u32()?,
            elem_stride: c.read_u64()?,
            max_cap: c.read_u64()?,
        })
    })?;
    let arg_bounds = cur.read_list("arg_bounds", 20, |c| {
        Ok((c.read_u32()?, c.read_u64()?, c.read_u64()?))
    })?;
    Ok(FlatDagNode::SwEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds,
        has_world_token,
    })
}

// ============================================================================
// Tag Decoders, Refinement Bridge & Helpers
// ============================================================================

fn decode_refine_prim_type(tag: u8) -> Result<RefinePrimType, FlatDagError> {
    match tag {
        1 => Ok(RefinePrimType::U8),
        2 => Ok(RefinePrimType::U16),
        3 => Ok(RefinePrimType::U32),
        4 => Ok(RefinePrimType::U64),
        5 => Ok(RefinePrimType::I8),
        6 => Ok(RefinePrimType::I16),
        7 => Ok(RefinePrimType::I32),
        8 => Ok(RefinePrimType::I64),
        9 => Ok(RefinePrimType::Bool),
        other => Err(FlatDagError::new(
            E_FLAT_DAG_INVALID_TAG,
            format!("invalid RefinePrimType tag {other}"),
        )),
    }
}

fn decode_refine_arith_op(tag: u8) -> Result<RefineArithOp, FlatDagError> {
    match tag {
        1 => Ok(RefineArithOp::Add),
        2 => Ok(RefineArithOp::Sub),
        3 => Ok(RefineArithOp::Mul),
        4 => Ok(RefineArithOp::Div),
        5 => Ok(RefineArithOp::Rem),
        6 => Ok(RefineArithOp::Band),
        7 => Ok(RefineArithOp::Bor),
        8 => Ok(RefineArithOp::Bxor),
        9 => Ok(RefineArithOp::Shl),
        10 => Ok(RefineArithOp::Shr),
        other => Err(FlatDagError::new(
            E_FLAT_DAG_INVALID_TAG,
            format!("invalid RefineArithOp tag {other}"),
        )),
    }
}

fn decode_canon_cmp_op(tag: u8) -> Result<CanonCmpOp, FlatDagError> {
    match tag {
        1 => Ok(CanonCmpOp::Eq),
        2 => Ok(CanonCmpOp::Ne),
        3 => Ok(CanonCmpOp::Lt),
        4 => Ok(CanonCmpOp::Le),
        other => Err(FlatDagError::new(
            E_FLAT_DAG_INVALID_TAG,
            format!("invalid CanonCmpOp tag {other}"),
        )),
    }
}

fn decode_scalar_bin_op(tag: u8) -> Result<ScalarBinOp, FlatDagError> {
    ScalarBinOp::from_tag(tag).map_err(|_| {
        FlatDagError::new(
            E_FLAT_DAG_INVALID_TAG,
            format!("invalid ScalarBinOp tag {tag}"),
        )
    })
}

fn decode_mem_region_class(tag: u8) -> Result<MemRegionClass, FlatDagError> {
    match tag {
        1 => Ok(MemRegionClass::Ram),
        2 => Ok(MemRegionClass::MmioVolatile),
        other => Err(FlatDagError::new(
            E_FLAT_DAG_INVALID_TAG,
            format!("invalid MemRegionClass tag {other}"),
        )),
    }
}

fn decode_builtin_callee_kind(tag: u8) -> Result<BuiltinCalleeKind, FlatDagError> {
    BuiltinCalleeKind::from_tag(tag).map_err(|_| {
        FlatDagError::new(
            E_FLAT_DAG_INVALID_TAG,
            format!("invalid BuiltinCalleeKind tag {tag}"),
        )
    })
}

const fn builtin_kind_canonical_name(kind: BuiltinCalleeKind) -> &'static str {
    match kind {
        BuiltinCalleeKind::Fnv1aHashU8 => "fnv1a_hash_u8",
        BuiltinCalleeKind::BytesEqAvx512 => "bytes_eq_avx512",
        BuiltinCalleeKind::Rfc1071CksumU8 => "rfc1071_cksum_u8",
        BuiltinCalleeKind::RespIndexLfAvx512 => "resp_index_lf_avx512",
        BuiltinCalleeKind::K1BaseScalar => "k1_base_scalar",
        BuiltinCalleeKind::K1FastBitmask => "k1_fast_bitmask",
        BuiltinCalleeKind::K1Avx2Lut => "k1_avx2_lut",
    }
}

fn canon_expr_to_surface(
    expr: &CanonRefineExpr,
    allowed_vars: &mut BTreeSet<String>,
) -> Result<RefineExpr, FlatDagError> {
    match expr {
        CanonRefineExpr::DeBruijn(0) => Ok(RefineExpr::SelfBinder),
        CanonRefineExpr::DeBruijn(k) => Ok(RefineExpr::DeBruijn(*k)),
        CanonRefineExpr::Imm(v) => Ok(RefineExpr::Imm(*v)),
        CanonRefineExpr::Var(name) => {
            if name == "self" {
                return Err(FlatDagError::new(
                    E_FLAT_DAG_INVALID_TAG,
                    "canonical Var cannot be literal `self`",
                ));
            }
            allowed_vars.insert(name.clone());
            Ok(RefineExpr::Var(name.clone()))
        }
        CanonRefineExpr::FieldRef { base, field } => {
            let base_str = match base {
                CanonFieldBase::DeBruijn(0) => "self".to_string(),
                CanonFieldBase::DeBruijn(k) => {
                    return Err(FlatDagError::new(
                        E_FLAT_DAG_INVALID_TAG,
                        format!("unsupported non-zero DeBruijn field base #{k}"),
                    ));
                }
                CanonFieldBase::Var(v) => {
                    if v == "self" {
                        return Err(FlatDagError::new(
                            E_FLAT_DAG_INVALID_TAG,
                            "canonical FieldRef Var base cannot be literal `self`",
                        ));
                    }
                    allowed_vars.insert(v.clone());
                    v.clone()
                }
            };
            Ok(RefineExpr::FieldRef {
                base: base_str,
                field: field.clone(),
            })
        }
        CanonRefineExpr::BinOp { op, lhs, rhs } => Ok(RefineExpr::BinOp {
            op: *op,
            lhs: Box::new(canon_expr_to_surface(lhs, allowed_vars)?),
            rhs: Box::new(canon_expr_to_surface(rhs, allowed_vars)?),
        }),
        CanonRefineExpr::BitNot(inner) => Ok(RefineExpr::BitNot(Box::new(canon_expr_to_surface(
            inner,
            allowed_vars,
        )?))),
    }
}

fn fold_balanced_preds(items: Vec<RefinePred>, is_and: bool) -> RefinePred {
    if items.is_empty() {
        return RefinePred::BoolLit(is_and);
    }
    let mut layer = items;
    while layer.len() > 1 {
        let mut next = Vec::with_capacity(layer.len().div_ceil(2));
        let mut iter = layer.into_iter();
        while let Some(a) = iter.next() {
            if let Some(b) = iter.next() {
                let combined = if is_and {
                    RefinePred::And(Box::new(a), Box::new(b))
                } else {
                    RefinePred::Or(Box::new(a), Box::new(b))
                };
                next.push(combined);
            } else {
                next.push(a);
            }
        }
        layer = next;
    }
    layer
        .into_iter()
        .next()
        .unwrap_or(RefinePred::BoolLit(is_and))
}

fn canon_pred_to_surface(
    pred: &CanonRefinePred,
    allowed_vars: &mut BTreeSet<String>,
) -> Result<RefinePred, FlatDagError> {
    match pred {
        CanonRefinePred::BoolLit(b) => Ok(RefinePred::BoolLit(*b)),
        CanonRefinePred::Cmp { op, lhs, rhs } => {
            let surface_op = match op {
                CanonCmpOp::Eq => RefineCmpOp::Eq,
                CanonCmpOp::Ne => RefineCmpOp::Ne,
                CanonCmpOp::Lt => RefineCmpOp::Lt,
                CanonCmpOp::Le => RefineCmpOp::Le,
            };
            Ok(RefinePred::Cmp {
                op: surface_op,
                lhs: canon_expr_to_surface(lhs, allowed_vars)?,
                rhs: canon_expr_to_surface(rhs, allowed_vars)?,
            })
        }
        CanonRefinePred::Not(inner) => Ok(RefinePred::Not(Box::new(canon_pred_to_surface(
            inner,
            allowed_vars,
        )?))),
        CanonRefinePred::And(items) | CanonRefinePred::Or(items) => {
            let is_and = matches!(pred, CanonRefinePred::And(_));
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(canon_pred_to_surface(item, allowed_vars)?);
            }
            Ok(fold_balanced_preds(out, is_and))
        }
    }
}

fn mismatch_err(msg: &str) -> FlatDagError {
    FlatDagError::new(E_FLAT_DAG_ROOT_TYPE_MISMATCH, msg)
}

fn hex_to_bytes32(hex: &Blake3Hex) -> Result<[u8; 32], FlatDagError> {
    hex.to_bytes_32()
        .map_err(|e| FlatDagError::new(E_FLAT_DAG_DIGEST_MISMATCH, e.to_string()))
}

fn check_non_empty(len: usize, label: &str) -> Result<(), FlatDagError> {
    if len == 0 {
        return Err(FlatDagError::new(
            E_FLAT_DAG_EMPTY,
            format!("{label}: flat DAG must contain at least one node"),
        ));
    }
    Ok(())
}

fn check_topological_index(
    child_idx: u32,
    bound_idx: u32,
    label: &str,
) -> Result<(), FlatDagError> {
    if child_idx >= bound_idx {
        return Err(FlatDagError::new(
            E_FLAT_DAG_CYCLE,
            format!("{label} index {child_idx} must be strictly less than {bound_idx}"),
        ));
    }
    Ok(())
}

fn check_cap(actual: usize, max: usize, label: &str) -> Result<(), FlatDagError> {
    if actual > max {
        return Err(FlatDagError::new(
            E_FLAT_DAG_CAPACITY_EXCEEDED,
            format!("{label} ({actual}) exceeds maximum ({max})"),
        ));
    }
    Ok(())
}

fn checked_u32(v: usize, label: &str) -> Result<u32, FlatDagError> {
    u32::try_from(v).map_err(|_| {
        FlatDagError::new(
            E_FLAT_DAG_CAPACITY_EXCEEDED,
            format!("{label}={v} exceeds u32::MAX"),
        )
    })
}

fn convert_slots3(slots: [usize; 3]) -> Result<[u32; 3], FlatDagError> {
    Ok([
        checked_u32(slots[0], "slot0")?,
        checked_u32(slots[1], "slot1")?,
        checked_u32(slots[2], "slot2")?,
    ])
}

fn convert_usize_vec(items: &[usize], label: &str) -> Result<Vec<u32>, FlatDagError> {
    let mut out = Vec::with_capacity(items.len());
    for &item in items {
        out.push(checked_u32(item, label)?);
    }
    Ok(out)
}

fn convert_usize_u64_pairs(
    items: &[(usize, u64)],
    label: &str,
) -> Result<Vec<(u32, u64)>, FlatDagError> {
    let mut out = Vec::with_capacity(items.len());
    for &(a, n) in items {
        out.push((checked_u32(a, label)?, n));
    }
    Ok(out)
}

fn consume_tree_budget(budget: &mut usize) -> Result<(), FlatDagError> {
    if *budget == 0 {
        return Err(FlatDagError::new(
            E_FLAT_DAG_CAPACITY_EXCEEDED,
            format!(
                "expanded AST tree exceeded MAX_FLAT_DAG_TREE_NODES ({MAX_FLAT_DAG_TREE_NODES})"
            ),
        ));
    }
    *budget = budget.saturating_sub(1);
    Ok(())
}

fn pop_value<T>(stack: &mut Vec<T>, label: &str) -> Result<T, FlatDagError> {
    stack.pop().ok_or_else(|| {
        FlatDagError::new(
            E_FLAT_DAG_ROOT_TYPE_MISMATCH,
            format!("missing stack operand while processing {label}"),
        )
    })
}

fn pop_single_root<T>(stack: &mut Vec<T>, label: &str) -> Result<T, FlatDagError> {
    let root = pop_value(stack, label)?;
    if !stack.is_empty() {
        return Err(FlatDagError::new(
            E_FLAT_DAG_ROOT_TYPE_MISMATCH,
            format!("{label} left unconsumed stack entries"),
        ));
    }
    Ok(root)
}
