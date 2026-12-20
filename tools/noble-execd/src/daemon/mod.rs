#![forbid(unsafe_code)]
//! Persistent Unix-domain-socket `.npkg` admission daemon state and bounded cache index.

pub mod server;

pub use server::{run_foreground, spawn, Handle};

/// Hard upper bound on in-memory verified admission entries to prevent unbounded growth.
pub const MAX_IN_MEMORY_ENTRIES: usize = 4096;

/// Default total in-flight `.npkg` byte budget across all concurrent worker threads (256 MiB).
/// Prevents 4 concurrent workers from spiking 4 x 256 MiB = 1 GiB simultaneously.
pub const DEFAULT_MAX_IN_FLIGHT_ADMISSION_BYTES: u64 = 256 * 1024 * 1024;

/// Explicit configuration for launching `noble-execd`.
#[derive(Clone, Debug)]
pub struct Config {
    pub socket_path: std::path::PathBuf,
    pub cache_dir: std::path::PathBuf,
    pub pubkey: noble_pcc::pqc_lms::LmsPublicKey,
    pub live_replay: Option<noble_witness_check::PackageSoLiveReplayConfig>,
    pub fsverity_mode: crate::cache::FsVerityMode,
    pub fsverity_bin: Option<std::path::PathBuf>,
    pub cache_verify_mode: crate::cache::VerifyMode,
    pub socket_mode: u32,
    /// Optional list of allowed root directories for admitted `.npkg` files.
    /// When non-empty, every admitted `npkg_path` must reside under one of these canonical roots.
    pub allowed_npkg_roots: Vec<std::path::PathBuf>,
    /// Hard cap on total concurrent in-flight `.npkg` bytes being read/verified across workers.
    pub max_in_flight_bytes: u64,
}

const V3_POLICY_KEY_DOMAIN: &[u8] = b"noble-execd-v3-policy-key/v1\0";
const V3_AUTH_KEY_DOMAIN: &[u8] = b"noble-execd-v3-auth-key/v1\0";

/// Typed warm-cache lookup key for `.npkg` v3 daemon admissions.
///
/// The private fields and single constructor make looking up or inserting a v3 warm-cache entry
/// without hashing the COMPLETE `(npkg_b3, kind, policy, auth)` tuple a compile error,
/// closing warm-cache policy and signature bypasses by construction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct V3AdmitCacheKey {
    npkg_b3: [u8; 32],
    kind: crate::admit::AdmissionKind,
    policy_digest_b3: [u8; 32],
    auth_context_b3: [u8; 32],
}

impl V3AdmitCacheKey {
    pub fn new(
        npkg_b3: [u8; 32],
        kind: crate::admit::AdmissionKind,
        auth: &noble_verify_core::npkg_v3_core::NpkgV3Auth<'_>,
        policy: &noble_verify_core::npkg_v3_core::NpkgV3AdmissionPolicy<'_>,
    ) -> Self {
        Self {
            npkg_b3,
            kind,
            policy_digest_b3: hash_v3_admission_policy(policy),
            auth_context_b3: hash_v3_auth_context(auth),
        }
    }

    pub const fn npkg_b3(&self) -> &[u8; 32] {
        &self.npkg_b3
    }

    pub const fn kind(&self) -> crate::admit::AdmissionKind {
        self.kind
    }

    pub const fn policy_digest_b3(&self) -> &[u8; 32] {
        &self.policy_digest_b3
    }

    pub const fn auth_context_b3(&self) -> &[u8; 32] {
        &self.auth_context_b3
    }
}

fn hash_v3_level_ast(
    h: &mut blake3::Hasher,
    lvl: &noble_verify_core::option_b_dag::OptionBNoStdLevelAst,
) {
    use noble_verify_core::option_b_dag::OptionBNoStdLevelAst;
    match lvl {
        OptionBNoStdLevelAst::Zero => {
            h.update(&[0x01]);
        }
        OptionBNoStdLevelAst::Succ(inner) => {
            h.update(&[0x02]);
            hash_v3_level_ast(h, inner);
        }
        OptionBNoStdLevelAst::Max(a, b) => {
            h.update(&[0x03]);
            hash_v3_level_ast(h, a);
            hash_v3_level_ast(h, b);
        }
        OptionBNoStdLevelAst::IMax(a, b) => {
            h.update(&[0x04]);
            hash_v3_level_ast(h, a);
            hash_v3_level_ast(h, b);
        }
        OptionBNoStdLevelAst::Param(name) => {
            h.update(&[0x05]);
            h.update(&(name.len() as u64).to_le_bytes());
            h.update(name.as_bytes());
        }
    }
}

fn hash_v3_expr_ast(
    h: &mut blake3::Hasher,
    ast: &noble_verify_core::option_b_dag::OptionBNoStdExprAst,
) {
    use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
    match ast {
        OptionBNoStdExprAst::BVar(idx) => {
            h.update(&[0x01]);
            h.update(&idx.to_le_bytes());
        }
        OptionBNoStdExprAst::Sort(lvl) => {
            h.update(&[0x02]);
            h.update(&lvl.to_le_bytes());
        }
        OptionBNoStdExprAst::Const(name) => {
            h.update(&[0x03]);
            h.update(&(name.len() as u64).to_le_bytes());
            h.update(name.as_bytes());
        }
        OptionBNoStdExprAst::ConstLevels(name, levels) => {
            h.update(&[0x0b]);
            h.update(&(name.len() as u64).to_le_bytes());
            h.update(name.as_bytes());
            h.update(&(levels.len() as u64).to_le_bytes());
            for lvl in levels {
                hash_v3_level_ast(h, lvl);
            }
        }
        OptionBNoStdExprAst::App(f, a) => {
            h.update(&[0x04]);
            hash_v3_expr_ast(h, f);
            hash_v3_expr_ast(h, a);
        }
        OptionBNoStdExprAst::Lam { ty, body } => {
            h.update(&[0x05]);
            hash_v3_expr_ast(h, ty);
            hash_v3_expr_ast(h, body);
        }
        OptionBNoStdExprAst::ForallE { ty, body } => {
            h.update(&[0x06]);
            hash_v3_expr_ast(h, ty);
            hash_v3_expr_ast(h, body);
        }
        OptionBNoStdExprAst::LetE { ty, val, body } => {
            h.update(&[0x07]);
            hash_v3_expr_ast(h, ty);
            hash_v3_expr_ast(h, val);
            hash_v3_expr_ast(h, body);
        }
        OptionBNoStdExprAst::Proj {
            type_name,
            idx,
            struct_expr,
        } => {
            h.update(&[0x08]);
            h.update(&(type_name.len() as u64).to_le_bytes());
            h.update(type_name.as_bytes());
            h.update(&idx.to_le_bytes());
            hash_v3_expr_ast(h, struct_expr);
        }
        OptionBNoStdExprAst::NatVal(val) => {
            h.update(&[0x09]);
            h.update(&(val.len() as u64).to_le_bytes());
            h.update(val.as_bytes());
        }
        OptionBNoStdExprAst::StrVal(val) => {
            h.update(&[0x0a]);
            h.update(&(val.len() as u64).to_le_bytes());
            h.update(val.as_bytes());
        }
    }
}

fn hash_v3_admission_policy(
    policy: &noble_verify_core::npkg_v3_core::NpkgV3AdmissionPolicy<'_>,
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(V3_POLICY_KEY_DOMAIN);
    h.update(&policy.base_checkpoint.closure_blake3());
    h.update(&(policy.base_checkpoint.base_decl_count() as u64).to_le_bytes());

    match policy.expected_symbol_spec_ids {
        None => {
            h.update(&[0u8]);
        }
        Some(map) => {
            h.update(&[1u8]);
            h.update(&(map.len() as u64).to_le_bytes());
            for ((isa, sym), spec_id) in map {
                h.update(&(isa.len() as u64).to_le_bytes());
                h.update(isa.as_bytes());
                h.update(&(sym.len() as u64).to_le_bytes());
                h.update(sym.as_bytes());
                h.update(spec_id);
            }
        }
    }

    h.update(&[1u8]);
    h.update(&(policy.expected_statements.len() as u64).to_le_bytes());
    for ((isa, sym), ast) in policy.expected_statements {
        h.update(&(isa.len() as u64).to_le_bytes());
        h.update(isa.as_bytes());
        h.update(&(sym.len() as u64).to_le_bytes());
        h.update(sym.as_bytes());
        hash_v3_expr_ast(&mut h, ast);
    }

    h.update(&[1u8]);
    h.update(&(policy.symbol_bindings.len() as u64).to_le_bytes());
    for ((isa, sym), binding) in policy.symbol_bindings {
        h.update(&(isa.len() as u64).to_le_bytes());
        h.update(isa.as_bytes());
        h.update(&(sym.len() as u64).to_le_bytes());
        h.update(sym.as_bytes());
        h.update(&(binding.code_def.len() as u64).to_le_bytes());
        h.update(binding.code_def.as_bytes());
        let layout_tag = match binding.code_layout {
            noble_verify_core::option_b_dag::ByteListLayout::FlatU8 => 0u8,
            noble_verify_core::option_b_dag::ByteListLayout::ChunkedListU8 => 1u8,
        };
        h.update(&[layout_tag]);
        h.update(&binding.meaning_closure_blake3);
    }

    h.update(&policy.limits.max_steps.to_le_bytes());
    h.update(&(policy.limits.max_depth as u64).to_le_bytes());
    h.update(&(policy.limits.max_expr_nodes as u64).to_le_bytes());
    h.update(&(policy.limits.max_decls as u64).to_le_bytes());
    *h.finalize().as_bytes()
}

fn hash_v3_custody(
    h: &mut blake3::Hasher,
    custody: noble_verify_core::npkg_v3_core::ReleaseKeyCustodyProfile,
) {
    let tag = match custody {
        noble_verify_core::npkg_v3_core::ReleaseKeyCustodyProfile::ProductionRelease => 1u8,
        noble_verify_core::npkg_v3_core::ReleaseKeyCustodyProfile::DevTestOnly => 2u8,
    };
    h.update(&[tag]);
}

fn hash_opt_digest(h: &mut blake3::Hasher, d: &Option<[u8; 32]>) {
    match d {
        None => {
            h.update(&[0u8]);
        }
        Some(bytes) => {
            h.update(&[1u8]);
            h.update(bytes);
        }
    }
}

fn hash_v3_auth_context(auth: &noble_verify_core::npkg_v3_core::NpkgV3Auth<'_>) -> [u8; 32] {
    use noble_verify_core::npkg_v3_core::NpkgV3Auth;
    let mut h = blake3::Hasher::new();
    h.update(V3_AUTH_KEY_DOMAIN);
    match auth {
        NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id,
            expected_exec_text_blake3,
            expected_artifact_blake3,
        } => {
            h.update(&[0u8]);
            hash_opt_digest(&mut h, expected_spec_id);
            hash_opt_digest(&mut h, expected_exec_text_blake3);
            hash_opt_digest(&mut h, expected_artifact_blake3);
        }
        NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        } => {
            h.update(&[1u8]);
            hash_v3_custody(&mut h, *custody);
            let pk_bytes = pubkey.to_bytes();
            let sig_bytes = signature.to_bytes();
            h.update(&(pk_bytes.len() as u64).to_le_bytes());
            h.update(&pk_bytes);
            h.update(&(sig_bytes.len() as u64).to_le_bytes());
            h.update(&sig_bytes);
        }
        NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        } => {
            h.update(&[2u8]);
            hash_v3_custody(&mut h, *custody);
            let pk_bytes = pubkey.to_bytes();
            let sig_bytes = signature.to_bytes();
            h.update(&(pk_bytes.len() as u64).to_le_bytes());
            h.update(&pk_bytes);
            h.update(&(sig_bytes.len() as u64).to_le_bytes());
            h.update(&sig_bytes);
        }
        NpkgV3Auth::PinnedHssSignatureV3 {
            pubkey,
            signature,
            custody,
        } => {
            h.update(&[3u8]);
            hash_v3_custody(&mut h, *custody);
            let pk_bytes = pubkey.to_bytes();
            let sig_bytes = signature.to_bytes();
            h.update(&(pk_bytes.len() as u64).to_le_bytes());
            h.update(&pk_bytes);
            h.update(&(sig_bytes.len() as u64).to_le_bytes());
            h.update(&sig_bytes);
        }
    }
    *h.finalize().as_bytes()
}

/// Separate cache namespaces so legacy socket admissions and `.npkg` v3 policy-bound admissions
/// can NEVER collide in `AdmissionIndex`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum AdmissionCacheKey {
    LegacySocket {
        npkg_b3: [u8; 32],
        kind: crate::admit::AdmissionKind,
    },
    V3(V3AdmitCacheKey),
}

#[derive(Clone, Debug)]
struct CachedEntry {
    admission: crate::admit::VerifiedAdmission,
    cached: crate::cache::PayloadRecord,
}

struct AdmissionIndex {
    entries: std::collections::BTreeMap<AdmissionCacheKey, CachedEntry>,
    fifo_order: std::collections::VecDeque<AdmissionCacheKey>,
    verifications_total: u64,
    cache_hits: u64,
    cache_misses: u64,
    denials_total: u64,
    exec_admissions_total: u64,
    library_admissions_total: u64,
}

impl AdmissionIndex {
    fn new() -> Self {
        Self {
            entries: std::collections::BTreeMap::new(),
            fifo_order: std::collections::VecDeque::with_capacity(64),
            verifications_total: 0,
            cache_hits: 0,
            cache_misses: 0,
            denials_total: 0,
            exec_admissions_total: 0,
            library_admissions_total: 0,
        }
    }

    fn insert_bounded(&mut self, key: AdmissionCacheKey, entry: CachedEntry) {
        if self.entries.contains_key(&key) {
            self.entries.insert(key, entry);
            return;
        }
        while self.entries.len() >= MAX_IN_MEMORY_ENTRIES {
            if let Some(oldest) = self.fifo_order.pop_front() {
                let _ = self.entries.remove(&oldest);
            } else {
                break;
            }
        }
        self.entries.insert(key, entry);
        self.fifo_order.push_back(key);
    }
}

/// RAII reservation guard for concurrent in-flight admission bytes, backed by
/// Verus-verified `noble_pcc_core::execd_slot_core::{plan_in_flight_acquire, plan_in_flight_release}`.
struct InFlightByteGuard<'a> {
    counter: &'a std::sync::atomic::AtomicU64,
    limit: u64,
    reserved: u64,
}

impl<'a> InFlightByteGuard<'a> {
    fn try_acquire(
        counter: &'a std::sync::atomic::AtomicU64,
        limit: u64,
        bytes: u64,
    ) -> Result<Self, crate::error::Failure> {
        let mut current = counter.load(std::sync::atomic::Ordering::Acquire);
        loop {
            let (next, needed) = match noble_pcc_core::execd_slot_core::plan_in_flight_acquire(
                current, limit, bytes,
            ) {
                Ok(planned) => planned,
                Err(noble_pcc_core::execd_slot_core::InFlightBudgetError::BudgetOverflow) => {
                    return Err(crate::error::Failure::new(
                        crate::error::E_CONCURRENCY_LIMIT,
                        "daemon in-flight admission byte budget overflow",
                    ));
                }
                Err(noble_pcc_core::execd_slot_core::InFlightBudgetError::BudgetExceeded) => {
                    let needed =
                        noble_pcc_core::execd_slot_core::normalize_in_flight_reservation(bytes);
                    return Err(crate::error::Failure::new(
                        crate::error::E_CONCURRENCY_LIMIT,
                        format!(
                            "daemon in-flight admission byte budget exhausted ({current} + {needed} > {limit} B)"
                        ),
                    ));
                }
                Err(
                    noble_pcc_core::execd_slot_core::InFlightBudgetError::InvalidBudgetLimit
                    | noble_pcc_core::execd_slot_core::InFlightBudgetError::InFlightExceedsLimit
                    | noble_pcc_core::execd_slot_core::InFlightBudgetError::ReleaseUnderflow,
                ) => {
                    return Err(crate::error::Failure::new(
                        crate::error::E_CONCURRENCY_LIMIT,
                        "daemon in-flight admission byte budget invariant violated",
                    ));
                }
            };
            match counter.compare_exchange_weak(
                current,
                next,
                std::sync::atomic::Ordering::AcqRel,
                std::sync::atomic::Ordering::Acquire,
            ) {
                Ok(_) => {
                    return Ok(Self {
                        counter,
                        limit,
                        reserved: needed,
                    });
                }
                Err(observed) => current = observed,
            }
        }
    }

    const fn reserved_bytes(&self) -> u64 {
        self.reserved
    }
}

impl Drop for InFlightByteGuard<'_> {
    fn drop(&mut self) {
        let mut current = self.counter.load(std::sync::atomic::Ordering::Acquire);
        loop {
            let Ok(next) = noble_pcc_core::execd_slot_core::plan_in_flight_release(
                current,
                self.limit,
                self.reserved,
            ) else {
                // Fail-safe non-underflowing floor if counter was externally corrupted.
                let floored = current.saturating_sub(self.reserved);
                match self.counter.compare_exchange_weak(
                    current,
                    floored,
                    std::sync::atomic::Ordering::AcqRel,
                    std::sync::atomic::Ordering::Acquire,
                ) {
                    Ok(_) => break,
                    Err(observed) => {
                        current = observed;
                        continue;
                    }
                }
            };
            match self.counter.compare_exchange_weak(
                current,
                next,
                std::sync::atomic::Ordering::AcqRel,
                std::sync::atomic::Ordering::Acquire,
            ) {
                Ok(_) => break,
                Err(observed) => current = observed,
            }
        }
    }
}

/// Core shared daemon state handling RPC admission and cache accounting.
pub struct State {
    pubkey: noble_pcc::pqc_lms::LmsPublicKey,
    pubkey_blake3: String,
    live_replay: Option<noble_witness_check::PackageSoLiveReplayConfig>,
    cache: crate::cache::PayloadStore,
    allowed_npkg_roots: Vec<std::path::PathBuf>,
    max_in_flight_bytes: u64,
    in_flight_bytes: std::sync::atomic::AtomicU64,
    index: std::sync::Mutex<AdmissionIndex>,
}

fn canonicalize_allowed_roots(
    roots: &[std::path::PathBuf],
) -> Result<Vec<std::path::PathBuf>, crate::error::Failure> {
    let mut canonical_roots = Vec::with_capacity(roots.len());
    for root in roots {
        if root.as_os_str().is_empty()
            || !root.is_absolute()
            || root
                .components()
                .any(|c| matches!(c, std::path::Component::ParentDir))
        {
            return Err(crate::error::Failure::new(
                crate::error::E_USAGE,
                format!(
                    "allowed_npkg_root `{}` must be an absolute path without `..`",
                    root.display()
                ),
            ));
        }
        let canon = std::fs::canonicalize(root).map_err(|e| {
            crate::error::Failure::new(
                crate::error::E_IO,
                format!(
                    "failed canonicalizing allowed_npkg_root `{}`: {e}",
                    root.display()
                ),
            )
        })?;
        let meta = std::fs::metadata(&canon).map_err(|e| {
            crate::error::Failure::new(
                crate::error::E_IO,
                format!("failed stat allowed_npkg_root `{}`: {e}", canon.display()),
            )
        })?;
        if !meta.is_dir() {
            return Err(crate::error::Failure::new(
                crate::error::E_USAGE,
                format!("allowed_npkg_root `{}` is not a directory", canon.display()),
            ));
        }
        canonical_roots.push(canon);
    }
    Ok(canonical_roots)
}

impl State {
    pub fn new(config: &Config) -> Result<Self, crate::error::Failure> {
        let Config {
            socket_path: _,
            cache_dir,
            pubkey,
            live_replay,
            fsverity_mode,
            fsverity_bin,
            cache_verify_mode,
            socket_mode: _,
            allowed_npkg_roots,
            max_in_flight_bytes,
        } = config;
        if *max_in_flight_bytes == 0 {
            return Err(crate::error::Failure::new(
                crate::error::E_USAGE,
                "max_in_flight_bytes must be >= 1",
            ));
        }
        crate::admit::reject_dev_ci_pubkey(pubkey)?;
        let canonical_roots = canonicalize_allowed_roots(allowed_npkg_roots)?;
        let cache = crate::cache::PayloadStore::open(
            cache_dir.clone(),
            *fsverity_mode,
            fsverity_bin.clone(),
            *cache_verify_mode,
        )?;
        let pubkey_blake3 = blake3::hash(&pubkey.to_bytes()).to_hex().to_string();
        Ok(Self {
            pubkey: pubkey.clone(),
            pubkey_blake3,
            live_replay: live_replay.clone(),
            cache,
            allowed_npkg_roots: canonical_roots,
            max_in_flight_bytes: *max_in_flight_bytes,
            in_flight_bytes: std::sync::atomic::AtomicU64::new(0),
            index: std::sync::Mutex::new(AdmissionIndex::new()),
        })
    }

    pub fn handle_request(
        &self,
        req: crate::rpc::protocol::Request,
    ) -> crate::rpc::protocol::Response {
        match req {
            crate::rpc::protocol::Request::Health => {
                crate::rpc::protocol::Response::Health(crate::rpc::protocol::HealthPayload {
                    schema: crate::DAEMON_SCHEMA.to_string(),
                    status: "ok".to_string(),
                    pubkey_blake3: self.pubkey_blake3.clone(),
                    is_require_replayed: self.live_replay.is_some(),
                    fsverity_mode: self.cache.fsverity_mode().as_str().to_string(),
                    cache_verify_mode: self.cache.verify_mode().as_str().to_string(),
                })
            }
            crate::rpc::protocol::Request::CacheStatus => self.handle_cache_status(),
            crate::rpc::protocol::Request::ExecAdmit { npkg_path } => {
                self.handle_admit(&npkg_path, crate::admit::AdmissionKind::Exec)
            }
            crate::rpc::protocol::Request::LibraryAdmit { npkg_path } => {
                self.handle_admit(&npkg_path, crate::admit::AdmissionKind::Library)
            }
        }
    }

    fn handle_cache_status(&self) -> crate::rpc::protocol::Response {
        let guard = match self.index.lock() {
            Ok(g) => g,
            Err(_) => {
                return denied_response(&crate::error::Failure::new(
                    crate::error::E_CACHE_CORRUPT,
                    "daemon admission index lock poisoned",
                ));
            }
        };
        let Ok(cached_entries) = u64::try_from(guard.entries.len()) else {
            return denied_response(&crate::error::Failure::new(
                crate::error::E_CACHE_CORRUPT,
                "cached entry count exceeds u64",
            ));
        };
        crate::rpc::protocol::Response::CacheStatus(crate::rpc::protocol::CacheStatusPayload {
            schema: crate::DAEMON_SCHEMA.to_string(),
            cache_dir: self.cache.dir().display().to_string(),
            cached_entries,
            verifications_total: guard.verifications_total,
            cache_hits: guard.cache_hits,
            cache_misses: guard.cache_misses,
            denials_total: guard.denials_total,
            exec_admissions_total: guard.exec_admissions_total,
            library_admissions_total: guard.library_admissions_total,
            fsverity_mode: self.cache.fsverity_mode().as_str().to_string(),
            cache_verify_mode: self.cache.verify_mode().as_str().to_string(),
        })
    }

    fn handle_admit(
        &self,
        npkg_path: &str,
        kind: crate::admit::AdmissionKind,
    ) -> crate::rpc::protocol::Response {
        match self.admit_inner(npkg_path, kind) {
            Ok(payload) => crate::rpc::protocol::Response::Admitted(payload),
            Err(err) => {
                if let Ok(mut guard) = self.index.lock() {
                    guard.denials_total = guard.denials_total.saturating_add(1);
                }
                denied_response(&err)
            }
        }
    }

    fn validate_npkg_path(
        &self,
        npkg_path: &str,
    ) -> Result<std::path::PathBuf, crate::error::Failure> {
        let path = std::path::Path::new(npkg_path);
        if npkg_path.is_empty()
            || !path.is_absolute()
            || path
                .components()
                .any(|c| matches!(c, std::path::Component::ParentDir))
        {
            return Err(crate::error::Failure::new(
                crate::error::E_USAGE,
                format!(
                    "npkg_path `{npkg_path}` must be an absolute path without `..` traversal components"
                ),
            ));
        }
        if self.allowed_npkg_roots.is_empty() {
            return Ok(path.to_path_buf());
        }
        if let Ok(meta) = std::fs::symlink_metadata(path) {
            if meta.file_type().is_symlink() {
                return Err(crate::error::Failure::new(
                    crate::error::E_SYMLINK_REJECTED,
                    format!(
                        "npkg `{}` rejected: symlink not allowed (O_NOFOLLOW)",
                        path.display()
                    ),
                ));
            }
        }
        let Some(parent) = path.parent() else {
            return Err(crate::error::Failure::new(
                crate::error::E_PATH_NOT_ALLOWED,
                format!("npkg_path `{npkg_path}` has no parent directory"),
            ));
        };
        let Some(file_name) = path.file_name() else {
            return Err(crate::error::Failure::new(
                crate::error::E_PATH_NOT_ALLOWED,
                format!("npkg_path `{npkg_path}` has no file name"),
            ));
        };
        // Walk every ancestor component of `parent` to reject intermediate directory symlinks
        // fail-closed before canonicalization or open.
        crate::io::verify_no_symlink_components(parent, "npkg parent dir")?;
        let canonical_parent = std::fs::canonicalize(parent).map_err(|e| {
            crate::error::Failure::new(
                crate::error::E_PATH_NOT_ALLOWED,
                format!(
                    "failed canonicalizing npkg parent dir `{}`: {e}",
                    parent.display()
                ),
            )
        })?;
        let candidate = canonical_parent.join(file_name);
        if !self
            .allowed_npkg_roots
            .iter()
            .any(|root| candidate.starts_with(root))
        {
            return Err(crate::error::Failure::new(
                crate::error::E_PATH_NOT_ALLOWED,
                format!(
                    "npkg_path `{}` is outside configured allowed_npkg_roots",
                    candidate.display()
                ),
            ));
        }
        Ok(candidate)
    }

    fn admit_inner(
        &self,
        npkg_path: &str,
        kind: crate::admit::AdmissionKind,
    ) -> Result<crate::rpc::protocol::AdmitWirePayload, crate::error::Failure> {
        let validated_path = self.validate_npkg_path(npkg_path)?;
        let file = crate::io::open_regular_nofollow(&validated_path, "npkg")?;
        let stat = crate::io::snapshot_file_stat(&file, "npkg")?;
        // Post-open kernel fd-path verification closes intermediate-directory symlink TOCTOU
        // between `validate_npkg_path` and `open_regular_nofollow` with zero `unsafe`.
        let confirmed_path =
            crate::io::verify_open_fd_confined(&file, &stat, &self.allowed_npkg_roots, "npkg")?;
        if stat.len > noble_witness_check::npkg::NPKG_MAX_FILE_BYTES {
            return Err(crate::error::Failure::new(
                "E_NPKG_TOO_LARGE",
                format!(
                    "npkg `{}` size {} B exceeds {}-byte cap",
                    confirmed_path.display(),
                    stat.len,
                    noble_witness_check::npkg::NPKG_MAX_FILE_BYTES
                ),
            ));
        }
        let byte_budget_guard = InFlightByteGuard::try_acquire(
            &self.in_flight_bytes,
            self.max_in_flight_bytes,
            stat.len,
        )?;
        let bounded_budget = stat
            .len
            .min(byte_budget_guard.reserved_bytes())
            .min(noble_witness_check::npkg::NPKG_MAX_FILE_BYTES);
        let read = crate::io::read_open_regular_file_bounded(
            file,
            stat,
            &confirmed_path,
            bounded_budget,
            "npkg",
            "E_NPKG_TOO_LARGE",
        )?;
        let npkg_b3 = *blake3::hash(&read.bytes).as_bytes();
        if noble_witness_check::npkg_v3::is_npkg_v3_bytes(&read.bytes) {
            return Err(crate::error::Failure::new(
                noble_verify_core::npkg_v3_core::E_NPKG_V3_UNBOUND_STATEMENT,
                "live socket admission for .npkg v3 requires consumer-owned expected_statements and BaseEnvCheckpoint via State::admit_v3_bytes / verify_npkg_v3_bytes_for_daemon",
            ));
        }

        let cache_key = AdmissionCacheKey::LegacySocket { npkg_b3, kind };
        if let Some(hit) = self.try_warm_hit(cache_key, kind)? {
            return Ok(hit);
        }

        let replay_policy = match self.live_replay.as_ref() {
            Some(cfg) => noble_witness_check::NpkgReplayPolicy::RequireLiveReplay(cfg),
            None => noble_witness_check::NpkgReplayPolicy::StaticUnreplayed,
        };
        {
            let mut guard = self.index.lock().map_err(|_| lock_poisoned_err())?;
            guard.cache_misses = guard.cache_misses.saturating_add(1);
            guard.verifications_total = guard.verifications_total.saturating_add(1);
        }

        crate::admit::reject_dev_ci_pubkey(&self.pubkey)?;
        let (admission, payload_slice) =
            crate::admit::verify_npkg_bytes(&read.bytes, &self.pubkey, replay_policy)?;
        admission.ensure_executable_if_required(kind)?;

        let cached = self
            .cache
            .materialize_verified(admission.artifact_blake3_hex(), payload_slice)?;
        let wire = build_admit_wire(&admission, &cached, false);

        {
            let mut guard = self.index.lock().map_err(|_| lock_poisoned_err())?;
            guard.insert_bounded(cache_key, CachedEntry { admission, cached });
            record_kind_stat(&mut guard, kind);
        }
        Ok(wire)
    }

    /// Admit a statement-bound `.npkg` v3 package directly into the daemon cache & index
    /// using the daemon's pinned LMS root key under `ProductionRelease` custody.
    pub fn admit_v3_bytes(
        &self,
        npkg_bytes: &[u8],
        kind: crate::admit::AdmissionKind,
        signature: &noble_verify_core::pqc_lms::LmsSignature,
        policy: &noble_verify_core::npkg_v3_core::NpkgV3AdmissionPolicy<'_>,
    ) -> Result<crate::rpc::protocol::AdmitWirePayload, crate::error::Failure> {
        crate::admit::reject_dev_ci_pubkey(&self.pubkey)?;
        let npkg_b3 = *blake3::hash(npkg_bytes).as_bytes();
        let core_pk = noble_verify_core::pqc_lms::LmsPublicKey::from_bytes(&self.pubkey.to_bytes())
            .map_err(|e| {
                crate::error::Failure::new(
                    "E_WITNESS_INVALID_PUBKEY",
                    format!("failed converting daemon LMS pubkey: {e}"),
                )
            })?;
        let auth = noble_verify_core::npkg_v3_core::NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: &core_pk,
            signature,
            custody: noble_verify_core::npkg_v3_core::ReleaseKeyCustodyProfile::ProductionRelease,
        };
        let cache_key =
            AdmissionCacheKey::V3(V3AdmitCacheKey::new(npkg_b3, kind, &auth, policy));
        if let Some(hit) = self.try_warm_hit(cache_key, kind)? {
            return Ok(hit);
        }
        {
            let mut guard = self.index.lock().map_err(|_| lock_poisoned_err())?;
            guard.cache_misses = guard.cache_misses.saturating_add(1);
            guard.verifications_total = guard.verifications_total.saturating_add(1);
        }
        let (admission, payload_slice) =
            crate::admit::verify_npkg_v3_bytes_for_daemon(npkg_bytes, &auth, policy)?;
        admission.ensure_executable_if_required(kind)?;
        let cached = self
            .cache
            .materialize_verified(admission.artifact_blake3_hex(), payload_slice)?;
        let wire = build_admit_wire(&admission, &cached, false);
        {
            let mut guard = self.index.lock().map_err(|_| lock_poisoned_err())?;
            guard.insert_bounded(cache_key, CachedEntry { admission, cached });
            record_kind_stat(&mut guard, kind);
        }
        Ok(wire)
    }

    fn try_warm_hit(
        &self,
        cache_key: AdmissionCacheKey,
        kind: crate::admit::AdmissionKind,
    ) -> Result<Option<crate::rpc::protocol::AdmitWirePayload>, crate::error::Failure> {
        let maybe_entry = {
            let guard = self.index.lock().map_err(|_| lock_poisoned_err())?;
            guard.entries.get(&cache_key).cloned()
        };
        let Some(entry) = maybe_entry else {
            return Ok(None);
        };
        entry.admission.ensure_executable_if_required(kind)?;
        let validated = self
            .cache
            .validate_warm_hit(&entry.cached, entry.admission.artifact_blake3_hex())?;
        let wire = build_admit_wire(&entry.admission, &validated, true);
        let mut guard = self.index.lock().map_err(|_| lock_poisoned_err())?;
        guard.cache_hits = guard.cache_hits.saturating_add(1);
        record_kind_stat(&mut guard, kind);
        if validated != entry.cached {
            guard.insert_bounded(
                cache_key,
                CachedEntry {
                    admission: entry.admission,
                    cached: validated,
                },
            );
        }
        Ok(Some(wire))
    }
}

fn lock_poisoned_err() -> crate::error::Failure {
    crate::error::Failure::new(crate::error::E_CACHE_CORRUPT, "admission index lock poisoned")
}

fn record_kind_stat(guard: &mut AdmissionIndex, kind: crate::admit::AdmissionKind) {
    match kind {
        crate::admit::AdmissionKind::Exec => {
            guard.exec_admissions_total = guard.exec_admissions_total.saturating_add(1);
        }
        crate::admit::AdmissionKind::Library => {
            guard.library_admissions_total = guard.library_admissions_total.saturating_add(1);
        }
    }
}

fn build_admit_wire(
    admission: &crate::admit::VerifiedAdmission,
    cached: &crate::cache::PayloadRecord,
    is_cache_hit: bool,
) -> crate::rpc::protocol::AdmitWirePayload {
    crate::rpc::protocol::AdmitWirePayload {
        schema: crate::DAEMON_SCHEMA.to_string(),
        is_authenticated: true,
        is_execution_authorized: true,
        is_live_replayed: admission.is_live_replayed(),
        is_independent_kernel_verified: admission.is_independent_kernel_verified(),
        is_cache_hit,
        is_fsverity_enabled: cached.is_fsverity_enabled,
        npkg_blake3: admission.npkg_blake3_hex().to_string(),
        header_blake3: admission.header_blake3_hex().to_string(),
        spec_id: admission.spec_id_hex().to_string(),
        contract_id: admission.contract_id_hex().to_string(),
        abi_id: admission.abi_id_hex().to_string(),
        artifact_blake3: admission.artifact_blake3_hex().to_string(),
        exec_text_off: admission.exec_text_off(),
        exec_text_len: admission.exec_text_len(),
        exec_text_blake3: admission.exec_text_blake3_hex().to_string(),
        payload_cache_path: cached.path.display().to_string(),
        executable_entry_vaddr: admission.executable_entry_vaddr(),
        symtab_json: admission.symtab_json().to_string(),
        symbols: admission.symbols().to_vec(),
    }
}

pub(crate) fn denied_response(err: &crate::error::Failure) -> crate::rpc::protocol::Response {
    crate::rpc::protocol::Response::Denied(crate::rpc::protocol::DeniedPayload {
        schema: crate::DAEMON_SCHEMA.to_string(),
        error_code: err.code().to_string(),
        message: err.message().to_string(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};

    #[test]
    fn in_flight_byte_guard_enforces_verus_budget_conservation_and_rejects_exhaustion() {
        let counter = AtomicU64::new(0);
        let limit = 1024u64;

        let g1 = InFlightByteGuard::try_acquire(&counter, limit, 600).expect("acquire 600");
        assert_eq!(g1.reserved_bytes(), 600);
        assert_eq!(counter.load(Ordering::Acquire), 600);

        // Zero-byte request still consumes 1 byte via Verus normalization
        let g0 = InFlightByteGuard::try_acquire(&counter, limit, 0).expect("acquire 0->1");
        assert_eq!(g0.reserved_bytes(), 1);
        assert_eq!(counter.load(Ordering::Acquire), 601);

        // Exhaustion exploit attempt: 601 + 424 = 1025 > 1024 MUST fail closed without mutating counter
        let err = InFlightByteGuard::try_acquire(&counter, limit, 424)
            .err()
            .expect("exceeding max_in_flight_bytes MUST fail closed");
        assert_eq!(err.code(), crate::error::E_CONCURRENCY_LIMIT);
        assert_eq!(counter.load(Ordering::Acquire), 601);

        // Overflow exploit attempt: u64::MAX MUST fail closed
        let overflow_err = InFlightByteGuard::try_acquire(&counter, u64::MAX, u64::MAX)
            .err()
            .expect("u64 overflow MUST fail closed");
        assert_eq!(overflow_err.code(), crate::error::E_CONCURRENCY_LIMIT);
        assert_eq!(counter.load(Ordering::Acquire), 601);

        // Exact conservation on Drop
        drop(g0);
        assert_eq!(counter.load(Ordering::Acquire), 600);
        drop(g1);
        assert_eq!(counter.load(Ordering::Acquire), 0);
    }

    #[test]
    fn high1_v3_warm_cache_rejects_different_policy_and_invalid_signature() {
        use crate::agent_eval::tests::TestSigner;
        use noble_code_bind_fixture::{x86_nop_padded, CodeBindFixture, X86_ROOT};
        use noble_verify_core::npkg_v3_core::{
            build_npkg_v3_bytes, verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy,
            NpkgV3BuildInputs, NpkgV3BuildSymbol,
        };
        use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
        use noble_verify_core::{
            KernelCheckLimits, LmsSignature as CoreLmsSig, NpkgCoreIsaProfile, NpkgElfKind,
            NpkgFatLayoutMode,
        };

        let fixture = CodeBindFixture::get();
        let code = x86_nop_padded(16);
        let nld1 = fixture.proof_for(&code).nld1.clone();
        let (expected_stmts_a, bindings_a) =
            fixture.x86_policy_maps(&[(NpkgCoreIsaProfile::X86_64Avx2.as_str(), "warm_cache_sym")]);

        let mut exec_text = [0x90u8; 32];
        exec_text[..16].copy_from_slice(&code);
        let syms = [NpkgV3BuildSymbol {
            name: "warm_cache_sym",
            exec_offset: 0,
            size_bytes: 16,
            stack_bound_bytes: 0,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
            spec_id: [0x11; 32],
            target_root: X86_ROOT,
            nld1_bytes: &nld1,
        }];
        let npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [0x11; 32],
            contract_id: [0x22; 32],
            abi_id: [0x33; 32],
            metadata_bytes: b"{}",
            exec_text_bytes: &exec_text,
            payload_bytes: &exec_text,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &syms,
        })
        .expect("build valid v3 npkg");

        let signer = TestSigner::from_seed([0x61; 16], [0x72; 32]);
        let pcc_pk =
            noble_pcc::pqc_lms::LmsPublicKey::from_bytes(&signer.public_key_core().to_bytes())
                .expect("pcc pk");
        let msg = verify_npkg_v3_structural_bytes(&npkg)
            .expect("structural")
            .canonical_lms_signing_message_v3();
        let valid_sig = signer.sign_core(0, [0x11; 32], &msg);
        // Corrupt a byte of the LMS signature to produce an invalid signature.
        let mut bad_sig_bytes = valid_sig.to_bytes();
        let last = bad_sig_bytes.len() - 1;
        bad_sig_bytes[last] ^= 0xff;
        let invalid_sig = CoreLmsSig::from_bytes(&bad_sig_bytes).expect("bad sig bytes");

        let tmp = std::env::temp_dir().join(format!(
            "noble-execd-high1-cache-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::create_dir_all(&tmp).expect("mkdir tmp");
        let state = State::new(&Config {
            socket_path: tmp.join("execd.sock"),
            cache_dir: tmp.join("cache"),
            pubkey: pcc_pk,
            live_replay: None,
            fsverity_mode: crate::cache::FsVerityMode::Off,
            fsverity_bin: None,
            cache_verify_mode: crate::cache::VerifyMode::Rehash,
            socket_mode: 0o600,
            allowed_npkg_roots: Vec::new(),
            max_in_flight_bytes: DEFAULT_MAX_IN_FLIGHT_ADMISSION_BYTES,
        })
        .expect("init daemon state");

        let policy_a = NpkgV3AdmissionPolicy {
            base_checkpoint: &fixture.checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: &expected_stmts_a,
            symbol_bindings: &bindings_a,
            limits: KernelCheckLimits::default_nostd(),
        };

        // 1. Cold admit under Policy A + valid signature succeeds (`is_cache_hit == false`).
        let cold = state
            .admit_v3_bytes(
                &npkg,
                crate::admit::AdmissionKind::Library,
                &valid_sig,
                &policy_a,
            )
            .expect("cold admit under Policy A");
        assert!(!cold.is_cache_hit);

        // 2. Identical Policy A + valid signature hits warm cache (`is_cache_hit == true`).
        let warm = state
            .admit_v3_bytes(
                &npkg,
                crate::admit::AdmissionKind::Library,
                &valid_sig,
                &policy_a,
            )
            .expect("warm hit under identical Policy A + valid sig");
        assert!(warm.is_cache_hit);

        // 3. Policy B (different expected_statements) MUST MISS cache and FAIL CLOSED!
        let mut expected_stmts_b = expected_stmts_a.clone();
        expected_stmts_b.insert(
            (
                NpkgCoreIsaProfile::X86_64Avx2.as_str().to_string(),
                "warm_cache_sym".to_string(),
            ),
            OptionBNoStdExprAst::Const("False".to_string()),
        );
        let policy_b = NpkgV3AdmissionPolicy {
            expected_statements: &expected_stmts_b,
            ..policy_a.clone()
        };
        let err_pol_b = state
            .admit_v3_bytes(
                &npkg,
                crate::admit::AdmissionKind::Library,
                &valid_sig,
                &policy_b,
            )
            .expect_err("Policy B MUST NOT hit Policy A warm cache");
        assert_eq!(
            err_pol_b.code(),
            noble_verify_core::npkg_v3_core::E_NPKG_V3_REPLAY_FAILED
        );

        // 4. Policy C (different meaning_closure_blake3 pin) MUST MISS cache and FAIL CLOSED!
        let mut bindings_c = bindings_a.clone();
        for b in bindings_c.values_mut() {
            b.meaning_closure_blake3[0] ^= 0xff;
        }
        let policy_c = NpkgV3AdmissionPolicy {
            symbol_bindings: &bindings_c,
            ..policy_a.clone()
        };
        let err_pol_c = state
            .admit_v3_bytes(
                &npkg,
                crate::admit::AdmissionKind::Library,
                &valid_sig,
                &policy_c,
            )
            .expect_err("different meaning_closure_blake3 MUST NOT hit Policy A warm cache");
        assert_eq!(
            err_pol_c.code(),
            noble_verify_core::npkg_v3_core::E_NPKG_V3_MEANING_CLOSURE_MISMATCH
        );

        // 5. Same Policy A + INVALID signature MUST MISS cache and FAIL CLOSED!
        let err_sig = state
            .admit_v3_bytes(
                &npkg,
                crate::admit::AdmissionKind::Library,
                &invalid_sig,
                &policy_a,
            )
            .expect_err("invalid signature MUST NOT hit Policy A warm cache");
        assert_eq!(
            err_sig.code(),
            noble_verify_core::npkg_v3_core::E_NPKG_V3_LMS_SIGNATURE_INVALID
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }
}
