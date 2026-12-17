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

#[derive(Clone, Debug)]
struct CachedEntry {
    admission: crate::admit::VerifiedAdmission,
    cached: crate::cache::PayloadRecord,
}

struct AdmissionIndex {
    entries: std::collections::BTreeMap<[u8; 32], CachedEntry>,
    fifo_order: std::collections::VecDeque<[u8; 32]>,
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

    fn insert_bounded(&mut self, key: [u8; 32], entry: CachedEntry) {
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

        if let Some(hit) = self.try_warm_hit(npkg_b3, kind)? {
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
            if noble_witness_check::npkg_v3::is_npkg_v3_bytes(&read.bytes) {
                return Err(crate::error::Failure::new(
                    noble_verify_core::npkg_v3_core::E_NPKG_V3_UNBOUND_STATEMENT,
                    "live socket admission for .npkg v3 requires consumer-owned expected_statements and BaseEnvCheckpoint via State::admit_v3_bytes / verify_npkg_v3_bytes_for_daemon",
                ));
            } else {
                crate::admit::verify_npkg_bytes(&read.bytes, &self.pubkey, replay_policy)?
            };
        admission.ensure_executable_if_required(kind)?;

        let cached = self
            .cache
            .materialize_verified(admission.artifact_blake3_hex(), payload_slice)?;
        let wire = build_admit_wire(&admission, &cached, false);

        {
            let mut guard = self.index.lock().map_err(|_| lock_poisoned_err())?;
            guard.insert_bounded(npkg_b3, CachedEntry { admission, cached });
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
        replay_policy: &noble_verify_core::npkg_v3_core::NpkgV3ReplayPolicy<'_>,
    ) -> Result<crate::rpc::protocol::AdmitWirePayload, crate::error::Failure> {
        crate::admit::reject_dev_ci_pubkey(&self.pubkey)?;
        let npkg_b3 = *blake3::hash(npkg_bytes).as_bytes();
        if let Some(hit) = self.try_warm_hit(npkg_b3, kind)? {
            return Ok(hit);
        }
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
        {
            let mut guard = self.index.lock().map_err(|_| lock_poisoned_err())?;
            guard.cache_misses = guard.cache_misses.saturating_add(1);
            guard.verifications_total = guard.verifications_total.saturating_add(1);
        }
        let (admission, payload_slice) =
            crate::admit::verify_npkg_v3_bytes_for_daemon(npkg_bytes, &auth, replay_policy)?;
        admission.ensure_executable_if_required(kind)?;
        let cached = self
            .cache
            .materialize_verified(admission.artifact_blake3_hex(), payload_slice)?;
        let wire = build_admit_wire(&admission, &cached, false);
        {
            let mut guard = self.index.lock().map_err(|_| lock_poisoned_err())?;
            guard.insert_bounded(npkg_b3, CachedEntry { admission, cached });
            record_kind_stat(&mut guard, kind);
        }
        Ok(wire)
    }

    fn try_warm_hit(
        &self,
        npkg_b3: [u8; 32],
        kind: crate::admit::AdmissionKind,
    ) -> Result<Option<crate::rpc::protocol::AdmitWirePayload>, crate::error::Failure> {
        let maybe_entry = {
            let guard = self.index.lock().map_err(|_| lock_poisoned_err())?;
            guard.entries.get(&npkg_b3).cloned()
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
            guard.insert_bounded(npkg_b3, CachedEntry { admission: entry.admission, cached: validated });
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
}
