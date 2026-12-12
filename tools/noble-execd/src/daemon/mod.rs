#![forbid(unsafe_code)]
//! Persistent Unix-domain-socket `.npkg` admission daemon state and bounded cache index.

pub mod server;

pub use server::{run_foreground, spawn, Handle};

/// Hard upper bound on in-memory verified admission entries to prevent unbounded growth.
pub const MAX_IN_MEMORY_ENTRIES: usize = 4096;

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

/// Core shared daemon state handling RPC admission and cache accounting.
pub struct State {
    pubkey: noble_pcc::pqc_lms::LmsPublicKey,
    pubkey_blake3: String,
    live_replay: Option<noble_witness_check::PackageSoLiveReplayConfig>,
    cache: crate::cache::PayloadStore,
    index: std::sync::Mutex<AdmissionIndex>,
}

impl State {
    pub fn new(config: &Config) -> Result<Self, crate::error::Failure> {
        let cache = crate::cache::PayloadStore::open(
            config.cache_dir.clone(),
            config.fsverity_mode,
            config.fsverity_bin.clone(),
            config.cache_verify_mode,
        )?;
        let pubkey_blake3 = blake3::hash(&config.pubkey.to_bytes()).to_hex().to_string();
        Ok(Self {
            pubkey: config.pubkey.clone(),
            pubkey_blake3,
            live_replay: config.live_replay.clone(),
            cache,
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

    fn admit_inner(
        &self,
        npkg_path: &str,
        kind: crate::admit::AdmissionKind,
    ) -> Result<crate::rpc::protocol::AdmitWirePayload, crate::error::Failure> {
        let read = crate::io::read_regular_file_bounded(
            std::path::Path::new(npkg_path),
            noble_witness_check::npkg::NPKG_MAX_FILE_BYTES,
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

        let (admission, payload_slice) =
            crate::admit::verify_npkg_bytes(&read.bytes, &self.pubkey, replay_policy)?;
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
