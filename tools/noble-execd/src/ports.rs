#![forbid(unsafe_code)]
//! Strict `#![no_std] + alloc` Hexagonal Ports and pure deterministic admission/RPC state
//! machine for `noble-execd`.
//!
//! Zero POSIX, zero `libc`, zero ambient clock/filesystem/socket calls. Designed to compile
//! cleanly on bare-metal targets (`x86_64-unknown-none`, `aarch64-unknown-none`) and swap
//! piece-by-piece with `.nssa` verified kernels and `noble-verify-core`.

use alloc::{
    collections::{BTreeMap, VecDeque},
    format,
    string::ToString,
    vec::Vec,
};

use crate::error::{self, Failure};
use crate::rpc::protocol::{
    decode_frame, denied_response, encode_frame, AdmitWirePayload, CacheStatusPayload,
    HealthPayload, Request, Response, MAX_REQUEST_FRAME_BYTES, MAX_RESPONSE_FRAME_BYTES,
};

/// Closed admission kind distinguishing direct ELF execution from library zero-copy `mmap`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdmissionRequestKind {
    Exec,
    Library,
}

/// Domain newtype representing a monotonic timestamp in nanoseconds (zero ambient clocks).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct MonotonicNanos(u64);

impl MonotonicNanos {
    pub const fn new(nanos: u64) -> Self {
        Self(nanos)
    }

    pub const fn as_u64(self) -> u64 {
        self.0
    }
}

/// Deterministic clock port injecting monotonic timestamps into the pure core.
pub trait MonotonicClockPort {
    fn now_nanos(&self) -> MonotonicNanos;
}

/// Deterministic fixed/stepping monotonic clock for `#![no_std]` and unit tests.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FixedMonotonicClock {
    now: MonotonicNanos,
}

impl FixedMonotonicClock {
    pub const fn new(now: MonotonicNanos) -> Self {
        Self { now }
    }

    pub fn advance_by(&mut self, delta_nanos: u64) {
        self.now = MonotonicNanos::new(self.now.as_u64().saturating_add(delta_nanos));
    }
}

impl MonotonicClockPort for FixedMonotonicClock {
    fn now_nanos(&self) -> MonotonicNanos {
        self.now
    }
}

/// Pure admission output produced by [`ExecdAdmissionPort::verify_and_stage`] on a cold miss.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StagedAdmission {
    pub npkg_blake3: [u8; 32],
    pub wire_payload: AdmitWirePayload,
    pub is_executable: bool,
}

/// Pure cache entry persisted via [`ExecdCachePort`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CachedAdmissionEntry {
    pub npkg_blake3: [u8; 32],
    pub wire_payload: AdmitWirePayload,
    pub is_executable: bool,
    pub admitted_at: MonotonicNanos,
}

/// Hexagonal port for resolving `.npkg` digests and verifying/staging uncached packages.
pub trait ExecdAdmissionPort {
    /// Read/hash the target package identifier into its 32-byte BLAKE3 digest for cache lookup.
    fn digest_for_path(&self, npkg_path: &str) -> Result<[u8; 32], Failure>;

    /// Verify an uncached `.npkg` package and stage its verified ELF payload.
    fn verify_and_stage(
        &self,
        npkg_path: &str,
        expected_npkg_blake3: [u8; 32],
        kind: AdmissionRequestKind,
    ) -> Result<StagedAdmission, Failure>;

    /// Re-validate a cached warm entry (e.g., `fs-verity` / stat / rehash check).
    fn validate_warm_entry(
        &self,
        entry: &CachedAdmissionEntry,
    ) -> Result<CachedAdmissionEntry, Failure>;

    /// Snapshot static daemon health metadata.
    fn health_snapshot(&self) -> HealthPayload;

    fn cache_dir_label(&self) -> &str;
    fn fsverity_mode_label(&self) -> &str;
    fn cache_verify_mode_label(&self) -> &str;
}

/// Hexagonal port for bounded content-addressed admission cache storage.
pub trait ExecdCachePort {
    fn get(&self, npkg_blake3: &[u8; 32]) -> Result<Option<CachedAdmissionEntry>, Failure>;
    fn put(&mut self, entry: CachedAdmissionEntry) -> Result<(), Failure>;
    fn len(&self) -> usize;
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
    fn capacity(&self) -> usize;
}

/// Hexagonal port for length-delimited RPC frame transport (Unix socket, virtio-vsock, ringbuf).
pub trait ExecdRpcTransportPort {
    fn recv_request_frame(&mut self, max_bytes: u32) -> Result<Vec<u8>, Failure>;
    fn send_response_frame(&mut self, frame: &[u8]) -> Result<(), Failure>;
}

/// Pure `#![no_std]` bounded FIFO in-memory implementation of [`ExecdCachePort`].
#[derive(Clone, Debug)]
pub struct BoundedMemoryCache {
    max_entries: usize,
    entries: BTreeMap<[u8; 32], CachedAdmissionEntry>,
    fifo_order: VecDeque<[u8; 32]>,
}

impl BoundedMemoryCache {
    pub fn new(max_entries: usize) -> Result<Self, Failure> {
        if max_entries == 0 {
            return Err(Failure::new(
                error::E_CACHE_CAPACITY,
                "cache max_entries must be >= 1",
            ));
        }
        Ok(Self {
            max_entries,
            entries: BTreeMap::new(),
            fifo_order: VecDeque::with_capacity(max_entries.min(64)),
        })
    }
}

impl ExecdCachePort for BoundedMemoryCache {
    fn get(&self, npkg_blake3: &[u8; 32]) -> Result<Option<CachedAdmissionEntry>, Failure> {
        Ok(self.entries.get(npkg_blake3).cloned())
    }

    fn put(&mut self, entry: CachedAdmissionEntry) -> Result<(), Failure> {
        let key = entry.npkg_blake3;
        if self.entries.contains_key(&key) {
            self.entries.insert(key, entry);
            return Ok(());
        }
        while self.entries.len() >= self.max_entries {
            if let Some(oldest) = self.fifo_order.pop_front() {
                let _ = self.entries.remove(&oldest);
            } else {
                break;
            }
        }
        self.entries.insert(key, entry);
        self.fifo_order.push_back(key);
        Ok(())
    }

    fn len(&self) -> usize {
        self.entries.len()
    }

    fn capacity(&self) -> usize {
        self.max_entries
    }
}

/// Pure `#![no_std]` in-memory RPC transport for zero-OS unit testing and bare-metal harnesses.
#[derive(Clone, Debug)]
pub struct InMemoryRpcTransport {
    inbound: VecDeque<Vec<u8>>,
    outbound: VecDeque<Vec<u8>>,
}

impl InMemoryRpcTransport {
    pub fn new() -> Self {
        Self {
            inbound: VecDeque::new(),
            outbound: VecDeque::new(),
        }
    }

    pub fn push_request_frame(&mut self, frame: Vec<u8>) {
        self.inbound.push_back(frame);
    }

    pub fn pop_response_frame(&mut self) -> Option<Vec<u8>> {
        self.outbound.pop_front()
    }
}

impl Default for InMemoryRpcTransport {
    fn default() -> Self {
        Self::new()
    }
}

impl ExecdRpcTransportPort for InMemoryRpcTransport {
    fn recv_request_frame(&mut self, max_bytes: u32) -> Result<Vec<u8>, Failure> {
        let frame = self.inbound.pop_front().ok_or_else(|| {
            Failure::new(error::E_UNAVAILABLE, "no inbound RPC frame queued")
        })?;
        let max_total = usize::try_from(max_bytes)
            .ok()
            .and_then(|m| m.checked_add(4))
            .ok_or_else(|| Failure::new(error::E_PROTOCOL, "max_bytes overflow"))?;
        if frame.len() > max_total {
            return Err(Failure::new(
                error::E_PROTOCOL,
                format!("queued frame length {} exceeds limit {max_total}", frame.len()),
            ));
        }
        Ok(frame)
    }

    fn send_response_frame(&mut self, frame: &[u8]) -> Result<(), Failure> {
        self.outbound.push_back(frame.to_vec());
        Ok(())
    }
}

/// Deterministic admission accounting counters maintained by [`ExecdCore`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdmissionCounters {
    pub verifications_total: u64,
    pub cache_hits: u64,
    pub cache_misses: u64,
    pub denials_total: u64,
    pub exec_admissions_total: u64,
    pub library_admissions_total: u64,
}

impl AdmissionCounters {
    pub const fn zero() -> Self {
        Self {
            verifications_total: 0,
            cache_hits: 0,
            cache_misses: 0,
            denials_total: 0,
            exec_admissions_total: 0,
            library_admissions_total: 0,
        }
    }

    fn record_kind(&mut self, kind: AdmissionRequestKind) {
        match kind {
            AdmissionRequestKind::Exec => {
                self.exec_admissions_total = self.exec_admissions_total.saturating_add(1);
            }
            AdmissionRequestKind::Library => {
                self.library_admissions_total = self.library_admissions_total.saturating_add(1);
            }
        }
    }
}

/// Pure `#![no_std]` deterministic RPC + cache admission engine wired strictly through hexagonal
/// ports (`ExecdAdmissionPort`, `ExecdCachePort`, `MonotonicClockPort`).
pub struct ExecdCore<A, C, K> {
    admission: A,
    cache: C,
    clock: K,
    counters: AdmissionCounters,
}

impl<A, C, K> ExecdCore<A, C, K>
where
    A: ExecdAdmissionPort,
    C: ExecdCachePort,
    K: MonotonicClockPort,
{
    pub const fn new(admission: A, cache: C, clock: K) -> Self {
        Self {
            admission,
            cache,
            clock,
            counters: AdmissionCounters::zero(),
        }
    }

    pub const fn counters(&self) -> AdmissionCounters {
        self.counters
    }

    pub fn cache(&self) -> &C {
        &self.cache
    }

    pub fn clock_mut(&mut self) -> &mut K {
        &mut self.clock
    }

    /// Pure deterministic RPC request handler.
    pub fn handle_request(&mut self, req: Request) -> Response {
        match req {
            Request::Health => Response::Health(self.admission.health_snapshot()),
            Request::CacheStatus => self.handle_cache_status(),
            Request::ExecAdmit { npkg_path } => {
                self.handle_admit(&npkg_path, AdmissionRequestKind::Exec)
            }
            Request::LibraryAdmit { npkg_path } => {
                self.handle_admit(&npkg_path, AdmissionRequestKind::Library)
            }
        }
    }

    /// Process a single length-prefixed request frame into a length-prefixed response frame.
    /// Malformed request frames produce a fail-closed `Response::Denied` frame.
    pub fn process_raw_frame(&mut self, request_frame: &[u8]) -> Result<Vec<u8>, Failure> {
        let response = match decode_frame::<Request>(request_frame, MAX_REQUEST_FRAME_BYTES) {
            Ok(req) => self.handle_request(req),
            Err(err) => {
                self.counters.denials_total = self.counters.denials_total.saturating_add(1);
                denied_response(&err)
            }
        };
        encode_frame(&response, MAX_RESPONSE_FRAME_BYTES)
    }

    /// Serve exactly one RPC exchange over an [`ExecdRpcTransportPort`].
    pub fn serve_one<T: ExecdRpcTransportPort>(&mut self, transport: &mut T) -> Result<(), Failure> {
        let raw_req = transport.recv_request_frame(MAX_REQUEST_FRAME_BYTES)?;
        let raw_resp = self.process_raw_frame(&raw_req)?;
        transport.send_response_frame(&raw_resp)
    }

    fn handle_cache_status(&self) -> Response {
        let Ok(cached_entries) = u64::try_from(self.cache.len()) else {
            return denied_response(&Failure::new(
                error::E_CACHE_CORRUPT,
                "cached entry count exceeds u64",
            ));
        };
        Response::CacheStatus(CacheStatusPayload {
            schema: crate::DAEMON_SCHEMA.to_string(),
            cache_dir: self.admission.cache_dir_label().to_string(),
            cached_entries,
            verifications_total: self.counters.verifications_total,
            cache_hits: self.counters.cache_hits,
            cache_misses: self.counters.cache_misses,
            denials_total: self.counters.denials_total,
            exec_admissions_total: self.counters.exec_admissions_total,
            library_admissions_total: self.counters.library_admissions_total,
            fsverity_mode: self.admission.fsverity_mode_label().to_string(),
            cache_verify_mode: self.admission.cache_verify_mode_label().to_string(),
        })
    }

    fn handle_admit(&mut self, npkg_path: &str, kind: AdmissionRequestKind) -> Response {
        match self.admit_inner(npkg_path, kind) {
            Ok(payload) => Response::Admitted(payload),
            Err(err) => {
                self.counters.denials_total = self.counters.denials_total.saturating_add(1);
                denied_response(&err)
            }
        }
    }

    fn admit_inner(
        &mut self,
        npkg_path: &str,
        kind: AdmissionRequestKind,
    ) -> Result<AdmitWirePayload, Failure> {
        let npkg_b3 = self.admission.digest_for_path(npkg_path)?;

        if let Some(cached) = self.cache.get(&npkg_b3)? {
            ensure_executable_policy(cached.is_executable, kind)?;
            let validated = self.admission.validate_warm_entry(&cached)?;
            let mut wire = validated.wire_payload.clone();
            wire.is_cache_hit = true;
            if validated != cached {
                self.cache.put(validated)?;
            }
            self.counters.cache_hits = self.counters.cache_hits.saturating_add(1);
            self.counters.record_kind(kind);
            return Ok(wire);
        }

        self.counters.cache_misses = self.counters.cache_misses.saturating_add(1);
        self.counters.verifications_total = self.counters.verifications_total.saturating_add(1);

        let staged = self.admission.verify_and_stage(npkg_path, npkg_b3, kind)?;
        if staged.npkg_blake3 != npkg_b3 {
            return Err(Failure::new(
                error::E_CACHE_DIGEST_MISMATCH,
                "staged admission digest disagreed with resolved npkg_blake3",
            ));
        }
        ensure_executable_policy(staged.is_executable, kind)?;

        let mut wire = staged.wire_payload;
        wire.is_cache_hit = false;

        let entry = CachedAdmissionEntry {
            npkg_blake3: npkg_b3,
            wire_payload: wire.clone(),
            is_executable: staged.is_executable,
            admitted_at: self.clock.now_nanos(),
        };
        self.cache.put(entry)?;
        self.counters.record_kind(kind);
        Ok(wire)
    }
}

/// Pure executable-vs-library admission policy guard.
pub fn ensure_executable_policy(
    is_executable: bool,
    kind: AdmissionRequestKind,
) -> Result<(), Failure> {
    match kind {
        AdmissionRequestKind::Library => Ok(()),
        AdmissionRequestKind::Exec => {
            if !is_executable {
                return Err(Failure::new(
                    error::E_NOT_EXECUTABLE,
                    "verified .npkg ELF64 payload has no valid executable e_entry inside PF_X",
                ));
            }
            Ok(())
        }
    }
}

/// Pure `#![no_std]` container verification bridge directly delegating to
/// `noble_verify_core::verify_npkg_container_bytes` (zero POSIX/std, ready for bare-metal
/// and `.nssa` cutover).
pub fn verify_npkg_container_core<'a>(
    npkg_bytes: &'a [u8],
    auth: &noble_verify_core::NpkgCoreAuth<'_>,
) -> Result<noble_verify_core::NpkgContainerView<'a>, Failure> {
    noble_verify_core::verify_npkg_container_bytes(npkg_bytes, auth)
        .map_err(|e| Failure::from_core_npkg(&e))
}

