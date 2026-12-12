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

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::{string::String, vec};

    struct StubPackage {
        npkg_blake3: [u8; 32],
        is_executable: bool,
        artifact_blake3: String,
    }

    struct StubAdmissionPort {
        packages: BTreeMap<String, StubPackage>,
    }

    impl StubAdmissionPort {
        fn new() -> Self {
            Self {
                packages: BTreeMap::new(),
            }
        }

        fn insert(&mut self, path: &str, bytes: &[u8], is_executable: bool) {
            let npkg_blake3 = *blake3::hash(bytes).as_bytes();
            let artifact_blake3 = blake3::hash(bytes).to_hex().to_string();
            self.packages.insert(
                String::from(path),
                StubPackage {
                    npkg_blake3,
                    is_executable,
                    artifact_blake3,
                },
            );
        }
    }

    impl ExecdAdmissionPort for StubAdmissionPort {
        fn digest_for_path(&self, npkg_path: &str) -> Result<[u8; 32], Failure> {
            self.packages
                .get(npkg_path)
                .map(|p| p.npkg_blake3)
                .ok_or_else(|| Failure::new(error::E_IO, format!("missing package `{npkg_path}`")))
        }

        fn verify_and_stage(
            &self,
            npkg_path: &str,
            expected_npkg_blake3: [u8; 32],
            _kind: AdmissionRequestKind,
        ) -> Result<StagedAdmission, Failure> {
            let pkg = self.packages.get(npkg_path).ok_or_else(|| {
                Failure::new(error::E_IO, format!("missing package `{npkg_path}`"))
            })?;
            let npkg_hex = blake3::Hash::from_bytes(expected_npkg_blake3)
                .to_hex()
                .to_string();
            let wire = AdmitWirePayload {
                schema: String::from(crate::DAEMON_SCHEMA),
                is_authenticated: true,
                is_execution_authorized: true,
                is_live_replayed: false,
                is_independent_kernel_verified: false,
                is_cache_hit: false,
                is_fsverity_enabled: false,
                npkg_blake3: npkg_hex,
                header_blake3: String::from("00"),
                spec_id: String::from("11"),
                contract_id: String::from("22"),
                abi_id: String::from("33"),
                artifact_blake3: pkg.artifact_blake3.clone(),
                exec_text_off: 4096,
                exec_text_len: 64,
                exec_text_blake3: String::from("44"),
                payload_cache_path: format!("/cache/{}.elf", pkg.artifact_blake3),
                executable_entry_vaddr: if pkg.is_executable { Some(0x1000) } else { None },
                symtab_json: String::from("[]"),
                symbols: vec![],
            };
            Ok(StagedAdmission {
                npkg_blake3: pkg.npkg_blake3,
                wire_payload: wire,
                is_executable: pkg.is_executable,
            })
        }

        fn validate_warm_entry(
            &self,
            entry: &CachedAdmissionEntry,
        ) -> Result<CachedAdmissionEntry, Failure> {
            Ok(entry.clone())
        }

        fn health_snapshot(&self) -> HealthPayload {
            HealthPayload {
                schema: String::from(crate::DAEMON_SCHEMA),
                status: String::from("ok"),
                pubkey_blake3: String::from("deadbeef"),
                is_require_replayed: false,
                fsverity_mode: String::from("off"),
                cache_verify_mode: String::from("rehash"),
            }
        }

        fn cache_dir_label(&self) -> &str {
            "/cache"
        }

        fn fsverity_mode_label(&self) -> &str {
            "off"
        }

        fn cache_verify_mode_label(&self) -> &str {
            "rehash"
        }
    }

    #[test]
    fn no_std_hexagonal_ports_cold_miss_warm_hit_denial_and_eviction() {
        let mut port = StubAdmissionPort::new();
        port.insert("/bin/app1.npkg", b"exec-app-1", true);
        port.insert("/lib/math.npkg", b"lib-math-1", false);
        port.insert("/bin/app2.npkg", b"exec-app-2", true);

        let cache = BoundedMemoryCache::new(2).expect("bounded cache capacity=2");
        let clock = FixedMonotonicClock::new(MonotonicNanos::new(1_000));
        let mut core = ExecdCore::new(port, cache, clock);

        // 1. Health check
        match core.handle_request(Request::Health) {
            Response::Health(h) => {
                assert_eq!(h.status, "ok");
                assert_eq!(h.pubkey_blake3, "deadbeef");
            }
            other => panic!("expected Health response, got {other:?}"),
        }

        // 2. Cold ExecAdmit miss -> verified & cached
        match core.handle_request(Request::ExecAdmit {
            npkg_path: String::from("/bin/app1.npkg"),
        }) {
            Response::Admitted(a) => {
                assert!(!a.is_cache_hit);
                assert_eq!(a.executable_entry_vaddr, Some(0x1000));
            }
            other => panic!("expected Admitted, got {other:?}"),
        }
        assert_eq!(core.counters().verifications_total, 1);
        assert_eq!(core.counters().cache_misses, 1);
        assert_eq!(core.counters().cache_hits, 0);
        assert_eq!(core.counters().exec_admissions_total, 1);

        // 3. Warm ExecAdmit hit -> zero re-verification
        core.clock_mut().advance_by(500);
        match core.handle_request(Request::ExecAdmit {
            npkg_path: String::from("/bin/app1.npkg"),
        }) {
            Response::Admitted(a) => assert!(a.is_cache_hit),
            other => panic!("expected warm hit, got {other:?}"),
        }
        assert_eq!(core.counters().verifications_total, 1);
        assert_eq!(core.counters().cache_hits, 1);
        assert_eq!(core.counters().exec_admissions_total, 2);

        // 4. LibraryAdmit succeeds on non-executable library; ExecAdmit on it MUST fail closed
        match core.handle_request(Request::LibraryAdmit {
            npkg_path: String::from("/lib/math.npkg"),
        }) {
            Response::Admitted(a) => {
                assert!(!a.is_cache_hit);
                assert_eq!(a.executable_entry_vaddr, None);
            }
            other => panic!("expected LibraryAdmit success, got {other:?}"),
        }
        assert_eq!(core.counters().library_admissions_total, 1);

        match core.handle_request(Request::ExecAdmit {
            npkg_path: String::from("/lib/math.npkg"),
        }) {
            Response::Denied(d) => assert_eq!(d.error_code, error::E_NOT_EXECUTABLE),
            other => panic!("expected E_NPKG_NOT_EXECUTABLE denial, got {other:?}"),
        }
        assert_eq!(core.counters().denials_total, 1);

        // 5. Third distinct entry triggers bounded FIFO eviction (capacity = 2)
        match core.handle_request(Request::ExecAdmit {
            npkg_path: String::from("/bin/app2.npkg"),
        }) {
            Response::Admitted(a) => assert!(!a.is_cache_hit),
            other => panic!("expected app2 admission, got {other:?}"),
        }
        assert_eq!(core.cache().len(), 2);

        // 6. Serve end-to-end framed RPC over InMemoryRpcTransport (valid + malformed)
        let mut transport = InMemoryRpcTransport::new();
        let req_frame = encode_frame(&Request::CacheStatus, MAX_REQUEST_FRAME_BYTES)
            .expect("encode CacheStatus");
        transport.push_request_frame(req_frame);
        core.serve_one(&mut transport).expect("serve CacheStatus");
        let resp_frame = transport
            .pop_response_frame()
            .expect("outbound CacheStatus frame");
        let resp: Response =
            decode_frame(&resp_frame, MAX_RESPONSE_FRAME_BYTES).expect("decode CacheStatus");
        match resp {
            Response::CacheStatus(s) => {
                assert_eq!(s.cached_entries, 2);
                assert_eq!(s.cache_hits, 1);
                assert_eq!(s.cache_misses, 3);
                assert_eq!(s.denials_total, 1);
            }
            other => panic!("expected CacheStatus, got {other:?}"),
        }

        // Malformed frame produces Denied response and increments denials_total
        transport.push_request_frame(vec![0, 0, 0, 2, b'{', b'!']);
        core.serve_one(&mut transport).expect("serve malformed");
        let bad_resp_frame = transport
            .pop_response_frame()
            .expect("outbound Denied frame");
        let bad_resp: Response =
            decode_frame(&bad_resp_frame, MAX_RESPONSE_FRAME_BYTES).expect("decode Denied");
        match bad_resp {
            Response::Denied(d) => assert_eq!(d.error_code, error::E_PROTOCOL),
            other => panic!("expected Denied, got {other:?}"),
        }
        assert_eq!(core.counters().denials_total, 2);
    }

    #[test]
    fn no_std_core_npkg_bridge_rejects_malformed_bytes() {
        let auth = noble_verify_core::NpkgCoreAuth::KeylessBlake3Pin {
            expected_spec_id: [0u8; 32],
            expected_exec_text_blake3: [0u8; 32],
            expected_artifact_blake3: None,
        };
        let err = verify_npkg_container_core(b"not-an-npkg", &auth)
            .expect_err("garbage bytes MUST fail closed");
        assert!(!err.code().is_empty());
    }
}
