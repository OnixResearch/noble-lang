//! Explicit `#![no_std] + alloc` Hexagonal Port traits separating pure `.npkg`
//! packing, inspection, and verification from OS filesystem/process I/O.
//!
//! Designed for deterministic unit testing, bare-metal / OnixOS embedding, and
//! future `.nssa` core replacement.

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

/// Port for reading labeled raw artifact/input bytes (e.g. ELF64, WASM, metadata,
/// witness, or approval envelopes) without coupling the pure core to `std::fs`.
pub trait ByteSourcePort {
    fn read_artifact(&self, label: &str) -> Result<Vec<u8>, String>;
}

/// Port for emitting a serialized `.npkg` container without coupling the pure core
/// to filesystem or network sinks.
pub trait ContainerSinkPort {
    fn write_container(&mut self, bytes: &[u8]) -> Result<(), String>;
}

/// Port for delegating external cryptographic/kernel receipt verification of an
/// extracted `.npkg` payload without spawning OS subprocesses inside the pure core.
pub trait ExternalReceiptVerifierPort {
    fn verify_receipt_bytes(&self, receipt_json: &[u8], payload: &[u8]) -> Result<(), String>;
}

/// Zero-OS deterministic in-memory implementation of [`ByteSourcePort`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct InMemoryByteSource {
    artifacts: BTreeMap<String, Vec<u8>>,
}

impl InMemoryByteSource {
    pub fn new() -> Self {
        Self {
            artifacts: BTreeMap::new(),
        }
    }

    pub fn insert(&mut self, label: impl Into<String>, bytes: impl Into<Vec<u8>>) -> Option<Vec<u8>> {
        self.artifacts.insert(label.into(), bytes.into())
    }

    pub fn with_artifact(mut self, label: impl Into<String>, bytes: impl Into<Vec<u8>>) -> Self {
        self.artifacts.insert(label.into(), bytes.into());
        self
    }

    pub fn contains(&self, label: &str) -> bool {
        self.artifacts.contains_key(label)
    }

    pub fn len(&self) -> usize {
        self.artifacts.len()
    }

    pub fn is_empty(&self) -> bool {
        self.artifacts.is_empty()
    }
}

impl ByteSourcePort for InMemoryByteSource {
    fn read_artifact(&self, label: &str) -> Result<Vec<u8>, String> {
        self.artifacts
            .get(label)
            .cloned()
            .ok_or_else(|| format!("E_NPKG_PORT_MISSING_ARTIFACT: unknown artifact label `{label}`"))
    }
}

/// Zero-OS deterministic in-memory implementation of [`ContainerSinkPort`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct InMemoryContainerSink {
    container: Option<Vec<u8>>,
}

impl InMemoryContainerSink {
    pub const fn new() -> Self {
        Self { container: None }
    }

    pub fn bytes(&self) -> Option<&[u8]> {
        self.container.as_deref()
    }

    pub fn into_bytes(self) -> Option<Vec<u8>> {
        self.container
    }
}

impl ContainerSinkPort for InMemoryContainerSink {
    fn write_container(&mut self, bytes: &[u8]) -> Result<(), String> {
        self.container = Some(bytes.to_vec());
        Ok(())
    }
}
