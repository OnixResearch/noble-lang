#![forbid(unsafe_code)]
//! Strict `#![no_std] + alloc` Hexagonal Ports and zero-OS monotonic leaf state/journal
//! adapters for `noble-human-signer`.
//!
//! Zero POSIX, zero `libc`, zero ambient `/dev/urandom`, zero ambient wall-clock or filesystem
//! access. Designed to compile offline on bare-metal targets (`x86_64-unknown-none`,
//! `aarch64-unknown-none`) and swap piece-by-piece with `.nssa` verified kernels.

use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};

use noble_verify_core::pqc_lms::LmsTreeHeight as CoreLmsTreeHeight;
use serde::{Deserialize, Serialize};

use crate::ceremony::{
    CEREMONY_JOURNAL_SCHEMA, CEREMONY_STATE_SCHEMA, E_CEREMONY_EXHAUSTED, E_CEREMONY_LEAF_REUSE,
    E_CEREMONY_STATE_CORRUPT,
};
use crate::SignerError;

pub const E_PORT_ENTROPY_FAILED: &str = "E_SIGNER_ENTROPY_FAILED";
pub const E_PORT_STATE_MISSING: &str = "E_SIGNER_STATE_MISSING";

/// Closed `#![no_std]` serde-enabled SP 800-208 Merkle tree height selector bridging
/// `noble_verify_core::pqc_lms::LmsTreeHeight` across hexagonal ports.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CeremonyTreeHeight {
    H5,
    H10,
}

impl CeremonyTreeHeight {
    pub const fn into_core(self) -> CoreLmsTreeHeight {
        match self {
            Self::H5 => CoreLmsTreeHeight::H5,
            Self::H10 => CoreLmsTreeHeight::H10,
        }
    }

    pub const fn from_core(height: CoreLmsTreeHeight) -> Self {
        match height {
            CoreLmsTreeHeight::H5 => Self::H5,
            CoreLmsTreeHeight::H10 => Self::H10,
        }
    }

    pub const fn height(self) -> usize {
        self.into_core().height()
    }

    pub const fn max_leaves(self) -> u32 {
        self.into_core().max_leaves()
    }

    pub const fn algorithm_label(self) -> &'static str {
        self.into_core().algorithm_label()
    }

    pub const fn hss_l2_algorithm_label(self) -> &'static str {
        self.into_core().hss_l2_algorithm_label()
    }
}

/// Pure `#![no_std]` single recorded OTS leaf consumption inside monotonic key state.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PortIssuedLeafRecord {
    pub leaf_index: u32,
    pub target_id: String,
    pub target_digest_blake3: String,
    pub issued_at_utc: String,
    pub chain_blake3: String,
}

/// Pure `#![no_std]` deterministic monotonic leaf-index state managed via [`KeyStateStorePort`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PortLeafState {
    pub schema: String,
    pub pubkey_blake3: String,
    pub height: CeremonyTreeHeight,
    pub max_leaves: u32,
    pub next_leaf_index: u32,
    pub state_chain_blake3: String,
    pub issued_leaves: Vec<PortIssuedLeafRecord>,
    pub last_updated_utc: String,
}

impl PortLeafState {
    /// Construct the initial leaf state (`next_leaf_index = 0`) for a freshly generated key.
    pub fn initial(
        pubkey_blake3: String,
        height: CeremonyTreeHeight,
        created_at_utc: String,
    ) -> Self {
        let state_chain_blake3 = initial_chain_digest_core(&pubkey_blake3, height.into_core());
        Self {
            schema: CEREMONY_STATE_SCHEMA.to_string(),
            pubkey_blake3,
            height,
            max_leaves: height.max_leaves(),
            next_leaf_index: 0,
            state_chain_blake3,
            issued_leaves: Vec::new(),
            last_updated_utc: created_at_utc,
        }
    }
}

/// Pure `#![no_std]` append-only BLAKE3-chained journal entry managed via [`LeafJournalPort`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PortLeafJournalEntry {
    pub schema: String,
    pub pubkey_blake3: String,
    pub reserved_leaf_index: u32,
    pub next_leaf_index: u32,
    pub target_id: String,
    pub target_digest_blake3: String,
    pub prev_chain_blake3: String,
    pub chain_blake3: String,
    pub recorded_at_utc: String,
}

/// Deterministic initial BLAKE3 chain seed for a ceremony key's monotonic leaf journal.
pub fn initial_chain_digest_core(pubkey_blake3: &str, height: CoreLmsTreeHeight) -> String {
    let seed = format!(
        "noble-ceremony-chain-init/v1\n{pubkey_blake3}\n{}\n",
        height.height()
    );
    blake3::hash(seed.as_bytes()).to_hex().to_string()
}

/// Deterministic BLAKE3 chain transition binding `(prev_chain, leaf_index, target_id, target_digest)`.
pub fn step_chain_digest_core(
    prev_chain_blake3: &str,
    leaf_index: u32,
    target_id: &str,
    target_digest_blake3: &str,
) -> String {
    let payload = format!(
        "noble-ceremony-chain-step/v1\n{prev_chain_blake3}\n{leaf_index}\n{target_id}\n{target_digest_blake3}\n"
    );
    blake3::hash(payload.as_bytes()).to_hex().to_string()
}

/// Hexagonal port for loading and committing monotonic OTS leaf state with a fail-closed
/// rollback guard (refusing any commit that fails to strictly advance `next_leaf_index`).
pub trait KeyStateStorePort {
    fn load_state(&self) -> Result<PortLeafState, SignerError>;
    fn commit_state(&mut self, next_state: PortLeafState) -> Result<(), SignerError>;
}

/// Hexagonal port for appending to and verifying a BLAKE3-chained monotonic leaf journal.
pub trait LeafJournalPort {
    fn append_entry(&mut self, entry: PortLeafJournalEntry) -> Result<(), SignerError>;
    fn verify_and_replay(
        &self,
        pubkey_blake3: &str,
        height: CeremonyTreeHeight,
    ) -> Result<(u32, String), SignerError>;
}

/// Hexagonal port for explicit CSPRNG entropy injection (ZERO ambient `/dev/urandom`).
pub trait EntropySourcePort {
    fn fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), SignerError>;
}

/// Hexagonal port for explicit UTC RFC 3339 timestamp injection (ZERO ambient wall-clock).
pub trait ClockPort {
    fn now_utc_rfc3339(&self) -> String;
}

/// Pure `#![no_std]` in-memory implementation of [`KeyStateStorePort`] enforcing fail-closed
/// monotonic leaf advancement and anti-rollback protection on every commit.
#[derive(Clone, Debug)]
pub struct InMemoryKeyStateStore {
    state: Option<PortLeafState>,
    high_water_next_leaf: u32,
}

impl InMemoryKeyStateStore {
    pub const fn empty() -> Self {
        Self {
            state: None,
            high_water_next_leaf: 0,
        }
    }

    pub fn initialized(initial: PortLeafState) -> Result<Self, SignerError> {
        if initial.schema != CEREMONY_STATE_SCHEMA {
            return Err(SignerError::new(
                E_CEREMONY_STATE_CORRUPT,
                format!("unexpected ceremony state schema `{}`", initial.schema),
            ));
        }
        let high_water_next_leaf = initial.next_leaf_index;
        Ok(Self {
            state: Some(initial),
            high_water_next_leaf,
        })
    }

    pub const fn high_water_next_leaf(&self) -> u32 {
        self.high_water_next_leaf
    }
}

impl KeyStateStorePort for InMemoryKeyStateStore {
    fn load_state(&self) -> Result<PortLeafState, SignerError> {
        self.state.clone().ok_or_else(|| {
            SignerError::new(E_PORT_STATE_MISSING, "in-memory key state store is empty")
        })
    }

    fn commit_state(&mut self, next_state: PortLeafState) -> Result<(), SignerError> {
        if next_state.schema != CEREMONY_STATE_SCHEMA {
            return Err(SignerError::new(
                E_CEREMONY_STATE_CORRUPT,
                format!("unexpected ceremony state schema `{}`", next_state.schema),
            ));
        }
        if let Some(current) = &self.state {
            if next_state.pubkey_blake3 != current.pubkey_blake3
                || next_state.height != current.height
                || next_state.max_leaves != current.max_leaves
            {
                return Err(SignerError::new(
                    E_CEREMONY_STATE_CORRUPT,
                    "commit_state metadata disagrees with existing key state",
                ));
            }
            if next_state.next_leaf_index <= current.next_leaf_index
                || next_state.next_leaf_index <= self.high_water_next_leaf
            {
                return Err(SignerError::new(
                    E_CEREMONY_LEAF_REUSE,
                    format!(
                        "monotonic rollback guard rejected commit next_leaf_index={} (current={}, high_water={})",
                        next_state.next_leaf_index,
                        current.next_leaf_index,
                        self.high_water_next_leaf
                    ),
                ));
            }
        }
        if next_state.next_leaf_index > next_state.max_leaves {
            return Err(SignerError::new(
                E_CEREMONY_EXHAUSTED,
                format!(
                    "commit next_leaf_index={} exceeds max_leaves={}",
                    next_state.next_leaf_index, next_state.max_leaves
                ),
            ));
        }
        self.high_water_next_leaf = next_state.next_leaf_index;
        self.state = Some(next_state);
        Ok(())
    }
}

/// Pure `#![no_std]` in-memory implementation of [`LeafJournalPort`] with full BLAKE3 hash-chain
/// verification on replay.
#[derive(Clone, Debug)]
pub struct InMemoryLeafJournal {
    entries: Vec<PortLeafJournalEntry>,
}

impl InMemoryLeafJournal {
    pub const fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    pub fn entries(&self) -> &[PortLeafJournalEntry] {
        &self.entries
    }

    /// Expose mutable entries ONLY inside unit tests for tamper-detection negative controls.
    #[cfg(test)]
    pub(crate) fn entries_mut(&mut self) -> &mut Vec<PortLeafJournalEntry> {
        &mut self.entries
    }
}

impl Default for InMemoryLeafJournal {
    fn default() -> Self {
        Self::new()
    }
}

impl LeafJournalPort for InMemoryLeafJournal {
    fn append_entry(&mut self, entry: PortLeafJournalEntry) -> Result<(), SignerError> {
        self.entries.push(entry);
        Ok(())
    }

    fn verify_and_replay(
        &self,
        pubkey_blake3: &str,
        height: CeremonyTreeHeight,
    ) -> Result<(u32, String), SignerError> {
        let mut expected_leaf = 0u32;
        let mut chain = initial_chain_digest_core(pubkey_blake3, height.into_core());
        for entry in &self.entries {
            let PortLeafJournalEntry {
                schema,
                pubkey_blake3: entry_pk_b3,
                reserved_leaf_index,
                next_leaf_index,
                target_id,
                target_digest_blake3,
                prev_chain_blake3,
                chain_blake3,
                recorded_at_utc: _,
            } = entry;
            if schema != CEREMONY_JOURNAL_SCHEMA || entry_pk_b3 != pubkey_blake3 {
                return Err(SignerError::new(
                    E_CEREMONY_STATE_CORRUPT,
                    "leaf journal metadata disagrees with ceremony key",
                ));
            }
            if *reserved_leaf_index != expected_leaf
                || *next_leaf_index != expected_leaf.saturating_add(1)
                || prev_chain_blake3 != &chain
            {
                return Err(SignerError::new(
                    E_CEREMONY_LEAF_REUSE,
                    format!(
                        "leaf journal discontinuity at leaf {reserved_leaf_index} (expected {expected_leaf})"
                    ),
                ));
            }
            let recomputed = step_chain_digest_core(
                prev_chain_blake3,
                *reserved_leaf_index,
                target_id,
                target_digest_blake3,
            );
            if &recomputed != chain_blake3 {
                return Err(SignerError::new(
                    E_CEREMONY_STATE_CORRUPT,
                    format!("leaf journal hash-chain tamper at leaf {reserved_leaf_index}"),
                ));
            }
            expected_leaf = *next_leaf_index;
            chain = chain_blake3.clone();
        }
        Ok((expected_leaf, chain))
    }
}

/// Deterministic `#![no_std]` BLAKE3-XOF entropy source for zero-OS unit testing.
///
/// Advances an internal 64-bit counter on every [`EntropySourcePort::fill_bytes`] call so
/// consecutive draws are distinct yet 100% reproducible given the same 32-byte seed.
#[derive(Clone, Debug)]
pub struct FixedEntropySource {
    seed: [u8; 32],
    counter: u64,
}

impl FixedEntropySource {
    pub const fn new(seed: [u8; 32]) -> Self {
        Self { seed, counter: 0 }
    }

    pub const fn draw_count(&self) -> u64 {
        self.counter
    }
}

impl EntropySourcePort for FixedEntropySource {
    fn fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), SignerError> {
        let ctr = self.counter;
        self.counter = self.counter.checked_add(1).ok_or_else(|| {
            SignerError::new(E_PORT_ENTROPY_FAILED, "fixed entropy counter exhausted")
        })?;
        let mut hasher = blake3::Hasher::new_keyed(&self.seed);
        hasher.update(b"noble-human-signer-fixed-entropy/v1");
        hasher.update(&ctr.to_le_bytes());
        let mut reader = hasher.finalize_xof();
        reader.fill(dst);
        Ok(())
    }
}

/// Deterministic `#![no_std]` UTC clock injecting a fixed RFC 3339 timestamp.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FixedClock {
    now_utc: String,
}

impl FixedClock {
    pub fn new(now_utc: impl Into<String>) -> Self {
        Self {
            now_utc: now_utc.into(),
        }
    }
}

impl ClockPort for FixedClock {
    fn now_utc_rfc3339(&self) -> String {
        self.now_utc.clone()
    }
}

/// Pure `#![no_std]` monotonic leaf reservation state machine operating solely through
/// [`KeyStateStorePort`], [`LeafJournalPort`], and [`ClockPort`].
///
/// Enforces journal/state consistency, anti-rollback protection, optional `expected_leaf_index`
/// binding, and strict leaf exhaustion limits — appending to the journal BEFORE committing the
/// updated state.
pub fn reserve_next_leaf_monotonic_via_ports<S, J, C>(
    store: &mut S,
    journal: &mut J,
    clock: &C,
    pubkey_blake3: &str,
    height: CeremonyTreeHeight,
    target_id: &str,
    target_digest_blake3: &str,
    expected_leaf_index: Option<u32>,
) -> Result<(u32, String), SignerError>
where
    S: KeyStateStorePort,
    J: LeafJournalPort,
    C: ClockPort,
{
    let state = store.load_state()?;
    let PortLeafState {
        schema,
        pubkey_blake3: state_pk_b3,
        height: state_height,
        max_leaves,
        next_leaf_index,
        state_chain_blake3,
        mut issued_leaves,
        last_updated_utc: _,
    } = state;

    let expected_max = height.max_leaves();
    if schema != CEREMONY_STATE_SCHEMA
        || state_pk_b3 != pubkey_blake3
        || state_height != height
        || max_leaves != expected_max
    {
        return Err(SignerError::new(
            E_CEREMONY_STATE_CORRUPT,
            "state metadata disagrees with ceremony key",
        ));
    }

    let (journal_next, journal_chain) = journal.verify_and_replay(pubkey_blake3, height)?;
    if next_leaf_index < journal_next || state_chain_blake3 != journal_chain {
        return Err(SignerError::new(
            E_CEREMONY_LEAF_REUSE,
            format!(
                "state rollback detected: state next_leaf_index={next_leaf_index}, journal high-water={journal_next}"
            ),
        ));
    }
    if next_leaf_index != journal_next {
        return Err(SignerError::new(
            E_CEREMONY_STATE_CORRUPT,
            format!(
                "state next_leaf_index={next_leaf_index} disagrees with journal high-water={journal_next}"
            ),
        ));
    }
    let issued_len = u32::try_from(issued_leaves.len()).unwrap_or(u32::MAX);
    if issued_len != next_leaf_index
        || issued_leaves
            .iter()
            .any(|rec| rec.leaf_index >= next_leaf_index)
    {
        return Err(SignerError::new(
            E_CEREMONY_LEAF_REUSE,
            format!(
                "leaf index reuse/inconsistency: next_leaf_index={next_leaf_index}, issued_leaves={issued_len}"
            ),
        ));
    }
    if let Some(req_leaf) = expected_leaf_index {
        if req_leaf != next_leaf_index {
            return Err(SignerError::new(
                E_CEREMONY_LEAF_REUSE,
                format!(
                    "expected_leaf_index={req_leaf} disagrees with current monotonic next_leaf_index={next_leaf_index}"
                ),
            ));
        }
    }
    if next_leaf_index >= max_leaves {
        return Err(SignerError::new(
            E_CEREMONY_EXHAUSTED,
            format!("all {max_leaves} OTS leaves exhausted (next_leaf_index={next_leaf_index})"),
        ));
    }

    let reserved_q = next_leaf_index;
    let new_next = reserved_q.saturating_add(1);
    let new_chain = step_chain_digest_core(
        &state_chain_blake3,
        reserved_q,
        target_id,
        target_digest_blake3,
    );
    let timestamp_utc = clock.now_utc_rfc3339();

    let journal_entry = PortLeafJournalEntry {
        schema: CEREMONY_JOURNAL_SCHEMA.to_string(),
        pubkey_blake3: pubkey_blake3.to_string(),
        reserved_leaf_index: reserved_q,
        next_leaf_index: new_next,
        target_id: target_id.to_string(),
        target_digest_blake3: target_digest_blake3.to_string(),
        prev_chain_blake3: state_chain_blake3,
        chain_blake3: new_chain.clone(),
        recorded_at_utc: timestamp_utc.clone(),
    };
    journal.append_entry(journal_entry)?;

    issued_leaves.push(PortIssuedLeafRecord {
        leaf_index: reserved_q,
        target_id: target_id.to_string(),
        target_digest_blake3: target_digest_blake3.to_string(),
        issued_at_utc: timestamp_utc.clone(),
        chain_blake3: new_chain.clone(),
    });
    let updated_state = PortLeafState {
        schema: CEREMONY_STATE_SCHEMA.to_string(),
        pubkey_blake3: pubkey_blake3.to_string(),
        height,
        max_leaves,
        next_leaf_index: new_next,
        state_chain_blake3: new_chain.clone(),
        issued_leaves,
        last_updated_utc: timestamp_utc,
    };
    store.commit_state(updated_state)?;

    Ok((reserved_q, new_chain))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn no_std_in_memory_store_enforces_monotonic_leaf_anti_reuse_and_exhaustion() {
        let pk_b3 = String::from("0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef");
        let clock = FixedClock::new("2026-12-11T00:00:00Z");
        let init_state = PortLeafState::initial(
            pk_b3.clone(),
            CeremonyTreeHeight::H5,
            clock.now_utc_rfc3339(),
        );
        let mut store =
            InMemoryKeyStateStore::initialized(init_state.clone()).expect("init in-memory store");
        let mut journal = InMemoryLeafJournal::new();

        // 1. Reserve leaf 0 cleanly
        let (q0, chain0) = reserve_next_leaf_monotonic_via_ports(
            &mut store,
            &mut journal,
            &clock,
            &pk_b3,
            CeremonyTreeHeight::H5,
            "delegate-0",
            "aaaa",
            Some(0),
        )
        .expect("reserve leaf 0");
        assert_eq!(q0, 0);
        assert_eq!(store.high_water_next_leaf(), 1);
        assert_eq!(journal.entries().len(), 1);

        // 2. Stale expected_leaf_index=0 MUST fail with E_CEREMONY_LEAF_REUSE
        let stale_err = reserve_next_leaf_monotonic_via_ports(
            &mut store,
            &mut journal,
            &clock,
            &pk_b3,
            CeremonyTreeHeight::H5,
            "delegate-replay",
            "bbbb",
            Some(0),
        )
        .expect_err("reusing leaf 0 MUST fail closed");
        assert_eq!(stale_err.code, E_CEREMONY_LEAF_REUSE);

        // 3. Direct rollback commit on InMemoryKeyStateStore MUST fail with E_CEREMONY_LEAF_REUSE
        let rollback_err = store
            .commit_state(init_state.clone())
            .expect_err("rollback commit MUST be refused");
        assert_eq!(rollback_err.code, E_CEREMONY_LEAF_REUSE);

        // Same-index commit MUST also be refused
        let same_state = store.load_state().expect("load current state");
        let same_err = store
            .commit_state(same_state)
            .expect_err("non-advancing commit MUST be refused");
        assert_eq!(same_err.code, E_CEREMONY_LEAF_REUSE);

        // 4. Simulated snapshot rollback where store is restored to leaf 0 while journal is at leaf 1
        let mut rolled_back_store =
            InMemoryKeyStateStore::initialized(init_state).expect("reinit old snapshot");
        let rb_err = reserve_next_leaf_monotonic_via_ports(
            &mut rolled_back_store,
            &mut journal,
            &clock,
            &pk_b3,
            CeremonyTreeHeight::H5,
            "delegate-after-rollback",
            "cccc",
            None,
        )
        .expect_err("state behind journal high-water MUST fail with E_CEREMONY_LEAF_REUSE");
        assert_eq!(rb_err.code, E_CEREMONY_LEAF_REUSE);

        // 5. Exhaust remaining 31 leaves of H5 (leaves 1..32), then leaf 32 MUST fail E_CEREMONY_EXHAUSTED
        for expected in 1..CeremonyTreeHeight::H5.max_leaves() {
            let (q, chain) = reserve_next_leaf_monotonic_via_ports(
                &mut store,
                &mut journal,
                &clock,
                &pk_b3,
                CeremonyTreeHeight::H5,
                &format!("delegate-{expected}"),
                &format!("{expected:04x}"),
                Some(expected),
            )
            .expect("reserve next monotonic leaf");
            assert_eq!(q, expected);
            assert_ne!(chain, chain0);
        }
        let exhausted = reserve_next_leaf_monotonic_via_ports(
            &mut store,
            &mut journal,
            &clock,
            &pk_b3,
            CeremonyTreeHeight::H5,
            "delegate-32",
            "ffff",
            None,
        )
        .expect_err("33rd leaf on H5 MUST fail with E_CEREMONY_EXHAUSTED");
        assert_eq!(exhausted.code, E_CEREMONY_EXHAUSTED);

        // 6. Tampering with a journal chain digest MUST fail with E_CEREMONY_STATE_CORRUPT
        journal.entries_mut()[0].chain_blake3 = String::from("tampered");
        let tamper_err = journal
            .verify_and_replay(&pk_b3, CeremonyTreeHeight::H5)
            .expect_err("tampered journal MUST fail");
        assert_eq!(tamper_err.code, E_CEREMONY_STATE_CORRUPT);
    }

    #[test]
    fn no_std_fixed_entropy_source_is_deterministic_and_non_repeating() {
        let mut rng_a = FixedEntropySource::new([0x42u8; 32]);
        let mut rng_b = FixedEntropySource::new([0x42u8; 32]);
        let mut a1 = [0u8; 32];
        let mut a2 = [0u8; 32];
        let mut b1 = [0u8; 32];
        rng_a.fill_bytes(&mut a1).expect("draw a1");
        rng_a.fill_bytes(&mut a2).expect("draw a2");
        rng_b.fill_bytes(&mut b1).expect("draw b1");
        assert_eq!(a1, b1);
        assert_ne!(a1, a2);
        assert_eq!(rng_a.draw_count(), 2);
    }
}
