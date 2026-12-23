#![forbid(unsafe_code)]
//! Thin adapter over canonical `#![no_std]` Verus-backed `noble-store-core::bao_stream`
//! (zero duplicate 4 KiB BLAKE3 Merkle math).

use noble_store_core::bao_stream as core_bao;

use crate::{CaFabricError, E_BAO_ROOT_MISMATCH, E_CA_FABRIC_INVALID_INPUT};

pub use core_bao::{
    chunk_count_for_len, BaoChunkPacket, BaoEncodedStream, BAO_CHUNK_GROUP_BYTES,
};

fn map_bao_err(err: core_bao::BaoStreamError) -> CaFabricError {
    let code = match err.kind {
        core_bao::BaoStreamErrorKind::CapacityExceeded
        | core_bao::BaoStreamErrorKind::InvalidRange => E_CA_FABRIC_INVALID_INPUT,
        core_bao::BaoStreamErrorKind::RootMismatch
        | core_bao::BaoStreamErrorKind::ChunkOob
        | core_bao::BaoStreamErrorKind::ProofTruncated
        | core_bao::BaoStreamErrorKind::LengthMismatch
        | core_bao::BaoStreamErrorKind::StreamAborted
        | core_bao::BaoStreamErrorKind::DuplicateChunk => E_BAO_ROOT_MISMATCH,
    };
    CaFabricError::new(code, err.message)
}

pub fn encode_bao_stream(bytes: &[u8]) -> Result<BaoEncodedStream, CaFabricError> {
    core_bao::encode_bao_stream(bytes).map_err(map_bao_err)
}

pub struct BaoStreamVerifier {
    inner: core_bao::BaoStreamVerifier,
}

impl BaoStreamVerifier {
    pub fn new(expected_root: [u8; 32], total_len: u64) -> Result<Self, CaFabricError> {
        let inner = core_bao::BaoStreamVerifier::new(expected_root, total_len)
            .map_err(map_bao_err)?;
        Ok(Self { inner })
    }

    pub fn verify_chunk(&mut self, packet: &BaoChunkPacket) -> Result<(), CaFabricError> {
        self.inner.verify_chunk(packet).map_err(map_bao_err)
    }

    pub fn finish(self) -> Result<Vec<u8>, CaFabricError> {
        self.inner.finish().map_err(map_bao_err)
    }
}
