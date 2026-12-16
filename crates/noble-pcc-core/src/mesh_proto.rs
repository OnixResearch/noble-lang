//! Verus-verified `#![no_std]` Multi-Node Mesh Wire Header & Cross-Node
//! Capability Delegation (`OS-4` Part A).
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus and compiled by
//! `rustc` with zero code duplication, zero raw pointers, zero `unsafe`,
//! zero proof bypasses, and zero lint suppressions.
//!
//! Wire layout (24 bytes, little-endian):
//!
//! | Offset | Size | Field         |
//! |--------|------|---------------|
//! | 0      | 4    | `magic`       |
//! | 4      | 2    | `version`     |
//! | 6      | 1    | `op`          |
//! | 7      | 1    | `hop_count`   |
//! | 8      | 2    | `src_node`    |
//! | 10     | 2    | `dst_node`    |
//! | 12     | 4    | `cap_rights`  |
//! | 16     | 4    | `seq`         |
//! | 20     | 4    | `payload_len` |

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::cap_arena::spec_valid_rights;
use crate::cap_arena::{CAP_RIGHT_ALL, CAP_RIGHT_DELEGATE};
use crate::elf64_loader::{read_u16_le, read_u32_le};
#[cfg(verus_keep_ghost)]
use crate::elf64_loader::{spec_u16_le_bits, spec_u32_le_bits};

/// Mesh frame magic (`"NMSH"` in big-endian ASCII).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MESH_MAGIC: u32 = 0x4E4D_5348;

/// Current mesh wire protocol version.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MESH_VERSION: u16 = 1;

/// Exact encoded mesh header size in bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MESH_HEADER_BYTES: usize = 24;

/// Maximum payload bytes following a mesh header.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MESH_MAX_PAYLOAD_BYTES: u32 = 16384;

/// Maximum forwarding / delegation hop count.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MESH_MAX_HOPS: u8 = 8;

/// Mesh operation codes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MeshOp {
    Ping = 1,
    KvGet = 2,
    KvSet = 3,
    FsRead = 4,
    FsWrite = 5,
    SipLoad = 6,
    SipMigrate = 7,
    CapDelegate = 8,
}

/// Decoded, validated mesh frame header.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MeshHeader {
    pub op: MeshOp,
    pub src_node: u16,
    pub dst_node: u16,
    pub hop_count: u8,
    pub cap_rights: u32,
    pub seq: u32,
    pub payload_len: u32,
}

/// Fail-closed error codes returned by mesh header codecs and delegation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MeshProtoError {
    BufferTooShort,
    BadMagic,
    BadVersion,
    UnknownOp,
    HopLimitExceeded,
    InvalidCapRights,
    PayloadTooLarge,
    MissingDelegateRight,
    DelegationEscalation,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Wire byte for each [`MeshOp`].
pub open spec fn spec_mesh_op_to_u8(op: MeshOp) -> u8 {
    match op {
        MeshOp::Ping => 1u8,
        MeshOp::KvGet => 2u8,
        MeshOp::KvSet => 3u8,
        MeshOp::FsRead => 4u8,
        MeshOp::FsWrite => 5u8,
        MeshOp::SipLoad => 6u8,
        MeshOp::SipMigrate => 7u8,
        MeshOp::CapDelegate => 8u8,
    }
}

/// Exact inverse of [`spec_mesh_op_to_u8`]; `None` for unknown bytes.
pub open spec fn spec_mesh_op_from_u8(b: u8) -> Option<MeshOp> {
    if b == 1u8 {
        Some(MeshOp::Ping)
    } else if b == 2u8 {
        Some(MeshOp::KvGet)
    } else if b == 3u8 {
        Some(MeshOp::KvSet)
    } else if b == 4u8 {
        Some(MeshOp::FsRead)
    } else if b == 5u8 {
        Some(MeshOp::FsWrite)
    } else if b == 6u8 {
        Some(MeshOp::SipLoad)
    } else if b == 7u8 {
        Some(MeshOp::SipMigrate)
    } else if b == 8u8 {
        Some(MeshOp::CapDelegate)
    } else {
        None
    }
}

/// Complete header field validity predicate.
pub open spec fn spec_valid_mesh_header(hdr: MeshHeader) -> bool {
    hdr.hop_count <= MESH_MAX_HOPS
        && spec_valid_rights(hdr.cap_rights)
        && hdr.payload_len <= MESH_MAX_PAYLOAD_BYTES
}

/// Exact byte layout relation: `b[0..24]` is the canonical encoding of `hdr`.
pub open spec fn spec_mesh_header_layout(hdr: MeshHeader, b: Seq<u8>) -> bool {
    b.len() >= MESH_HEADER_BYTES
        && spec_u32_le_bits(b, 0) == MESH_MAGIC
        && spec_u16_le_bits(b, 4) == MESH_VERSION
        && b[6] == spec_mesh_op_to_u8(hdr.op)
        && b[7] == hdr.hop_count
        && spec_u16_le_bits(b, 8) == hdr.src_node
        && spec_u16_le_bits(b, 10) == hdr.dst_node
        && spec_u32_le_bits(b, 12) == hdr.cap_rights
        && spec_u32_le_bits(b, 16) == hdr.seq
        && spec_u32_le_bits(b, 20) == hdr.payload_len
}

/// Exact, total reference decoder over arbitrary byte sequences.
pub open spec fn spec_decode_mesh_header(b: Seq<u8>) -> Result<MeshHeader, MeshProtoError> {
    if b.len() < MESH_HEADER_BYTES {
        Err(MeshProtoError::BufferTooShort)
    } else if spec_u32_le_bits(b, 0) != MESH_MAGIC {
        Err(MeshProtoError::BadMagic)
    } else if spec_u16_le_bits(b, 4) != MESH_VERSION {
        Err(MeshProtoError::BadVersion)
    } else {
        match spec_mesh_op_from_u8(b[6]) {
            None => Err(MeshProtoError::UnknownOp),
            Some(op) => {
                if b[7] > MESH_MAX_HOPS {
                    Err(MeshProtoError::HopLimitExceeded)
                } else if !spec_valid_rights(spec_u32_le_bits(b, 12)) {
                    Err(MeshProtoError::InvalidCapRights)
                } else if spec_u32_le_bits(b, 20) > MESH_MAX_PAYLOAD_BYTES {
                    Err(MeshProtoError::PayloadTooLarge)
                } else {
                    Ok(MeshHeader {
                        op,
                        src_node: spec_u16_le_bits(b, 8),
                        dst_node: spec_u16_le_bits(b, 10),
                        hop_count: b[7],
                        cap_rights: spec_u32_le_bits(b, 12),
                        seq: spec_u32_le_bits(b, 16),
                        payload_len: spec_u32_le_bits(b, 20),
                    })
                }
            },
        }
    }
}

/// Option-discriminant equivalence helper for Lean Zero-Z3 discharge.
proof fn lemma_option_mesh_op_cases(x: Option<MeshOp>)
    ensures
        (x is None) <==> !(x is Some),
{
    match x {
        None => {},
        Some(_) => {},
    }
}

/// Op byte codec round-trip: `from_u8(to_u8(op)) == Some(op)`, and every
/// accepted byte re-encodes to itself.
pub proof fn lemma_mesh_op_roundtrip(op: MeshOp, b: u8)
    ensures
        spec_mesh_op_from_u8(spec_mesh_op_to_u8(op)) == Some(op),
        spec_mesh_op_from_u8(b) is Some ==> spec_mesh_op_to_u8(spec_mesh_op_from_u8(b)->Some_0) == b,
{
    match op {
        MeshOp::Ping => {
            assert(spec_mesh_op_to_u8(op) == 1u8);
            assert(spec_mesh_op_from_u8(spec_mesh_op_to_u8(op)) == Some(op));
        },
        MeshOp::KvGet => {
            assert(spec_mesh_op_to_u8(op) == 2u8);
            assert(spec_mesh_op_from_u8(spec_mesh_op_to_u8(op)) == Some(op));
        },
        MeshOp::KvSet => {
            assert(spec_mesh_op_to_u8(op) == 3u8);
            assert(spec_mesh_op_from_u8(spec_mesh_op_to_u8(op)) == Some(op));
        },
        MeshOp::FsRead => {
            assert(spec_mesh_op_to_u8(op) == 4u8);
            assert(spec_mesh_op_from_u8(spec_mesh_op_to_u8(op)) == Some(op));
        },
        MeshOp::FsWrite => {
            assert(spec_mesh_op_to_u8(op) == 5u8);
            assert(spec_mesh_op_from_u8(spec_mesh_op_to_u8(op)) == Some(op));
        },
        MeshOp::SipLoad => {
            assert(spec_mesh_op_to_u8(op) == 6u8);
            assert(spec_mesh_op_from_u8(spec_mesh_op_to_u8(op)) == Some(op));
        },
        MeshOp::SipMigrate => {
            assert(spec_mesh_op_to_u8(op) == 7u8);
            assert(spec_mesh_op_from_u8(spec_mesh_op_to_u8(op)) == Some(op));
        },
        MeshOp::CapDelegate => {
            assert(spec_mesh_op_to_u8(op) == 8u8);
            assert(spec_mesh_op_from_u8(spec_mesh_op_to_u8(op)) == Some(op));
        },
    }
    if b == 1u8 {
        assert(spec_mesh_op_from_u8(b) == Some(MeshOp::Ping));
        assert(spec_mesh_op_from_u8(b)->Some_0 == MeshOp::Ping);
        assert(spec_mesh_op_to_u8(MeshOp::Ping) == 1u8);
        assert(spec_mesh_op_from_u8(b) is Some ==> spec_mesh_op_to_u8(spec_mesh_op_from_u8(b)->Some_0) == b);
    } else if b == 2u8 {
        assert(spec_mesh_op_from_u8(b) == Some(MeshOp::KvGet));
        assert(spec_mesh_op_from_u8(b)->Some_0 == MeshOp::KvGet);
        assert(spec_mesh_op_to_u8(MeshOp::KvGet) == 2u8);
        assert(spec_mesh_op_from_u8(b) is Some ==> spec_mesh_op_to_u8(spec_mesh_op_from_u8(b)->Some_0) == b);
    } else if b == 3u8 {
        assert(spec_mesh_op_from_u8(b) == Some(MeshOp::KvSet));
        assert(spec_mesh_op_from_u8(b)->Some_0 == MeshOp::KvSet);
        assert(spec_mesh_op_to_u8(MeshOp::KvSet) == 3u8);
        assert(spec_mesh_op_from_u8(b) is Some ==> spec_mesh_op_to_u8(spec_mesh_op_from_u8(b)->Some_0) == b);
    } else if b == 4u8 {
        assert(spec_mesh_op_from_u8(b) == Some(MeshOp::FsRead));
        assert(spec_mesh_op_from_u8(b)->Some_0 == MeshOp::FsRead);
        assert(spec_mesh_op_to_u8(MeshOp::FsRead) == 4u8);
        assert(spec_mesh_op_from_u8(b) is Some ==> spec_mesh_op_to_u8(spec_mesh_op_from_u8(b)->Some_0) == b);
    } else if b == 5u8 {
        assert(spec_mesh_op_from_u8(b) == Some(MeshOp::FsWrite));
        assert(spec_mesh_op_from_u8(b)->Some_0 == MeshOp::FsWrite);
        assert(spec_mesh_op_to_u8(MeshOp::FsWrite) == 5u8);
        assert(spec_mesh_op_from_u8(b) is Some ==> spec_mesh_op_to_u8(spec_mesh_op_from_u8(b)->Some_0) == b);
    } else if b == 6u8 {
        assert(spec_mesh_op_from_u8(b) == Some(MeshOp::SipLoad));
        assert(spec_mesh_op_from_u8(b)->Some_0 == MeshOp::SipLoad);
        assert(spec_mesh_op_to_u8(MeshOp::SipLoad) == 6u8);
        assert(spec_mesh_op_from_u8(b) is Some ==> spec_mesh_op_to_u8(spec_mesh_op_from_u8(b)->Some_0) == b);
    } else if b == 7u8 {
        assert(spec_mesh_op_from_u8(b) == Some(MeshOp::SipMigrate));
        assert(spec_mesh_op_from_u8(b)->Some_0 == MeshOp::SipMigrate);
        assert(spec_mesh_op_to_u8(MeshOp::SipMigrate) == 7u8);
        assert(spec_mesh_op_from_u8(b) is Some ==> spec_mesh_op_to_u8(spec_mesh_op_from_u8(b)->Some_0) == b);
    } else if b == 8u8 {
        assert(spec_mesh_op_from_u8(b) == Some(MeshOp::CapDelegate));
        assert(spec_mesh_op_from_u8(b)->Some_0 == MeshOp::CapDelegate);
        assert(spec_mesh_op_to_u8(MeshOp::CapDelegate) == 8u8);
        assert(spec_mesh_op_from_u8(b) is Some ==> spec_mesh_op_to_u8(spec_mesh_op_from_u8(b)->Some_0) == b);
    } else {
        assert(spec_mesh_op_from_u8(b) == None::<MeshOp>);
        assert(spec_mesh_op_from_u8(b) is Some ==> spec_mesh_op_to_u8(spec_mesh_op_from_u8(b)->Some_0) == b);
    }
}

/// Focused decoder-evaluation helper with minimal context for Zero-Z3 discharge.
proof fn lemma_decode_mesh_header_ok(b: Seq<u8>, op: MeshOp)
    requires
        b.len() >= MESH_HEADER_BYTES,
        spec_u32_le_bits(b, 0) == MESH_MAGIC,
        spec_u16_le_bits(b, 4) == MESH_VERSION,
        !(spec_mesh_op_from_u8(b[6]) is None),
        spec_mesh_op_from_u8(b[6])->Some_0 == op,
        b[7] <= MESH_MAX_HOPS,
        spec_valid_rights(spec_u32_le_bits(b, 12)),
        spec_u32_le_bits(b, 20) <= MESH_MAX_PAYLOAD_BYTES,
    ensures
        spec_decode_mesh_header(b) == Ok::<MeshHeader, MeshProtoError>(MeshHeader {
            op,
            src_node: spec_u16_le_bits(b, 8),
            dst_node: spec_u16_le_bits(b, 10),
            hop_count: b[7],
            cap_rights: spec_u32_le_bits(b, 12),
            seq: spec_u32_le_bits(b, 16),
            payload_len: spec_u32_le_bits(b, 20),
        }),
{
}

/// Frame-preservation helper for 16-bit LE fields across a disjoint slice write.
proof fn lemma_disjoint_write_preserves_u16(
    old_s: Seq<u8>,
    new_s: Seq<u8>,
    target_off: int,
    write_off: int,
    write_len: int,
)
    requires
        0 <= target_off && target_off + 2 <= old_s.len(),
        new_s.len() == old_s.len(),
        target_off + 2 <= write_off || target_off >= write_off + write_len,
        forall|k: int|
            0 <= k < new_s.len() && (k < write_off || k >= write_off + write_len)
                ==> #[trigger] new_s[k] == old_s[k],
    ensures
        spec_u16_le_bits(new_s, target_off) == spec_u16_le_bits(old_s, target_off),
{
    assert(new_s[target_off] == old_s[target_off]);
    assert(new_s[target_off + 1] == old_s[target_off + 1]);
}

/// Frame-preservation helper for 32-bit LE fields across a disjoint slice write.
proof fn lemma_disjoint_write_preserves_u32(
    old_s: Seq<u8>,
    new_s: Seq<u8>,
    target_off: int,
    write_off: int,
    write_len: int,
)
    requires
        0 <= target_off && target_off + 4 <= old_s.len(),
        new_s.len() == old_s.len(),
        target_off + 4 <= write_off || target_off >= write_off + write_len,
        forall|k: int|
            0 <= k < new_s.len() && (k < write_off || k >= write_off + write_len)
                ==> #[trigger] new_s[k] == old_s[k],
    ensures
        spec_u32_le_bits(new_s, target_off) == spec_u32_le_bits(old_s, target_off),
{
    assert(new_s[target_off] == old_s[target_off]);
    assert(new_s[target_off + 1] == old_s[target_off + 1]);
    assert(new_s[target_off + 2] == old_s[target_off + 2]);
    assert(new_s[target_off + 3] == old_s[target_off + 3]);
}

/// Little-endian `u16` split/rejoin identity.
proof fn lemma_u16_le_split_roundtrip(v: u16)
    ensures
        ((((v & 0xffu16) as u8) as u16) | ((((v >> 8u16) as u8) as u16) << 8u16)) == v,
{
    assert(((((v & 0xffu16) as u8) as u16) | ((((v >> 8u16) as u8) as u16) << 8u16)) == v)
        by (bit_vector);
}

/// Little-endian `u32` split/rejoin identity.
proof fn lemma_u32_le_split_roundtrip(v: u32)
    ensures
        ((((v & 0xffu32) as u8) as u32)
            | ((((v >> 8u32) as u8) as u32) << 8u32)
            | ((((v >> 16u32) as u8) as u32) << 16u32)
            | ((((v >> 24u32) as u8) as u32) << 24u32)) == v,
{
    assert(
        ((((v & 0xffu32) as u8) as u32)
            | ((((v >> 8u32) as u8) as u32) << 8u32)
            | ((((v >> 16u32) as u8) as u32) << 16u32)
            | ((((v >> 24u32) as u8) as u32) << 24u32)) == v
    ) by (bit_vector);
}

/// Exact round-trip theorem: for ANY valid header `hdr` and ANY byte sequence
/// `b` whose first 24 bytes are the canonical encoding of `hdr`, the reference
/// decoder returns exactly `Ok(hdr)` — on `b` itself and on `b[0..24]`.
pub proof fn lemma_mesh_header_roundtrip(hdr: MeshHeader, b: Seq<u8>)
    requires
        spec_valid_mesh_header(hdr),
        spec_mesh_header_layout(hdr, b),
    ensures
        spec_decode_mesh_header(b) == Ok::<MeshHeader, MeshProtoError>(hdr),
        spec_mesh_header_layout(hdr, b.subrange(0, MESH_HEADER_BYTES as int)),
        spec_decode_mesh_header(b.subrange(0, MESH_HEADER_BYTES as int))
            == Ok::<MeshHeader, MeshProtoError>(hdr),
{
    assert(b.len() >= MESH_HEADER_BYTES);
    assert(spec_u32_le_bits(b, 0) == MESH_MAGIC);
    assert(spec_u16_le_bits(b, 4) == MESH_VERSION);
    assert(b[6] == spec_mesh_op_to_u8(hdr.op));
    assert(b[7] == hdr.hop_count);
    assert(b[7] <= MESH_MAX_HOPS);
    assert(spec_u16_le_bits(b, 8) == hdr.src_node);
    assert(spec_u16_le_bits(b, 10) == hdr.dst_node);
    assert(spec_u32_le_bits(b, 12) == hdr.cap_rights);
    assert(spec_valid_rights(spec_u32_le_bits(b, 12)));
    assert(spec_u32_le_bits(b, 16) == hdr.seq);
    assert(spec_u32_le_bits(b, 20) == hdr.payload_len);
    assert(spec_u32_le_bits(b, 20) <= MESH_MAX_PAYLOAD_BYTES);
    lemma_mesh_op_roundtrip(hdr.op, b[6]);
    assert(spec_mesh_op_from_u8(b[6]) == Some(hdr.op));
    lemma_option_mesh_op_cases(spec_mesh_op_from_u8(b[6]));
    assert(!(spec_mesh_op_from_u8(b[6]) is None));
    assert(spec_mesh_op_from_u8(b[6])->Some_0 == hdr.op);
    assert(MeshHeader {
        op: hdr.op,
        src_node: hdr.src_node,
        dst_node: hdr.dst_node,
        hop_count: hdr.hop_count,
        cap_rights: hdr.cap_rights,
        seq: hdr.seq,
        payload_len: hdr.payload_len,
    } == hdr);
    lemma_decode_mesh_header_ok(b, hdr.op);
    let p = b.subrange(0, MESH_HEADER_BYTES as int);
    assert forall|k: int| 0 <= k < 24 implies #[trigger] p[k] == b[k] by {};
    assert(p.len() >= MESH_HEADER_BYTES);
    assert(spec_u32_le_bits(p, 0) == spec_u32_le_bits(b, 0));
    assert(spec_u16_le_bits(p, 4) == spec_u16_le_bits(b, 4));
    assert(p[6] == b[6]);
    assert(spec_mesh_op_from_u8(p[6]) == Some(hdr.op));
    lemma_option_mesh_op_cases(spec_mesh_op_from_u8(p[6]));
    assert(!(spec_mesh_op_from_u8(p[6]) is None));
    assert(spec_mesh_op_from_u8(p[6])->Some_0 == hdr.op);
    assert(p[7] == b[7]);
    assert(spec_u16_le_bits(p, 8) == spec_u16_le_bits(b, 8));
    assert(spec_u16_le_bits(p, 10) == spec_u16_le_bits(b, 10));
    assert(spec_u32_le_bits(p, 12) == spec_u32_le_bits(b, 12));
    assert(spec_u32_le_bits(p, 16) == spec_u32_le_bits(b, 16));
    assert(spec_u32_le_bits(p, 20) == spec_u32_le_bits(b, 20));
    lemma_decode_mesh_header_ok(p, hdr.op);
}

/// Canonicality theorem: the decoder accepts ONLY canonical encodings — any
/// successfully decoded header is valid and `b[0..24]` is exactly its layout.
pub proof fn lemma_mesh_decode_canonical(b: Seq<u8>)
    requires
        spec_decode_mesh_header(b) is Ok,
    ensures
        spec_valid_mesh_header(spec_decode_mesh_header(b)->Ok_0),
        spec_mesh_header_layout(spec_decode_mesh_header(b)->Ok_0, b),
{
    assert(b.len() >= MESH_HEADER_BYTES);
    assert(spec_u32_le_bits(b, 0) == MESH_MAGIC);
    assert(spec_u16_le_bits(b, 4) == MESH_VERSION);
    let op_opt = spec_mesh_op_from_u8(b[6]);
    lemma_option_mesh_op_cases(op_opt);
    assert(!(op_opt is None));
    assert(op_opt is Some);
    let op = op_opt->Some_0;
    assert(b[7] <= MESH_MAX_HOPS);
    assert(spec_valid_rights(spec_u32_le_bits(b, 12)));
    assert(spec_u32_le_bits(b, 20) <= MESH_MAX_PAYLOAD_BYTES);
    lemma_mesh_op_roundtrip(op, b[6]);
    assert(spec_mesh_op_to_u8(op) == b[6]);
    let hdr = MeshHeader {
        op,
        src_node: spec_u16_le_bits(b, 8),
        dst_node: spec_u16_le_bits(b, 10),
        hop_count: b[7],
        cap_rights: spec_u32_le_bits(b, 12),
        seq: spec_u32_le_bits(b, 16),
        payload_len: spec_u32_le_bits(b, 20),
    };
    lemma_decode_mesh_header_ok(b, op);
    assert(spec_decode_mesh_header(b) == Ok::<MeshHeader, MeshProtoError>(hdr));
    assert(spec_decode_mesh_header(b)->Ok_0 == hdr);
}

/// Delegation attenuation theorem: `parent & requested` is a subset of both
/// operands and of `CAP_RIGHT_ALL`.
pub proof fn lemma_mesh_delegate_attenuates(parent_rights: u32, requested_rights: u32)
    requires
        spec_valid_rights(parent_rights),
        spec_valid_rights(requested_rights),
    ensures
        ((parent_rights & requested_rights) & !parent_rights) == 0u32,
        ((parent_rights & requested_rights) & !requested_rights) == 0u32,
        spec_valid_rights(parent_rights & requested_rights),
{
    assert(((parent_rights & requested_rights) & !parent_rights) == 0u32) by (bit_vector);
    assert(((parent_rights & requested_rights) & !requested_rights) == 0u32) by (bit_vector);
    assert(
        ((parent_rights & !0x1Fu32) == 0u32)
            ==> (((parent_rights & requested_rights) & !0x1Fu32) == 0u32)
    ) by (bit_vector);
}

/// Multi-hop attenuation is transitive: rights delegated across any chain of
/// hops remain a subset of the origin's rights.
pub proof fn lemma_mesh_delegate_chain_subset(r0: u32, r1: u32, r2: u32)
    requires
        (r1 & !r0) == 0u32,
        (r2 & !r1) == 0u32,
    ensures
        (r2 & !r0) == 0u32,
{
    assert(((r1 & !r0) == 0u32 && (r2 & !r1) == 0u32) ==> (r2 & !r0) == 0u32) by (bit_vector);
}

} // verus!

/// Encodes a [`MeshOp`] as its wire byte.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res == spec_mesh_op_to_u8(op),
    )
)]
pub fn mesh_op_to_u8(op: MeshOp) -> u8 {
    match op {
        MeshOp::Ping => 1,
        MeshOp::KvGet => 2,
        MeshOp::KvSet => 3,
        MeshOp::FsRead => 4,
        MeshOp::FsWrite => 5,
        MeshOp::SipLoad => 6,
        MeshOp::SipMigrate => 7,
        MeshOp::CapDelegate => 8,
    }
}

/// Decodes a wire byte into a [`MeshOp`], rejecting unknown opcodes.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res == spec_mesh_op_from_u8(b),
    )
)]
pub fn mesh_op_from_u8(b: u8) -> Option<MeshOp> {
    match b {
        1 => Some(MeshOp::Ping),
        2 => Some(MeshOp::KvGet),
        3 => Some(MeshOp::KvSet),
        4 => Some(MeshOp::FsRead),
        5 => Some(MeshOp::FsWrite),
        6 => Some(MeshOp::SipLoad),
        7 => Some(MeshOp::SipMigrate),
        8 => Some(MeshOp::CapDelegate),
        _ => None,
    }
}

/// Writes `v` little-endian into `out[off..off + 2]`, leaving all other bytes untouched.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(
        requires
            (off as int) + 2 <= old(out).len(),
        ensures
            final(out).len() == old(out).len(),
            spec_u16_le_bits(final(out)@, off as int) == v,
            forall|k: int|
                0 <= k < final(out).len() && (k < off as int || k >= (off as int) + 2)
                    ==> #[trigger] final(out)@[k] == old(out)@[k],
    )
)]
fn write_u16_le(out: &mut [u8], off: usize, v: u16) {
    let b0 = v & 0xff;
    let b1 = v >> 8u16;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(b0 <= 255u16 && b1 <= 255u16) by (bit_vector)
            requires b0 == (v & 0xffu16), b1 == (v >> 8u16);
    }
    out[off] = if b0 <= u8::MAX as u16 { b0 as u8 } else { 0 };
    out[off.saturating_add(1)] = if b1 <= u8::MAX as u16 { b1 as u8 } else { 0 };
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_u16_le_split_roundtrip(v);
    }
}

/// Writes `v` little-endian into `out[off..off + 4]`, leaving all other bytes untouched.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(
        requires
            (off as int) + 4 <= old(out).len(),
        ensures
            final(out).len() == old(out).len(),
            spec_u32_le_bits(final(out)@, off as int) == v,
            forall|k: int|
                0 <= k < final(out).len() && (k < off as int || k >= (off as int) + 4)
                    ==> #[trigger] final(out)@[k] == old(out)@[k],
    )
)]
fn write_u32_le(out: &mut [u8], off: usize, v: u32) {
    let b0 = v & 0xff;
    let b1 = (v >> 8u32) & 0xff;
    let b2 = (v >> 16u32) & 0xff;
    let b3 = v >> 24u32;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(
            b0 <= 255u32 && b1 <= 255u32 && b2 <= 255u32 && b3 <= 255u32
                && (b1 as u8) == ((v >> 8u32) as u8)
                && (b2 as u8) == ((v >> 16u32) as u8)
        ) by (bit_vector)
            requires
                b0 == (v & 0xffu32),
                b1 == ((v >> 8u32) & 0xffu32),
                b2 == ((v >> 16u32) & 0xffu32),
                b3 == (v >> 24u32);
    }
    out[off] = if b0 <= u8::MAX as u32 { b0 as u8 } else { 0 };
    out[off.saturating_add(1)] = if b1 <= u8::MAX as u32 { b1 as u8 } else { 0 };
    out[off.saturating_add(2)] = if b2 <= u8::MAX as u32 { b2 as u8 } else { 0 };
    out[off.saturating_add(3)] = if b3 <= u8::MAX as u32 { b3 as u8 } else { 0 };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(out@[off as int] == ((v & 0xffu32) as u8));
        assert(out@[(off as int) + 1] == ((v >> 8u32) as u8));
        assert(out@[(off as int) + 2] == ((v >> 16u32) as u8));
        assert(out@[(off as int) + 3] == ((v >> 24u32) as u8));
        lemma_u32_le_split_roundtrip(v);
    }
}

/// Writes two consecutive bytes `b0, b1` into `out[off..off + 2]`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(
        requires
            (off as int) + 2 <= old(out).len(),
        ensures
            final(out).len() == old(out).len(),
            final(out)@[off as int] == b0,
            final(out)@[(off as int) + 1] == b1,
            forall|k: int|
                0 <= k < final(out).len() && (k < off as int || k >= (off as int) + 2)
                    ==> #[trigger] final(out)@[k] == old(out)@[k],
    )
)]
fn write_two_bytes(out: &mut [u8], off: usize, b0: u8, b1: u8) {
    out[off] = b0;
    out[off.saturating_add(1)] = b1;
}

/// Writes header bytes `0..8` (`magic`, `version`, `op`, `hop_count`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(
        requires
            old(out).len() >= MESH_HEADER_BYTES,
        ensures
            final(out).len() == old(out).len(),
            spec_u32_le_bits(final(out)@, 0) == MESH_MAGIC,
            spec_u16_le_bits(final(out)@, 4) == MESH_VERSION,
            final(out)@[6] == spec_mesh_op_to_u8(hdr.op),
            final(out)@[7] == hdr.hop_count,
            forall|k: int|
                8 <= k < final(out).len() ==> #[trigger] final(out)@[k] == old(out)@[k],
    )
)]
fn write_mesh_header_0_8(hdr: &MeshHeader, out: &mut [u8]) {
    write_u32_le(out, 0, MESH_MAGIC);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost s0: Seq<u8> = out@; }
    write_u16_le(out, 4, MESH_VERSION);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost s1: Seq<u8> = out@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_disjoint_write_preserves_u32(s0, s1, 0, 4, 2);
    }
    write_two_bytes(out, 6, mesh_op_to_u8(hdr.op), hdr.hop_count);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost s2: Seq<u8> = out@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_disjoint_write_preserves_u32(s1, s2, 0, 6, 2);
        lemma_disjoint_write_preserves_u16(s1, s2, 4, 6, 2);
        assert forall|k: int| 8 <= k < s2.len() implies #[trigger] s2[k] == old(out)@[k] by {
            assert(s2[k] == s1[k]);
            assert(s1[k] == s0[k]);
            assert(s0[k] == old(out)@[k]);
        };
    }
}

/// Writes header bytes `8..16` (`src_node`, `dst_node`, `cap_rights`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(
        requires
            old(out).len() >= MESH_HEADER_BYTES,
        ensures
            final(out).len() == old(out).len(),
            spec_u16_le_bits(final(out)@, 8) == hdr.src_node,
            spec_u16_le_bits(final(out)@, 10) == hdr.dst_node,
            spec_u32_le_bits(final(out)@, 12) == hdr.cap_rights,
            forall|k: int|
                0 <= k < final(out).len() && (k < 8 || k >= 16)
                    ==> #[trigger] final(out)@[k] == old(out)@[k],
    )
)]
fn write_mesh_header_8_16(hdr: &MeshHeader, out: &mut [u8]) {
    write_u16_le(out, 8, hdr.src_node);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost s0: Seq<u8> = out@; }
    write_u16_le(out, 10, hdr.dst_node);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost s1: Seq<u8> = out@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_disjoint_write_preserves_u16(s0, s1, 8, 10, 2);
    }
    write_u32_le(out, 12, hdr.cap_rights);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost s2: Seq<u8> = out@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_disjoint_write_preserves_u16(s1, s2, 8, 12, 4);
        lemma_disjoint_write_preserves_u16(s1, s2, 10, 12, 4);
    }
}

/// Writes header bytes `16..24` (`seq`, `payload_len`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(
        requires
            old(out).len() >= MESH_HEADER_BYTES,
        ensures
            final(out).len() == old(out).len(),
            spec_u32_le_bits(final(out)@, 16) == hdr.seq,
            spec_u32_le_bits(final(out)@, 20) == hdr.payload_len,
            forall|k: int|
                0 <= k < final(out).len() && (k < 16 || k >= 24)
                    ==> #[trigger] final(out)@[k] == old(out)@[k],
    )
)]
fn write_mesh_header_16_24(hdr: &MeshHeader, out: &mut [u8]) {
    write_u32_le(out, 16, hdr.seq);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost s0: Seq<u8> = out@; }
    write_u32_le(out, 20, hdr.payload_len);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost s1: Seq<u8> = out@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_disjoint_write_preserves_u32(s0, s1, 16, 20, 4);
    }
}

/// Encodes `hdr` as the exact 24-byte little-endian mesh header into `out[0..24]`.
///
/// Proves that on success `out[0..24]` is the canonical layout of `hdr`, all
/// bytes beyond 24 are untouched, and decoding `out` (or `out[0..24]`) returns
/// exactly `Ok(*hdr)`; on any error `out` is completely unmodified.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            final(out).len() == old(out).len(),
            res.is_ok() <==> (spec_valid_mesh_header(*hdr) && old(out).len() >= MESH_HEADER_BYTES),
            match res {
                Ok(n) => {
                    n == MESH_HEADER_BYTES
                        && spec_valid_mesh_header(*hdr)
                        && spec_mesh_header_layout(*hdr, final(out)@)
                        && spec_decode_mesh_header(final(out)@) == Ok::<MeshHeader, MeshProtoError>(*hdr)
                        && spec_decode_mesh_header(final(out)@.subrange(0, MESH_HEADER_BYTES as int))
                            == Ok::<MeshHeader, MeshProtoError>(*hdr)
                        && (forall|k: int|
                            MESH_HEADER_BYTES as int <= k < final(out).len()
                                ==> #[trigger] final(out)@[k] == old(out)@[k])
                },
                Err(MeshProtoError::HopLimitExceeded) => {
                    hdr.hop_count > MESH_MAX_HOPS && final(out)@ == old(out)@
                },
                Err(MeshProtoError::InvalidCapRights) => {
                    hdr.hop_count <= MESH_MAX_HOPS
                        && !spec_valid_rights(hdr.cap_rights)
                        && final(out)@ == old(out)@
                },
                Err(MeshProtoError::PayloadTooLarge) => {
                    hdr.hop_count <= MESH_MAX_HOPS
                        && spec_valid_rights(hdr.cap_rights)
                        && hdr.payload_len > MESH_MAX_PAYLOAD_BYTES
                        && final(out)@ == old(out)@
                },
                Err(MeshProtoError::BufferTooShort) => {
                    spec_valid_mesh_header(*hdr)
                        && old(out).len() < MESH_HEADER_BYTES
                        && final(out)@ == old(out)@
                },
                Err(_) => false,
            },
    )
)]
pub fn encode_mesh_header(hdr: &MeshHeader, out: &mut [u8]) -> Result<usize, MeshProtoError> {
    if hdr.hop_count > MESH_MAX_HOPS {
        return Err(MeshProtoError::HopLimitExceeded);
    }
    if (hdr.cap_rights & !CAP_RIGHT_ALL) != 0 {
        return Err(MeshProtoError::InvalidCapRights);
    }
    if hdr.payload_len > MESH_MAX_PAYLOAD_BYTES {
        return Err(MeshProtoError::PayloadTooLarge);
    }
    if out.len() < MESH_HEADER_BYTES {
        return Err(MeshProtoError::BufferTooShort);
    }

    write_mesh_header_0_8(hdr, out);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost s0: Seq<u8> = out@; }
    write_mesh_header_8_16(hdr, out);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost s1: Seq<u8> = out@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_disjoint_write_preserves_u32(s0, s1, 0, 8, 8);
        lemma_disjoint_write_preserves_u16(s0, s1, 4, 8, 8);
        assert(s1[6] == s0[6]);
        assert(s1[7] == s0[7]);
    }
    write_mesh_header_16_24(hdr, out);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost s2: Seq<u8> = out@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_disjoint_write_preserves_u32(s1, s2, 0, 16, 8);
        lemma_disjoint_write_preserves_u16(s1, s2, 4, 16, 8);
        assert(s2[6] == s1[6]);
        assert(s2[7] == s1[7]);
        lemma_disjoint_write_preserves_u16(s1, s2, 8, 16, 8);
        lemma_disjoint_write_preserves_u16(s1, s2, 10, 16, 8);
        lemma_disjoint_write_preserves_u32(s1, s2, 12, 16, 8);
        assert(spec_mesh_header_layout(*hdr, out@));
        lemma_mesh_header_roundtrip(*hdr, out@);
        assert forall|k: int|
            MESH_HEADER_BYTES as int <= k < out@.len()
                implies #[trigger] out@[k] == old(out)@[k] by {
            assert(s2[k] == s1[k]);
            assert(s1[k] == s0[k]);
            assert(s0[k] == old(out)@[k]);
        };
    }

    Ok(MESH_HEADER_BYTES)
}

/// Decodes and fully validates a 24-byte little-endian mesh header from the
/// front of `buf` (panic-free on any input).
///
/// Proves `res == spec_decode_mesh_header(buf@)` exactly, and that any accepted
/// header is valid and `buf[0..24]` is its unique canonical encoding.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res == spec_decode_mesh_header(buf@),
            match res {
                Ok(hdr) => spec_valid_mesh_header(hdr) && spec_mesh_header_layout(hdr, buf@),
                Err(_) => true,
            },
    )
)]
pub fn decode_mesh_header(buf: &[u8]) -> Result<MeshHeader, MeshProtoError> {
    if buf.len() < MESH_HEADER_BYTES {
        return Err(MeshProtoError::BufferTooShort);
    }
    let magic = match read_u32_le(buf, 0) {
        Some(v) => v,
        None => return Err(MeshProtoError::BufferTooShort),
    };
    if magic != MESH_MAGIC {
        return Err(MeshProtoError::BadMagic);
    }
    let version = match read_u16_le(buf, 4) {
        Some(v) => v,
        None => return Err(MeshProtoError::BufferTooShort),
    };
    if version != MESH_VERSION {
        return Err(MeshProtoError::BadVersion);
    }
    let op = match mesh_op_from_u8(buf[6]) {
        Some(op) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_option_mesh_op_cases(spec_mesh_op_from_u8(buf@[6]));
                assert(!(spec_mesh_op_from_u8(buf@[6]) is None));
                assert(spec_mesh_op_from_u8(buf@[6]) == Some(op));
            }
            op
        }
        None => {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_option_mesh_op_cases(spec_mesh_op_from_u8(buf@[6]));
                assert(spec_mesh_op_from_u8(buf@[6]) is None);
            }
            return Err(MeshProtoError::UnknownOp);
        }
    };
    let hop_count = buf[7];
    if hop_count > MESH_MAX_HOPS {
        return Err(MeshProtoError::HopLimitExceeded);
    }
    let src_node = match read_u16_le(buf, 8) {
        Some(v) => v,
        None => return Err(MeshProtoError::BufferTooShort),
    };
    let dst_node = match read_u16_le(buf, 10) {
        Some(v) => v,
        None => return Err(MeshProtoError::BufferTooShort),
    };
    let cap_rights = match read_u32_le(buf, 12) {
        Some(v) => v,
        None => return Err(MeshProtoError::BufferTooShort),
    };
    if (cap_rights & !CAP_RIGHT_ALL) != 0 {
        return Err(MeshProtoError::InvalidCapRights);
    }
    let seq = match read_u32_le(buf, 16) {
        Some(v) => v,
        None => return Err(MeshProtoError::BufferTooShort),
    };
    let payload_len = match read_u32_le(buf, 20) {
        Some(v) => v,
        None => return Err(MeshProtoError::BufferTooShort),
    };
    if payload_len > MESH_MAX_PAYLOAD_BYTES {
        return Err(MeshProtoError::PayloadTooLarge);
    }
    let hdr = MeshHeader {
        op,
        src_node,
        dst_node,
        hop_count,
        cap_rights,
        seq,
        payload_len,
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(buf@.len() >= MESH_HEADER_BYTES);
        assert(spec_u32_le_bits(buf@, 0) == MESH_MAGIC);
        assert(spec_u16_le_bits(buf@, 4) == MESH_VERSION);
        assert(!(spec_mesh_op_from_u8(buf@[6]) is None));
        assert(spec_mesh_op_from_u8(buf@[6])->Some_0 == op);
        assert(buf@[7] <= MESH_MAX_HOPS);
        assert(spec_valid_rights(spec_u32_le_bits(buf@, 12)));
        assert(spec_u32_le_bits(buf@, 20) <= MESH_MAX_PAYLOAD_BYTES);
        assert(spec_decode_mesh_header(buf@) == Ok::<MeshHeader, MeshProtoError>(hdr));
        assert(spec_decode_mesh_header(buf@) is Ok);
        lemma_mesh_decode_canonical(buf@);
    }
    Ok(hdr)
}

/// Delegates a capability one hop across the mesh: validates
/// `cur_hops < MESH_MAX_HOPS`, both rights masks, and that `parent_rights`
/// carries [`CAP_RIGHT_DELEGATE`], returning the monotonically attenuated
/// `child_rights = parent_rights & requested_rights` together with `cur_hops + 1`.
///
/// Proves `(parent_rights & CAP_RIGHT_DELEGATE) != 0`, `child_rights ⊆ parent_rights`,
/// `child_rights ⊆ requested_rights`, `child_rights ⊆ CAP_RIGHT_ALL`, and
/// `next_hops == cur_hops + 1 <= MESH_MAX_HOPS`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                cur_hops < MESH_MAX_HOPS
                    && spec_valid_rights(parent_rights)
                    && spec_valid_rights(requested_rights)
                    && (parent_rights & CAP_RIGHT_DELEGATE) != 0u32
            ),
            match res {
                Ok((child_rights, next_hops)) => {
                    cur_hops < MESH_MAX_HOPS
                        && spec_valid_rights(parent_rights)
                        && spec_valid_rights(requested_rights)
                        && (parent_rights & CAP_RIGHT_DELEGATE) != 0u32
                        && child_rights == (parent_rights & requested_rights)
                        && (child_rights & !parent_rights) == 0u32
                        && (child_rights & !requested_rights) == 0u32
                        && spec_valid_rights(child_rights)
                        && next_hops as int == cur_hops as int + 1
                        && next_hops <= MESH_MAX_HOPS
                },
                Err(MeshProtoError::HopLimitExceeded) => cur_hops >= MESH_MAX_HOPS,
                Err(MeshProtoError::InvalidCapRights) => {
                    cur_hops < MESH_MAX_HOPS
                        && (!spec_valid_rights(parent_rights) || !spec_valid_rights(requested_rights))
                },
                Err(MeshProtoError::MissingDelegateRight) => {
                    cur_hops < MESH_MAX_HOPS
                        && spec_valid_rights(parent_rights)
                        && spec_valid_rights(requested_rights)
                        && (parent_rights & CAP_RIGHT_DELEGATE) == 0u32
                },
                Err(_) => false,
            },
    )
)]
pub fn delegate_mesh_capability(
    parent_rights: u32,
    requested_rights: u32,
    cur_hops: u8,
) -> Result<(u32, u8), MeshProtoError> {
    if cur_hops >= MESH_MAX_HOPS {
        return Err(MeshProtoError::HopLimitExceeded);
    }
    if (parent_rights & !CAP_RIGHT_ALL) != 0 || (requested_rights & !CAP_RIGHT_ALL) != 0 {
        return Err(MeshProtoError::InvalidCapRights);
    }
    if (parent_rights & CAP_RIGHT_DELEGATE) == 0 {
        return Err(MeshProtoError::MissingDelegateRight);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_mesh_delegate_attenuates(parent_rights, requested_rights);
    }
    Ok((parent_rights & requested_rights, cur_hops.saturating_add(1)))
}

/// Receiver-side delegation audit: verifies the sender holds
/// [`CAP_RIGHT_DELEGATE`] (else [`MeshProtoError::MissingDelegateRight`]) and
/// rejects any incoming delegated capability whose `child_rights` is not a
/// bitmask subset of `parent_rights` with [`MeshProtoError::DelegationEscalation`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (
                spec_valid_rights(parent_rights)
                    && spec_valid_rights(child_rights)
                    && (parent_rights & CAP_RIGHT_DELEGATE) != 0u32
                    && (child_rights & !parent_rights) == 0u32
            ),
            match res {
                Ok(()) => {
                    (parent_rights & CAP_RIGHT_DELEGATE) != 0u32
                        && (child_rights & !parent_rights) == 0u32
                },
                Err(MeshProtoError::InvalidCapRights) => {
                    !spec_valid_rights(parent_rights) || !spec_valid_rights(child_rights)
                },
                Err(MeshProtoError::MissingDelegateRight) => {
                    spec_valid_rights(parent_rights)
                        && spec_valid_rights(child_rights)
                        && (parent_rights & CAP_RIGHT_DELEGATE) == 0u32
                },
                Err(MeshProtoError::DelegationEscalation) => {
                    spec_valid_rights(parent_rights)
                        && spec_valid_rights(child_rights)
                        && (parent_rights & CAP_RIGHT_DELEGATE) != 0u32
                        && (child_rights & !parent_rights) != 0u32
                },
                Err(_) => false,
            },
    )
)]
pub fn check_mesh_delegation_attenuated(
    parent_rights: u32,
    child_rights: u32,
) -> Result<(), MeshProtoError> {
    if (parent_rights & !CAP_RIGHT_ALL) != 0 || (child_rights & !CAP_RIGHT_ALL) != 0 {
        return Err(MeshProtoError::InvalidCapRights);
    }
    if (parent_rights & CAP_RIGHT_DELEGATE) == 0 {
        return Err(MeshProtoError::MissingDelegateRight);
    }
    if (child_rights & !parent_rights) != 0 {
        return Err(MeshProtoError::DelegationEscalation);
    }
    Ok(())
}
