// Package noblenpkg implements a zero-dependency Go consumer SDK for Noble `.npkg` v1/v2
// containers, `NFAT` multi-ISA slices, and `noble-pinned-spec-manifest/v2` keyless pins.
//
// Honest Trust Boundary (matching docs/SCOPE_CARD.md and Vault #37):
//   - TrustLevel == "authenticated_pinned_code", LeanProofReplayed == false:
//     Authenticates container geometry, zero-padding gaps, all 6 section BLAKE3-256 digests,
//     NFAT multi-ISA slices, and exact symbol code/offset pins against an out-of-band v2
//     manifest. Does NOT replay Lean 4.35 proof exports.
package noblenpkg

/*
#cgo linux LDFLAGS: -ldl
#include <dlfcn.h>
#include <stdlib.h>
#include <stdint.h>
#include "../../tools/noble-verify-abi/include/noble_verify_abi.h"

typedef uint32_t (*noble_abi_version_fn)(void);
typedef const char *(*noble_abi_status_code_fn)(int32_t);
typedef int32_t (*noble_abi_verify_npkg_v2_fn)(
    const uint8_t *, size_t, const uint8_t *, size_t, uint32_t,
    const uint8_t *, const uint8_t *, const uint8_t *,
    const uint8_t *, size_t, noble_npkg_verify_out_t *);
typedef int32_t (*noble_abi_verify_npkg_nld1_fn)(
    const uint8_t *, size_t, const uint8_t *, size_t,
    const uint8_t *, size_t, const uint8_t *, size_t,
    const uint8_t *, const uint8_t *, const uint8_t *, const uint8_t *,
    noble_npkg_nld1_verify_out_t *);
typedef int32_t (*noble_abi_verify_npkg_v3_fn)(
    const uint8_t *, size_t, const uint8_t *, size_t,
    const uint8_t *, const uint8_t *,
    const uint8_t *, size_t, const uint8_t *, size_t,
    uint32_t, noble_npkg_nld1_verify_out_t *);
typedef int32_t (*noble_abi_verify_single_container_fn)(
    const uint8_t *, size_t);
typedef int32_t (*noble_abi_compute_base_table_fn)(
    const noble_base_table_slot_desc_t *, size_t, uint8_t *);

typedef struct {
    const uint8_t *isa_ptr;
    size_t         isa_len;
    const uint8_t *symbol_ptr;
    size_t         symbol_len;
    const uint8_t *stmt_json_ptr;
    size_t         stmt_json_len;
    const uint8_t *code_def_ptr;
    size_t         code_def_len;
    uint32_t       code_layout;
    uint32_t       reserved0;
    const uint8_t *meaning_closure_blake3_32;
} noble_go_expected_stmt_desc_t;

typedef int32_t (*noble_abi_stdlib_admit_v3_fn)(
    const uint8_t *, size_t, const uint8_t *, size_t,
    const noble_go_expected_stmt_desc_t *, size_t,
    const uint8_t *, size_t, const uint8_t *, size_t,
    noble_npkg_nld1_verify_out_t *);
typedef int32_t (*noble_abi_open_admitted_v3_fn)(
    const uint8_t *, size_t, const uint8_t *, size_t,
    const noble_go_expected_stmt_desc_t *, size_t,
    const uint8_t *, size_t, const uint8_t *, size_t,
    uint64_t *, noble_npkg_nld1_verify_out_t *);
typedef int32_t (*noble_abi_admitted_lookup_v3_fn)(
    uint64_t, const uint8_t *, size_t, size_t *, size_t *, uint32_t *);
typedef int32_t (*noble_abi_admitted_call_scalar6_v3_fn)(
    uint64_t, const uint8_t *, size_t,
    int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t *);
typedef int32_t (*noble_abi_admitted_close_v3_fn)(uint64_t);

typedef struct {
    void *handle;
    noble_abi_version_fn version_fn;
    noble_abi_status_code_fn status_fn;
    noble_abi_verify_npkg_v2_fn verify_npkg_v2_fn;
    noble_abi_verify_npkg_nld1_fn verify_npkg_nld1_fn;
    noble_abi_verify_npkg_v3_fn verify_npkg_v3_fn;
    noble_abi_verify_single_container_fn verify_single_container_fn;
    noble_abi_compute_base_table_fn compute_base_table_fn;
    noble_abi_stdlib_admit_v3_fn stdlib_admit_v3_fn;
    noble_abi_open_admitted_v3_fn open_admitted_v3_fn;
    noble_abi_admitted_lookup_v3_fn admitted_lookup_v3_fn;
    noble_abi_admitted_call_scalar6_v3_fn admitted_call_scalar6_v3_fn;
    noble_abi_admitted_close_v3_fn admitted_close_v3_fn;
} noble_go_abi_handle_t;

static int noble_go_abi_open(const char *path, noble_go_abi_handle_t *out) {
    void *h = dlopen(path, RTLD_LAZY | RTLD_LOCAL);
    if (!h) return -1;
    out->handle = h;
    out->version_fn = (noble_abi_version_fn)dlsym(h, "noble_verify_abi_version");
    out->status_fn = (noble_abi_status_code_fn)dlsym(h, "noble_verify_abi_status_code");
    out->verify_npkg_v2_fn = (noble_abi_verify_npkg_v2_fn)dlsym(h, "noble_verify_npkg_v2_abi");
    out->verify_npkg_nld1_fn = (noble_abi_verify_npkg_nld1_fn)dlsym(h, "noble_abi_verify_npkg_nld1");
    out->verify_npkg_v3_fn = (noble_abi_verify_npkg_v3_fn)dlsym(h, "noble_abi_verify_npkg_v3");
    out->verify_single_container_fn = (noble_abi_verify_single_container_fn)dlsym(h, "noble_verify_single_container_magic_abi");
    out->compute_base_table_fn = (noble_abi_compute_base_table_fn)dlsym(h, "noble_compute_base_table_blake3_abi");
    out->stdlib_admit_v3_fn = (noble_abi_stdlib_admit_v3_fn)dlsym(h, "noble_stdlib_admit_npkg_v3");
    out->open_admitted_v3_fn = (noble_abi_open_admitted_v3_fn)dlsym(h, "noble_npkg_open_admitted_v3");
    out->admitted_lookup_v3_fn = (noble_abi_admitted_lookup_v3_fn)dlsym(h, "noble_npkg_admitted_lookup_v3");
    out->admitted_call_scalar6_v3_fn = (noble_abi_admitted_call_scalar6_v3_fn)dlsym(h, "noble_npkg_admitted_call_scalar6_v3");
    out->admitted_close_v3_fn = (noble_abi_admitted_close_v3_fn)dlsym(h, "noble_npkg_admitted_close_v3");
    if (!out->version_fn || !out->status_fn || !out->verify_npkg_v2_fn ||
        !out->verify_npkg_nld1_fn || !out->verify_npkg_v3_fn || !out->verify_single_container_fn ||
        !out->compute_base_table_fn) {
        dlclose(h);
        out->handle = NULL;
        return -2;
    }
    if (out->version_fn() != NOBLE_VERIFY_ABI_VERSION) {
        dlclose(h);
        out->handle = NULL;
        return -3;
    }
    return 0;
}

static int32_t noble_go_abi_call_stdlib_admit_v3(
    const noble_go_abi_handle_t *h,
    const uint8_t *npkg_ptr, size_t npkg_len,
    const uint8_t *base_ptr, size_t base_len,
    const noble_go_expected_stmt_desc_t *descs, size_t count,
    const uint8_t *pk_ptr, size_t pk_len,
    const uint8_t *sig_ptr, size_t sig_len,
    noble_npkg_nld1_verify_out_t *out) {
    if (!h->stdlib_admit_v3_fn) return -3;
    return h->stdlib_admit_v3_fn(
        npkg_ptr, npkg_len, base_ptr, base_len, descs, count,
        pk_ptr, pk_len, sig_ptr, sig_len, out);
}

static int32_t noble_go_abi_call_open_admitted_v3(
    const noble_go_abi_handle_t *h,
    const uint8_t *npkg_ptr, size_t npkg_len,
    const uint8_t *base_ptr, size_t base_len,
    const noble_go_expected_stmt_desc_t *descs, size_t count,
    const uint8_t *pk_ptr, size_t pk_len,
    const uint8_t *sig_ptr, size_t sig_len,
    uint64_t *out_handle, noble_npkg_nld1_verify_out_t *out) {
    if (!h->open_admitted_v3_fn) return -3;
    return h->open_admitted_v3_fn(
        npkg_ptr, npkg_len, base_ptr, base_len, descs, count,
        pk_ptr, pk_len, sig_ptr, sig_len, out_handle, out);
}

static int32_t noble_go_abi_call_admitted_lookup_v3(
    const noble_go_abi_handle_t *h,
    uint64_t admitted_handle,
    const uint8_t *sym_ptr, size_t sym_len,
    size_t *out_off, size_t *out_sz, uint32_t *out_stack) {
    if (!h->admitted_lookup_v3_fn) return -3;
    return h->admitted_lookup_v3_fn(admitted_handle, sym_ptr, sym_len, out_off, out_sz, out_stack);
}

static int32_t noble_go_abi_call_admitted_scalar6_v3(
    const noble_go_abi_handle_t *h,
    uint64_t admitted_handle,
    const uint8_t *sym_ptr, size_t sym_len,
    int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5,
    int64_t *out_ret) {
    if (!h->admitted_call_scalar6_v3_fn) return -3;
    return h->admitted_call_scalar6_v3_fn(
        admitted_handle, sym_ptr, sym_len, a0, a1, a2, a3, a4, a5, out_ret);
}

static int32_t noble_go_abi_call_admitted_close_v3(
    const noble_go_abi_handle_t *h,
    uint64_t admitted_handle) {
    if (!h->admitted_close_v3_fn) return -3;
    return h->admitted_close_v3_fn(admitted_handle);
}

static int32_t noble_go_abi_call_npkg_v3(
    const noble_go_abi_handle_t *h,
    const uint8_t *npkg_ptr, size_t npkg_len,
    const uint8_t *base_ptr, size_t base_len,
    const uint8_t *exp_spec, const uint8_t *exp_exec,
    const uint8_t *pk_ptr, size_t pk_len,
    const uint8_t *sig_ptr, size_t sig_len,
    uint32_t require_prod_custody,
    noble_npkg_nld1_verify_out_t *out) {
    return h->verify_npkg_v3_fn(
        npkg_ptr, npkg_len, base_ptr, base_len, exp_spec, exp_exec,
        pk_ptr, pk_len, sig_ptr, sig_len, require_prod_custody, out);
}

static const char *noble_go_abi_status(const noble_go_abi_handle_t *h, int32_t rc) {
    return h->status_fn(rc);
}

static int32_t noble_go_abi_call_npkg_v2(
    const noble_go_abi_handle_t *h,
    const uint8_t *npkg_ptr, size_t npkg_len,
    const uint8_t *manifest_ptr, size_t manifest_len,
    uint32_t target_isa,
    const uint8_t *lookup_ptr, size_t lookup_len,
    noble_npkg_verify_out_t *out) {
    return h->verify_npkg_v2_fn(
        npkg_ptr, npkg_len, manifest_ptr, manifest_len, target_isa,
        NULL, NULL, NULL, lookup_ptr, lookup_len, out);
}

static int32_t noble_go_abi_call_npkg_nld1(
    const noble_go_abi_handle_t *h,
    const uint8_t *npkg_ptr, size_t npkg_len,
    const uint8_t *base_ptr, size_t base_len,
    const uint8_t *nld1_ptr, size_t nld1_len,
    const uint8_t *root_ptr, size_t root_len,
    const uint8_t *exp_spec, const uint8_t *exp_exec,
    const uint8_t *exp_base, const uint8_t *exp_delta,
    noble_npkg_nld1_verify_out_t *out) {
    return h->verify_npkg_nld1_fn(
        npkg_ptr, npkg_len, base_ptr, base_len,
        nld1_ptr, nld1_len, root_ptr, root_len,
        exp_spec, exp_exec, exp_base, exp_delta, out);
}

static int32_t noble_go_abi_call_single_container(
    const noble_go_abi_handle_t *h,
    const uint8_t *bytes_ptr, size_t bytes_len) {
    return h->verify_single_container_fn(bytes_ptr, bytes_len);
}

static int32_t noble_go_abi_call_base_table(
    const noble_go_abi_handle_t *h,
    const noble_base_table_slot_desc_t *slots, size_t count,
    uint8_t *out32) {
    return h->compute_base_table_fn(slots, count, out32);
}
*/
import "C"

import (
	"bytes"
	"crypto/subtle"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"math/bits"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"sync"
	"unicode/utf8"
	"unsafe"
)

const (
	NpkgVersionV1          uint32 = 1
	NpkgVersionV2          uint32 = 2
	NpkgHeaderSize         int    = 512
	NpkgHeaderHashCovered  int    = 480
	NpkgPageSize           uint64 = 4096
	NpkgSymtabEntrySize    int    = 128
	NpkgSymNameMax         int    = 64
	NpkgMaxSymbols         uint32 = 4096
	NpkgMaxMetadataBytes   uint64 = 16 * 1024 * 1024
	NpkgMaxFileBytes       uint64 = 256 * 1024 * 1024
	NpkgMaxIsaSlices       int    = 16
	NfatPayloadHeaderSize  int    = 16
	NfatSliceRecordSize    int    = 64
	NpkgFlagHasExecText    uint32 = 1 << 0
	NpkgFlagHasWitness     uint32 = 1 << 1
	NpkgFlagHasApproval    uint32 = 1 << 2
	NpkgFlagElfExec        uint32 = 1 << 3
	NpkgFlagElfDyn         uint32 = 1 << 4
	NpkgFlagFatMultiIsa    uint32 = 1 << 5
	NpkgKnownFlagsMask     uint32 = NpkgFlagHasExecText | NpkgFlagHasWitness | NpkgFlagHasApproval | NpkgFlagElfExec | NpkgFlagElfDyn | NpkgFlagFatMultiIsa
	SchemaPinnedManifestV1        = "noble-pinned-spec-manifest/v1"
	SchemaPinnedManifestV2        = "noble-pinned-spec-manifest/v2"
	SymbolReceiptBundleSchema     = "noble-symbol-receipt-bundle/v1"
	SymbolReceiptBundleDigestDom  = "noble-symbol-receipt-bundle-digest/v1"
	HonestTrustLevel              = "authenticated_pinned_code"
	HonestScopeNotice             = "authenticated_pinned_code ONLY (LeanProofReplayed=false): verifies .npkg container integrity, NFAT slices, and noble-pinned-spec-manifest/v2 exact symbol code/offset pins; does NOT replay Lean 4.35 proof exports."
)

var (
	NpkgMagicV1      = [8]byte{'N', 'P', 'K', 'G', 0x01, 0x00, 0x00, 0x00}
	NpkgMagicV2      = [8]byte{'N', 'P', 'K', 'G', 0x02, 0x00, 0x00, 0x00}
	NpkgMagicV3      = [8]byte{'N', 'P', 'K', 'G', 0x03, 0x00, 0x00, 0x00}
	NfatPayloadMagic = [8]byte{'N', 'F', 'A', 'T', 0x01, 0x00, 0x00, 0x00}

	isaWireIDToName = map[uint32]string{
		1: "x86_64-avx512vl",
		2: "x86_64-avx2",
		3: "x86_64-baseline",
		4: "aarch64-neon",
		5: "wasm32",
		6: "riscv64",
	}
	isaNameToWireID = map[string]uint32{
		"x86_64-avx512vl": 1,
		"x86_64-avx2":     2,
		"x86_64-baseline": 3,
		"aarch64-neon":    4,
		"wasm32":          5,
		"riscv64":         6,
	}
)

// Error represents a fail-closed `.npkg` verification or manifest authentication error.
type Error struct {
	Code    string
	Message string
}

func (e *Error) Error() string {
	return fmt.Sprintf("%s: %s", e.Code, e.Message)
}

func newErr(code, msg string) *Error {
	return &Error{Code: code, Message: msg}
}

// ---------------------------------------------------------------------------
// Pure-Go BLAKE3-256 (zero external dependencies)
// ---------------------------------------------------------------------------

var (
	b3IV      = [8]uint32{0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19}
	b3MsgPerm = [16]int{2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8}
)

const (
	b3ChunkLen   = 1024
	b3BlockLen   = 64
	b3ChunkStart = uint32(1 << 0)
	b3ChunkEnd   = uint32(1 << 1)
	b3Parent     = uint32(1 << 2)
	b3Root       = uint32(1 << 3)
)

func b3G(s *[16]uint32, a, b, c, d int, mx, my uint32) {
	s[a] = s[a] + s[b] + mx
	s[d] = bits.RotateLeft32(s[d]^s[a], -16)
	s[c] = s[c] + s[d]
	s[b] = bits.RotateLeft32(s[b]^s[c], -12)
	s[a] = s[a] + s[b] + my
	s[d] = bits.RotateLeft32(s[d]^s[a], -8)
	s[c] = s[c] + s[d]
	s[b] = bits.RotateLeft32(s[b]^s[c], -7)
}

func b3Compress(cv [8]uint32, blockWords [16]uint32, counter uint64, blockLen uint32, flags uint32) [16]uint32 {
	var s [16]uint32
	copy(s[0:8], cv[:])
	s[8] = b3IV[0]
	s[9] = b3IV[1]
	s[10] = b3IV[2]
	s[11] = b3IV[3]
	s[12] = uint32(counter)
	s[13] = uint32(counter >> 32)
	s[14] = blockLen
	s[15] = flags

	m := blockWords
	for r := 0; r < 7; r++ {
		b3G(&s, 0, 4, 8, 12, m[0], m[1])
		b3G(&s, 1, 5, 9, 13, m[2], m[3])
		b3G(&s, 2, 6, 10, 14, m[4], m[5])
		b3G(&s, 3, 7, 11, 15, m[6], m[7])
		b3G(&s, 0, 5, 10, 15, m[8], m[9])
		b3G(&s, 1, 6, 11, 12, m[10], m[11])
		b3G(&s, 2, 7, 8, 13, m[12], m[13])
		b3G(&s, 3, 4, 9, 14, m[14], m[15])
		if r < 6 {
			var next [16]uint32
			for i := 0; i < 16; i++ {
				next[i] = m[b3MsgPerm[i]]
			}
			m = next
		}
	}
	for i := 0; i < 8; i++ {
		s[i] ^= s[i+8]
		s[i+8] ^= cv[i]
	}
	return s
}

func b3BlockToWords(block []byte) [16]uint32 {
	var padded [b3BlockLen]byte
	copy(padded[:], block)
	var words [16]uint32
	for i := 0; i < 16; i++ {
		words[i] = binary.LittleEndian.Uint32(padded[i*4 : (i+1)*4])
	}
	return words
}

func b3First8(s [16]uint32) [8]uint32 {
	var out [8]uint32
	copy(out[:], s[0:8])
	return out
}

func b3ParentWords(left, right [8]uint32) [16]uint32 {
	var out [16]uint32
	copy(out[0:8], left[:])
	copy(out[8:16], right[:])
	return out
}

func b3ChunkCV(chunk []byte, counter uint64, isRoot bool) [8]uint32 {
	cv := b3IV
	if len(chunk) == 0 {
		flags := b3ChunkStart | b3ChunkEnd
		if isRoot {
			flags |= b3Root
		}
		var zero [16]uint32
		return b3First8(b3Compress(cv, zero, counter, 0, flags))
	}
	offset := 0
	blockIdx := 0
	for offset < len(chunk) {
		end := offset + b3BlockLen
		if end > len(chunk) {
			end = len(chunk)
		}
		block := chunk[offset:end]
		var flags uint32
		if blockIdx == 0 {
			flags |= b3ChunkStart
		}
		if end == len(chunk) {
			flags |= b3ChunkEnd
			if isRoot {
				flags |= b3Root
			}
		}
		cv = b3First8(b3Compress(cv, b3BlockToWords(block), counter, uint32(len(block)), flags))
		offset = end
		blockIdx++
	}
	return cv
}

func b3WordsToBytes32(words [8]uint32) [32]byte {
	var out [32]byte
	for i := 0; i < 8; i++ {
		binary.LittleEndian.PutUint32(out[i*4:(i+1)*4], words[i])
	}
	return out
}

// Blake3_256 computes the canonical 32-byte BLAKE3-256 digest in pure Go.
func Blake3_256(data []byte) [32]byte {
	total := len(data)
	if total <= b3ChunkLen {
		return b3WordsToBytes32(b3ChunkCV(data, 0, true))
	}
	var stack [][8]uint32
	var counter uint64
	pos := 0
	for pos+b3ChunkLen < total {
		cv := b3ChunkCV(data[pos:pos+b3ChunkLen], counter, false)
		counter++
		pos += b3ChunkLen
		totalChunks := counter
		for (totalChunks & 1) == 0 {
			left := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			cv = b3First8(b3Compress(b3IV, b3ParentWords(left, cv), 0, b3BlockLen, b3Parent))
			totalChunks >>= 1
		}
		stack = append(stack, cv)
	}
	right := b3ChunkCV(data[pos:total], counter, false)
	for len(stack) > 1 {
		left := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		right = b3First8(b3Compress(b3IV, b3ParentWords(left, right), 0, b3BlockLen, b3Parent))
	}
	left := stack[0]
	root := b3First8(b3Compress(b3IV, b3ParentWords(left, right), 0, b3BlockLen, b3Parent|b3Root))
	return b3WordsToBytes32(root)
}

// Blake3_256Hex returns the lowercase 64-char hex BLAKE3-256 digest.
func Blake3_256Hex(data []byte) string {
	sum := Blake3_256(data)
	return hex.EncodeToString(sum[:])
}

func ctEq32(a, b [32]byte) bool {
	return subtle.ConstantTimeCompare(a[:], b[:]) == 1
}

// ---------------------------------------------------------------------------
// `.npkg` v1/v2 + `NFAT` Structural Verification
// ---------------------------------------------------------------------------

type Symbol struct {
	Name            string
	ExecOffset      uint32
	SizeBytes       uint32
	StackBoundBytes uint32
	Isa             string
}

type FatSlice struct {
	IsaProfile       string
	WireID           uint32
	PayloadOffset    uint64
	PayloadSizeBytes uint64
	ArtifactBlake3   [32]byte
	PayloadBytes     []byte
}

type StructuralPackage struct {
	FormatName      string
	Version         uint32
	Flags           uint32
	ElfKind         string
	IsFatMultiIsa   bool
	SpecID          [32]byte
	ContractID      [32]byte
	AbiID           [32]byte
	ArtifactBlake3  [32]byte
	HeaderBlake3    [32]byte
	ExecTextBlake3  [32]byte
	WitnessBlake3   [32]byte
	ExecText        []byte
	Payload         []byte
	MetadataBytes     []byte
	MetadataTextVaddr *uint64
	WitnessBytes      []byte
	Symbols           []Symbol
	FatSlices         []FatSlice
}

// SelectIsaSlice picks the highest-priority verified NFAT slice matching preferredProfiles.
func (p *StructuralPackage) SelectIsaSlice(preferredProfiles []string) (*FatSlice, bool) {
	for _, want := range preferredProfiles {
		for i := range p.FatSlices {
			if p.FatSlices[i].IsaProfile == want {
				return &p.FatSlices[i], true
			}
		}
	}
	return nil, false
}

type AuthenticatedPackage struct {
	Package              *StructuralPackage
	ManifestSchema       string
	ManifestBlake3Hex    string
	TargetIsa            string
	PinnedSymbols        []string
	AuthenticatedSymbols map[string]Symbol
	TrustLevel           string
	LeanProofReplayed    bool
	HonestScopeNotice    string
}

// LookupPinnedSymbol resolves a symbol strictly from the authenticated pinned symbol set
// and target ISA slice, rejecting unpinned symbols or cross-ISA lookups fail-closed.
func (a *AuthenticatedPackage) LookupPinnedSymbol(name, isa string) (Symbol, error) {
	if isa != "" && a.TargetIsa != "" && isa != a.TargetIsa {
		return Symbol{}, newErr("E_NPKG_UNPINNED_SYMBOL", fmt.Sprintf("symbol `%s` requested for isa `%s` != authenticated TargetIsa `%s`", name, isa, a.TargetIsa))
	}
	sym, ok := a.AuthenticatedSymbols[name]
	if !ok || (isa != "" && sym.Isa != isa) {
		return Symbol{}, newErr("E_NPKG_UNPINNED_SYMBOL", fmt.Sprintf("symbol `%s` is not in the authenticated pinned symbol set", name))
	}
	return sym, nil
}

type regionSpan struct {
	start int
	end   int
	name  string
}

func verifyZeroGaps(buf []byte, regions []regionSpan) error {
	sort.Slice(regions, func(i, j int) bool {
		if regions[i].start != regions[j].start {
			return regions[i].start < regions[j].start
		}
		return regions[i].end < regions[j].end
	})
	cursor := 0
	prev := "start"
	for _, r := range regions {
		if r.start < cursor {
			return newErr("E_NPKG_OVERLAP", fmt.Sprintf("regions `%s` and `%s` overlap", prev, r.name))
		}
		for i := cursor; i < r.start; i++ {
			if buf[i] != 0 {
				return newErr("E_NPKG_PADDING_TAMPER", fmt.Sprintf("non-zero padding byte 0x%02x at offset %d", buf[i], i))
			}
		}
		cursor = r.end
		prev = r.name
	}
	for i := cursor; i < len(buf); i++ {
		if buf[i] != 0 {
			return newErr("E_NPKG_PADDING_TAMPER", fmt.Sprintf("non-zero trailing padding byte 0x%02x at offset %d", buf[i], i))
		}
	}
	return nil
}

func checkedSlice(buf []byte, off, length uint64, label string) ([]byte, error) {
	if length == 0 {
		if off != 0 {
			return nil, newErr("E_NPKG_SECTION_OOB", fmt.Sprintf("empty section `%s` has non-zero offset %d", label, off))
		}
		return []byte{}, nil
	}
	if off < uint64(NpkgHeaderSize) || off > uint64(len(buf)) || length > uint64(len(buf))-off {
		return nil, newErr("E_NPKG_SECTION_OOB", fmt.Sprintf("section `%s` [%d..+%d) out of bounds", label, off, length))
	}
	return buf[int(off):int(off+length)], nil
}

func decodeNulPaddedStr(raw []byte, field string) (string, error) {
	nul := bytes.IndexByte(raw, 0)
	if nul == -1 {
		return "", newErr("E_NPKG_BAD_SYMBOL", field+" missing NUL terminator")
	}
	if nul == 0 {
		return "", newErr("E_NPKG_BAD_SYMBOL", field+" is empty")
	}
	for _, b := range raw[nul:] {
		if b != 0 {
			return "", newErr("E_NPKG_BAD_SYMBOL", field+" has non-zero bytes after NUL")
		}
	}
	if !utf8.Valid(raw[:nul]) {
		return "", newErr("E_NPKG_BAD_SYMBOL", field+" invalid UTF-8")
	}
	return string(raw[:nul]), nil
}

func decodeNfatDirectory(payload []byte) ([]FatSlice, error) {
	if len(payload) < NfatPayloadHeaderSize || !bytes.Equal(payload[0:8], NfatPayloadMagic[:]) {
		return nil, newErr("E_NPKG_INVALID_FAT", "fat payload missing NFAT\\x01\\x00\\x00\\x00 magic")
	}
	count := int(binary.LittleEndian.Uint32(payload[8:12]))
	rsv := binary.LittleEndian.Uint32(payload[12:16])
	if rsv != 0 || count == 0 || count > NpkgMaxIsaSlices {
		return nil, newErr("E_NPKG_INVALID_FAT", fmt.Sprintf("invalid NFAT header (count=%d, rsv=0x%08x)", count, rsv))
	}
	dirEnd := NfatPayloadHeaderSize + count*NfatSliceRecordSize
	if dirEnd > len(payload) {
		return nil, newErr("E_NPKG_INVALID_FAT", "NFAT payload truncated inside directory")
	}

	seen := make(map[string]struct{}, count)
	regions := make([]regionSpan, 0, count+1)
	regions = append(regions, regionSpan{start: 0, end: dirEnd, name: "fat_dir"})
	slices := make([]FatSlice, 0, count)
	prevEnd := uint64(dirEnd)

	for idx := 0; idx < count; idx++ {
		rec := NfatPayloadHeaderSize + idx*NfatSliceRecordSize
		wireID := binary.LittleEndian.Uint32(payload[rec : rec+4])
		rsv0 := binary.LittleEndian.Uint32(payload[rec+4 : rec+8])
		slOff := binary.LittleEndian.Uint64(payload[rec+8 : rec+16])
		slLen := binary.LittleEndian.Uint64(payload[rec+16 : rec+24])
		rsv1 := binary.LittleEndian.Uint64(payload[rec+24 : rec+32])
		var slB3 [32]byte
		copy(slB3[:], payload[rec+32:rec+64])
		if rsv0 != 0 || rsv1 != 0 {
			return nil, newErr("E_NPKG_INVALID_FAT", fmt.Sprintf("NFAT record[%d] reserved fields non-zero", idx))
		}
		isaName, ok := isaWireIDToName[wireID]
		if !ok {
			return nil, newErr("E_NPKG_UNKNOWN_ISA", fmt.Sprintf("NFAT record[%d] unknown wire_id=%d", idx, wireID))
		}
		if _, dup := seen[isaName]; dup {
			return nil, newErr("E_NPKG_DUPLICATE_ISA", fmt.Sprintf("duplicate NFAT profile `%s`", isaName))
		}
		seen[isaName] = struct{}{}
		if slLen == 0 || slOff < uint64(dirEnd) || slOff > uint64(len(payload)) || slLen > uint64(len(payload))-slOff {
			return nil, newErr("E_NPKG_SECTION_OOB", fmt.Sprintf("NFAT slice `%s` out of bounds", isaName))
		}
		if (slOff & 7) != 0 {
			return nil, newErr("E_NPKG_UNALIGNED_SECTION", fmt.Sprintf("NFAT slice `%s` offset %d is not 8-byte aligned", isaName, slOff))
		}
		if slOff < prevEnd {
			return nil, newErr("E_NPKG_OVERLAP", fmt.Sprintf("NFAT slice `%s` offset %d precedes previous end %d", isaName, slOff, prevEnd))
		}
		prevEnd = slOff + slLen
		slBytes := payload[int(slOff):int(slOff+slLen)]
		if !ctEq32(Blake3_256(slBytes), slB3) {
			return nil, newErr("E_NPKG_SLICE_HASH_MISMATCH", fmt.Sprintf("NFAT slice `%s` BLAKE3 mismatch", isaName))
		}
		regions = append(regions, regionSpan{start: int(slOff), end: int(slOff + slLen), name: isaName})
		slices = append(slices, FatSlice{
			IsaProfile:       isaName,
			WireID:           wireID,
			PayloadOffset:    slOff,
			PayloadSizeBytes: slLen,
			ArtifactBlake3:   slB3,
			PayloadBytes:     slBytes,
		})
	}
	if err := verifyZeroGaps(payload, regions); err != nil {
		return nil, err
	}
	return slices, nil
}

// VerifyStructural strictly validates `.npkg` v1/v2 geometry, zero-gaps, BLAKE3 digests, symtab, and NFAT.
func VerifyStructural(data []byte) (*StructuralPackage, error) {
	if len(data) < NpkgHeaderSize {
		return nil, newErr("E_NPKG_TOO_SHORT", fmt.Sprintf("input %d B < %d B header", len(data), NpkgHeaderSize))
	}
	if uint64(len(data)) > NpkgMaxFileBytes {
		return nil, newErr("E_NPKG_TOO_LARGE", fmt.Sprintf("input %d B > max %d B", len(data), NpkgMaxFileBytes))
	}

	var magic [8]byte
	copy(magic[:], data[0:8])
	version := binary.LittleEndian.Uint32(data[8:12])
	flags := binary.LittleEndian.Uint32(data[12:16])

	isFat := (flags & NpkgFlagFatMultiIsa) != 0
	var formatName string
	switch {
	case magic == NpkgMagicV1 && version == NpkgVersionV1:
		if isFat {
			formatName = "fat_multi_isa_v1"
		} else {
			formatName = "single_isa_v1"
		}
	case magic == NpkgMagicV2 && version == NpkgVersionV2:
		if !isFat {
			return nil, newErr("E_NPKG_FLAG_MISMATCH", ".npkg v2 requires NPKG_FLAG_FAT_MULTI_ISA")
		}
		formatName = "fat_multi_isa_v2"
	case magic == NpkgMagicV1 || magic == NpkgMagicV2:
		return nil, newErr("E_NPKG_BAD_VERSION", fmt.Sprintf("mismatched magic/version (%d)", version))
	default:
		return nil, newErr("E_NPKG_BAD_MAGIC", "invalid .npkg magic bytes")
	}

	if (flags & ^NpkgKnownFlagsMask) != 0 {
		return nil, newErr("E_NPKG_UNKNOWN_FLAGS", fmt.Sprintf("unknown flags 0x%08x", flags))
	}
	reservedZero := binary.LittleEndian.Uint64(data[248:256])
	padBad := false
	for _, b := range data[448:480] {
		if b != 0 {
			padBad = true
		}
	}
	if reservedZero != 0 || padBad {
		return nil, newErr("E_NPKG_NONZERO_RESERVED", "header reserved/padding bytes must be zero")
	}

	hasExec := (flags & NpkgFlagElfExec) != 0
	hasDyn := (flags & NpkgFlagElfDyn) != 0
	if hasExec == hasDyn {
		return nil, newErr("E_NPKG_FLAG_MISMATCH", "exactly one of ELF_EXEC or ELF_DYN must be set")
	}
	elfKind := "ET_DYN"
	if hasExec {
		elfKind = "ET_EXEC"
	}

	totalFileLen := binary.LittleEndian.Uint64(data[240:248])
	if totalFileLen != uint64(len(data)) {
		return nil, newErr("E_NPKG_LENGTH_MISMATCH", fmt.Sprintf("header total_file_len %d != actual %d", totalFileLen, len(data)))
	}
	var headerB3 [32]byte
	copy(headerB3[:], data[480:512])
	if !ctEq32(Blake3_256(data[:NpkgHeaderHashCovered]), headerB3) {
		return nil, newErr("E_NPKG_HEADER_HASH_MISMATCH", "header BLAKE3-256 mismatch")
	}

	symtabOff := binary.LittleEndian.Uint64(data[144:152])
	symtabCount := binary.LittleEndian.Uint32(data[152:156])
	symtabEntrySize := binary.LittleEndian.Uint32(data[156:160])
	metadataOff := binary.LittleEndian.Uint64(data[160:168])
	metadataLen := binary.LittleEndian.Uint64(data[168:176])
	payloadOff := binary.LittleEndian.Uint64(data[176:184])
	payloadLen := binary.LittleEndian.Uint64(data[184:192])
	execTextOff := binary.LittleEndian.Uint64(data[192:200])
	execTextLen := binary.LittleEndian.Uint64(data[200:208])
	witnessOff := binary.LittleEndian.Uint64(data[208:216])
	witnessLen := binary.LittleEndian.Uint64(data[216:224])
	approvalOff := binary.LittleEndian.Uint64(data[224:232])
	approvalLen := binary.LittleEndian.Uint64(data[232:240])

	if int(symtabEntrySize) != NpkgSymtabEntrySize || symtabCount > NpkgMaxSymbols {
		return nil, newErr("E_NPKG_BAD_SYMTAB", "invalid symtab entry size or symbol count")
	}
	if metadataLen == 0 || metadataLen > NpkgMaxMetadataBytes {
		return nil, newErr("E_NPKG_SECTION_OOB", "invalid metadata length")
	}
	if payloadLen == 0 || payloadOff%NpkgPageSize != 0 {
		return nil, newErr("E_NPKG_UNALIGNED", "payload empty or not 4096-byte aligned")
	}
	if ((flags&NpkgFlagHasExecText) != 0) != (execTextLen > 0) ||
		((flags&NpkgFlagHasWitness) != 0) != (witnessLen > 0) ||
		((flags&NpkgFlagHasApproval) != 0) != (approvalLen > 0) {
		return nil, newErr("E_NPKG_FLAG_MISMATCH", "header section flags disagree with lengths")
	}
	if execTextLen == 0 || execTextOff%NpkgPageSize != 0 {
		return nil, newErr("E_NPKG_UNALIGNED", "exec_text empty or not 4096-byte aligned")
	}
	if symtabCount > 0 && symtabOff != uint64(NpkgHeaderSize) {
		return nil, newErr("E_NPKG_UNALIGNED", fmt.Sprintf("non-empty symtab must start at %d, got %d", NpkgHeaderSize, symtabOff))
	}
	if metadataOff%8 != 0 {
		return nil, newErr("E_NPKG_UNALIGNED", fmt.Sprintf("metadata_off %d not 8-byte aligned", metadataOff))
	}
	if witnessLen > 0 && witnessOff%8 != 0 {
		return nil, newErr("E_NPKG_UNALIGNED", fmt.Sprintf("witness_off %d not 8-byte aligned", witnessOff))
	}
	if approvalLen > 0 && approvalOff%8 != 0 {
		return nil, newErr("E_NPKG_UNALIGNED", fmt.Sprintf("approval_off %d not 8-byte aligned", approvalOff))
	}

	symtabLen := uint64(symtabCount) * uint64(symtabEntrySize)
	symtabSlice, err := checkedSlice(data, symtabOff, symtabLen, "symtab")
	if err != nil {
		return nil, err
	}
	metadataSlice, err := checkedSlice(data, metadataOff, metadataLen, "metadata")
	if err != nil {
		return nil, err
	}
	execTextSlice, err := checkedSlice(data, execTextOff, execTextLen, "exec_text")
	if err != nil {
		return nil, err
	}
	payloadSlice, err := checkedSlice(data, payloadOff, payloadLen, "payload")
	if err != nil {
		return nil, err
	}
	witnessSlice, err := checkedSlice(data, witnessOff, witnessLen, "witness")
	if err != nil {
		return nil, err
	}
	approvalSlice, err := checkedSlice(data, approvalOff, approvalLen, "approval")
	if err != nil {
		return nil, err
	}

	regions := []regionSpan{{start: 0, end: NpkgHeaderSize, name: "header"}}
	addRegion := func(off, l uint64, name string) {
		if l > 0 {
			regions = append(regions, regionSpan{start: int(off), end: int(off + l), name: name})
		}
	}
	addRegion(symtabOff, symtabLen, "symtab")
	addRegion(metadataOff, metadataLen, "metadata")
	addRegion(execTextOff, execTextLen, "exec_text")
	addRegion(payloadOff, payloadLen, "payload")
	addRegion(witnessOff, witnessLen, "witness")
	addRegion(approvalOff, approvalLen, "approval")
	if err := verifyZeroGaps(data, regions); err != nil {
		return nil, err
	}

	var specID, contractID, abiID, artifactB3, symtabB3, metadataB3, payloadB3, execB3, witnessB3, approvalB3 [32]byte
	copy(specID[:], data[16:48])
	copy(contractID[:], data[48:80])
	copy(abiID[:], data[80:112])
	copy(artifactB3[:], data[112:144])
	copy(symtabB3[:], data[256:288])
	copy(metadataB3[:], data[288:320])
	copy(payloadB3[:], data[320:352])
	copy(execB3[:], data[352:384])
	copy(witnessB3[:], data[384:416])
	copy(approvalB3[:], data[416:448])

	checks := []struct {
		label string
		slice []byte
		want  [32]byte
	}{
		{"symtab", symtabSlice, symtabB3},
		{"metadata", metadataSlice, metadataB3},
		{"payload", payloadSlice, payloadB3},
		{"exec_text", execTextSlice, execB3},
		{"witness", witnessSlice, witnessB3},
		{"approval", approvalSlice, approvalB3},
	}
	for _, c := range checks {
		if !ctEq32(Blake3_256(c.slice), c.want) {
			return nil, newErr("E_NPKG_SECTION_HASH_MISMATCH", c.label+" BLAKE3-256 mismatch")
		}
	}
	if !ctEq32(artifactB3, payloadB3) {
		return nil, newErr("E_NPKG_ARTIFACT_HASH_MISMATCH", "header artifact_blake3 != payload_blake3")
	}
	metaTextVaddr, err := validateNpkgMetadataJSON(metadataSlice, specID, contractID, abiID)
	if err != nil {
		return nil, err
	}

	symbols := make([]Symbol, 0, symtabCount)
	seenSingle := make(map[string]struct{}, symtabCount)
	seenFat := make(map[string]struct{}, symtabCount)
	for idx := uint32(0); idx < symtabCount; idx++ {
		base := int(idx) * NpkgSymtabEntrySize
		entry := symtabSlice[base : base+NpkgSymtabEntrySize]
		name, err := decodeNulPaddedStr(entry[0:NpkgSymNameMax], "sym.name")
		if err != nil {
			return nil, err
		}
		execOff := binary.LittleEndian.Uint32(entry[64:68])
		sizeBytes := binary.LittleEndian.Uint32(entry[68:72])
		stackBound := binary.LittleEndian.Uint32(entry[72:76])
		rsv := binary.LittleEndian.Uint32(entry[76:80])
		if rsv != 0 {
			return nil, newErr("E_NPKG_BAD_SYMBOL", fmt.Sprintf("symtab[%d] reserved field non-zero", idx))
		}
		if sizeBytes == 0 || uint64(execOff)+uint64(sizeBytes) > execTextLen {
			return nil, newErr("E_NPKG_SYMBOL_FORGED", fmt.Sprintf("symbol `%s` span exceeds exec_text", name))
		}
		isa, err := decodeNulPaddedStr(entry[80:128], "sym.isa")
		if err != nil {
			return nil, err
		}
		if isFat {
			if _, ok := isaNameToWireID[isa]; !ok {
				return nil, newErr("E_NPKG_UNKNOWN_ISA", fmt.Sprintf("fat symtab[%d] unknown ISA `%s`", idx, isa))
			}
			key := name + "@" + isa
			if _, dup := seenFat[key]; dup {
				return nil, newErr("E_NPKG_DUPLICATE_SYMBOL", fmt.Sprintf("duplicate fat symbol `%s`", key))
			}
			seenFat[key] = struct{}{}
		} else {
			if _, dup := seenSingle[name]; dup {
				return nil, newErr("E_NPKG_DUPLICATE_SYMBOL", fmt.Sprintf("duplicate symbol `%s`", name))
			}
			seenSingle[name] = struct{}{}
		}
		symbols = append(symbols, Symbol{
			Name:            name,
			ExecOffset:      execOff,
			SizeBytes:       sizeBytes,
			StackBoundBytes: stackBound,
			Isa:             isa,
		})
	}

	var fatSlices []FatSlice
	if isFat {
		fatSlices, err = decodeNfatDirectory(payloadSlice)
		if err != nil {
			return nil, err
		}
	}

	return &StructuralPackage{
		FormatName:     formatName,
		Version:        version,
		Flags:          flags,
		ElfKind:        elfKind,
		IsFatMultiIsa:  isFat,
		SpecID:         specID,
		ContractID:     contractID,
		AbiID:          abiID,
		ArtifactBlake3: artifactB3,
		HeaderBlake3:   headerB3,
		ExecTextBlake3: execB3,
		WitnessBlake3:  witnessB3,
		ExecText:       execTextSlice,
		Payload:        payloadSlice,
		MetadataBytes:     metadataSlice,
		MetadataTextVaddr: metaTextVaddr,
		WitnessBytes:      witnessSlice,
		Symbols:           symbols,
		FatSlices:         fatSlices,
	}, nil
}

// ---------------------------------------------------------------------------
// ELF64 ET_DYN Loader-View Auditor & NFAT / Single-ISA exec_text Binding
// ---------------------------------------------------------------------------

const (
	elfClass64              = 2
	elfData2Lsb             = 1
	elfEvCurrent            = 1
	elfEtDyn                = 3
	elfEmX8664              = 62
	elf64EhdrSize           = 64
	elf64Phentsize          = 56
	elf64SymSize            = 24
	elfPtLoad               = 1
	elfPtDynamic            = 2
	elfPtInterp             = 3
	elfPtTls                = 7
	elfPtGnuStack           = 0x6474e551
	elfPfX                  = 1
	elfPfW                  = 2
	elfPfR                  = 4
	elfDtNull               = int64(0)
	elfDtHash               = int64(4)
	elfDtStrtab             = int64(5)
	elfDtSymtab             = int64(6)
	elfDtStrsz              = int64(10)
	elfDtSyment             = int64(11)
	elfDtSoname             = int64(14)
	elfDtFlags              = int64(30)
	elfDfTextrel            = uint64(0x4)
	elfStbGlobal            = 1
	elfSttFunc              = 2
	elfSttGnuIfunc          = 10
	elfShnLoreserve         = 0xff00
	maxNpkgTextBytes        = 262144
	maxNpkgExecPaddingBytes = 63
	maxNpkgDynsymEntries    = 65536
)

var elfMagic = [4]byte{0x7f, 'E', 'L', 'F'}

type ptLoadRec struct {
	pFlags  uint32
	pOffset uint64
	pVaddr  uint64
	pFilesz uint64
	pMemsz  uint64
}

type exportedElfSym struct {
	sliceB3 [32]byte
	size    uint64
	vaddr   uint64
}

func elfSysvHash(name []byte) uint32 {
	var h uint32
	for _, b := range name {
		h = (h << 4) + uint32(b)
		g := h & 0xf0000000
		if g != 0 {
			h ^= g >> 24
		}
		h &= ^g
	}
	return h
}

func elfReadCstr(dynstr []byte, off uint32) (string, error) {
	if int(off) >= len(dynstr) {
		return "", newErr("E_NPKG_ELF_INVALID", fmt.Sprintf("st_name 0x%x OOB in DT_STRTAB", off))
	}
	tail := dynstr[int(off):]
	nul := bytes.IndexByte(tail, 0)
	if nul == -1 {
		return "", newErr("E_NPKG_ELF_INVALID", "unterminated string in DT_STRTAB")
	}
	if !utf8.Valid(tail[:nul]) {
		return "", newErr("E_NPKG_ELF_INVALID", "non-UTF8 symbol in DT_STRTAB")
	}
	return string(tail[:nul]), nil
}

func elfMapVaddr(soBytes []byte, ptLoads []ptLoadRec, vaddr, size uint64, label string) ([]byte, error) {
	vaddrEnd := vaddr + size
	if vaddrEnd < vaddr {
		return nil, newErr("E_NPKG_ELF_INVALID", label+" vaddr+size overflow")
	}
	for _, seg := range ptLoads {
		segEnd := seg.pVaddr + seg.pFilesz
		if segEnd < seg.pVaddr {
			continue
		}
		if vaddr >= seg.pVaddr && vaddrEnd <= segEnd {
			if (seg.pFlags&elfPfR) == 0 || (seg.pFlags&elfPfX) != 0 {
				return nil, newErr("E_NPKG_ELF_INVALID", fmt.Sprintf("covering PT_LOAD for %s has invalid flags 0x%x", label, seg.pFlags))
			}
			mappedOff := seg.pOffset + (vaddr - seg.pVaddr)
			if mappedOff > uint64(len(soBytes)) || size > uint64(len(soBytes))-mappedOff {
				return nil, newErr("E_NPKG_ELF_INVALID", label+" mapped slice OOB")
			}
			return soBytes[int(mappedOff):int(mappedOff+size)], nil
		}
	}
	return nil, newErr("E_NPKG_ELF_INVALID", fmt.Sprintf("%s range [0x%x, 0x%x) not file-backed by PT_LOAD", label, vaddr, vaddrEnd))
}

func elfLookupSysvHash(hashTbl []byte, nbucket, nchain uint32, dynsym, dynstr []byte, target string) (uint32, bool, error) {
	bucketIdx := elfSysvHash([]byte(target)) % nbucket
	chainsBase := 8 + int(nbucket)*4
	cur := binary.LittleEndian.Uint32(hashTbl[8+int(bucketIdx)*4 : 12+int(bucketIdx)*4])
	var steps uint32
	for cur != 0 {
		if steps >= nchain || cur >= nchain {
			return 0, false, newErr("E_NPKG_ELF_INVALID", fmt.Sprintf("DT_HASH chain cycle or OOB index %d", cur))
		}
		symOff := int(cur) * 24
		stName := binary.LittleEndian.Uint32(dynsym[symOff : symOff+4])
		s, err := elfReadCstr(dynstr, stName)
		if err != nil {
			return 0, false, err
		}
		if s == target {
			return cur, true, nil
		}
		chOff := chainsBase + int(cur)*4
		cur = binary.LittleEndian.Uint32(hashTbl[chOff : chOff+4])
		steps++
	}
	return 0, false, nil
}

func auditElf64EtDyn(soBytes []byte) ([]byte, uint64, map[string]exportedElfSym, error) {
	if len(soBytes) < elf64EhdrSize || !bytes.Equal(soBytes[0:4], elfMagic[:]) {
		return nil, 0, nil, newErr("E_NPKG_ELF_HEADER", "ELF64 header missing magic or truncated")
	}
	if soBytes[4] != elfClass64 || soBytes[5] != elfData2Lsb || soBytes[6] != elfEvCurrent {
		return nil, 0, nil, newErr("E_NPKG_ELF_HEADER", "ELF64 header invalid class/endian/version")
	}
	eType := binary.LittleEndian.Uint16(soBytes[16:18])
	eMachine := binary.LittleEndian.Uint16(soBytes[18:20])
	eVersion := binary.LittleEndian.Uint32(soBytes[20:24])
	if eType != elfEtDyn {
		return nil, 0, nil, newErr("E_NPKG_ELF_HEADER", fmt.Sprintf("ELF64 e_type (%d) != ET_DYN (%d)", eType, elfEtDyn))
	}
	if eMachine != elfEmX8664 {
		return nil, 0, nil, newErr("E_NPKG_ELF_HEADER", fmt.Sprintf("unsupported ELF64 e_machine (%d); expected EM_X86_64 (%d)", eMachine, elfEmX8664))
	}
	if eVersion != elfEvCurrent {
		return nil, 0, nil, newErr("E_NPKG_ELF_HEADER", fmt.Sprintf("ELF64 e_version (%d) != 1", eVersion))
	}
	ePhoff := binary.LittleEndian.Uint64(soBytes[32:40])
	eEhsize := binary.LittleEndian.Uint16(soBytes[52:54])
	ePhentsize := binary.LittleEndian.Uint16(soBytes[54:56])
	ePhnum := binary.LittleEndian.Uint16(soBytes[56:58])
	phTableBytes := uint64(ePhnum) * uint64(elf64Phentsize)
	if eEhsize != elf64EhdrSize || ePhentsize != elf64Phentsize || ePhnum == 0 ||
		ePhoff < uint64(elf64EhdrSize) || ePhoff > uint64(len(soBytes)) || phTableBytes > uint64(len(soBytes))-ePhoff {
		return nil, 0, nil, newErr("E_NPKG_ELF_HEADER", "ELF64 program header table geometry invalid")
	}

	var ptLoads []ptLoadRec
	type pageSpan struct{ start, end uint64 }
	var pageRanges []pageSpan
	type dynHdr struct{ pOffset, pVaddr, pFilesz, pMemsz uint64 }
	var ptDynamic *dynHdr
	gnuStackCount := 0

	for idx := 0; idx < int(ePhnum); idx++ {
		base := int(ePhoff) + idx*elf64Phentsize
		pType := binary.LittleEndian.Uint32(soBytes[base : base+4])
		pFlags := binary.LittleEndian.Uint32(soBytes[base+4 : base+8])
		pOffset := binary.LittleEndian.Uint64(soBytes[base+8 : base+16])
		pVaddr := binary.LittleEndian.Uint64(soBytes[base+16 : base+24])
		pFilesz := binary.LittleEndian.Uint64(soBytes[base+32 : base+40])
		pMemsz := binary.LittleEndian.Uint64(soBytes[base+40 : base+48])
		pAlign := binary.LittleEndian.Uint64(soBytes[base+48 : base+56])

		if pType == elfPtInterp {
			return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "forbidden PT_INTERP")
		}
		if pType == elfPtTls {
			return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "forbidden PT_TLS")
		}
		if pType == elfPtGnuStack {
			if (pFlags & elfPfX) != 0 {
				return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "forbidden executable PT_GNU_STACK")
			}
			gnuStackCount++
			continue
		}
		if pType == elfPtLoad {
			if (pFlags & (elfPfW | elfPfX)) == (elfPfW | elfPfX) {
				return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "PT_LOAD violates W^X")
			}
			if pFilesz > pMemsz || pOffset > uint64(len(soBytes)) || pFilesz > uint64(len(soBytes))-pOffset {
				return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "PT_LOAD file/mem bounds invalid")
			}
			if pAlign < NpkgPageSize || (pAlign&(pAlign-1)) != 0 {
				return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "PT_LOAD p_align invalid")
			}
			if pOffset%NpkgPageSize != pVaddr%NpkgPageSize {
				return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "PT_LOAD offset/vaddr not 4KiB congruent")
			}
			if pMemsz > 0 {
				vEnd := pVaddr + pMemsz
				if vEnd < pVaddr {
					return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "PT_LOAD vaddr+memsz overflow")
				}
				pStart := pVaddr &^ (NpkgPageSize - 1)
				pEnd := ((vEnd + NpkgPageSize - 1) / NpkgPageSize) * NpkgPageSize
				pageRanges = append(pageRanges, pageSpan{pStart, pEnd})
			}
			ptLoads = append(ptLoads, ptLoadRec{pFlags, pOffset, pVaddr, pFilesz, pMemsz})
		} else if pType == elfPtDynamic {
			if ptDynamic != nil {
				return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "multiple PT_DYNAMIC headers")
			}
			ptDynamic = &dynHdr{pOffset, pVaddr, pFilesz, pMemsz}
		}
	}

	sort.Slice(pageRanges, func(i, j int) bool {
		if pageRanges[i].start != pageRanges[j].start {
			return pageRanges[i].start < pageRanges[j].start
		}
		return pageRanges[i].end < pageRanges[j].end
	})
	for i := 1; i < len(pageRanges); i++ {
		if pageRanges[i].start < pageRanges[i-1].end {
			return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "overlapping PT_LOAD virtual pages")
		}
	}
	if ptDynamic == nil {
		return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "expected exactly 1 PT_DYNAMIC")
	}
	if gnuStackCount != 1 {
		return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "expected exactly 1 non-exec PT_GNU_STACK")
	}

	var execSegs []ptLoadRec
	for _, s := range ptLoads {
		if (s.pFlags & elfPfX) != 0 {
			execSegs = append(execSegs, s)
		}
	}
	if len(execSegs) != 1 {
		return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", fmt.Sprintf("expected 1 PF_X PT_LOAD, got %d", len(execSegs)))
	}
	ex := execSegs[0]
	if (ex.pFlags&elfPfW) != 0 || ex.pMemsz != ex.pFilesz || ex.pFilesz == 0 {
		return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "invalid PF_X PT_LOAD flags or memsz")
	}
	execSlice := soBytes[int(ex.pOffset):int(ex.pOffset+ex.pFilesz)]
	execEndVaddr := ex.pVaddr + ex.pFilesz

	if ptDynamic.pMemsz != ptDynamic.pFilesz || ptDynamic.pFilesz < 16 || ptDynamic.pFilesz%16 != 0 ||
		ptDynamic.pOffset > uint64(len(soBytes)) || ptDynamic.pFilesz > uint64(len(soBytes))-ptDynamic.pOffset {
		return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "PT_DYNAMIC size/memsz invalid")
	}
	rawDyn := soBytes[int(ptDynamic.pOffset):int(ptDynamic.pOffset+ptDynamic.pFilesz)]
	mappedDyn, err := elfMapVaddr(soBytes, ptLoads, ptDynamic.pVaddr, ptDynamic.pFilesz, "PT_DYNAMIC")
	if err != nil {
		return nil, 0, nil, err
	}
	if !bytes.Equal(mappedDyn, rawDyn) {
		return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "PT_DYNAMIC file slice disagrees with PT_LOAD view")
	}

	dtVals := make(map[int64]uint64)
	sawDtNull := false
	for cur := 0; cur+16 <= len(rawDyn); cur += 16 {
		tag := int64(binary.LittleEndian.Uint64(rawDyn[cur : cur+8]))
		val := binary.LittleEndian.Uint64(rawDyn[cur+8 : cur+16])
		if tag == elfDtNull {
			sawDtNull = true
			break
		}
		switch tag {
		case elfDtHash, elfDtStrtab, elfDtSymtab, elfDtStrsz, elfDtSyment, elfDtSoname:
			if _, dup := dtVals[tag]; dup {
				return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", fmt.Sprintf("duplicate DT tag %d", tag))
			}
			dtVals[tag] = val
		case elfDtFlags:
			if (val & elfDfTextrel) != 0 {
				return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "forbidden DF_TEXTREL in DT_FLAGS")
			}
			if _, dup := dtVals[tag]; dup {
				return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "duplicate DT_FLAGS")
			}
			dtVals[tag] = val
		default:
			return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", fmt.Sprintf("forbidden PT_DYNAMIC tag %d", tag))
		}
	}
	if !sawDtNull {
		return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "PT_DYNAMIC missing DT_NULL")
	}
	if dtVals[elfDtSyment] != elf64SymSize {
		return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "DT_SYMENT != 24")
	}
	dtHash, okH := dtVals[elfDtHash]
	dtStrtab, okS := dtVals[elfDtStrtab]
	dtSymtab, okY := dtVals[elfDtSymtab]
	dtStrsz, okZ := dtVals[elfDtStrsz]
	if !okH || !okS || !okY || !okZ || dtStrsz == 0 {
		return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "PT_DYNAMIC missing required DT_* entry")
	}

	dynstr, err := elfMapVaddr(soBytes, ptLoads, dtStrtab, dtStrsz, "DT_STRTAB")
	if err != nil {
		return nil, 0, nil, err
	}
	if dynstr[0] != 0 {
		return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "DT_STRTAB must begin with NUL")
	}
	hashHdr, err := elfMapVaddr(soBytes, ptLoads, dtHash, 8, "DT_HASH")
	if err != nil {
		return nil, 0, nil, err
	}
	nbucket := binary.LittleEndian.Uint32(hashHdr[0:4])
	nchain := binary.LittleEndian.Uint32(hashHdr[4:8])
	if nbucket == 0 || nchain < 2 || nchain > maxNpkgDynsymEntries {
		return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", fmt.Sprintf("invalid DT_HASH nbucket=%d nchain=%d", nbucket, nchain))
	}
	hashBytes := (uint64(nbucket) + uint64(nchain) + 2) * 4
	hashTbl, err := elfMapVaddr(soBytes, ptLoads, dtHash, hashBytes, "DT_HASH")
	if err != nil {
		return nil, 0, nil, err
	}
	for i := 0; i < int(nbucket)+int(nchain); i++ {
		v := binary.LittleEndian.Uint32(hashTbl[8+i*4 : 12+i*4])
		if v >= nchain {
			return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", fmt.Sprintf("DT_HASH entry %d index %d >= %d", i, v, nchain))
		}
	}
	dynsym, err := elfMapVaddr(soBytes, ptLoads, dtSymtab, uint64(nchain)*elf64SymSize, "DT_SYMTAB")
	if err != nil {
		return nil, 0, nil, err
	}
	for i := 0; i < 24; i++ {
		if dynsym[i] != 0 {
			return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "STN_UNDEF dynsym[0] must be zero")
		}
	}

	type span struct{ s, e int }
	var funcRanges []span
	exported := make(map[string]exportedElfSym)
	for idx := uint32(1); idx < nchain; idx++ {
		base := int(idx) * 24
		stName := binary.LittleEndian.Uint32(dynsym[base : base+4])
		stInfo := dynsym[base+4]
		stShndx := binary.LittleEndian.Uint16(dynsym[base+6 : base+8])
		stValue := binary.LittleEndian.Uint64(dynsym[base+8 : base+16])
		stSize := binary.LittleEndian.Uint64(dynsym[base+16 : base+24])
		stBind := stInfo >> 4
		stType := stInfo & 0xf
		if stType == elfSttGnuIfunc {
			return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "forbidden STT_GNU_IFUNC")
		}
		symStr, err := elfReadCstr(dynstr, stName)
		if err != nil {
			return nil, 0, nil, err
		}
		if stShndx == 0 || stShndx >= elfShnLoreserve {
			return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", fmt.Sprintf("forbidden st_shndx 0x%x", stShndx))
		}
		if stType == elfSttFunc {
			if stBind != elfStbGlobal || symStr == "" {
				return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "STT_FUNC must be named STB_GLOBAL")
			}
			if stSize == 0 || stSize > maxNpkgTextBytes {
				return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "invalid STT_FUNC st_size")
			}
			symEnd := stValue + stSize
			if symEnd < stValue || stValue < ex.pVaddr || symEnd > execEndVaddr {
				return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "STT_FUNC outside PF_X")
			}
			if _, dup := exported[symStr]; dup {
				return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", fmt.Sprintf("duplicate STT_FUNC `%s`", symStr))
			}
			foundIdx, found, err := elfLookupSysvHash(hashTbl, nbucket, nchain, dynsym, dynstr, symStr)
			if err != nil {
				return nil, 0, nil, err
			}
			if !found || foundIdx != idx {
				return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", fmt.Sprintf("DT_HASH mismatch for `%s`", symStr))
			}
			relS := int(stValue - ex.pVaddr)
			relE := int(symEnd - ex.pVaddr)
			funcRanges = append(funcRanges, span{relS, relE})
			exported[symStr] = exportedElfSym{
				sliceB3: Blake3_256(execSlice[relS:relE]),
				size:    stSize,
				vaddr:   stValue,
			}
		} else if stValue >= ex.pVaddr && stValue < execEndVaddr {
			return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "non-STT_FUNC symbol inside PF_X")
		}
	}

	if len(funcRanges) == 0 {
		return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", "no exported STT_FUNC symbols")
	}
	sort.Slice(funcRanges, func(i, j int) bool {
		if funcRanges[i].s != funcRanges[j].s {
			return funcRanges[i].s < funcRanges[j].s
		}
		return funcRanges[i].e < funcRanges[j].e
	})
	var merged []span
	for _, r := range funcRanges {
		if len(merged) > 0 && r.s <= merged[len(merged)-1].e {
			if r.e > merged[len(merged)-1].e {
				merged[len(merged)-1].e = r.e
			}
		} else {
			merged = append(merged, r)
		}
	}
	cursor := 0
	for _, r := range merged {
		gap := r.s - cursor
		if gap > maxNpkgExecPaddingBytes {
			return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", fmt.Sprintf("PF_X unverified gap (%d B)", gap))
		}
		for i := cursor; i < r.s; i++ {
			if execSlice[i] != 0xcc && execSlice[i] != 0x90 {
				return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", fmt.Sprintf("PF_X non-pad gap byte at %d", i))
			}
		}
		cursor = r.e
	}
	trailing := len(execSlice) - cursor
	if trailing > maxNpkgExecPaddingBytes {
		return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", fmt.Sprintf("PF_X trailing unverified bytes (%d B)", trailing))
	}
	for i := cursor; i < len(execSlice); i++ {
		if execSlice[i] != 0xcc && execSlice[i] != 0x90 {
			return nil, 0, nil, newErr("E_NPKG_ELF_INVALID", fmt.Sprintf("PF_X non-pad trailing byte at %d", i))
		}
	}
	return execSlice, ex.pVaddr, exported, nil
}

func verifyFatSliceExecBinding(pkg *StructuralPackage, selectedSlice *FatSlice, selectedSymbols []Symbol, targetIsa string) error {
	if len(selectedSymbols) == 0 {
		return newErr("E_NPKG_ISA_SLICE_NOT_FOUND", fmt.Sprintf("fat multi-ISA .npkg has 0 symbols for targetIsa `%s`", targetIsa))
	}
	slicePayload := selectedSlice.PayloadBytes
	if len(slicePayload) >= 4 && bytes.Equal(slicePayload[0:4], elfMagic[:]) {
		_, _, exported, err := auditElf64EtDyn(slicePayload)
		if err != nil {
			return err
		}
		seen := make(map[string]struct{}, len(selectedSymbols))
		for _, sym := range selectedSymbols {
			elfSym, ok := exported[sym.Name]
			if !ok {
				return newErr("E_NPKG_SYMTAB_MISMATCH", fmt.Sprintf("fat symtab `%s` missing from slice ELF .dynsym", sym.Name))
			}
			codeSlice := pkg.ExecText[sym.ExecOffset : sym.ExecOffset+sym.SizeBytes]
			if uint64(sym.SizeBytes) != elfSym.size || !ctEq32(Blake3_256(codeSlice), elfSym.sliceB3) {
				return newErr("E_NPKG_EXEC_TEXT_MISMATCH", fmt.Sprintf("fat exec_text `%s` disagrees with slice ELF PF_X", sym.Name))
			}
			seen[sym.Name] = struct{}{}
		}
		if len(seen) != len(exported) {
			return newErr("E_NPKG_SYMTAB_MISMATCH", "fat slice ELF .dynsym count disagrees with targetIsa symtab")
		}
		return nil
	}

	type span struct{ s, e int }
	spans := make([]span, 0, len(selectedSymbols))
	for _, s := range selectedSymbols {
		spans = append(spans, span{int(s.ExecOffset), int(s.ExecOffset + s.SizeBytes)})
	}
	sort.Slice(spans, func(i, j int) bool {
		if spans[i].s != spans[j].s {
			return spans[i].s < spans[j].s
		}
		return spans[i].e < spans[j].e
	})
	baseOff := spans[0].s
	maxEnd := 0
	for _, sp := range spans {
		if sp.e > maxEnd {
			maxEnd = sp.e
		}
	}
	if !bytes.Equal(pkg.ExecText[baseOff:maxEnd], slicePayload) {
		return newErr("E_NPKG_EXEC_TEXT_MISMATCH", "fat raw ISA exec_text disagrees with NFAT slice payload")
	}
	cursor := baseOff
	for _, sp := range spans {
		if sp.s > cursor {
			return newErr("E_NPKG_EXEC_TEXT_MISMATCH", "uncovered gap inside fat raw ISA slice")
		}
		if sp.e > cursor {
			cursor = sp.e
		}
	}
	if cursor != maxEnd {
		return newErr("E_NPKG_EXEC_TEXT_MISMATCH", "uncovered tail inside fat raw ISA slice")
	}
	return nil
}

func verifySingleIsaElfBinding(pkg *StructuralPackage) error {
	if (pkg.Flags & NpkgFlagElfDyn) == 0 {
		return newErr("E_NPKG_UNSUPPORTED_ELF_KIND", "single-ISA .npkg verification requires FLAG_ELF_DYN shared library payload")
	}
	pfXBytes, pfXVaddr, exported, err := auditElf64EtDyn(pkg.Payload)
	if err != nil {
		return err
	}
	if !bytes.Equal(pkg.ExecText, pfXBytes) {
		return newErr("E_NPKG_EXEC_TEXT_MISMATCH", ".npkg exec_text disagrees with ELF64 loader-view PF_X")
	}
	if pkg.MetadataTextVaddr != nil && *pkg.MetadataTextVaddr != pfXVaddr {
		return newErr("E_NPKG_METADATA_ID_MISMATCH", fmt.Sprintf("metadata text_vaddr (0x%x) != ELF64 PF_X p_vaddr (0x%x)", *pkg.MetadataTextVaddr, pfXVaddr))
	}
	if len(pkg.Symbols) == 0 || len(pkg.Symbols) != len(exported) {
		return newErr("E_NPKG_SYMTAB_MISMATCH", fmt.Sprintf(".npkg symtab count (%d) != ELF64 .dynsym count (%d)", len(pkg.Symbols), len(exported)))
	}
	for _, sym := range pkg.Symbols {
		elfSym, ok := exported[sym.Name]
		if !ok {
			return newErr("E_NPKG_SYMTAB_MISMATCH", fmt.Sprintf(".npkg symtab `%s` not exported in ELF64 .dynsym", sym.Name))
		}
		if uint64(sym.ExecOffset) != elfSym.vaddr-pfXVaddr || uint64(sym.SizeBytes) != elfSym.size {
			return newErr("E_NPKG_SYMTAB_MISMATCH", fmt.Sprintf(".npkg symtab `%s` offset/size disagrees with ELF64 .dynsym", sym.Name))
		}
		codeSlice := pkg.ExecText[sym.ExecOffset : sym.ExecOffset+sym.SizeBytes]
		if !ctEq32(Blake3_256(codeSlice), elfSym.sliceB3) {
			return newErr("E_NPKG_EXEC_TEXT_MISMATCH", fmt.Sprintf(".npkg exec_text slice for `%s` disagrees with ELF64 PF_X", sym.Name))
		}
	}
	return nil
}

// ---------------------------------------------------------------------------
// Strict JSON, Metadata, and `noble-symbol-receipt-bundle/v1` Digest Helpers
// ---------------------------------------------------------------------------

type rawPinnedSymbol struct {
	SpecID         *string `json:"spec_id"`
	ArtifactBlake3 string  `json:"artifact_blake3"`
	ExecOffset     *uint32 `json:"exec_offset"`
}

type rawPinnedManifest struct {
	Schema               string                     `json:"schema"`
	Witness              *string                    `json:"witness"`
	SymbolReceiptsBlake3 *string                    `json:"symbol_receipts_blake3"`
	AbiID                *string                    `json:"abi_id"`
	ContractID           *string                    `json:"contract_id"`
	Symbols              map[string]rawPinnedSymbol `json:"symbols"`
}

// SymbolReceiptDigestEntry holds the fields hashed into `bundle_blake3`.
type SymbolReceiptDigestEntry struct {
	SymbolName                string
	SpecID                    string
	AbiID                     string
	ArtifactBlake3            string
	StmtBlake3                string
	ClaimID                   string
	IndependentKernelVerified bool
	ReleaseReceiptBlake3      string
	LmsReceiptSignatureHex    string
}

type rawSymbolReceiptEntry struct {
	SymbolName                *string         `json:"symbol_name"`
	SpecID                    *string         `json:"spec_id"`
	AbiID                     *string         `json:"abi_id"`
	ArtifactBlake3            *string         `json:"artifact_blake3"`
	StmtBlake3                *string         `json:"stmt_blake3"`
	ClaimID                   *string         `json:"claim_id"`
	IndependentKernelVerified *bool           `json:"independent_kernel_verified"`
	ReleaseReceiptBlake3      *string         `json:"release_receipt_blake3"`
	ReleaseReceipt            json.RawMessage `json:"release_receipt"`
	LmsReceiptSignatureHex    *string         `json:"lms_receipt_signature_hex"`
	OptionBExportPath         *string         `json:"option_b_export_path"`
	OptionBExport             json.RawMessage `json:"option_b_export"`
}

type rawSymbolReceiptBundle struct {
	Schema          *string                 `json:"schema"`
	SpecID          *string                 `json:"spec_id"`
	ContractID      *string                 `json:"contract_id"`
	AbiID           *string                 `json:"abi_id"`
	SoBlake3        *string                 `json:"so_blake3"`
	BundleBlake3    *string                 `json:"bundle_blake3"`
	SignatureKind   *string                 `json:"signature_kind"`
	LmsSignatureHex *string                 `json:"lms_signature_hex"`
	Symbols         []rawSymbolReceiptEntry `json:"symbols"`
}

func decodeLowerHex32WithCode(raw, label, errCode string) ([32]byte, error) {
	var out [32]byte
	if len(raw) != 64 {
		return out, newErr(errCode, label+" must be 64 lowercase hex chars")
	}
	for i := 0; i < 64; i++ {
		c := raw[i]
		if !((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')) {
			return out, newErr(errCode, label+" contains non-lowercase-hex char")
		}
	}
	decoded, err := hex.DecodeString(raw)
	if err != nil || len(decoded) != 32 {
		return out, newErr(errCode, label+" invalid hex")
	}
	copy(out[:], decoded)
	return out, nil
}

func decodeLowerHex32(raw, label string) ([32]byte, error) {
	return decodeLowerHex32WithCode(raw, label, "E_NPKG_PINNED_SPEC_INVALID")
}

func rejectDuplicateJSONKeysWithCodes(raw []byte, dupCode, invalidCode string) error {
	dec := json.NewDecoder(bytes.NewReader(raw))
	var scan func(depth int) error
	scan = func(depth int) error {
		if depth > 64 {
			return newErr(invalidCode, "JSON nesting depth exceeded")
		}
		tok, err := dec.Token()
		if err != nil {
			return newErr(invalidCode, fmt.Sprintf("JSON syntax error: %v", err))
		}
		delim, ok := tok.(json.Delim)
		if !ok {
			return nil
		}
		switch delim {
		case '{':
			seen := make(map[string]struct{})
			for dec.More() {
				kTok, err := dec.Token()
				if err != nil {
					return newErr(invalidCode, fmt.Sprintf("JSON key error: %v", err))
				}
				key, ok := kTok.(string)
				if !ok {
					return newErr(invalidCode, "expected string object key")
				}
				if _, dup := seen[key]; dup {
					return newErr(dupCode, fmt.Sprintf("duplicate JSON key `%s`", key))
				}
				seen[key] = struct{}{}
				if err := scan(depth + 1); err != nil {
					return err
				}
			}
			_, err := dec.Token()
			if err != nil {
				return newErr(invalidCode, fmt.Sprintf("JSON object close error: %v", err))
			}
			return nil
		case '[':
			for dec.More() {
				if err := scan(depth + 1); err != nil {
					return err
				}
			}
			_, err := dec.Token()
			if err != nil {
				return newErr(invalidCode, fmt.Sprintf("JSON array close error: %v", err))
			}
			return nil
		}
		return nil
	}
	if err := scan(0); err != nil {
		return err
	}
	if _, err := dec.Token(); err != io.EOF {
		return newErr(invalidCode, "trailing JSON content")
	}
	return nil
}

func validateNpkgMetadataJSON(metadataSlice []byte, specID, contractID, abiID [32]byte) (*uint64, error) {
	if !utf8.Valid(metadataSlice) {
		return nil, newErr("E_NPKG_INVALID_METADATA", "metadata section is not valid UTF-8")
	}
	if err := rejectDuplicateJSONKeysWithCodes(metadataSlice, "E_NPKG_METADATA_DUPLICATE_KEY", "E_NPKG_INVALID_METADATA"); err != nil {
		return nil, err
	}
	trimmed := bytes.TrimSpace(metadataSlice)
	if len(trimmed) == 0 || trimmed[0] != '{' {
		return nil, newErr("E_NPKG_INVALID_METADATA", "metadata JSON root must be an object")
	}
	var fields map[string]json.RawMessage
	if err := json.Unmarshal(metadataSlice, &fields); err != nil {
		return nil, newErr("E_NPKG_INVALID_METADATA", fmt.Sprintf("metadata JSON decode error: %v", err))
	}
	idChecks := []struct {
		name string
		want [32]byte
	}{
		{"spec_id", specID},
		{"contract_id", contractID},
		{"abi_id", abiID},
	}
	for _, chk := range idChecks {
		rawVal, ok := fields[chk.name]
		if !ok {
			return nil, newErr("E_NPKG_INVALID_METADATA", fmt.Sprintf("metadata missing required `%s` field", chk.name))
		}
		var s string
		if err := json.Unmarshal(rawVal, &s); err != nil {
			return nil, newErr("E_NPKG_METADATA_ID_MISMATCH", fmt.Sprintf("metadata `%s` must be a string", chk.name))
		}
		parsed, err := decodeLowerHex32WithCode(s, "metadata."+chk.name, "E_NPKG_METADATA_ID_MISMATCH")
		if err != nil {
			return nil, err
		}
		if !ctEq32(parsed, chk.want) {
			return nil, newErr("E_NPKG_METADATA_ID_MISMATCH", fmt.Sprintf("metadata `%s` disagrees with .npkg header", chk.name))
		}
	}
	var textVaddr *uint64
	if rawTV, ok := fields["text_vaddr"]; ok && string(bytes.TrimSpace(rawTV)) != "null" {
		var tv uint64
		if err := json.Unmarshal(rawTV, &tv); err != nil {
			return nil, newErr("E_NPKG_INVALID_METADATA", "metadata `text_vaddr` must be an unsigned integer")
		}
		textVaddr = &tv
	}
	return textVaddr, nil
}

// ComputeSymbolReceiptBundleBlake3 computes the canonical `noble-symbol-receipt-bundle-digest/v1` digest.
func ComputeSymbolReceiptBundleBlake3(
	schema, specID, contractID, abiID, soBlake3 string,
	entries []SymbolReceiptDigestEntry,
) [32]byte {
	sorted := append([]SymbolReceiptDigestEntry(nil), entries...)
	sort.Slice(sorted, func(i, j int) bool {
		return sorted[i].SymbolName < sorted[j].SymbolName
	})
	var buf bytes.Buffer
	var lenBuf [8]byte
	writeField := func(s string) {
		binary.LittleEndian.PutUint64(lenBuf[:], uint64(len(s)))
		buf.Write(lenBuf[:])
		buf.WriteString(s)
		buf.WriteByte(0)
	}
	buf.WriteString(SymbolReceiptBundleDigestDom)
	buf.WriteByte(0)
	for _, f := range []string{schema, specID, contractID, abiID, soBlake3} {
		writeField(f)
	}
	binary.LittleEndian.PutUint64(lenBuf[:], uint64(len(sorted)))
	buf.Write(lenBuf[:])
	for _, item := range sorted {
		for _, f := range []string{
			item.SymbolName,
			item.SpecID,
			item.AbiID,
			item.ArtifactBlake3,
			item.StmtBlake3,
			item.ClaimID,
			item.ReleaseReceiptBlake3,
			item.LmsReceiptSignatureHex,
		} {
			writeField(f)
		}
		if item.IndependentKernelVerified {
			buf.WriteByte(1)
		} else {
			buf.WriteByte(0)
		}
	}
	return Blake3_256(buf.Bytes())
}

// ComputeSymbolReceiptBundleBlake3Hex returns the lowercase 64-char hex bundle digest.
func ComputeSymbolReceiptBundleBlake3Hex(
	schema, specID, contractID, abiID, soBlake3 string,
	entries []SymbolReceiptDigestEntry,
) string {
	sum := ComputeSymbolReceiptBundleBlake3(schema, specID, contractID, abiID, soBlake3, entries)
	return hex.EncodeToString(sum[:])
}

func verifySymbolReceiptBundleWitness(
	pkg *StructuralPackage,
	expectedSoB3 [32]byte,
	expectedBundleB3 *[32]byte,
	selectedByName map[string]Symbol,
	pinnedSpecIDs map[string][32]byte,
) error {
	if !utf8.Valid(pkg.WitnessBytes) {
		return newErr("E_NPKG_WITNESS_INVALID", "witness section is not valid UTF-8")
	}
	if err := rejectDuplicateJSONKeysWithCodes(pkg.WitnessBytes, "E_NPKG_WITNESS_DUPLICATE_KEY", "E_NPKG_WITNESS_INVALID"); err != nil {
		return err
	}
	trimmed := bytes.TrimSpace(pkg.WitnessBytes)
	if len(trimmed) == 0 || trimmed[0] != '{' {
		return newErr("E_NPKG_WITNESS_INVALID", "witness JSON root must be an object")
	}
	dec := json.NewDecoder(bytes.NewReader(pkg.WitnessBytes))
	dec.DisallowUnknownFields()
	var bundle rawSymbolReceiptBundle
	if err := dec.Decode(&bundle); err != nil {
		return newErr("E_NPKG_WITNESS_INVALID", fmt.Sprintf("witness bundle decode error: %v", err))
	}
	if bundle.Schema == nil || *bundle.Schema != SymbolReceiptBundleSchema {
		return newErr("E_NPKG_WITNESS_INVALID", "unexpected witness bundle schema")
	}
	if bundle.SpecID == nil || bundle.ContractID == nil || bundle.AbiID == nil ||
		bundle.SoBlake3 == nil || bundle.BundleBlake3 == nil ||
		bundle.SignatureKind == nil || bundle.LmsSignatureHex == nil {
		return newErr("E_NPKG_WITNESS_INVALID", "witness bundle missing required header field")
	}
	bSpec, err := decodeLowerHex32WithCode(*bundle.SpecID, "witness.spec_id", "E_NPKG_WITNESS_INVALID")
	if err != nil {
		return err
	}
	bContract, err := decodeLowerHex32WithCode(*bundle.ContractID, "witness.contract_id", "E_NPKG_WITNESS_INVALID")
	if err != nil {
		return err
	}
	bAbi, err := decodeLowerHex32WithCode(*bundle.AbiID, "witness.abi_id", "E_NPKG_WITNESS_INVALID")
	if err != nil {
		return err
	}
	bSo, err := decodeLowerHex32WithCode(*bundle.SoBlake3, "witness.so_blake3", "E_NPKG_WITNESS_INVALID")
	if err != nil {
		return err
	}
	declaredBundleB3, err := decodeLowerHex32WithCode(*bundle.BundleBlake3, "witness.bundle_blake3", "E_NPKG_WITNESS_INVALID")
	if err != nil {
		return err
	}
	if !ctEq32(bSpec, pkg.SpecID) || !ctEq32(bContract, pkg.ContractID) || !ctEq32(bAbi, pkg.AbiID) || !ctEq32(bSo, expectedSoB3) {
		return newErr("E_NPKG_WITNESS_INVALID", "witness bundle identity disagrees with container")
	}
	if len(bundle.Symbols) == 0 || uint32(len(bundle.Symbols)) > NpkgMaxSymbols {
		return newErr("E_NPKG_WITNESS_INVALID", "witness bundle symbols must be non-empty within cap")
	}

	type parsedEntry struct {
		specID     [32]byte
		artifactB3 [32]byte
	}
	entriesByName := make(map[string]parsedEntry, len(bundle.Symbols))
	digestEntries := make([]SymbolReceiptDigestEntry, 0, len(bundle.Symbols))
	for idx, item := range bundle.Symbols {
		if item.SymbolName == nil || item.SpecID == nil || item.AbiID == nil ||
			item.ArtifactBlake3 == nil || item.StmtBlake3 == nil || item.ClaimID == nil ||
			item.IndependentKernelVerified == nil || item.ReleaseReceiptBlake3 == nil {
			return newErr("E_NPKG_WITNESS_INVALID", fmt.Sprintf("witness.symbols[%d] missing required field", idx))
		}
		symName := *item.SymbolName
		if strings.TrimSpace(symName) == "" || symName != strings.TrimSpace(symName) {
			return newErr("E_NPKG_WITNESS_INVALID", fmt.Sprintf("witness.symbols[%d] invalid symbol_name", idx))
		}
		if _, dup := entriesByName[symName]; dup {
			return newErr("E_NPKG_WITNESS_INVALID", fmt.Sprintf("duplicate witness symbol `%s`", symName))
		}
		entrySpec, err := decodeLowerHex32WithCode(*item.SpecID, "witness.symbol.spec_id", "E_NPKG_WITNESS_INVALID")
		if err != nil {
			return err
		}
		entryAbi, err := decodeLowerHex32WithCode(*item.AbiID, "witness.symbol.abi_id", "E_NPKG_WITNESS_INVALID")
		if err != nil {
			return err
		}
		entryArt, err := decodeLowerHex32WithCode(*item.ArtifactBlake3, "witness.symbol.artifact_blake3", "E_NPKG_WITNESS_INVALID")
		if err != nil {
			return err
		}
		if _, err := decodeLowerHex32WithCode(*item.StmtBlake3, "witness.symbol.stmt_blake3", "E_NPKG_WITNESS_INVALID"); err != nil {
			return err
		}
		if _, err := decodeLowerHex32WithCode(*item.ClaimID, "witness.symbol.claim_id", "E_NPKG_WITNESS_INVALID"); err != nil {
			return err
		}
		if _, err := decodeLowerHex32WithCode(*item.ReleaseReceiptBlake3, "witness.symbol.release_receipt_blake3", "E_NPKG_WITNESS_INVALID"); err != nil {
			return err
		}
		if !ctEq32(entryAbi, pkg.AbiID) {
			return newErr("E_NPKG_WITNESS_INVALID", fmt.Sprintf("witness symbol `%s` abi_id mismatch", symName))
		}
		if !*item.IndependentKernelVerified {
			return newErr("E_NPKG_WITNESS_INVALID", fmt.Sprintf("witness symbol `%s` unverified", symName))
		}
		sigHex := ""
		if item.LmsReceiptSignatureHex != nil {
			sigHex = *item.LmsReceiptSignatureHex
		}
		entriesByName[symName] = parsedEntry{specID: entrySpec, artifactB3: entryArt}
		digestEntries = append(digestEntries, SymbolReceiptDigestEntry{
			SymbolName:                symName,
			SpecID:                    *item.SpecID,
			AbiID:                     *item.AbiID,
			ArtifactBlake3:            *item.ArtifactBlake3,
			StmtBlake3:                *item.StmtBlake3,
			ClaimID:                   *item.ClaimID,
			IndependentKernelVerified: *item.IndependentKernelVerified,
			ReleaseReceiptBlake3:      *item.ReleaseReceiptBlake3,
			LmsReceiptSignatureHex:    sigHex,
		})
	}

	recomputedB3 := ComputeSymbolReceiptBundleBlake3(
		*bundle.Schema,
		*bundle.SpecID,
		*bundle.ContractID,
		*bundle.AbiID,
		*bundle.SoBlake3,
		digestEntries,
	)
	if !ctEq32(recomputedB3, declaredBundleB3) {
		return newErr("E_NPKG_WITNESS_HASH_MISMATCH", "witness bundle_blake3 disagrees with recomputed noble-symbol-receipt-bundle-digest/v1")
	}
	if expectedBundleB3 != nil && !ctEq32(recomputedB3, *expectedBundleB3) {
		return newErr("E_NPKG_WITNESS_HASH_MISMATCH", "witness bundle_blake3 does not match manifest.symbol_receipts_blake3")
	}

	if len(entriesByName) != len(selectedByName) {
		return newErr("E_NPKG_WITNESS_INVALID", "witness bundle symbol set disagrees with container")
	}
	for symName, sym := range selectedByName {
		entry, ok := entriesByName[symName]
		if !ok {
			return newErr("E_NPKG_WITNESS_INVALID", fmt.Sprintf("witness bundle missing symbol `%s`", symName))
		}
		codeSlice := pkg.ExecText[sym.ExecOffset : sym.ExecOffset+sym.SizeBytes]
		if !ctEq32(entry.artifactB3, Blake3_256(codeSlice)) {
			return newErr("E_NPKG_PIN_MISMATCH", fmt.Sprintf("witness symbol `%s` artifact_blake3 mismatch", symName))
		}
		wantSpec, ok := pinnedSpecIDs[symName]
		if !ok || !ctEq32(entry.specID, wantSpec) {
			return newErr("E_NPKG_PIN_MISMATCH", fmt.Sprintf("symbols.%s.spec_id mismatch", symName))
		}
	}
	return nil
}

// VerifyWithPinnedManifest strictly validates `.npkg` integrity and `noble-pinned-spec-manifest/v2` pins.
// Delegates unconditionally to Verus-backed `libnoble_verify_abi` whenever available.
func VerifyWithPinnedManifest(npkgBytes []byte, manifestJSON []byte, targetIsa string) (*AuthenticatedPackage, error) {
	if os.Getenv("NOBLE_DISABLE_VERIFIED_ABI") != "1" {
		if abiPath := DiscoverVerifiedAbiLib(""); abiPath != "" {
			out, err := verifyNpkgViaVerifiedAbiRaw(npkgBytes, manifestJSON, targetIsa, "", abiPath)
			if err != nil {
				return nil, err
			}
			return buildAuthenticatedFromVerifiedAbi(npkgBytes, manifestJSON, targetIsa, &out), nil
		}
	}
	pkg, err := VerifyStructural(npkgBytes)
	if err != nil {
		return nil, err
	}
	if err := rejectDuplicateJSONKeysWithCodes(manifestJSON, "E_NPKG_MANIFEST_DUPLICATE_KEY", "E_NPKG_PINNED_SPEC_INVALID"); err != nil {
		return nil, err
	}

	var probe struct {
		Schema string `json:"schema"`
	}
	if err := json.Unmarshal(manifestJSON, &probe); err != nil {
		return nil, newErr("E_NPKG_PINNED_SPEC_INVALID", fmt.Sprintf("manifest JSON error: %v", err))
	}
	if probe.Schema == SchemaPinnedManifestV1 {
		return nil, newErr("E_NPKG_PINNED_SPEC_V1_REJECTED", "noble-pinned-spec-manifest/v1 pins only spec_id and is rejected fail-closed; use v2")
	}

	dec := json.NewDecoder(bytes.NewReader(manifestJSON))
	dec.DisallowUnknownFields()
	var parsed rawPinnedManifest
	if err := dec.Decode(&parsed); err != nil {
		return nil, newErr("E_NPKG_PINNED_SPEC_INVALID", fmt.Sprintf("manifest decode error: %v", err))
	}
	if parsed.Schema != SchemaPinnedManifestV2 {
		return nil, newErr("E_NPKG_PINNED_SPEC_INVALID", fmt.Sprintf("unexpected manifest schema `%s`", parsed.Schema))
	}
	if len(parsed.Symbols) == 0 {
		return nil, newErr("E_NPKG_PINNED_SPEC_MISSING", "manifest symbols map must be non-empty")
	}

	if parsed.AbiID != nil {
		wantAbi, err := decodeLowerHex32(*parsed.AbiID, "manifest.abi_id")
		if err != nil {
			return nil, err
		}
		if !ctEq32(wantAbi, pkg.AbiID) {
			return nil, newErr("E_NPKG_PIN_MISMATCH", "manifest abi_id mismatch")
		}
	}
	if parsed.ContractID != nil {
		wantContract, err := decodeLowerHex32(*parsed.ContractID, "manifest.contract_id")
		if err != nil {
			return nil, err
		}
		if !ctEq32(wantContract, pkg.ContractID) {
			return nil, newErr("E_NPKG_PIN_MISMATCH", "manifest contract_id mismatch")
		}
	}

	requiresSpecID := true
	var expectedBundleB3 *[32]byte
	if parsed.Witness != nil {
		switch *parsed.Witness {
		case "none":
			requiresSpecID = false
			if parsed.SymbolReceiptsBlake3 != nil {
				return nil, newErr("E_NPKG_PINNED_SPEC_INVALID", "symbol_receipts_blake3 forbidden when witness=none")
			}
			if len(pkg.WitnessBytes) > 0 {
				return nil, newErr("E_NPKG_UNEXPECTED_WITNESS", "container carries non-empty witness section when manifest witness=none")
			}
		case "symbol_receipts":
			if parsed.SymbolReceiptsBlake3 == nil {
				return nil, newErr("E_NPKG_PINNED_SPEC_INVALID", "symbol_receipts_blake3 required when witness=symbol_receipts")
			}
			wantWitnessB3, err := decodeLowerHex32(*parsed.SymbolReceiptsBlake3, "manifest.symbol_receipts_blake3")
			if err != nil {
				return nil, err
			}
			if len(pkg.WitnessBytes) == 0 {
				return nil, newErr("E_NPKG_WITNESS_MISSING", "manifest requires witness=symbol_receipts but container witness section is empty")
			}
			expectedBundleB3 = &wantWitnessB3
		default:
			return nil, newErr("E_NPKG_PINNED_SPEC_INVALID", fmt.Sprintf("invalid witness policy `%s`", *parsed.Witness))
		}
	} else {
		if parsed.SymbolReceiptsBlake3 != nil {
			return nil, newErr("E_NPKG_PINNED_SPEC_INVALID", "symbol_receipts_blake3 requires witness=symbol_receipts")
		}
		if len(pkg.WitnessBytes) == 0 {
			return nil, newErr("E_NPKG_WITNESS_MISSING", "default witness policy requires a non-empty container witness section")
		}
	}

	expectedSoB3 := pkg.ArtifactBlake3
	selectedSymbols := make([]Symbol, 0, len(pkg.Symbols))
	for _, s := range pkg.Symbols {
		if targetIsa == "" || s.Isa == targetIsa {
			selectedSymbols = append(selectedSymbols, s)
		}
	}
	if pkg.IsFatMultiIsa {
		if targetIsa == "" {
			return nil, newErr("E_NPKG_TARGET_ISA_REQUIRED", "fat multi-ISA .npkg requires an explicit targetIsa for pinned-manifest verification")
		}
		selectedSlice, ok := pkg.SelectIsaSlice([]string{targetIsa})
		if !ok {
			return nil, newErr("E_NPKG_ISA_SLICE_NOT_FOUND", fmt.Sprintf("fat multi-ISA .npkg does not contain NFAT slice for targetIsa `%s`", targetIsa))
		}
		if err := verifyFatSliceExecBinding(pkg, selectedSlice, selectedSymbols, targetIsa); err != nil {
			return nil, err
		}
		expectedSoB3 = selectedSlice.ArtifactBlake3
	} else {
		if targetIsa != "" {
			if len(pkg.Symbols) == 0 {
				return nil, newErr("E_NPKG_ISA_SLICE_NOT_FOUND", fmt.Sprintf("single-ISA .npkg does not match requested targetIsa `%s`", targetIsa))
			}
			for _, s := range pkg.Symbols {
				if s.Isa != targetIsa {
					return nil, newErr("E_NPKG_ISA_SLICE_NOT_FOUND", fmt.Sprintf("single-ISA .npkg does not match requested targetIsa `%s`", targetIsa))
				}
			}
		}
		if err := verifySingleIsaElfBinding(pkg); err != nil {
			return nil, err
		}
	}

	selectedByName := make(map[string]Symbol, len(parsed.Symbols))
	for _, s := range selectedSymbols {
		if _, ok := parsed.Symbols[s.Name]; !ok {
			return nil, newErr("E_NPKG_PINNED_SPEC_MISSING", fmt.Sprintf("exported .npkg symbol `%s` is missing from pinned spec manifest", s.Name))
		}
		selectedByName[s.Name] = s
	}
	if len(selectedSymbols) != len(parsed.Symbols) {
		return nil, newErr("E_NPKG_PINNED_SPEC_MISSING", fmt.Sprintf(".npkg exports %d symbol(s) for isa=%s but manifest pins %d (exact symbol-set bijection required)", len(selectedSymbols), targetIsa, len(parsed.Symbols)))
	}

	pinnedNames := make([]string, 0, len(parsed.Symbols))
	authSymbols := make(map[string]Symbol, len(parsed.Symbols))
	pinnedSpecIDs := make(map[string][32]byte, len(parsed.Symbols))
	for symName, pin := range parsed.Symbols {
		if strings.TrimSpace(symName) == "" || symName != strings.TrimSpace(symName) {
			return nil, newErr("E_NPKG_PINNED_SPEC_INVALID", fmt.Sprintf("invalid symbol name `%s`", symName))
		}
		hasSpec := pin.SpecID != nil
		if hasSpec != requiresSpecID {
			return nil, newErr("E_NPKG_PINNED_SPEC_INVALID", fmt.Sprintf("symbols.%s.spec_id policy mismatch", symName))
		}
		if hasSpec {
			wantSid, err := decodeLowerHex32(*pin.SpecID, "symbols."+symName+".spec_id")
			if err != nil {
				return nil, err
			}
			pinnedSpecIDs[symName] = wantSid
		}
		wantArt, err := decodeLowerHex32(pin.ArtifactBlake3, "symbols."+symName+".artifact_blake3")
		if err != nil {
			return nil, err
		}
		if pin.ExecOffset == nil {
			return nil, newErr("E_NPKG_PINNED_SPEC_INVALID", fmt.Sprintf("symbols.%s.exec_offset missing", symName))
		}
		matched, ok := selectedByName[symName]
		if !ok {
			return nil, newErr("E_NPKG_PIN_SYMBOL_MISSING", fmt.Sprintf("pinned symbol `%s` not found", symName))
		}
		if matched.ExecOffset != *pin.ExecOffset {
			return nil, newErr("E_NPKG_PIN_OFFSET_MISMATCH", fmt.Sprintf("symbol `%s` exec_offset %d != pinned %d", symName, matched.ExecOffset, *pin.ExecOffset))
		}
		codeSlice := pkg.ExecText[matched.ExecOffset : matched.ExecOffset+matched.SizeBytes]
		if !ctEq32(Blake3_256(codeSlice), wantArt) {
			return nil, newErr("E_NPKG_PIN_MISMATCH", fmt.Sprintf("symbol `%s` artifact_blake3 mismatch", symName))
		}
		pinnedNames = append(pinnedNames, symName)
		authSymbols[symName] = matched
	}
	sort.Strings(pinnedNames)

	if requiresSpecID {
		if err := verifySymbolReceiptBundleWitness(pkg, expectedSoB3, expectedBundleB3, selectedByName, pinnedSpecIDs); err != nil {
			return nil, err
		}
	}

	return &AuthenticatedPackage{
		Package:              pkg,
		ManifestSchema:       SchemaPinnedManifestV2,
		ManifestBlake3Hex:    Blake3_256Hex(manifestJSON),
		TargetIsa:            targetIsa,
		PinnedSymbols:        pinnedNames,
		AuthenticatedSymbols: authSymbols,
		TrustLevel:           HonestTrustLevel,
		LeanProofReplayed:    false,
		HonestScopeNotice:    HonestScopeNotice,
	}, nil
}

// ---------------------------------------------------------------------------
// Single Verus-Verified C-ABI Bridge Delegation (`libnoble_verify_abi.so`)
// ---------------------------------------------------------------------------

// VerifiedAbiNpkgSummary holds the verified summary returned by `noble_verify_npkg_v2_abi`.
type VerifiedAbiNpkgSummary struct {
	Version           uint32
	Flags             uint32
	ElfKind           uint32
	IsFatMultiIsa     bool
	SymCount          uint32
	FatSliceCount     uint32
	SelectedIsaWireID uint32
	ExecTextOff       uint64
	ExecTextLen       uint64
	SpecID            [32]byte
	ContractID        [32]byte
	AbiID             [32]byte
	ArtifactBlake3    [32]byte
	ExecTextBlake3    [32]byte
	NpkgBlake3        [32]byte
	TrustLevel        string
	LeanProofReplayed bool
}

// VerifiedAbiNpkgNld1Summary holds the admitted summary returned by `noble_abi_verify_npkg_nld1`.
type VerifiedAbiNpkgNld1Summary struct {
	Admitted             bool
	NpkgVersion          uint32
	NpkgFlags            uint32
	SymCount             uint32
	BaseDeclCount        uint32
	DeltaCheckedDecls    uint32
	DeltaCheckedTheorems uint32
	DeltaCheckedDefs     uint32
	ExecTextOff          uint64
	ExecTextLen          uint64
	StepsUsed            uint64
	DeltaWireBytes       uint64
	SpecID               [32]byte
	ContractID           [32]byte
	AbiID                [32]byte
	ExecTextBlake3       [32]byte
	NpkgBlake3           [32]byte
	BaseClosureBlake3    [32]byte
	DeltaPayloadBlake3   [32]byte
	TrustLevel           string
	LeanProofReplayed    bool
}

var (
	abiBridgeMu    sync.Mutex
	abiBridgeCache = map[string]*C.noble_go_abi_handle_t{}
)

func isRegularFile(path string) bool {
	if path == "" {
		return false
	}
	st, err := os.Stat(path)
	return err == nil && !st.IsDir()
}

// DiscoverVerifiedAbiLib locates `libnoble_verify_abi.{so,dylib}` automatically.
func DiscoverVerifiedAbiLib(explicitPath string) string {
	if explicitPath != "" {
		if isRegularFile(explicitPath) {
			return explicitPath
		}
		return ""
	}
	if envPath := os.Getenv("NOBLE_VERIFY_ABI_LIB"); envPath != "" {
		if isRegularFile(envPath) {
			return envPath
		}
		return ""
	}
	ext := "so"
	if runtime.GOOS == "darwin" {
		ext = "dylib"
	}
	libName := "libnoble_verify_abi." + ext
	candidates := make([]string, 0, 8)
	if cargoTarget := os.Getenv("CARGO_TARGET_DIR"); cargoTarget != "" {
		candidates = append(candidates,
			filepath.Join(cargoTarget, "release", libName),
			filepath.Join(cargoTarget, "debug", libName),
		)
	}
	if _, thisFile, _, ok := runtime.Caller(0); ok {
		repoRoot := filepath.Clean(filepath.Join(filepath.Dir(thisFile), "..", ".."))
		for _, base := range []string{
			filepath.Join(repoRoot, "tools", "noble-verify-abi", "target"),
			filepath.Join(repoRoot, "target"),
		} {
			candidates = append(candidates,
				filepath.Join(base, "release", libName),
				filepath.Join(base, "debug", libName),
			)
		}
	}
	for _, cand := range candidates {
		if isRegularFile(cand) {
			return cand
		}
	}
	return ""
}

func loadVerifiedAbiHandle(explicitPath string) (*C.noble_go_abi_handle_t, error) {
	resolved := DiscoverVerifiedAbiLib(explicitPath)
	if resolved == "" {
		return nil, newErr("E_ABI_NOT_CONFIGURED", "set NOBLE_VERIFY_ABI_LIB or build tools/noble-verify-abi")
	}
	abiBridgeMu.Lock()
	defer abiBridgeMu.Unlock()
	if h, ok := abiBridgeCache[resolved]; ok {
		return h, nil
	}
	cpath := C.CString(resolved)
	defer C.free(unsafe.Pointer(cpath))
	h := new(C.noble_go_abi_handle_t)
	if rc := C.noble_go_abi_open(cpath, h); rc != 0 {
		return nil, newErr("E_ABI_LOAD_FAILED", fmt.Sprintf("dlopen/dlsym failed for %s (rc=%d)", resolved, int(rc)))
	}
	abiBridgeCache[resolved] = h
	return h, nil
}

func abiStatusCode(h *C.noble_go_abi_handle_t, rc C.int32_t) string {
	cstr := C.noble_go_abi_status(h, rc)
	if cstr == nil {
		return "E_ABI_UNKNOWN_STATUS"
	}
	return C.GoString(cstr)
}

func cBytesPtr(b []byte, dummy *byte) *C.uint8_t {
	if len(b) == 0 {
		return (*C.uint8_t)(unsafe.Pointer(dummy))
	}
	return (*C.uint8_t)(unsafe.Pointer(&b[0]))
}

func cOptBytesPtr(b []byte) *C.uint8_t {
	if len(b) == 0 {
		return nil
	}
	return (*C.uint8_t)(unsafe.Pointer(&b[0]))
}

func cOptPin32Ptr(p *[32]byte) *C.uint8_t {
	if p == nil {
		return nil
	}
	return (*C.uint8_t)(unsafe.Pointer(&p[0]))
}

func copyCBytes32(src [32]C.uint8_t) [32]byte {
	var dst [32]byte
	for i := 0; i < 32; i++ {
		dst[i] = byte(src[i])
	}
	return dst
}

func verifyNpkgViaVerifiedAbiRaw(
	npkgBytes []byte,
	manifestJSON []byte,
	targetIsa string,
	lookupSymbol string,
	libPath string,
) (C.noble_npkg_verify_out_t, error) {
	var zero C.noble_npkg_verify_out_t
	h, err := loadVerifiedAbiHandle(libPath)
	if err != nil {
		return zero, err
	}
	var isaWire uint32
	if targetIsa != "" {
		w, ok := isaNameToWireID[targetIsa]
		if !ok {
			return zero, newErr("E_NPKG_UNKNOWN_ISA", fmt.Sprintf("unknown targetIsa `%s`", targetIsa))
		}
		isaWire = w
	}
	var dummy byte
	lookupBytes := []byte(lookupSymbol)
	var out C.noble_npkg_verify_out_t
	rc := C.noble_go_abi_call_npkg_v2(
		h,
		cBytesPtr(npkgBytes, &dummy),
		C.size_t(len(npkgBytes)),
		cOptBytesPtr(manifestJSON),
		C.size_t(len(manifestJSON)),
		C.uint32_t(isaWire),
		cOptBytesPtr(lookupBytes),
		C.size_t(len(lookupBytes)),
		&out,
	)
	if rc != 0 {
		return zero, newErr(abiStatusCode(h, rc), fmt.Sprintf("libnoble_verify_abi rejected .npkg (status=%d)", int(rc)))
	}
	return out, nil
}

func buildAuthenticatedFromVerifiedAbi(
	npkgBytes []byte,
	manifestJSON []byte,
	targetIsa string,
	out *C.noble_npkg_verify_out_t,
) *AuthenticatedPackage {
	isFat := out.is_fat_multi_isa != 0
	formatName := "single_isa_v1"
	if uint32(out.version) == NpkgVersionV2 {
		formatName = "fat_multi_isa_v2"
	} else if isFat {
		formatName = "fat_multi_isa_v1"
	}
	elfKind := "ET_DYN"
	if out.elf_kind == 0 {
		elfKind = "ET_EXEC"
	}

	symCount := int(out.sym_count)
	symOff := int(out.symtab_off)
	symbols := make([]Symbol, 0, symCount)
	for i := 0; i < symCount; i++ {
		base := symOff + i*NpkgSymtabEntrySize
		entry := npkgBytes[base : base+NpkgSymtabEntrySize]
		nameEnd := bytes.IndexByte(entry[0:NpkgSymNameMax], 0)
		if nameEnd < 0 {
			nameEnd = NpkgSymNameMax
		}
		isaEnd := bytes.IndexByte(entry[80:128], 0)
		if isaEnd < 0 {
			isaEnd = 48
		}
		symbols = append(symbols, Symbol{
			Name:            string(entry[0:nameEnd]),
			ExecOffset:      binary.LittleEndian.Uint32(entry[64:68]),
			SizeBytes:       binary.LittleEndian.Uint32(entry[68:72]),
			StackBoundBytes: binary.LittleEndian.Uint32(entry[72:76]),
			Isa:             string(entry[80 : 80+isaEnd]),
		})
	}

	payloadSlice := npkgBytes[int(out.payload_off) : int(out.payload_off)+int(out.payload_len)]
	var fatSlices []FatSlice
	if isFat && out.fat_slice_count > 0 {
		fatSlices = make([]FatSlice, 0, int(out.fat_slice_count))
		for i := 0; i < int(out.fat_slice_count); i++ {
			rec := NfatPayloadHeaderSize + i*NfatSliceRecordSize
			wireID := binary.LittleEndian.Uint32(payloadSlice[rec : rec+4])
			slOff := binary.LittleEndian.Uint64(payloadSlice[rec+8 : rec+16])
			slLen := binary.LittleEndian.Uint64(payloadSlice[rec+16 : rec+24])
			var slB3 [32]byte
			copy(slB3[:], payloadSlice[rec+32:rec+64])
			fatSlices = append(fatSlices, FatSlice{
				IsaProfile:       isaWireIDToName[wireID],
				WireID:           wireID,
				PayloadOffset:    slOff,
				PayloadSizeBytes: slLen,
				ArtifactBlake3:   slB3,
				PayloadBytes:     payloadSlice[int(slOff):int(slOff+slLen)],
			})
		}
	}

	var hdrB3, witB3 [32]byte
	copy(hdrB3[:], npkgBytes[480:512])
	copy(witB3[:], npkgBytes[384:416])
	pkg := &StructuralPackage{
		FormatName:     formatName,
		Version:        uint32(out.version),
		Flags:          uint32(out.flags),
		ElfKind:        elfKind,
		IsFatMultiIsa:  isFat,
		SpecID:         copyCBytes32(out.spec_id),
		ContractID:     copyCBytes32(out.contract_id),
		AbiID:          copyCBytes32(out.abi_id),
		ArtifactBlake3: copyCBytes32(out.artifact_blake3),
		HeaderBlake3:   hdrB3,
		ExecTextBlake3: copyCBytes32(out.exec_text_blake3),
		WitnessBlake3:  witB3,
		ExecText:       npkgBytes[int(out.exec_text_off) : int(out.exec_text_off)+int(out.exec_text_len)],
		Payload:        payloadSlice,
		MetadataBytes:  npkgBytes[int(out.metadata_off) : int(out.metadata_off)+int(out.metadata_len)],
		WitnessBytes:   npkgBytes[int(out.witness_off) : int(out.witness_off)+int(out.witness_len)],
		Symbols:        symbols,
		FatSlices:      fatSlices,
	}

	pinnedNames := make([]string, 0, len(symbols))
	authSymbols := make(map[string]Symbol, len(symbols))
	for _, s := range symbols {
		if targetIsa == "" || s.Isa == targetIsa {
			pinnedNames = append(pinnedNames, s.Name)
			authSymbols[s.Name] = s
		}
	}
	sort.Strings(pinnedNames)

	return &AuthenticatedPackage{
		Package:              pkg,
		ManifestSchema:       SchemaPinnedManifestV2,
		ManifestBlake3Hex:    Blake3_256Hex(manifestJSON),
		TargetIsa:            targetIsa,
		PinnedSymbols:        pinnedNames,
		AuthenticatedSymbols: authSymbols,
		TrustLevel:           HonestTrustLevel,
		LeanProofReplayed:    false,
		HonestScopeNotice:    HonestScopeNotice,
	}
}

// VerifyNpkgViaVerifiedAbi delegates `.npkg` v1/v2 verification directly to Verus-backed `libnoble_verify_abi`.
func VerifyNpkgViaVerifiedAbi(
	npkgBytes []byte,
	manifestJSON []byte,
	targetIsa string,
	lookupSymbol string,
	libPath string,
) (*VerifiedAbiNpkgSummary, error) {
	out, err := verifyNpkgViaVerifiedAbiRaw(npkgBytes, manifestJSON, targetIsa, lookupSymbol, libPath)
	if err != nil {
		return nil, err
	}
	return &VerifiedAbiNpkgSummary{
		Version:           uint32(out.version),
		Flags:             uint32(out.flags),
		ElfKind:           uint32(out.elf_kind),
		IsFatMultiIsa:     out.is_fat_multi_isa != 0,
		SymCount:          uint32(out.sym_count),
		FatSliceCount:     uint32(out.fat_slice_count),
		SelectedIsaWireID: uint32(out.selected_isa_wire_id),
		ExecTextOff:       uint64(out.exec_text_off),
		ExecTextLen:       uint64(out.exec_text_len),
		SpecID:            copyCBytes32(out.spec_id),
		ContractID:        copyCBytes32(out.contract_id),
		AbiID:             copyCBytes32(out.abi_id),
		ArtifactBlake3:    copyCBytes32(out.artifact_blake3),
		ExecTextBlake3:    copyCBytes32(out.exec_text_blake3),
		NpkgBlake3:        copyCBytes32(out.npkg_blake3),
		TrustLevel:        HonestTrustLevel,
		LeanProofReplayed: false,
	}, nil
}

// VerifyNpkgNld1ViaVerifiedAbi delegates `.npkg` + `NLD1` `#![no_std]` CIC proof replay to `libnoble_verify_abi`.
func VerifyNpkgNld1ViaVerifiedAbi(
	npkgBytes []byte,
	baseNdjson []byte,
	nld1Bytes []byte,
	targetRoot string,
	expectedBaseClosure *[32]byte,
	expectedDeltaPayload *[32]byte,
	libPath string,
) (*VerifiedAbiNpkgNld1Summary, error) {
	h, err := loadVerifiedAbiHandle(libPath)
	if err != nil {
		return nil, err
	}
	var dummy byte
	rootBytes := []byte(targetRoot)
	var out C.noble_npkg_nld1_verify_out_t
	rc := C.noble_go_abi_call_npkg_nld1(
		h,
		cBytesPtr(npkgBytes, &dummy),
		C.size_t(len(npkgBytes)),
		cBytesPtr(baseNdjson, &dummy),
		C.size_t(len(baseNdjson)),
		cBytesPtr(nld1Bytes, &dummy),
		C.size_t(len(nld1Bytes)),
		cBytesPtr(rootBytes, &dummy),
		C.size_t(len(rootBytes)),
		nil,
		nil,
		cOptPin32Ptr(expectedBaseClosure),
		cOptPin32Ptr(expectedDeltaPayload),
		&out,
	)
	if rc != 0 || out.admitted != 1 {
		return nil, newErr(abiStatusCode(h, rc), fmt.Sprintf("libnoble_verify_abi rejected .npkg+NLD1 (status=%d)", int(rc)))
	}
	return &VerifiedAbiNpkgNld1Summary{
		Admitted:             true,
		NpkgVersion:          uint32(out.npkg_version),
		NpkgFlags:            uint32(out.npkg_flags),
		SymCount:             uint32(out.sym_count),
		BaseDeclCount:        uint32(out.base_decl_count),
		DeltaCheckedDecls:    uint32(out.delta_checked_decls),
		DeltaCheckedTheorems: uint32(out.delta_checked_theorems),
		DeltaCheckedDefs:     uint32(out.delta_checked_defs),
		ExecTextOff:          uint64(out.exec_text_off),
		ExecTextLen:          uint64(out.exec_text_len),
		StepsUsed:            uint64(out.steps_used),
		DeltaWireBytes:       uint64(out.delta_wire_bytes),
		SpecID:               copyCBytes32(out.spec_id),
		ContractID:           copyCBytes32(out.contract_id),
		AbiID:                copyCBytes32(out.abi_id),
		ExecTextBlake3:       copyCBytes32(out.exec_text_blake3),
		NpkgBlake3:           copyCBytes32(out.npkg_blake3),
		BaseClosureBlake3:    copyCBytes32(out.base_closure_blake3),
		DeltaPayloadBlake3:   copyCBytes32(out.delta_payload_blake3),
		TrustLevel:           "spec_verified_nld1",
		LeanProofReplayed:    true,
	}, nil
}

// VerifySingleContainerMagicViaVerifiedAbi enforces `.npkg` v3 wire-magic uniqueness
// (`NPKG\x03\x00\x00\x00` ONLY), rejecting retired `.nsto`, `.unpkg`, and legacy v1/v2 containers.
func VerifySingleContainerMagicViaVerifiedAbi(input []byte, libPath string) error {
	h, err := loadVerifiedAbiHandle(libPath)
	if err != nil {
		return err
	}
	var dummy byte
	rc := C.noble_go_abi_call_single_container(
		h,
		cBytesPtr(input, &dummy),
		C.size_t(len(input)),
	)
	if rc != 0 {
		return newErr(abiStatusCode(h, rc), fmt.Sprintf("libnoble_verify_abi rejected container magic (status=%d)", int(rc)))
	}
	return nil
}

// VerifyNpkgV3Options configures `.npkg` v3 verification with unconditional `#![no_std]` NLD1 replay.
type VerifyNpkgV3Options struct {
	ExpectedSpecID         *[32]byte
	ExpectedExecTextBlake3 *[32]byte
	LmsPubkey              []byte
	LmsSignature           []byte
	AllowDevKeyTestOnly    bool
	LibPath                string
}

// VerifyNpkgV3ViaVerifiedAbi delegates `.npkg` v3 verification + unconditional embedded NLD1 replay
// to Verus-backed `libnoble_verify_abi` (`noble_abi_verify_npkg_v3`).
func VerifyNpkgV3ViaVerifiedAbi(npkgBytes, baseNdjson []byte, opts VerifyNpkgV3Options) (*VerifiedAbiNpkgNld1Summary, error) {
	h, err := loadVerifiedAbiHandle(opts.LibPath)
	if err != nil {
		return nil, err
	}
	var dummyNpkg, dummyBase byte
	var out C.noble_npkg_nld1_verify_out_t
	prodCustody := C.uint32_t(1)
	if opts.AllowDevKeyTestOnly {
		prodCustody = 0
	}
	rc := C.noble_go_abi_call_npkg_v3(
		h,
		cBytesPtr(npkgBytes, &dummyNpkg),
		C.size_t(len(npkgBytes)),
		cBytesPtr(baseNdjson, &dummyBase),
		C.size_t(len(baseNdjson)),
		cOptPin32Ptr(opts.ExpectedSpecID),
		cOptPin32Ptr(opts.ExpectedExecTextBlake3),
		cOptBytesPtr(opts.LmsPubkey),
		C.size_t(len(opts.LmsPubkey)),
		cOptBytesPtr(opts.LmsSignature),
		C.size_t(len(opts.LmsSignature)),
		prodCustody,
		&out,
	)
	if rc != 0 || out.admitted != 1 || out.npkg_version != 3 {
		return nil, newErr(abiStatusCode(h, rc), fmt.Sprintf("libnoble_verify_abi rejected .npkg v3 (status=%d)", int(rc)))
	}
	return &VerifiedAbiNpkgNld1Summary{
		Admitted:             true,
		NpkgVersion:          uint32(out.npkg_version),
		NpkgFlags:            uint32(out.npkg_flags),
		SymCount:             uint32(out.sym_count),
		BaseDeclCount:        uint32(out.base_decl_count),
		DeltaCheckedDecls:    uint32(out.delta_checked_decls),
		DeltaCheckedTheorems: uint32(out.delta_checked_theorems),
		DeltaCheckedDefs:     uint32(out.delta_checked_defs),
		ExecTextOff:          uint64(out.exec_text_off),
		ExecTextLen:          uint64(out.exec_text_len),
		StepsUsed:            uint64(out.steps_used),
		DeltaWireBytes:       uint64(out.delta_wire_bytes),
		SpecID:               copyCBytes32(out.spec_id),
		ContractID:           copyCBytes32(out.contract_id),
		AbiID:                copyCBytes32(out.abi_id),
		ExecTextBlake3:       copyCBytes32(out.exec_text_blake3),
		NpkgBlake3:           copyCBytes32(out.npkg_blake3),
		BaseClosureBlake3:    copyCBytes32(out.base_closure_blake3),
		DeltaPayloadBlake3:   copyCBytes32(out.delta_payload_blake3),
		TrustLevel:           "spec_verified_nld1",
		LeanProofReplayed:    true,
	}, nil
}

const (
	CodeLayoutFlatU8         uint32 = 0
	CodeLayoutChunkedListU8  uint32 = 1
	DevCiLmsPubkeyBlake3Hex         = "68b037bd70adb2f75b65676800f5b6b3623852fc8398415276368cce70f54ad8"
	LmsPubkeyBytes           int    = 56
	HssPubkeyBytes           int    = 60
)

// IsDevCiLmsPubkey returns true if pubkeyBytes matches the forbidden CI dev LMS key.
func IsDevCiLmsPubkey(pubkeyBytes []byte) bool {
	var target []byte
	switch len(pubkeyBytes) {
	case LmsPubkeyBytes:
		target = pubkeyBytes
	case HssPubkeyBytes:
		target = pubkeyBytes[4:60]
	default:
		return false
	}
	gotHex := Blake3_256Hex(target)
	return subtle.ConstantTimeCompare([]byte(gotHex), []byte(DevCiLmsPubkeyBlake3Hex)) == 1
}

// ExpectedStatementBinding describes one consumer-owned `(isa, symbol)` theorem statement and
// exact code-byte binding required for `.npkg` v3 admission.
type ExpectedStatementBinding struct {
	ISA                  string
	Symbol               string
	StmtJSON             string
	CodeDef              string
	MeaningClosureBlake3 []byte
	CodeLayout           uint32
}

// OpenAdmittedOptions configures first-class `.npkg` v3 admission and OS-W^X RX loading.
type OpenAdmittedOptions struct {
	LmsPubkey    []byte
	LmsSignature []byte
	LibPath      string
}

// AdmittedSymbolMetadata describes a host-ISA symbol inside an AdmittedNpkgHandle.
type AdmittedSymbolMetadata struct {
	ExecOffset      uint64
	SizeBytes       uint64
	StackBoundBytes uint32
}

// AdmittedNpkgHandle owns a live OS-W^X RX-sealed `.npkg` v3 handle managed exclusively by
// `libnoble_verify_abi` (`noble_npkg_open_admitted_v3`). Zero executable mapping occurs in Go.
type AdmittedNpkgHandle struct {
	abi      *C.noble_go_abi_handle_t
	handleID uint64
	summary  VerifiedAbiNpkgNld1Summary
	closed   bool
}

func (h *AdmittedNpkgHandle) Summary() VerifiedAbiNpkgNld1Summary {
	return h.summary
}

func (h *AdmittedNpkgHandle) LookupSymbol(name string) (AdmittedSymbolMetadata, error) {
	if h == nil || h.closed || h.handleID == 0 || h.abi == nil {
		return AdmittedSymbolMetadata{}, newErr("E_ADMITTED_HANDLE_CLOSED", "admitted handle is closed")
	}
	if len(name) == 0 {
		return AdmittedSymbolMetadata{}, newErr("E_ABI_INVALID_ARG", "symbol name must be non-empty")
	}
	symBytes := []byte(name)
	var dummy byte
	var off, sz C.size_t
	var stack C.uint32_t
	rc := C.noble_go_abi_call_admitted_lookup_v3(
		h.abi,
		C.uint64_t(h.handleID),
		cBytesPtr(symBytes, &dummy),
		C.size_t(len(symBytes)),
		&off,
		&sz,
		&stack,
	)
	if rc != 0 {
		return AdmittedSymbolMetadata{}, newErr(abiStatusCode(h.abi, rc), fmt.Sprintf("lookup `%s` failed (status=%d)", name, int(rc)))
	}
	return AdmittedSymbolMetadata{
		ExecOffset:      uint64(off),
		SizeBytes:       uint64(sz),
		StackBoundBytes: uint32(stack),
	}, nil
}

func (h *AdmittedNpkgHandle) CallScalar6(name string, a0, a1, a2, a3, a4, a5 int64) (int64, error) {
	if h == nil || h.closed || h.handleID == 0 || h.abi == nil {
		return 0, newErr("E_ADMITTED_HANDLE_CLOSED", "admitted handle is closed")
	}
	if len(name) == 0 {
		return 0, newErr("E_ABI_INVALID_ARG", "symbol name must be non-empty")
	}
	symBytes := []byte(name)
	var dummy byte
	var outRet C.int64_t
	rc := C.noble_go_abi_call_admitted_scalar6_v3(
		h.abi,
		C.uint64_t(h.handleID),
		cBytesPtr(symBytes, &dummy),
		C.size_t(len(symBytes)),
		C.int64_t(a0),
		C.int64_t(a1),
		C.int64_t(a2),
		C.int64_t(a3),
		C.int64_t(a4),
		C.int64_t(a5),
		&outRet,
	)
	if rc != 0 {
		return 0, newErr(abiStatusCode(h.abi, rc), fmt.Sprintf("call `%s` failed (status=%d)", name, int(rc)))
	}
	return int64(outRet), nil
}

// Close irreversibly revokes the sealed RX pages and retires the generational runtime handle.
func (h *AdmittedNpkgHandle) Close() error {
	if h == nil || h.closed || h.handleID == 0 || h.abi == nil {
		return nil
	}
	rc := C.noble_go_abi_call_admitted_close_v3(h.abi, C.uint64_t(h.handleID))
	h.handleID = 0
	h.closed = true
	if rc != 0 {
		return newErr(abiStatusCode(h.abi, rc), fmt.Sprintf("noble_npkg_admitted_close_v3 failed (status=%d)", int(rc)))
	}
	return nil
}

func validateAdmitInputs(
	expectedStatements []ExpectedStatementBinding,
	opts OpenAdmittedOptions,
) error {
	if len(expectedStatements) == 0 {
		return newErr("E_NPKG_V3_UNBOUND_STATEMENT", "OpenAdmitted requires at least one ExpectedStatementBinding")
	}
	if len(opts.LmsPubkey) == 0 || len(opts.LmsSignature) == 0 {
		return newErr("E_NPKG_V3_UNAUTHENTICATED", "OpenAdmitted requires non-empty production LMS/HSS public key and signature")
	}
	if IsDevCiLmsPubkey(opts.LmsPubkey) {
		return newErr("E_RELEASE_DEV_KEY_FORBIDDEN", "CI dev LMS public key is forbidden in production custody")
	}
	for idx, item := range expectedStatements {
		if item.ISA == "" || item.Symbol == "" || item.StmtJSON == "" || item.CodeDef == "" {
			return newErr("E_NPKG_V3_BINDING_REQUIRED", fmt.Sprintf("expectedStatements[%d] requires non-empty ISA, Symbol, StmtJSON, and CodeDef", idx))
		}
		if item.CodeLayout != CodeLayoutFlatU8 && item.CodeLayout != CodeLayoutChunkedListU8 {
			return newErr("E_ABI_INVALID_ARG", fmt.Sprintf("expectedStatements[%d] invalid CodeLayout=%d", idx, item.CodeLayout))
		}
		if len(item.MeaningClosureBlake3) != 32 {
			return newErr("E_ABI_INVALID_ARG", fmt.Sprintf("expectedStatements[%d] MeaningClosureBlake3 must be 32 bytes", idx))
		}
	}
	return nil
}

func buildCExpectedStmtDescs(items []ExpectedStatementBinding) (*C.noble_go_expected_stmt_desc_t, func()) {
	n := len(items)
	descs := (*C.noble_go_expected_stmt_desc_t)(C.calloc(C.size_t(n), C.sizeof_noble_go_expected_stmt_desc_t))
	descSlice := unsafe.Slice(descs, n)
	var allocs []unsafe.Pointer
	allocBytes := func(b []byte) *C.uint8_t {
		p := C.CBytes(b)
		allocs = append(allocs, p)
		return (*C.uint8_t)(p)
	}
	for i, item := range items {
		isaB := []byte(item.ISA)
		symB := []byte(item.Symbol)
		stmtB := []byte(item.StmtJSON)
		codeB := []byte(item.CodeDef)
		descSlice[i] = C.noble_go_expected_stmt_desc_t{
			isa_ptr:                   allocBytes(isaB),
			isa_len:                   C.size_t(len(isaB)),
			symbol_ptr:                allocBytes(symB),
			symbol_len:                C.size_t(len(symB)),
			stmt_json_ptr:             allocBytes(stmtB),
			stmt_json_len:             C.size_t(len(stmtB)),
			code_def_ptr:              allocBytes(codeB),
			code_def_len:              C.size_t(len(codeB)),
			code_layout:               C.uint32_t(item.CodeLayout),
			reserved0:                 0,
			meaning_closure_blake3_32: allocBytes(item.MeaningClosureBlake3),
		}
	}
	cleanup := func() {
		for _, p := range allocs {
			C.free(p)
		}
		C.free(unsafe.Pointer(descs))
	}
	return descs, cleanup
}

// AdmitNpkgV3 verifies and admits an `.npkg` v3 package via `noble_stdlib_admit_npkg_v3`
// (without mapping executable memory), enforcing consumer statements, exact code bindings,
// and production SP 800-208 LMS/HSS custody.
func AdmitNpkgV3(
	npkgBytes, baseNdjson []byte,
	expectedStatements []ExpectedStatementBinding,
	opts OpenAdmittedOptions,
) (*VerifiedAbiNpkgNld1Summary, error) {
	if err := validateAdmitInputs(expectedStatements, opts); err != nil {
		return nil, err
	}
	h, err := loadVerifiedAbiHandle(opts.LibPath)
	if err != nil {
		return nil, err
	}
	descs, freeDescs := buildCExpectedStmtDescs(expectedStatements)
	defer freeDescs()

	var dummyNpkg, dummyBase, dummyPk, dummySig byte
	var out C.noble_npkg_nld1_verify_out_t
	rc := C.noble_go_abi_call_stdlib_admit_v3(
		h,
		cBytesPtr(npkgBytes, &dummyNpkg),
		C.size_t(len(npkgBytes)),
		cBytesPtr(baseNdjson, &dummyBase),
		C.size_t(len(baseNdjson)),
		descs,
		C.size_t(len(expectedStatements)),
		cBytesPtr(opts.LmsPubkey, &dummyPk),
		C.size_t(len(opts.LmsPubkey)),
		cBytesPtr(opts.LmsSignature, &dummySig),
		C.size_t(len(opts.LmsSignature)),
		&out,
	)
	if rc != 0 || out.admitted != 1 || out.npkg_version != 3 {
		code := "E_NPKG_V3_UNBOUND_STATEMENT"
		if rc != 0 {
			code = abiStatusCode(h, rc)
		}
		return nil, newErr(code, fmt.Sprintf("noble_stdlib_admit_npkg_v3 rejected .npkg v3 (status=%d)", int(rc)))
	}
	return &VerifiedAbiNpkgNld1Summary{
		Admitted:             true,
		NpkgVersion:          uint32(out.npkg_version),
		NpkgFlags:            uint32(out.npkg_flags),
		SymCount:             uint32(out.sym_count),
		BaseDeclCount:        uint32(out.base_decl_count),
		DeltaCheckedDecls:    uint32(out.delta_checked_decls),
		DeltaCheckedTheorems: uint32(out.delta_checked_theorems),
		DeltaCheckedDefs:     uint32(out.delta_checked_defs),
		ExecTextOff:          uint64(out.exec_text_off),
		ExecTextLen:          uint64(out.exec_text_len),
		StepsUsed:            uint64(out.steps_used),
		DeltaWireBytes:       uint64(out.delta_wire_bytes),
		SpecID:               copyCBytes32(out.spec_id),
		ContractID:           copyCBytes32(out.contract_id),
		AbiID:                copyCBytes32(out.abi_id),
		ExecTextBlake3:       copyCBytes32(out.exec_text_blake3),
		NpkgBlake3:           copyCBytes32(out.npkg_blake3),
		BaseClosureBlake3:    copyCBytes32(out.base_closure_blake3),
		DeltaPayloadBlake3:   copyCBytes32(out.delta_payload_blake3),
		TrustLevel:           "spec_verified_nld1",
		LeanProofReplayed:    true,
	}, nil
}

// OpenAdmitted admits an `.npkg` v3 package AND seals ONLY its host-ISA machine code through
// the single verified Rust `noble_npkg_open_admitted_v3` (`verify_npkg_v3_and_admit` +
// `SealPermit` + `OsExecMemoryPort`) choke point. Refuses any unadmitted, legacy, keyless,
// tampered, or dev-key package fail-closed.
func OpenAdmitted(
	npkgBytes, baseNdjson []byte,
	expectedStatements []ExpectedStatementBinding,
	opts OpenAdmittedOptions,
) (*AdmittedNpkgHandle, error) {
	if err := validateAdmitInputs(expectedStatements, opts); err != nil {
		return nil, err
	}
	h, err := loadVerifiedAbiHandle(opts.LibPath)
	if err != nil {
		return nil, err
	}
	descs, freeDescs := buildCExpectedStmtDescs(expectedStatements)
	defer freeDescs()

	var dummyNpkg, dummyBase, dummyPk, dummySig byte
	var rawHandle C.uint64_t
	var out C.noble_npkg_nld1_verify_out_t
	rc := C.noble_go_abi_call_open_admitted_v3(
		h,
		cBytesPtr(npkgBytes, &dummyNpkg),
		C.size_t(len(npkgBytes)),
		cBytesPtr(baseNdjson, &dummyBase),
		C.size_t(len(baseNdjson)),
		descs,
		C.size_t(len(expectedStatements)),
		cBytesPtr(opts.LmsPubkey, &dummyPk),
		C.size_t(len(opts.LmsPubkey)),
		cBytesPtr(opts.LmsSignature, &dummySig),
		C.size_t(len(opts.LmsSignature)),
		&rawHandle,
		&out,
	)
	if rc != 0 || out.admitted != 1 || out.npkg_version != 3 || rawHandle == 0 {
		if rc == 0 && rawHandle != 0 {
			_ = C.noble_go_abi_call_admitted_close_v3(h, rawHandle)
		}
		code := "E_NPKG_V3_UNBOUND_STATEMENT"
		if rc != 0 {
			code = abiStatusCode(h, rc)
		}
		return nil, newErr(code, fmt.Sprintf("noble_npkg_open_admitted_v3 rejected .npkg v3 (status=%d)", int(rc)))
	}
	return &AdmittedNpkgHandle{
		abi:      h,
		handleID: uint64(rawHandle),
		summary: VerifiedAbiNpkgNld1Summary{
			Admitted:             true,
			NpkgVersion:          uint32(out.npkg_version),
			NpkgFlags:            uint32(out.npkg_flags),
			SymCount:             uint32(out.sym_count),
			BaseDeclCount:        uint32(out.base_decl_count),
			DeltaCheckedDecls:    uint32(out.delta_checked_decls),
			DeltaCheckedTheorems: uint32(out.delta_checked_theorems),
			DeltaCheckedDefs:     uint32(out.delta_checked_defs),
			ExecTextOff:          uint64(out.exec_text_off),
			ExecTextLen:          uint64(out.exec_text_len),
			StepsUsed:            uint64(out.steps_used),
			DeltaWireBytes:       uint64(out.delta_wire_bytes),
			SpecID:               copyCBytes32(out.spec_id),
			ContractID:           copyCBytes32(out.contract_id),
			AbiID:                copyCBytes32(out.abi_id),
			ExecTextBlake3:       copyCBytes32(out.exec_text_blake3),
			NpkgBlake3:           copyCBytes32(out.npkg_blake3),
			BaseClosureBlake3:    copyCBytes32(out.base_closure_blake3),
			DeltaPayloadBlake3:   copyCBytes32(out.delta_payload_blake3),
			TrustLevel:           "spec_verified_nld1",
			LeanProofReplayed:    true,
		},
	}, nil
}
