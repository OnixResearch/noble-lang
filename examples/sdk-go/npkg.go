// Package noblenpkg implements a zero-dependency Go consumer SDK for Noble `.npkg` v1/v2
// containers, `NFAT` multi-ISA slices, and `noble-pinned-spec-manifest/v2` keyless pins.
//
// Honest Trust Boundary (matching docs/SCOPE_CARD.md and Vault #37):
//   - TrustLevel == "authenticated_pinned_code", LeanProofReplayed == false:
//     Authenticates container geometry, zero-padding gaps, all 6 section BLAKE3-256 digests,
//     NFAT multi-ISA slices, and exact symbol code/offset pins against an out-of-band v2
//     manifest. Does NOT replay Lean 4.35 proof exports.
package noblenpkg

import (
	"bytes"
	"crypto/subtle"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"math/bits"
	"sort"
	"strings"
	"unicode/utf8"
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
	NfatPayloadMagic = [8]byte{'N', 'F', 'A', 'T', 0x01, 0x00, 0x00, 0x00}

	isaWireIDToName = map[uint32]string{
		1: "x86_64-avx512vl",
		2: "x86_64-avx2",
		3: "x86_64-baseline",
		4: "aarch64-neon",
		5: "wasm32",
	}
	isaNameToWireID = map[string]uint32{
		"x86_64-avx512vl": 1,
		"x86_64-avx2":     2,
		"x86_64-baseline": 3,
		"aarch64-neon":    4,
		"wasm32":          5,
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
	MetadataBytes   []byte
	WitnessBytes    []byte
	Symbols         []Symbol
	FatSlices       []FatSlice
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
	if err := validateNpkgMetadataJSON(metadataSlice, specID, contractID, abiID); err != nil {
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
		MetadataBytes:  metadataSlice,
		WitnessBytes:   witnessSlice,
		Symbols:        symbols,
		FatSlices:      fatSlices,
	}, nil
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

func validateNpkgMetadataJSON(metadataSlice []byte, specID, contractID, abiID [32]byte) error {
	if !utf8.Valid(metadataSlice) {
		return newErr("E_NPKG_INVALID_METADATA", "metadata section is not valid UTF-8")
	}
	if err := rejectDuplicateJSONKeysWithCodes(metadataSlice, "E_NPKG_METADATA_DUPLICATE_KEY", "E_NPKG_INVALID_METADATA"); err != nil {
		return err
	}
	trimmed := bytes.TrimSpace(metadataSlice)
	if len(trimmed) == 0 || trimmed[0] != '{' {
		return newErr("E_NPKG_INVALID_METADATA", "metadata JSON root must be an object")
	}
	var fields map[string]json.RawMessage
	if err := json.Unmarshal(metadataSlice, &fields); err != nil {
		return newErr("E_NPKG_INVALID_METADATA", fmt.Sprintf("metadata JSON decode error: %v", err))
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
			return newErr("E_NPKG_INVALID_METADATA", fmt.Sprintf("metadata missing required `%s` field", chk.name))
		}
		var s string
		if err := json.Unmarshal(rawVal, &s); err != nil {
			return newErr("E_NPKG_METADATA_ID_MISMATCH", fmt.Sprintf("metadata `%s` must be a string", chk.name))
		}
		parsed, err := decodeLowerHex32WithCode(s, "metadata."+chk.name, "E_NPKG_METADATA_ID_MISMATCH")
		if err != nil {
			return err
		}
		if !ctEq32(parsed, chk.want) {
			return newErr("E_NPKG_METADATA_ID_MISMATCH", fmt.Sprintf("metadata `%s` disagrees with .npkg header", chk.name))
		}
	}
	if rawTV, ok := fields["text_vaddr"]; ok && string(bytes.TrimSpace(rawTV)) != "null" {
		var tv uint64
		if err := json.Unmarshal(rawTV, &tv); err != nil {
			return newErr("E_NPKG_INVALID_METADATA", "metadata `text_vaddr` must be an unsigned integer")
		}
	}
	return nil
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
func VerifyWithPinnedManifest(npkgBytes []byte, manifestJSON []byte, targetIsa string) (*AuthenticatedPackage, error) {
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
	if pkg.IsFatMultiIsa {
		if targetIsa == "" {
			return nil, newErr("E_NPKG_TARGET_ISA_REQUIRED", "fat multi-ISA .npkg requires an explicit targetIsa for pinned-manifest verification")
		}
		selectedSlice, ok := pkg.SelectIsaSlice([]string{targetIsa})
		if !ok {
			return nil, newErr("E_NPKG_ISA_SLICE_NOT_FOUND", fmt.Sprintf("fat multi-ISA .npkg does not contain NFAT slice for targetIsa `%s`", targetIsa))
		}
		expectedSoB3 = selectedSlice.ArtifactBlake3
	} else if targetIsa != "" {
		if len(pkg.Symbols) == 0 {
			return nil, newErr("E_NPKG_ISA_SLICE_NOT_FOUND", fmt.Sprintf("single-ISA .npkg does not match requested targetIsa `%s`", targetIsa))
		}
		for _, s := range pkg.Symbols {
			if s.Isa != targetIsa {
				return nil, newErr("E_NPKG_ISA_SLICE_NOT_FOUND", fmt.Sprintf("single-ISA .npkg does not match requested targetIsa `%s`", targetIsa))
			}
		}
	}

	selectedByName := make(map[string]Symbol, len(parsed.Symbols))
	selectedCount := 0
	for _, s := range pkg.Symbols {
		if targetIsa == "" || s.Isa == targetIsa {
			selectedCount++
			if _, ok := parsed.Symbols[s.Name]; !ok {
				return nil, newErr("E_NPKG_PINNED_SPEC_MISSING", fmt.Sprintf("exported .npkg symbol `%s` is missing from pinned spec manifest", s.Name))
			}
			selectedByName[s.Name] = s
		}
	}
	if selectedCount != len(parsed.Symbols) {
		return nil, newErr("E_NPKG_PINNED_SPEC_MISSING", fmt.Sprintf(".npkg exports %d symbol(s) for isa=%s but manifest pins %d (exact symbol-set bijection required)", selectedCount, targetIsa, len(parsed.Symbols)))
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
