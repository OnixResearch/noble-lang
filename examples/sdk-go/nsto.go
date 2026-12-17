// Pure-Go zero-dependency consumer SDK for Noble `NSTO` v1 store-linked artifacts.
//
// Honest Trust Boundary (matching docs/SCOPE_CARD.md and Vault #02 §7):
//   - TrustLevel == "authenticated_store_linked_code", LeanProofReplayed == false:
//     Verifies NSTO v1 framing, fixed-stride 8-byte W^X trampolines (zero indirect
//     0xFF/BR/BLR gadgets), strictly ascending disjoint function bodies, zero unverified
//     gap/tail bytes (<= 15 B), BLAKE3-256 content pins, and monotone hot-swap contract
//     subsumption (c_new <= c_old). Does NOT replay Lean 4.35 proof exports.
package noblenpkg

import (
	"bytes"
	"crypto/subtle"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"math"
	"os"
)

const (
	NstoVersion           uint32 = 1
	NstoHeaderSize        int    = 48
	NstoDepRecordSize     int    = 64
	NstoEntryRecordSize   int    = 64
	NstoTrampolineStride  uint32 = 8
	NstoCodeAlign         uint64 = 16
	NstoMaxEntries        uint32 = 4096
	NstoMaxDeps           uint32 = 64
	NstoMaxBaseSlots      int    = 64
	NstoMaxGapBytes       int    = 15
	NstoMaxFileBytes      uint64 = 64 * 1024 * 1024
	NstoPageSize          uint64 = 4096
	NstoIsaX86_64Baseline uint32 = 3
	NstoIsaAArch64Neon    uint32 = 4

	NstoHonestTrustLevel = "authenticated_store_linked_code"
	NstoHonestScopeNotice = "authenticated_store_linked_code ONLY (LeanProofReplayed=false): verifies NSTO v1 " +
		"structure, fixed-stride 8-byte trampolines (zero indirect gadgets), zero unverified " +
		"gap bytes, BLAKE3-256 content pins, and monotone hot-swap subsumption; does NOT " +
		"replay Lean 4.35 proof exports."
)

var (
	NstoMagic             = [8]byte{'N', 'S', 'T', 'O', 0x01, 0x00, 0x00, 0x00}
	NstoCodeBlake3Domain  = []byte("noble-nsto-code/v1\x00")
	NstoTableBlake3Domain = []byte("noble-nsto-base-table/v1\x00")
	nstoA64NopBytes       = [4]byte{0x1f, 0x20, 0x03, 0xd5}
	nstoA64Brk0Bytes      = [4]byte{0x00, 0x00, 0x20, 0xd4}

	nstoIsaWireIDToName = map[uint32]string{
		NstoIsaX86_64Baseline: "x86_64-baseline",
		NstoIsaAArch64Neon:    "aarch64-neon",
	}
)

// NstoDep describes one immutable O(artifacts) dependency record in an NSTO v1 header.
type NstoDep struct {
	DepArtifactBlake3 [32]byte
	DepAbiID          [32]byte
}

// NstoEntry describes one verified exported trampoline slot in an NSTO v1 artifact.
type NstoEntry struct {
	ContractID      [32]byte
	SlotIndex       uint32
	BodyOffset      uint32
	BodyLen         uint32
	StackBoundBytes uint32
	CapMask         uint64
}

// VerifiedNstoArtifact holds an authenticated, structurally verified NSTO v1 snapshot.
type VerifiedNstoArtifact struct {
	Version                   uint32
	IsaWireID                 uint32
	IsaName                   string
	CodeOffset                uint64
	CodeLen                   uint64
	Deps                      []NstoDep
	Entries                   []NstoEntry
	RxCode                    []byte
	CodeBlake3                [32]byte
	ArtifactBlake3            [32]byte
	TrustLevel                string
	LeanProofReplayed         bool
	Admitted                  bool
	IndependentKernelVerified bool
	UnverifiedTextBytes       uint64
	WxClean                   bool
	HonestScopeNotice         string
}

func (a *VerifiedNstoArtifact) EntryCount() int {
	return len(a.Entries)
}

func (a *VerifiedNstoArtifact) DepCount() int {
	return len(a.Deps)
}

func (a *VerifiedNstoArtifact) CodeBlake3Hex() string {
	return hex.EncodeToString(a.CodeBlake3[:])
}

func (a *VerifiedNstoArtifact) ArtifactBlake3Hex() string {
	return hex.EncodeToString(a.ArtifactBlake3[:])
}

// NstoPinOptions specifies optional content-addressed pins enforced during verification.
type NstoPinOptions struct {
	ExpectedArtifactBlake3Hex string
	ExpectedCodeBlake3Hex     string
	ExpectedIsaWireID         *uint32
}

func alignUp16U64(n uint64) uint64 {
	return (n + 15) &^ 15
}

func decodeLowerHex32Nsto(s, label string) ([32]byte, error) {
	var out [32]byte
	if len(s) != 64 {
		return out, newErr("E_NSTO_BAD_PIN_FORMAT", fmt.Sprintf("%s must be 64 lowercase hex chars", label))
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		if !((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')) {
			return out, newErr("E_NSTO_BAD_PIN_FORMAT", fmt.Sprintf("%s must be lowercase hex", label))
		}
	}
	raw, err := hex.DecodeString(s)
	if err != nil || len(raw) != 32 {
		return out, newErr("E_NSTO_BAD_PIN_FORMAT", fmt.Sprintf("%s invalid hex", label))
	}
	copy(out[:], raw)
	return out, nil
}

func validateNstoRxGap(isaWireID uint32, gap []byte, label string) error {
	if len(gap) > NstoMaxGapBytes {
		return newErr("E_NSTO_GAP_TOO_LARGE", fmt.Sprintf("%s length %d exceeds max %d", label, len(gap), NstoMaxGapBytes))
	}
	if len(gap) == 0 {
		return nil
	}
	if isaWireID == NstoIsaX86_64Baseline {
		for _, b := range gap {
			if b != 0xcc && b != 0x90 {
				return newErr("E_NSTO_UNVERIFIED_GAP_BYTES", fmt.Sprintf("x86_64 %s contains non-padding byte 0x%02x", label, b))
			}
		}
		return nil
	}
	if len(gap)%4 != 0 {
		return newErr("E_NSTO_A64_UNALIGNED", fmt.Sprintf("aarch64 %s length %d not 4-byte aligned", label, len(gap)))
	}
	for off := 0; off < len(gap); off += 4 {
		var w [4]byte
		copy(w[:], gap[off:off+4])
		if w != nstoA64NopBytes && w != nstoA64Brk0Bytes {
			return newErr("E_NSTO_UNVERIFIED_GAP_BYTES", fmt.Sprintf("aarch64 %s contains non-NOP/BRK word %x", label, w))
		}
	}
	return nil
}

func validateNstoTrampoline(isaWireID uint32, idx uint32, entry NstoEntry, rxCode []byte) error {
	slotOff := uint64(idx) * uint64(NstoTrampolineStride)
	tramp := rxCode[slotOff : slotOff+uint64(NstoTrampolineStride)]
	if isaWireID == NstoIsaX86_64Baseline {
		op := tramp[0]
		if op == 0xff {
			return newErr("E_NSTO_INDIRECT_GADGET_FORBIDDEN", fmt.Sprintf("x86_64 trampoline slot %d contains forbidden 0xFF indirect gadget", idx))
		}
		if op != 0xe9 {
			return newErr("E_NSTO_BAD_TRAMPOLINE_OPCODE", fmt.Sprintf("x86_64 trampoline slot %d opcode 0x%02x != 0xE9", idx, op))
		}
		expectedRel := int64(entry.BodyOffset) - int64(slotOff+5)
		if expectedRel <= 0 || expectedRel > math.MaxInt32 {
			return newErr("E_NSTO_BAD_TRAMPOLINE_TARGET", fmt.Sprintf("x86_64 trampoline slot %d expected rel32 %d out of range", idx, expectedRel))
		}
		actualRel := int32(binary.LittleEndian.Uint32(tramp[1:5]))
		if int64(actualRel) != expectedRel {
			return newErr("E_NSTO_BAD_TRAMPOLINE_TARGET", fmt.Sprintf("x86_64 trampoline slot %d rel32 %d != expected %d", idx, actualRel, expectedRel))
		}
		if tramp[5] != 0xcc || tramp[6] != 0xcc || tramp[7] != 0xcc {
			return newErr("E_NSTO_BAD_TRAMPOLINE_PAD", fmt.Sprintf("x86_64 trampoline slot %d pad != 0xCC x 3", idx))
		}
		return nil
	}

	insn := binary.LittleEndian.Uint32(tramp[0:4])
	masked := insn & 0xfffffc1f
	if masked == 0xd61f0000 || masked == 0xd63f0000 {
		return newErr("E_NSTO_INDIRECT_GADGET_FORBIDDEN", fmt.Sprintf("aarch64 trampoline slot %d contains forbidden BR/BLR indirect gadget", idx))
	}
	if (insn >> 26) != 0x05 {
		return newErr("E_NSTO_BAD_TRAMPOLINE_OPCODE", fmt.Sprintf("aarch64 trampoline slot %d opcode top6 0x%02x != 0x05", idx, insn>>26))
	}
	if uint64(entry.BodyOffset) <= slotOff {
		return newErr("E_NSTO_BAD_TRAMPOLINE_TARGET", fmt.Sprintf("aarch64 trampoline slot %d non-positive delta", idx))
	}
	delta := uint64(entry.BodyOffset) - slotOff
	if delta%4 != 0 || (delta>>2) >= (1<<25) {
		return newErr("E_NSTO_BAD_TRAMPOLINE_TARGET", fmt.Sprintf("aarch64 trampoline slot %d delta %d invalid for B imm26", idx, delta))
	}
	expectedInsn := uint32(0x14000000) | uint32(delta>>2)
	if insn != expectedInsn {
		return newErr("E_NSTO_BAD_TRAMPOLINE_TARGET", fmt.Sprintf("aarch64 trampoline slot %d insn 0x%08x != expected 0x%08x", idx, insn, expectedInsn))
	}
	var pad [4]byte
	copy(pad[:], tramp[4:8])
	if pad != nstoA64Brk0Bytes {
		return newErr("E_NSTO_BAD_TRAMPOLINE_PAD", fmt.Sprintf("aarch64 trampoline slot %d trailing word != BRK #0", idx))
	}
	return nil
}

// ParseAndVerifyNsto strictly parses and structurally verifies an NSTO v1 binary snapshot.
func ParseAndVerifyNsto(input []byte) (*VerifiedNstoArtifact, error) {
	// Single-read immutable snapshot copy.
	raw := make([]byte, len(input))
	copy(raw, input)

	totalLen := uint64(len(raw))
	if totalLen < uint64(NstoHeaderSize) {
		return nil, newErr("E_NSTO_TRUNCATED", fmt.Sprintf("NSTO buffer length %d < %d-byte header", totalLen, NstoHeaderSize))
	}
	if totalLen > NstoMaxFileBytes {
		return nil, newErr("E_NSTO_TOO_LARGE", fmt.Sprintf("NSTO buffer length %d exceeds max %d", totalLen, NstoMaxFileBytes))
	}
	if !bytes.Equal(raw[0:8], NstoMagic[:]) {
		return nil, newErr("E_NSTO_BAD_MAGIC", "invalid NSTO v1 magic")
	}

	version := binary.LittleEndian.Uint32(raw[8:12])
	flags := binary.LittleEndian.Uint32(raw[12:16])
	isaWireID := binary.LittleEndian.Uint32(raw[16:20])
	entryCount := binary.LittleEndian.Uint32(raw[20:24])
	depCount := binary.LittleEndian.Uint32(raw[24:28])
	trampolineStride := binary.LittleEndian.Uint32(raw[28:32])
	codeOffset := binary.LittleEndian.Uint64(raw[32:40])
	codeLen := binary.LittleEndian.Uint64(raw[40:48])

	if version != NstoVersion {
		return nil, newErr("E_NSTO_BAD_VERSION", fmt.Sprintf("unsupported NSTO version %d", version))
	}
	if flags != 0 {
		return nil, newErr("E_NSTO_BAD_FLAGS", fmt.Sprintf("non-zero NSTO flags 0x%08x", flags))
	}
	isaName, ok := nstoIsaWireIDToName[isaWireID]
	if !ok {
		return nil, newErr("E_NSTO_UNSUPPORTED_ISA", fmt.Sprintf("unsupported isa_wire_id %d", isaWireID))
	}
	if entryCount < 1 || entryCount > NstoMaxEntries {
		return nil, newErr("E_NSTO_BAD_ENTRY_COUNT", fmt.Sprintf("entry_count %d outside 1..=%d", entryCount, NstoMaxEntries))
	}
	if depCount > NstoMaxDeps {
		return nil, newErr("E_NSTO_BAD_DEP_COUNT", fmt.Sprintf("dep_count %d exceeds max %d", depCount, NstoMaxDeps))
	}
	if trampolineStride != NstoTrampolineStride {
		return nil, newErr("E_NSTO_BAD_TRAMPOLINE_STRIDE", fmt.Sprintf("trampoline_stride %d != %d", trampolineStride, NstoTrampolineStride))
	}

	depsOffset := uint64(NstoHeaderSize)
	entriesOffset := depsOffset + uint64(depCount)*uint64(NstoDepRecordSize)
	tableEnd := entriesOffset + uint64(entryCount)*uint64(NstoEntryRecordSize)
	expectedCodeOffset := alignUp16U64(tableEnd)

	if codeOffset > tableEnd &&
		codeOffset <= totalLen &&
		codeOffset%NstoCodeAlign == 0 &&
		codeLen <= totalLen-codeOffset &&
		codeOffset+codeLen == totalLen {
		for i := tableEnd; i < codeOffset; i++ {
			if raw[i] != 0 {
				return nil, newErr("E_NSTO_DIRTY_HEADER_GAP", "non-zero byte in header padding gap")
			}
		}
	}
	if codeOffset != expectedCodeOffset {
		return nil, newErr("E_NSTO_BAD_CODE_OFFSET", fmt.Sprintf("code_offset %d != expected %d", codeOffset, expectedCodeOffset))
	}
	if codeOffset > totalLen {
		return nil, newErr("E_NSTO_TRUNCATED", fmt.Sprintf("code_offset %d exceeds totalLen %d", codeOffset, totalLen))
	}

	remaining := totalLen - codeOffset
	if codeLen > remaining {
		return nil, newErr("E_NSTO_TRUNCATED", fmt.Sprintf("code_offset + code_len exceeds totalLen %d", totalLen))
	}
	if codeLen < remaining {
		return nil, newErr("E_NSTO_TRAILING_BYTES", fmt.Sprintf("trailing bytes after code image: %d extra byte(s)", remaining-codeLen))
	}

	trampLen := uint64(entryCount) * uint64(NstoTrampolineStride)
	if codeLen < trampLen || codeLen > math.MaxInt32 {
		return nil, newErr("E_NSTO_BAD_CODE_BOUNDS", fmt.Sprintf("code_len %d invalid (trampLen=%d)", codeLen, trampLen))
	}
	if isaWireID == NstoIsaAArch64Neon && codeLen%4 != 0 {
		return nil, newErr("E_NSTO_A64_UNALIGNED", fmt.Sprintf("aarch64 code_len %d not 4-byte aligned", codeLen))
	}

	for i := tableEnd; i < codeOffset; i++ {
		if raw[i] != 0 {
			return nil, newErr("E_NSTO_DIRTY_HEADER_GAP", "non-zero byte in header padding gap")
		}
	}

	deps := make([]NstoDep, depCount)
	for d := uint32(0); d < depCount; d++ {
		off := depsOffset + uint64(d)*uint64(NstoDepRecordSize)
		copy(deps[d].DepArtifactBlake3[:], raw[off:off+32])
		copy(deps[d].DepAbiID[:], raw[off+32:off+64])
	}

	rxCode := make([]byte, codeLen)
	copy(rxCode, raw[codeOffset:codeOffset+codeLen])

	entries := make([]NstoEntry, entryCount)
	seenContracts := make(map[[32]byte]struct{}, entryCount)
	prevEnd := trampLen

	for idx := uint32(0); idx < entryCount; idx++ {
		off := entriesOffset + uint64(idx)*uint64(NstoEntryRecordSize)
		var contractID [32]byte
		copy(contractID[:], raw[off:off+32])
		if _, dup := seenContracts[contractID]; dup {
			return nil, newErr("E_NSTO_DUPLICATE_CONTRACT_ID", fmt.Sprintf("duplicate contract_id at entry %d", idx))
		}
		seenContracts[contractID] = struct{}{}

		slotIndex := binary.LittleEndian.Uint32(raw[off+32 : off+36])
		bodyOffset := binary.LittleEndian.Uint32(raw[off+36 : off+40])
		bodyLen := binary.LittleEndian.Uint32(raw[off+40 : off+44])
		stackBoundBytes := binary.LittleEndian.Uint32(raw[off+44 : off+48])
		capMask := binary.LittleEndian.Uint64(raw[off+48 : off+56])
		reserved := binary.LittleEndian.Uint64(raw[off+56 : off+64])

		if slotIndex != idx {
			return nil, newErr("E_NSTO_BAD_SLOT_INDEX", fmt.Sprintf("entry %d has slot_index %d != %d", idx, slotIndex, idx))
		}
		if bodyLen == 0 {
			return nil, newErr("E_NSTO_EMPTY_BODY", fmt.Sprintf("entry %d has zero body_len", idx))
		}
		if reserved != 0 {
			return nil, newErr("E_NSTO_BAD_RESERVED", fmt.Sprintf("entry %d has non-zero reserved 0x%016x", idx, reserved))
		}
		if uint64(bodyOffset) < trampLen {
			return nil, newErr("E_NSTO_BODY_IN_TRAMPOLINES", fmt.Sprintf("entry %d body_offset %d < trampLen %d", idx, bodyOffset, trampLen))
		}
		if uint64(bodyOffset) < prevEnd {
			return nil, newErr("E_NSTO_BODY_OVERLAP_OR_UNSORTED", fmt.Sprintf("entry %d body_offset %d < prevEnd %d", idx, bodyOffset, prevEnd))
		}
		if uint64(bodyOffset) > codeLen || uint64(bodyLen) > codeLen-uint64(bodyOffset) {
			return nil, newErr("E_NSTO_BODY_OOB", fmt.Sprintf("entry %d body [%d..%d) exceeds codeLen %d", idx, bodyOffset, uint64(bodyOffset)+uint64(bodyLen), codeLen))
		}
		if isaWireID == NstoIsaAArch64Neon && (bodyOffset%4 != 0 || bodyLen%4 != 0) {
			return nil, newErr("E_NSTO_A64_UNALIGNED", fmt.Sprintf("aarch64 entry %d unaligned", idx))
		}

		if err := validateNstoRxGap(isaWireID, rxCode[prevEnd:bodyOffset], fmt.Sprintf("gap before entry %d", idx)); err != nil {
			return nil, err
		}
		prevEnd = uint64(bodyOffset) + uint64(bodyLen)

		entries[idx] = NstoEntry{
			ContractID:      contractID,
			SlotIndex:       slotIndex,
			BodyOffset:      bodyOffset,
			BodyLen:         bodyLen,
			StackBoundBytes: stackBoundBytes,
			CapMask:         capMask,
		}
	}

	if err := validateNstoRxGap(isaWireID, rxCode[prevEnd:codeLen], "tail gap"); err != nil {
		return nil, err
	}

	for idx, entry := range entries {
		if err := validateNstoTrampoline(isaWireID, uint32(idx), entry, rxCode); err != nil {
			return nil, err
		}
	}

	codeInput := make([]byte, len(NstoCodeBlake3Domain)+len(rxCode))
	copy(codeInput, NstoCodeBlake3Domain)
	copy(codeInput[len(NstoCodeBlake3Domain):], rxCode)
	codeB3 := Blake3_256(codeInput)
	artB3 := Blake3_256(raw)

	return &VerifiedNstoArtifact{
		Version:                   version,
		IsaWireID:                 isaWireID,
		IsaName:                   isaName,
		CodeOffset:                codeOffset,
		CodeLen:                   codeLen,
		Deps:                      deps,
		Entries:                   entries,
		RxCode:                    rxCode,
		CodeBlake3:                codeB3,
		ArtifactBlake3:            artB3,
		TrustLevel:                NstoHonestTrustLevel,
		LeanProofReplayed:         false,
		Admitted:                  false,
		IndependentKernelVerified: false,
		UnverifiedTextBytes:       0,
		WxClean:                   true,
		HonestScopeNotice:         NstoHonestScopeNotice,
	}, nil
}

func projectVerifiedNstoFromAbi(raw []byte, summary *VerifiedAbiNstoSummary) *VerifiedNstoArtifact {
	deps := make([]NstoDep, 0, summary.DepCount)
	for i := uint32(0); i < summary.DepCount; i++ {
		off := NstoHeaderSize + int(i)*NstoDepRecordSize
		var depArt, depAbi [32]byte
		copy(depArt[:], raw[off:off+32])
		copy(depAbi[:], raw[off+32:off+64])
		deps = append(deps, NstoDep{DepArtifactBlake3: depArt, DepAbiID: depAbi})
	}
	entriesStart := NstoHeaderSize + int(summary.DepCount)*NstoDepRecordSize
	entries := make([]NstoEntry, 0, summary.EntryCount)
	for i := uint32(0); i < summary.EntryCount; i++ {
		off := entriesStart + int(i)*NstoEntryRecordSize
		var cid [32]byte
		copy(cid[:], raw[off:off+32])
		entries = append(entries, NstoEntry{
			ContractID:      cid,
			SlotIndex:       binary.LittleEndian.Uint32(raw[off+32 : off+36]),
			BodyOffset:      binary.LittleEndian.Uint32(raw[off+36 : off+40]),
			BodyLen:         binary.LittleEndian.Uint32(raw[off+40 : off+44]),
			StackBoundBytes: binary.LittleEndian.Uint32(raw[off+44 : off+48]),
			CapMask:         binary.LittleEndian.Uint64(raw[off+48 : off+56]),
		})
	}
	rxCode := raw[int(summary.CodeOffset) : int(summary.CodeOffset)+int(summary.CodeLen)]
	return &VerifiedNstoArtifact{
		Version:                   summary.Version,
		IsaWireID:                 summary.IsaWireID,
		IsaName:                   summary.IsaName,
		CodeOffset:                summary.CodeOffset,
		CodeLen:                   summary.CodeLen,
		Deps:                      deps,
		Entries:                   entries,
		RxCode:                    rxCode,
		CodeBlake3:                summary.CodeBlake3,
		ArtifactBlake3:            summary.ArtifactBlake3,
		TrustLevel:                NstoHonestTrustLevel,
		LeanProofReplayed:         false,
		Admitted:                  false,
		IndependentKernelVerified: false,
		UnverifiedTextBytes:       0,
		WxClean:                   true,
		HonestScopeNotice:         NstoHonestScopeNotice,
	}
}

// VerifyNstoPinned verifies NSTO v1 structure and optional content-addressed BLAKE3/ISA pins.
// Delegates unconditionally to Verus-backed `libnoble_verify_abi` whenever available.
func VerifyNstoPinned(input []byte, opts NstoPinOptions) (*VerifiedNstoArtifact, error) {
	if os.Getenv("NOBLE_DISABLE_VERIFIED_ABI") != "1" {
		if abiPath := DiscoverVerifiedAbiLib(""); abiPath != "" {
			summary, err := VerifyNstoViaVerifiedAbi(input, opts, abiPath)
			if err != nil {
				return nil, err
			}
			return projectVerifiedNstoFromAbi(input, summary), nil
		}
	}
	art, err := ParseAndVerifyNsto(input)
	if err != nil {
		return nil, err
	}
	if opts.ExpectedIsaWireID != nil && art.IsaWireID != *opts.ExpectedIsaWireID {
		return nil, newErr("E_NSTO_ISA_MISMATCH", fmt.Sprintf("artifact isa_wire_id %d != expected %d", art.IsaWireID, *opts.ExpectedIsaWireID))
	}
	if opts.ExpectedArtifactBlake3Hex != "" {
		expArt, err := decodeLowerHex32Nsto(opts.ExpectedArtifactBlake3Hex, "expected_artifact_blake3")
		if err != nil {
			return nil, err
		}
		if subtle.ConstantTimeCompare(art.ArtifactBlake3[:], expArt[:]) != 1 {
			return nil, newErr("E_NSTO_ARTIFACT_PIN_MISMATCH", fmt.Sprintf("artifact_blake3 %s != pinned %s", art.ArtifactBlake3Hex(), opts.ExpectedArtifactBlake3Hex))
		}
	}
	if opts.ExpectedCodeBlake3Hex != "" {
		expCode, err := decodeLowerHex32Nsto(opts.ExpectedCodeBlake3Hex, "expected_code_blake3")
		if err != nil {
			return nil, err
		}
		if subtle.ConstantTimeCompare(art.CodeBlake3[:], expCode[:]) != 1 {
			return nil, newErr("E_NSTO_CODE_PIN_MISMATCH", fmt.Sprintf("code_blake3 %s != pinned %s", art.CodeBlake3Hex(), opts.ExpectedCodeBlake3Hex))
		}
	}
	return art, nil
}

// CheckNstoHotswapSubsumption enforces monotone hot-swap contract subsumption `c_new <= c_old`.
func CheckNstoHotswapSubsumption(oldArt, newArt *VerifiedNstoArtifact) error {
	if newArt.IsaWireID != oldArt.IsaWireID {
		return newErr("E_NSTO_HOTSWAP_ISA_MISMATCH", fmt.Sprintf("hot-swap isa_wire_id %d != old %d", newArt.IsaWireID, oldArt.IsaWireID))
	}
	if len(newArt.Entries) < len(oldArt.Entries) {
		return newErr("E_NSTO_HOTSWAP_ENTRY_SHRINK", fmt.Sprintf("hot-swap entry_count %d < old %d", len(newArt.Entries), len(oldArt.Entries)))
	}
	for idx := 0; idx < len(oldArt.Entries); idx++ {
		oldE := oldArt.Entries[idx]
		newE := newArt.Entries[idx]
		if subtle.ConstantTimeCompare(newE.ContractID[:], oldE.ContractID[:]) != 1 {
			return newErr("E_NSTO_HOTSWAP_CONTRACT_MISMATCH", fmt.Sprintf("hot-swap slot %d contract_id mismatch", idx))
		}
		if (newE.CapMask & ^oldE.CapMask) != 0 {
			return newErr("E_NSTO_HOTSWAP_CAP_ESCALATION", fmt.Sprintf("hot-swap slot %d cap_mask 0x%x escalates old 0x%x", idx, newE.CapMask, oldE.CapMask))
		}
		if newE.StackBoundBytes > oldE.StackBoundBytes {
			return newErr("E_NSTO_HOTSWAP_STACK_WIDENED", fmt.Sprintf("hot-swap slot %d stack_bound %d > old %d", idx, newE.StackBoundBytes, oldE.StackBoundBytes))
		}
	}
	return nil
}

// ---------------------------------------------------------------------------
// O(artifacts) ArtifactBaseTable (bounded MAX_BASE_SLOTS = 64, atomic hot-swap)
// ---------------------------------------------------------------------------

type nstoBaseSlot struct {
	artifact   *VerifiedNstoArtifact
	baseAddr   uint64
	generation uint64
}

// ArtifactBaseTable manages O(artifacts) store-linked NSTO base slots with monotone hot-swap.
type ArtifactBaseTable struct {
	slots        []nstoBaseSlot
	HotswapCount int
}

// NewArtifactBaseTable constructs an empty bounded ArtifactBaseTable.
func NewArtifactBaseTable() *ArtifactBaseTable {
	return &ArtifactBaseTable{
		slots: make([]nstoBaseSlot, 0, 8),
	}
}

func (t *ArtifactBaseTable) ArtifactCount() int {
	return len(t.slots)
}

func (t *ArtifactBaseTable) checkDisjoint(baseAddr, codeLen uint64) error {
	if baseAddr == 0 {
		return newErr("E_NSTO_INVALID_BASE_ADDR", "base address must be non-zero")
	}
	if baseAddr%NstoPageSize != 0 {
		return newErr("E_NSTO_UNALIGNED_BASE", fmt.Sprintf("base address 0x%x is not %d-byte page aligned", baseAddr, NstoPageSize))
	}
	if codeLen == 0 || baseAddr > math.MaxUint64-codeLen {
		return newErr("E_NSTO_INVALID_BASE_ADDR", fmt.Sprintf("invalid base range [0x%x, +0x%x)", baseAddr, codeLen))
	}
	newEnd := baseAddr + codeLen
	for i, s := range t.slots {
		sStart := s.baseAddr
		sEnd := sStart + s.artifact.CodeLen
		if baseAddr < sEnd && sStart < newEnd {
			return newErr("E_NSTO_OVERLAPPING_BASE_RANGE", fmt.Sprintf("base range overlaps existing slot %d", i))
		}
	}
	return nil
}

// RegisterArtifact verifies and registers an NSTO v1 artifact into one O(1) base slot.
// If baseAddr == 0, a deterministic non-overlapping 4 KiB-aligned synthetic base address is assigned.
func (t *ArtifactBaseTable) RegisterArtifact(nstoBytes []byte, opts NstoPinOptions, baseAddr uint64) (int, error) {
	if len(t.slots) >= NstoMaxBaseSlots {
		return -1, newErr("E_NSTO_TABLE_FULL", fmt.Sprintf("ArtifactBaseTable full (max %d artifacts)", NstoMaxBaseSlots))
	}
	art, err := VerifyNstoPinned(nstoBytes, opts)
	if err != nil {
		return -1, err
	}
	assignedBase := baseAddr
	if assignedBase == 0 {
		assignedBase = 0x10000000 + uint64(len(t.slots))*0x01000000
	}
	if err := t.checkDisjoint(assignedBase, art.CodeLen); err != nil {
		return -1, err
	}
	t.slots = append(t.slots, nstoBaseSlot{artifact: art, baseAddr: assignedBase, generation: 1})
	return len(t.slots) - 1, nil
}

func (t *ArtifactBaseTable) GetArtifact(depIdx int) (*VerifiedNstoArtifact, error) {
	if depIdx < 0 || depIdx >= len(t.slots) {
		return nil, newErr("E_NSTO_BAD_DEP_INDEX", fmt.Sprintf("depIdx %d out of bounds", depIdx))
	}
	return t.slots[depIdx].artifact, nil
}

func (t *ArtifactBaseTable) GetBaseAddr(depIdx int) (uint64, error) {
	if depIdx < 0 || depIdx >= len(t.slots) {
		return 0, newErr("E_NSTO_BAD_DEP_INDEX", fmt.Sprintf("depIdx %d out of bounds", depIdx))
	}
	return t.slots[depIdx].baseAddr, nil
}

func (t *ArtifactBaseTable) GetGeneration(depIdx int) (uint64, error) {
	if depIdx < 0 || depIdx >= len(t.slots) {
		return 0, newErr("E_NSTO_BAD_DEP_INDEX", fmt.Sprintf("depIdx %d out of bounds", depIdx))
	}
	return t.slots[depIdx].generation, nil
}

// ResolveSlotOffset returns the fixed-stride 8-byte trampoline offset (`slotIdx * 8`).
func (t *ArtifactBaseTable) ResolveSlotOffset(depIdx, slotIdx int) (uint64, error) {
	art, err := t.GetArtifact(depIdx)
	if err != nil {
		return 0, err
	}
	if slotIdx < 0 || slotIdx >= len(art.Entries) {
		return 0, newErr("E_NSTO_BAD_SLOT_LOOKUP", fmt.Sprintf("slotIdx %d >= entryCount %d for dep %d", slotIdx, len(art.Entries), depIdx))
	}
	return uint64(slotIdx) * uint64(NstoTrampolineStride), nil
}

// ResolveSlotAddress returns `base[depIdx] + slotIdx * 8`.
func (t *ArtifactBaseTable) ResolveSlotAddress(depIdx, slotIdx int) (uint64, error) {
	off, err := t.ResolveSlotOffset(depIdx, slotIdx)
	if err != nil {
		return 0, err
	}
	return t.slots[depIdx].baseAddr + off, nil
}

// HotSwapArtifact atomically replaces base[depIdx] after proving `c_new <= c_old`,
// 4 KiB page alignment, and pairwise VA disjointness against all active slots including retiring slot.
func (t *ArtifactBaseTable) HotSwapArtifact(depIdx int, newNstoBytes []byte, opts NstoPinOptions, newBaseAddr uint64) (*VerifiedNstoArtifact, error) {
	if depIdx < 0 || depIdx >= len(t.slots) {
		return nil, newErr("E_NSTO_BAD_DEP_INDEX", fmt.Sprintf("depIdx %d out of bounds", depIdx))
	}
	oldSlot := t.slots[depIdx]
	newArt, err := VerifyNstoPinned(newNstoBytes, opts)
	if err != nil {
		return nil, err
	}
	if err := CheckNstoHotswapSubsumption(oldSlot.artifact, newArt); err != nil {
		return nil, err
	}
	if oldSlot.generation == math.MaxUint64 {
		return nil, newErr("E_NSTO_GENERATION_OVERFLOW", "slot generation overflows u64")
	}
	assignedBase := newBaseAddr
	if assignedBase == 0 {
		assignedBase = oldSlot.baseAddr + 0x00100000
	}
	if err := t.checkDisjoint(assignedBase, newArt.CodeLen); err != nil {
		return nil, err
	}
	t.slots[depIdx] = nstoBaseSlot{
		artifact:   newArt,
		baseAddr:   assignedBase,
		generation: oldSlot.generation + 1,
	}
	t.HotswapCount++
	return newArt, nil
}

// TableBlake3 computes the canonical BLAKE3-256 digest matching `noble-verify-core::ArtifactBaseTableCore::table_blake3`.
func (t *ArtifactBaseTable) TableBlake3() [32]byte {
	if os.Getenv("NOBLE_DISABLE_VERIFIED_ABI") != "1" {
		if abiPath := DiscoverVerifiedAbiLib(""); abiPath != "" {
			if digest, err := ComputeBaseTableBlake3ViaVerifiedAbi(t, abiPath); err == nil {
				return digest
			}
		}
	}
	buf := make([]byte, 0, len(NstoTableBlake3Domain)+4+len(t.slots)*100)
	buf = append(buf, NstoTableBlake3Domain...)
	var tmp4 [4]byte
	var tmp8 [8]byte
	binary.LittleEndian.PutUint32(tmp4[:], uint32(len(t.slots)))
	buf = append(buf, tmp4[:]...)
	for depIdx, slot := range t.slots {
		binary.LittleEndian.PutUint32(tmp4[:], uint32(depIdx))
		buf = append(buf, tmp4[:]...)
		binary.LittleEndian.PutUint64(tmp8[:], slot.baseAddr)
		buf = append(buf, tmp8[:]...)
		binary.LittleEndian.PutUint64(tmp8[:], slot.artifact.CodeLen)
		buf = append(buf, tmp8[:]...)
		binary.LittleEndian.PutUint32(tmp4[:], uint32(len(slot.artifact.Entries)))
		buf = append(buf, tmp4[:]...)
		binary.LittleEndian.PutUint32(tmp4[:], slot.artifact.IsaWireID)
		buf = append(buf, tmp4[:]...)
		binary.LittleEndian.PutUint64(tmp8[:], slot.generation)
		buf = append(buf, tmp8[:]...)
		buf = append(buf, slot.artifact.ArtifactBlake3[:]...)
		buf = append(buf, slot.artifact.CodeBlake3[:]...)
	}
	return Blake3_256(buf)
}
