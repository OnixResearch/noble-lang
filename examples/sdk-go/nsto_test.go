package noblenpkg

import (
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"slices"
	"testing"
)

const (
	nstoConformanceVerifierID = "sdk-go"
	nstoConformanceSchema     = "noble-nsto-conformance-vectors/v1"
)

type nstoConformanceMutation struct {
	Kind     string `json:"kind"`
	Offset   int    `json:"offset"`
	Mask     byte   `json:"mask"`
	Len      int    `json:"len"`
	BytesHex string `json:"bytes_hex"`
}

type nstoConformanceVector struct {
	ID                     string                   `json:"id"`
	Category               string                   `json:"category"`
	Operation              string                   `json:"operation"`
	Description            string                   `json:"description"`
	NstoFile               string                   `json:"nsto_file"`
	BaseNstoFile           *string                  `json:"base_nsto_file"`
	Mutation               *nstoConformanceMutation `json:"mutation"`
	ExpectedArtifactBlake3 *string                  `json:"expected_artifact_blake3"`
	ExpectedCodeBlake3     *string                  `json:"expected_code_blake3"`
	ExpectedIsaWireID      *uint32                  `json:"expected_isa_wire_id"`
	ExpectedEntryCount     *int                     `json:"expected_entry_count"`
	ExpectedDepCount       *int                     `json:"expected_dep_count"`
	ExpectedAccept         bool                     `json:"expected_accept"`
	ExpectedErrorCode      *string                  `json:"expected_error_code"`
	ApplicableVerifiers    []string                 `json:"applicable_verifiers"`
	VerifierDivergences    map[string]any           `json:"verifier_divergences"`
}

type nstoConformanceSuite struct {
	Schema             string                  `json:"schema"`
	FixturesTotalBytes int                     `json:"fixtures_total_bytes"`
	KnownDivergences   []any                   `json:"known_divergences"`
	Vectors            []nstoConformanceVector `json:"vectors"`
}

func applyNstoConformanceMutation(t *testing.T, base []byte, mut *nstoConformanceMutation) []byte {
	t.Helper()
	if mut == nil {
		return base
	}
	switch mut.Kind {
	case "truncate":
		return append([]byte(nil), base[:mut.Len]...)
	case "append_hex":
		extra, err := hex.DecodeString(mut.BytesHex)
		if err != nil {
			t.Fatalf("invalid append_hex %q: %v", mut.BytesHex, err)
		}
		out := make([]byte, len(base)+len(extra))
		copy(out, base)
		copy(out[len(base):], extra)
		return out
	case "overwrite_hex":
		patch, err := hex.DecodeString(mut.BytesHex)
		if err != nil {
			t.Fatalf("invalid overwrite_hex %q: %v", mut.BytesHex, err)
		}
		out := append([]byte(nil), base...)
		copy(out[mut.Offset:mut.Offset+len(patch)], patch)
		return out
	case "xor_byte":
		out := append([]byte(nil), base...)
		out[mut.Offset] ^= mut.Mask
		return out
	default:
		t.Fatalf("unsupported NSTO mutation kind: %q", mut.Kind)
		return nil
	}
}

func assertNstoErrorCode(t *testing.T, err error, wantCode, label string) {
	t.Helper()
	if err == nil {
		t.Fatalf("%s: expected error %s, got nil", label, wantCode)
	}
	var nErr *Error
	if !errors.As(err, &nErr) {
		t.Fatalf("%s: expected *Error(%s), got %T (%v)", label, wantCode, err, err)
	}
	if nErr.Code != wantCode {
		t.Fatalf("%s: expected error code %s, got %s (%s)", label, wantCode, nErr.Code, nErr.Message)
	}
}

func TestNstoCanonicalConformanceV1(t *testing.T) {
	suiteRoot := filepath.Join("..", "..", "tests", "nsto-conformance-v1")
	suiteBytes, err := os.ReadFile(filepath.Join(suiteRoot, "conformance_vectors.json"))
	if err != nil {
		t.Fatalf("read conformance_vectors.json: %v", err)
	}
	var suite nstoConformanceSuite
	if err := json.Unmarshal(suiteBytes, &suite); err != nil {
		t.Fatalf("unmarshal conformance_vectors.json: %v", err)
	}
	if suite.Schema != nstoConformanceSchema {
		t.Fatalf("unexpected schema %q != %q", suite.Schema, nstoConformanceSchema)
	}
	if len(suite.KnownDivergences) != 0 {
		t.Fatalf("expected 0 known divergences, got %d", len(suite.KnownDivergences))
	}
	if suite.FixturesTotalBytes >= 16*1024 {
		t.Fatalf("fixtures_total_bytes %d >= 16 KB", suite.FixturesTotalBytes)
	}
	if len(suite.Vectors) != 40 {
		t.Fatalf("expected 40 vectors, got %d", len(suite.Vectors))
	}

	executed := 0
	for _, vec := range suite.Vectors {
		if !slices.Contains(vec.ApplicableVerifiers, nstoConformanceVerifierID) {
			continue
		}
		if len(vec.VerifierDivergences) != 0 {
			t.Fatalf("%s: unexpected verifier divergences: %v", vec.ID, vec.VerifierDivergences)
		}

		raw, err := os.ReadFile(filepath.Join(suiteRoot, vec.NstoFile))
		if err != nil {
			t.Fatalf("%s: read %s: %v", vec.ID, vec.NstoFile, err)
		}
		mutated := applyNstoConformanceMutation(t, raw, vec.Mutation)

		opts := NstoPinOptions{
			ExpectedIsaWireID: vec.ExpectedIsaWireID,
		}
		if vec.ExpectedArtifactBlake3 != nil {
			opts.ExpectedArtifactBlake3Hex = *vec.ExpectedArtifactBlake3
		}
		if vec.ExpectedCodeBlake3 != nil {
			opts.ExpectedCodeBlake3Hex = *vec.ExpectedCodeBlake3
		}

		var art *VerifiedNstoArtifact
		var runErr error

		switch vec.Operation {
		case "verify":
			art, runErr = VerifyNstoPinned(mutated, opts)
		case "hotswap":
			if vec.BaseNstoFile == nil {
				t.Fatalf("%s: hotswap vector missing base_nsto_file", vec.ID)
			}
			baseRaw, err := os.ReadFile(filepath.Join(suiteRoot, *vec.BaseNstoFile))
			if err != nil {
				t.Fatalf("%s: read base %s: %v", vec.ID, *vec.BaseNstoFile, err)
			}
			tbl := NewArtifactBaseTable()
			depIdx, err := tbl.RegisterArtifact(baseRaw, NstoPinOptions{}, 0)
			if err != nil {
				t.Fatalf("%s: register base artifact failed: %v", vec.ID, err)
			}
			art, runErr = tbl.HotSwapArtifact(depIdx, mutated, opts, 0)
		default:
			t.Fatalf("%s: unsupported operation %q", vec.ID, vec.Operation)
		}

		if vec.ExpectedAccept {
			if runErr != nil {
				t.Fatalf("%s: expected accept, got error: %v", vec.ID, runErr)
			}
			if art.TrustLevel != NstoHonestTrustLevel {
				t.Fatalf("%s: trust level %q != %q", vec.ID, art.TrustLevel, NstoHonestTrustLevel)
			}
			if art.LeanProofReplayed || art.Admitted || art.IndependentKernelVerified {
				t.Fatalf("%s: dishonest verification flags set", vec.ID)
			}
			if art.UnverifiedTextBytes != 0 || !art.WxClean {
				t.Fatalf("%s: unexpected unverified_text_bytes=%d wx_clean=%v", vec.ID, art.UnverifiedTextBytes, art.WxClean)
			}
			if vec.ExpectedIsaWireID != nil && art.IsaWireID != *vec.ExpectedIsaWireID {
				t.Fatalf("%s: isa %d != %d", vec.ID, art.IsaWireID, *vec.ExpectedIsaWireID)
			}
			if vec.ExpectedEntryCount != nil && art.EntryCount() != *vec.ExpectedEntryCount {
				t.Fatalf("%s: entryCount %d != %d", vec.ID, art.EntryCount(), *vec.ExpectedEntryCount)
			}
			if vec.ExpectedDepCount != nil && art.DepCount() != *vec.ExpectedDepCount {
				t.Fatalf("%s: depCount %d != %d", vec.ID, art.DepCount(), *vec.ExpectedDepCount)
			}
			if vec.ExpectedArtifactBlake3 != nil && art.ArtifactBlake3Hex() != *vec.ExpectedArtifactBlake3 {
				t.Fatalf("%s: artifact_blake3 %s != %s", vec.ID, art.ArtifactBlake3Hex(), *vec.ExpectedArtifactBlake3)
			}
			if vec.ExpectedCodeBlake3 != nil && art.CodeBlake3Hex() != *vec.ExpectedCodeBlake3 {
				t.Fatalf("%s: code_blake3 %s != %s", vec.ID, art.CodeBlake3Hex(), *vec.ExpectedCodeBlake3)
			}
		} else {
			if vec.ExpectedErrorCode == nil {
				t.Fatalf("%s: negative vector missing expected_error_code", vec.ID)
			}
			assertNstoErrorCode(t, runErr, *vec.ExpectedErrorCode, vec.ID)
		}
		executed++
	}

	if executed != len(suite.Vectors) {
		t.Fatalf("executed %d != total %d vectors", executed, len(suite.Vectors))
	}
	t.Logf("PASS: %d/%d canonical NSTO conformance v1 vectors passed in Go SDK with 0 divergences", executed, len(suite.Vectors))
}

func TestNstoArtifactBaseTableAndHotswapAtomicity(t *testing.T) {
	suiteRoot := filepath.Join("..", "..", "tests", "nsto-conformance-v1")
	v1Bytes, err := os.ReadFile(filepath.Join(suiteRoot, "fixtures", "x86_64_v1.nsto"))
	if err != nil {
		t.Fatalf("read v1 fixture: %v", err)
	}
	v2Bytes, err := os.ReadFile(filepath.Join(suiteRoot, "fixtures", "x86_64_v2_hotswap.nsto"))
	if err != nil {
		t.Fatalf("read v2 fixture: %v", err)
	}

	v1Art, err := ParseAndVerifyNsto(v1Bytes)
	if err != nil {
		t.Fatalf("parse v1: %v", err)
	}
	v2Art, err := ParseAndVerifyNsto(v2Bytes)
	if err != nil {
		t.Fatalf("parse v2: %v", err)
	}
	if v1Art.Entries[0].BodyOffset == v2Art.Entries[0].BodyOffset {
		t.Fatalf("expected shifted body_offset between v1 and v2")
	}

	tbl := NewArtifactBaseTable()
	dep0, err := tbl.RegisterArtifact(v1Bytes, NstoPinOptions{
		ExpectedArtifactBlake3Hex: v1Art.ArtifactBlake3Hex(),
		ExpectedCodeBlake3Hex:     v1Art.CodeBlake3Hex(),
	}, 0x20000000)
	if err != nil {
		t.Fatalf("register v1: %v", err)
	}
	if dep0 != 0 || tbl.ArtifactCount() != 1 {
		t.Fatalf("unexpected dep0=%d count=%d", dep0, tbl.ArtifactCount())
	}

	off0, err := tbl.ResolveSlotOffset(dep0, 0)
	if err != nil || off0 != 0 {
		t.Fatalf("ResolveSlotOffset(0,0) = %d, %v", off0, err)
	}
	off1, err := tbl.ResolveSlotOffset(dep0, 1)
	if err != nil || off1 != 8 {
		t.Fatalf("ResolveSlotOffset(0,1) = %d, %v", off1, err)
	}
	addr1, err := tbl.ResolveSlotAddress(dep0, 1)
	if err != nil || addr1 != 0x20000008 {
		t.Fatalf("ResolveSlotAddress(0,1) = 0x%x, %v", addr1, err)
	}

	_, err = tbl.ResolveSlotOffset(dep0, 2)
	assertNstoErrorCode(t, err, "E_NSTO_BAD_SLOT_LOOKUP", "oob_slot")

	// Reject non-4KiB-aligned base address on register & hot-swap.
	_, err = tbl.RegisterArtifact(v1Bytes, NstoPinOptions{}, 0x10000080)
	assertNstoErrorCode(t, err, "E_NSTO_UNALIGNED_BASE", "unaligned_base_register")

	_, err = tbl.RegisterArtifact(v1Bytes, NstoPinOptions{}, 0x20000010)
	assertNstoErrorCode(t, err, "E_NSTO_UNALIGNED_BASE", "unaligned_base_overlap")

	// Reject 4KiB-aligned overlapping base range.
	_, err = tbl.RegisterArtifact(v1Bytes, NstoPinOptions{}, 0x20000000)
	assertNstoErrorCode(t, err, "E_NSTO_OVERLAPPING_BASE_RANGE", "overlapping_base")

	digestBefore := tbl.TableBlake3()

	// Reject non-4KiB-aligned hot-swap target address.
	_, err = tbl.HotSwapArtifact(dep0, v2Bytes, NstoPinOptions{}, 0x21000080)
	assertNstoErrorCode(t, err, "E_NSTO_UNALIGNED_BASE", "hotswap_unaligned")

	// Reject hot-swap aliasing the retiring slot's own VA range.
	_, err = tbl.HotSwapArtifact(dep0, v2Bytes, NstoPinOptions{}, 0x20000000)
	assertNstoErrorCode(t, err, "E_NSTO_OVERLAPPING_BASE_RANGE", "hotswap_retiring_alias")
	if tbl.HotswapCount != 0 || tbl.TableBlake3() != digestBefore {
		t.Fatalf("failed aliasing/unaligned hot-swap mutated table state")
	}

	// Reject escalated hot-swap atomically (old slot untouched).
	capEscalated := append([]byte(nil), v2Bytes...)
	binary.LittleEndian.PutUint64(capEscalated[96:104], 0x0f)
	_, err = tbl.HotSwapArtifact(dep0, capEscalated, NstoPinOptions{}, 0x21000000)
	assertNstoErrorCode(t, err, "E_NSTO_HOTSWAP_CAP_ESCALATION", "cap_escalation")
	if tbl.HotswapCount != 0 || tbl.TableBlake3() != digestBefore {
		t.Fatalf("failed hot-swap mutated table state")
	}

	// Valid monotone hot-swap v1 -> v2 with shifted body offsets.
	swapped, err := tbl.HotSwapArtifact(dep0, v2Bytes, NstoPinOptions{
		ExpectedArtifactBlake3Hex: v2Art.ArtifactBlake3Hex(),
		ExpectedCodeBlake3Hex:     v2Art.CodeBlake3Hex(),
	}, 0x21000000)
	if err != nil {
		t.Fatalf("valid hot-swap failed: %v", err)
	}
	if swapped.EntryCount() != 3 || tbl.HotswapCount != 1 {
		t.Fatalf("unexpected swapped entryCount=%d hotswapCount=%d", swapped.EntryCount(), tbl.HotswapCount)
	}
	if gen, err := tbl.GetGeneration(dep0); err != nil || gen != 2 {
		t.Fatalf("expected generation 2 after hot-swap, got %d, %v", gen, err)
	}
	if tbl.TableBlake3() == digestBefore {
		t.Fatalf("expected TableBlake3 digest to change after hot-swap")
	}
	off2, err := tbl.ResolveSlotOffset(dep0, 2)
	if err != nil || off2 != 16 {
		t.Fatalf("ResolveSlotOffset(0,2) after swap = %d, %v", off2, err)
	}

	// Reverse hot-swap (3 -> 2 entries) rejected fail-closed.
	_, err = tbl.HotSwapArtifact(dep0, v1Bytes, NstoPinOptions{}, 0x22000000)
	assertNstoErrorCode(t, err, "E_NSTO_HOTSWAP_ENTRY_SHRINK", "reverse_shrink")

	// Fill up to NstoMaxBaseSlots (64) and reject 65th.
	for i := 1; i < NstoMaxBaseSlots; i++ {
		if _, err := tbl.RegisterArtifact(v1Bytes, NstoPinOptions{}, 0x30000000+uint64(i)*0x1000); err != nil {
			t.Fatalf("register slot %d failed: %v", i, err)
		}
	}
	_, err = tbl.RegisterArtifact(v1Bytes, NstoPinOptions{}, 0x40000000)
	assertNstoErrorCode(t, err, "E_NSTO_TABLE_FULL", "table_full")
}

func TestNstoCanonicalTableBlake3Golden(t *testing.T) {
	suiteRoot := filepath.Join("..", "..", "tests", "nsto-conformance-v1", "fixtures")
	x86V1, err := os.ReadFile(filepath.Join(suiteRoot, "x86_64_v1.nsto"))
	if err != nil {
		t.Fatalf("read x86_64_v1.nsto: %v", err)
	}
	x86V2, err := os.ReadFile(filepath.Join(suiteRoot, "x86_64_v2_hotswap.nsto"))
	if err != nil {
		t.Fatalf("read x86_64_v2_hotswap.nsto: %v", err)
	}
	a64V1, err := os.ReadFile(filepath.Join(suiteRoot, "aarch64_v1.nsto"))
	if err != nil {
		t.Fatalf("read aarch64_v1.nsto: %v", err)
	}

	const expectedGoldenV1 = "50350b720682e632f276ecee9b34d2e1593a0af6d07f85044a1d043484c0e947"
	const expectedGoldenV2 = "8b457ec4334a3f6139ddc970c9968d1d5fe25f12817386b24d4e815f5540c720"

	tbl := NewArtifactBaseTable()
	d0, err := tbl.RegisterArtifact(x86V1, NstoPinOptions{}, 0x10000000)
	if err != nil || d0 != 0 {
		t.Fatalf("register d0: %d, %v", d0, err)
	}
	d1, err := tbl.RegisterArtifact(a64V1, NstoPinOptions{}, 0x11000000)
	if err != nil || d1 != 1 {
		t.Fatalf("register d1: %d, %v", d1, err)
	}
	b3V1 := tbl.TableBlake3()
	if got := hex.EncodeToString(b3V1[:]); got != expectedGoldenV1 {
		t.Fatalf("golden v1 table_blake3 mismatch:\n got:  %s\n want: %s", got, expectedGoldenV1)
	}

	if _, err := tbl.HotSwapArtifact(0, x86V2, NstoPinOptions{}, 0x12000000); err != nil {
		t.Fatalf("hot-swap d0: %v", err)
	}
	if gen, err := tbl.GetGeneration(0); err != nil || gen != 2 {
		t.Fatalf("expected generation 2 for slot 0, got %d, %v", gen, err)
	}
	if gen, err := tbl.GetGeneration(1); err != nil || gen != 1 {
		t.Fatalf("expected generation 1 for slot 1, got %d, %v", gen, err)
	}
	b3V2 := tbl.TableBlake3()
	if got := hex.EncodeToString(b3V2[:]); got != expectedGoldenV2 {
		t.Fatalf("golden v2 table_blake3 mismatch:\n got:  %s\n want: %s", got, expectedGoldenV2)
	}
}

func TestNstoVerifiedAbiBridgeParityAll40VectorsAndGoldenTable(t *testing.T) {
	libPath := DiscoverVerifiedAbiLib("")
	if libPath == "" {
		t.Skip("libnoble_verify_abi not built")
	}
	suiteRoot := filepath.Join("..", "..", "tests", "nsto-conformance-v1")
	suiteBytes, err := os.ReadFile(filepath.Join(suiteRoot, "conformance_vectors.json"))
	if err != nil {
		t.Fatalf("read conformance_vectors.json: %v", err)
	}
	var suite nstoConformanceSuite
	if err := json.Unmarshal(suiteBytes, &suite); err != nil {
		t.Fatalf("unmarshal conformance_vectors.json: %v", err)
	}
	if len(suite.Vectors) != 40 {
		t.Fatalf("expected 40 vectors, got %d", len(suite.Vectors))
	}
	for _, vec := range suite.Vectors {
		raw, err := os.ReadFile(filepath.Join(suiteRoot, vec.NstoFile))
		if err != nil {
			t.Fatalf("%s: read %s: %v", vec.ID, vec.NstoFile, err)
		}
		mutated := applyNstoConformanceMutation(t, raw, vec.Mutation)
		opts := NstoPinOptions{ExpectedIsaWireID: vec.ExpectedIsaWireID}
		if vec.ExpectedArtifactBlake3 != nil {
			opts.ExpectedArtifactBlake3Hex = *vec.ExpectedArtifactBlake3
		}
		if vec.ExpectedCodeBlake3 != nil {
			opts.ExpectedCodeBlake3Hex = *vec.ExpectedCodeBlake3
		}
		var sum *VerifiedAbiNstoSummary
		var runErr error
		if vec.Operation == "verify" {
			sum, runErr = VerifyNstoViaVerifiedAbi(mutated, opts, libPath)
		} else {
			baseRaw, err := os.ReadFile(filepath.Join(suiteRoot, *vec.BaseNstoFile))
			if err != nil {
				t.Fatalf("%s: read base: %v", vec.ID, err)
			}
			sum, runErr = VerifyHotswapSubsumptionViaVerifiedAbi(baseRaw, mutated, libPath)
		}
		if vec.ExpectedAccept {
			if runErr != nil {
				t.Fatalf("%s: ABI rejected valid NSTO vector: %v", vec.ID, runErr)
			}
			if vec.ExpectedArtifactBlake3 != nil && hex.EncodeToString(sum.ArtifactBlake3[:]) != *vec.ExpectedArtifactBlake3 {
				t.Fatalf("%s: ABI artifact_blake3 mismatch", vec.ID)
			}
			if vec.ExpectedCodeBlake3 != nil && hex.EncodeToString(sum.CodeBlake3[:]) != *vec.ExpectedCodeBlake3 {
				t.Fatalf("%s: ABI code_blake3 mismatch", vec.ID)
			}
		} else {
			assertNstoErrorCode(t, runErr, *vec.ExpectedErrorCode, vec.ID)
		}
	}

	// Golden base-table BLAKE3 parity via libnoble_verify_abi.
	x86V1, err := os.ReadFile(filepath.Join(suiteRoot, "fixtures", "x86_64_v1.nsto"))
	if err != nil {
		t.Fatalf("read x86_64_v1.nsto: %v", err)
	}
	a64V1, err := os.ReadFile(filepath.Join(suiteRoot, "fixtures", "aarch64_v1.nsto"))
	if err != nil {
		t.Fatalf("read aarch64_v1.nsto: %v", err)
	}
	tbl := NewArtifactBaseTable()
	if _, err := tbl.RegisterArtifact(x86V1, NstoPinOptions{}, 0x10000000); err != nil {
		t.Fatalf("register x86: %v", err)
	}
	if _, err := tbl.RegisterArtifact(a64V1, NstoPinOptions{}, 0x11000000); err != nil {
		t.Fatalf("register a64: %v", err)
	}
	abiDigest, err := ComputeBaseTableBlake3ViaVerifiedAbi(tbl, libPath)
	if err != nil {
		t.Fatalf("ComputeBaseTableBlake3ViaVerifiedAbi: %v", err)
	}
	const expectedGoldenV1 = "50350b720682e632f276ecee9b34d2e1593a0af6d07f85044a1d043484c0e947"
	if got := hex.EncodeToString(abiDigest[:]); got != expectedGoldenV1 {
		t.Fatalf("ABI golden v1 table_blake3 mismatch: got %s want %s", got, expectedGoldenV1)
	}
}
