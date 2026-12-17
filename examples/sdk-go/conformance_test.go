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
	conformanceVerifierID = "sdk-go"
	conformanceSchema     = "noble-npkg-conformance-vectors/v1"
)

type conformanceMutation struct {
	Kind           string `json:"kind"`
	Offset         int    `json:"offset"`
	Mask           byte   `json:"mask"`
	Len            int    `json:"len"`
	BytesHex       string `json:"bytes_hex"`
	MetadataJSON   string `json:"metadata_json"`
	SliceIndex     int    `json:"slice_index"`
	SliceRelOffset int    `json:"slice_rel_offset"`
}

type conformanceVector struct {
	ID                   string                `json:"id"`
	Category             string                `json:"category"`
	Description          string                `json:"description"`
	NpkgFile             string                `json:"npkg_file"`
	ManifestFile         string                `json:"manifest_file"`
	TargetIsa            *string               `json:"target_isa"`
	Mutation             *conformanceMutation  `json:"mutation"`
	PostAuthLookupSymbol *string               `json:"post_auth_lookup_symbol"`
	ExpectedAccept       bool                  `json:"expected_accept"`
	ApplicableVerifiers  []string              `json:"applicable_verifiers"`
	ExpectedErrorClass   *string               `json:"expected_error_class"`
	VerifierDivergences  map[string]any        `json:"verifier_divergences"`
}

type conformanceSuite struct {
	Schema           string              `json:"schema"`
	KnownDivergences []any               `json:"known_divergences"`
	Vectors          []conformanceVector `json:"vectors"`
}

var goErrorClassToCodes = map[string][]string{
	"section_hash_mismatch":     {"E_NPKG_SECTION_HASH_MISMATCH"},
	"header_hash_mismatch":      {"E_NPKG_HEADER_HASH_MISMATCH"},
	"slice_hash_mismatch":       {"E_NPKG_SLICE_HASH_MISMATCH"},
	"v1_manifest_rejected":      {"E_NPKG_PINNED_SPEC_V1_REJECTED"},
	"symbol_bijection_mismatch": {"E_NPKG_PINNED_SPEC_MISSING"},
	"pin_offset_mismatch":       {"E_NPKG_PIN_OFFSET_MISMATCH"},
	"pin_artifact_mismatch":     {"E_NPKG_PIN_MISMATCH"},
	"pin_spec_id_mismatch":      {"E_NPKG_PIN_MISMATCH"},
	"target_isa_required":       {"E_NPKG_TARGET_ISA_REQUIRED"},
	"isa_slice_not_found":       {"E_NPKG_ISA_SLICE_NOT_FOUND"},
	"unpinned_symbol_lookup":    {"E_NPKG_UNPINNED_SYMBOL"},
	"witness_missing":           {"E_NPKG_WITNESS_MISSING"},
	"unexpected_witness":        {"E_NPKG_UNEXPECTED_WITNESS"},
	"witness_hash_mismatch":     {"E_NPKG_WITNESS_HASH_MISMATCH"},
	"duplicate_json_key":        {"E_NPKG_MANIFEST_DUPLICATE_KEY", "E_NPKG_METADATA_DUPLICATE_KEY", "E_NPKG_WITNESS_DUPLICATE_KEY"},
	"metadata_id_mismatch":      {"E_NPKG_METADATA_ID_MISMATCH"},
	"invalid_metadata":          {"E_NPKG_INVALID_METADATA"},
	"too_short":                 {"E_NPKG_TOO_SHORT"},
	"length_mismatch":           {"E_NPKG_LENGTH_MISMATCH"},
	"bad_magic":                 {"E_NPKG_BAD_MAGIC"},
	"padding_tamper":            {"E_NPKG_PADDING_TAMPER"},
	"invalid_elf_slice":         {"E_NPKG_ELF_HEADER", "E_NPKG_ELF_INVALID"},
	"exec_text_mismatch":        {"E_NPKG_EXEC_TEXT_MISMATCH"},
	"duplicate_isa_profile":     {"E_NPKG_DUPLICATE_ISA"},
	"overlap":                   {"E_NPKG_OVERLAP"},
	"unaligned_section":         {"E_NPKG_UNALIGNED_SECTION"},
	"invalid_fat":               {"E_NPKG_INVALID_FAT"},
	"flag_mismatch":             {"E_NPKG_FLAG_MISMATCH"},
	"nonzero_reserved":          {"E_NPKG_NONZERO_RESERVED"},
}

func applyConformanceMutation(t *testing.T, base []byte, mut *conformanceMutation, id string) []byte {
	t.Helper()
	if mut == nil {
		return base
	}
	buf := append([]byte(nil), base...)
	switch mut.Kind {
	case "xor_byte":
		buf[mut.Offset] ^= mut.Mask
		return buf
	case "xor_byte_rehash_outer_payload":
		buf[mut.Offset] ^= mut.Mask
		payOff := int(binary.LittleEndian.Uint64(buf[176:184]))
		payLen := int(binary.LittleEndian.Uint64(buf[184:192]))
		payB3 := Blake3_256(buf[payOff : payOff+payLen])
		copy(buf[112:144], payB3[:])
		copy(buf[320:352], payB3[:])
		hdrB3 := Blake3_256(buf[:NpkgHeaderHashCovered])
		copy(buf[480:512], hdrB3[:])
		return buf
	case "overwrite_metadata_rehash":
		metaOff := int(binary.LittleEndian.Uint64(buf[160:168]))
		metaLen := int(binary.LittleEndian.Uint64(buf[168:176]))
		replacement := []byte(mut.MetadataJSON)
		if len(replacement) > metaLen {
			t.Fatalf("%s: replacement metadata (%d B) exceeds section (%d B)", id, len(replacement), metaLen)
		}
		padded := make([]byte, metaLen)
		for i := range padded {
			padded[i] = ' '
		}
		copy(padded, replacement)
		copy(buf[metaOff:metaOff+metaLen], padded)
		metaB3 := Blake3_256(padded)
		copy(buf[288:320], metaB3[:])
		hdrB3 := Blake3_256(buf[:NpkgHeaderHashCovered])
		copy(buf[480:512], hdrB3[:])
		return buf
	case "truncate":
		return buf[:mut.Len]
	case "append_hex":
		extra, err := hex.DecodeString(mut.BytesHex)
		if err != nil {
			t.Fatalf("%s: decode append_hex: %v", id, err)
		}
		return append(buf, extra...)
	case "overwrite_hex":
		patch, err := hex.DecodeString(mut.BytesHex)
		if err != nil {
			t.Fatalf("%s: decode overwrite_hex: %v", id, err)
		}
		copy(buf[mut.Offset:mut.Offset+len(patch)], patch)
		return buf
	case "xor_header_rehash":
		buf[mut.Offset] ^= mut.Mask
		hdrB3 := Blake3_256(buf[:NpkgHeaderHashCovered])
		copy(buf[480:512], hdrB3[:])
		return buf
	case "overwrite_hex_rehash_outer_payload":
		patch, err := hex.DecodeString(mut.BytesHex)
		if err != nil {
			t.Fatalf("%s: decode overwrite_hex_rehash_outer_payload: %v", id, err)
		}
		copy(buf[mut.Offset:mut.Offset+len(patch)], patch)
		payOff := int(binary.LittleEndian.Uint64(buf[176:184]))
		payLen := int(binary.LittleEndian.Uint64(buf[184:192]))
		payB3 := Blake3_256(buf[payOff : payOff+payLen])
		copy(buf[112:144], payB3[:])
		copy(buf[320:352], payB3[:])
		hdrB3 := Blake3_256(buf[:NpkgHeaderHashCovered])
		copy(buf[480:512], hdrB3[:])
		return buf
	case "overwrite_nfat_slice_hex_rehash":
		patch, err := hex.DecodeString(mut.BytesHex)
		if err != nil {
			t.Fatalf("%s: decode overwrite_nfat_slice_hex_rehash: %v", id, err)
		}
		payOff := int(binary.LittleEndian.Uint64(buf[176:184]))
		payLen := int(binary.LittleEndian.Uint64(buf[184:192]))
		rec := payOff + 16 + mut.SliceIndex*64
		sOff := int(binary.LittleEndian.Uint64(buf[rec+8 : rec+16]))
		sLen := int(binary.LittleEndian.Uint64(buf[rec+16 : rec+24]))
		absOff := payOff + sOff + mut.SliceRelOffset
		copy(buf[absOff:absOff+len(patch)], patch)
		sB3 := Blake3_256(buf[payOff+sOff : payOff+sOff+sLen])
		copy(buf[rec+32:rec+64], sB3[:])
		payB3 := Blake3_256(buf[payOff : payOff+payLen])
		copy(buf[112:144], payB3[:])
		copy(buf[320:352], payB3[:])
		hdrB3 := Blake3_256(buf[:NpkgHeaderHashCovered])
		copy(buf[480:512], hdrB3[:])
		return buf
	default:
		t.Fatalf("%s: unsupported mutation kind %q", id, mut.Kind)
		return nil
	}
}

func assertGoErrorClass(t *testing.T, vecID string, gotErr error, class string) {
	t.Helper()
	wantCodes, ok := goErrorClassToCodes[class]
	if !ok {
		t.Fatalf("%s: unknown error class %q", vecID, class)
	}
	var nerr *Error
	if !errors.As(gotErr, &nerr) {
		t.Fatalf("%s: expected *Error for class %q, got %v", vecID, class, gotErr)
	}
	if !slices.Contains(wantCodes, nerr.Code) {
		t.Fatalf("%s: got code %s (%s), want one of %v", vecID, nerr.Code, nerr.Message, wantCodes)
	}
}

func TestCanonicalNpkgConformanceV1Go(t *testing.T) {
	suiteRoot := filepath.Join("..", "..", "tests", "npkg-conformance-v1")
	raw, err := os.ReadFile(filepath.Join(suiteRoot, "conformance_vectors.json"))
	if err != nil {
		t.Fatalf("read conformance_vectors.json: %v", err)
	}
	var suite conformanceSuite
	if err := json.Unmarshal(raw, &suite); err != nil {
		t.Fatalf("unmarshal conformance_vectors.json: %v", err)
	}
	if suite.Schema != conformanceSchema {
		t.Fatalf("unexpected schema %q (want %q)", suite.Schema, conformanceSchema)
	}
	if len(suite.KnownDivergences) != 0 {
		t.Fatalf("Wave 52 zero-divergence ratchet: expected 0 known_divergences, got %d", len(suite.KnownDivergences))
	}
	if len(suite.Vectors) < 40 {
		t.Fatalf("expected >= 40 conformance vectors, got %d", len(suite.Vectors))
	}

	applicableRan := 0

	for _, vec := range suite.Vectors {
		if len(vec.VerifierDivergences) != 0 {
			t.Fatalf("%s: zero-divergence ratchet requires empty verifier_divergences", vec.ID)
		}
		if !slices.Contains(vec.ApplicableVerifiers, conformanceVerifierID) {
			t.Fatalf("%s: every vector must apply directly to %s", vec.ID, conformanceVerifierID)
		}

		baseBytes, err := os.ReadFile(filepath.Join(suiteRoot, vec.NpkgFile))
		if err != nil {
			t.Fatalf("%s: read npkg fixture: %v", vec.ID, err)
		}
		npkgBytes := applyConformanceMutation(t, baseBytes, vec.Mutation, vec.ID)
		manifestBytes, err := os.ReadFile(filepath.Join(suiteRoot, vec.ManifestFile))
		if err != nil {
			t.Fatalf("%s: read manifest: %v", vec.ID, err)
		}
		targetIsa := ""
		if vec.TargetIsa != nil {
			targetIsa = *vec.TargetIsa
		}

		applicableRan++
		auth, verifyErr := VerifyWithPinnedManifest(npkgBytes, manifestBytes, targetIsa)
		if vec.ExpectedAccept {
			if verifyErr != nil {
				t.Fatalf("%s: sdk-go unexpectedly rejected valid vector: %v", vec.ID, verifyErr)
			}
			if auth.TrustLevel != HonestTrustLevel {
				t.Fatalf("%s: unexpected TrustLevel %q", vec.ID, auth.TrustLevel)
			}
			if auth.LeanProofReplayed {
				t.Fatalf("%s: LeanProofReplayed must be false", vec.ID)
			}
			if auth.ManifestSchema != SchemaPinnedManifestV2 {
				t.Fatalf("%s: unexpected ManifestSchema %q", vec.ID, auth.ManifestSchema)
			}
		} else {
			if vec.ExpectedErrorClass == nil {
				t.Fatalf("%s: negative vector missing expected_error_class", vec.ID)
			}
			if vec.PostAuthLookupSymbol != nil {
				if verifyErr != nil {
					t.Fatalf("%s: expected authentication to succeed before lookup test, got: %v", vec.ID, verifyErr)
				}
				_, lookupErr := auth.LookupPinnedSymbol(*vec.PostAuthLookupSymbol, targetIsa)
				if lookupErr == nil {
					t.Fatalf("%s: LookupPinnedSymbol(%q) MUST fail closed", vec.ID, *vec.PostAuthLookupSymbol)
				}
				assertGoErrorClass(t, vec.ID, lookupErr, *vec.ExpectedErrorClass)
			} else {
				if verifyErr == nil {
					t.Fatalf("%s: sdk-go MUST reject adversarial vector", vec.ID)
				}
				assertGoErrorClass(t, vec.ID, verifyErr, *vec.ExpectedErrorClass)
			}
		}
	}

	if applicableRan != len(suite.Vectors) {
		t.Fatalf("ran %d != total %d", applicableRan, len(suite.Vectors))
	}
}

func TestVerifiedAbiBridgeParityAll46VectorsAndNld1(t *testing.T) {
	libPath := DiscoverVerifiedAbiLib("")
	if libPath == "" {
		t.Skip("libnoble_verify_abi not built")
	}
	suiteRoot := filepath.Join("..", "..", "tests", "npkg-conformance-v1")
	raw, err := os.ReadFile(filepath.Join(suiteRoot, "conformance_vectors.json"))
	if err != nil {
		t.Fatalf("read conformance_vectors.json: %v", err)
	}
	var suite conformanceSuite
	if err := json.Unmarshal(raw, &suite); err != nil {
		t.Fatalf("unmarshal conformance_vectors.json: %v", err)
	}
	if len(suite.Vectors) != 46 {
		t.Fatalf("expected 46 vectors, got %d", len(suite.Vectors))
	}

	for _, vec := range suite.Vectors {
		baseBytes, err := os.ReadFile(filepath.Join(suiteRoot, vec.NpkgFile))
		if err != nil {
			t.Fatalf("%s: read npkg: %v", vec.ID, err)
		}
		npkgBytes := applyConformanceMutation(t, baseBytes, vec.Mutation, vec.ID)
		manifestBytes, err := os.ReadFile(filepath.Join(suiteRoot, vec.ManifestFile))
		if err != nil {
			t.Fatalf("%s: read manifest: %v", vec.ID, err)
		}
		targetIsa := ""
		if vec.TargetIsa != nil {
			targetIsa = *vec.TargetIsa
		}
		lookupSym := ""
		if vec.PostAuthLookupSymbol != nil {
			lookupSym = *vec.PostAuthLookupSymbol
		}
		summary, verifyErr := VerifyNpkgViaVerifiedAbi(npkgBytes, manifestBytes, targetIsa, lookupSym, libPath)
		if vec.ExpectedAccept {
			if verifyErr != nil {
				t.Fatalf("%s: ABI rejected valid vector: %v", vec.ID, verifyErr)
			}
			if summary.TrustLevel != HonestTrustLevel || summary.LeanProofReplayed {
				t.Fatalf("%s: unexpected trust summary %+v", vec.ID, summary)
			}
			if summary.NpkgBlake3 != Blake3_256(npkgBytes) {
				t.Fatalf("%s: npkg_blake3 mismatch", vec.ID)
			}
		} else {
			if verifyErr == nil {
				t.Fatalf("%s: ABI MUST reject adversarial vector", vec.ID)
			}
			assertGoErrorClass(t, vec.ID, verifyErr, *vec.ExpectedErrorClass)
		}
	}

	// NLD1 positive admission + 1-bit tamper + missing symbol delta fail-closed checks.
	npkgBytes, err := os.ReadFile(filepath.Join(suiteRoot, "fixtures", "v1_single_isa.npkg"))
	if err != nil {
		t.Fatalf("read v1_single_isa.npkg: %v", err)
	}
	baseNdjson := []byte(
		"{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n" +
			"{\"in\":1,\"str\":{\"pre\":0,\"str\":\"BaseIdProp\"}}\n" +
			"{\"in\":2,\"str\":{\"pre\":0,\"str\":\"p\"}}\n" +
			"{\"in\":3,\"str\":{\"pre\":0,\"str\":\"hp\"}}\n" +
			"{\"ie\":0,\"sort\":0}\n" +
			"{\"ie\":1,\"bvar\":0}\n" +
			"{\"ie\":2,\"bvar\":1}\n" +
			"{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1}}\n" +
			"{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":0}}\n" +
			"{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":4}}\n",
	)
	nld1Wire, err := hex.DecodeString(
		"4e4c443101000000380616808feeab039756ca68f588ae386f737b4acd3770ea" +
			"bab32ed714a0d540010000000100000004000000040000000000000005000000" +
			"17c0d29b6ac0a53fbbfbdb7913e29a105916cad2319767e483bc2afdd0262325" +
			"0a44656c7461496454686d0a42617365496450726f7001700268700100000100" +
			"0101000201000302020001000000040400020204030001030201000004",
	)
	if err != nil {
		t.Fatalf("decode nld1 hex: %v", err)
	}
	baseClosureBytes, _ := hex.DecodeString("380616808feeab039756ca68f588ae386f737b4acd3770eabab32ed714a0d540")
	var baseClosure [32]byte
	copy(baseClosure[:], baseClosureBytes)

	nld1Out, err := VerifyNpkgNld1ViaVerifiedAbi(npkgBytes, baseNdjson, nld1Wire, "DeltaIdThm", &baseClosure, nil, libPath)
	if err != nil {
		t.Fatalf("valid NLD1 must admit: %v", err)
	}
	if !nld1Out.Admitted || !nld1Out.LeanProofReplayed || nld1Out.DeltaCheckedTheorems != 1 {
		t.Fatalf("unexpected NLD1 summary: %+v", nld1Out)
	}

	// 1-bit mutated NLD1 proof MUST fail closed.
	badNld1 := append([]byte(nil), nld1Wire...)
	badNld1[len(badNld1)-1] ^= 0x01
	_, err = VerifyNpkgNld1ViaVerifiedAbi(npkgBytes, baseNdjson, badNld1, "DeltaIdThm", nil, nil, libPath)
	var nerr *Error
	if !errors.As(err, &nerr) || nerr.Code != "E_DELTA_PAYLOAD_HASH_MISMATCH" {
		t.Fatalf("expected E_DELTA_PAYLOAD_HASH_MISMATCH for 1-bit tampered NLD1, got %v", err)
	}

	// Missing symbol delta (base decl bypass) MUST fail closed.
	_, err = VerifyNpkgNld1ViaVerifiedAbi(npkgBytes, baseNdjson, nld1Wire, "BaseIdProp", nil, nil, libPath)
	if !errors.As(err, &nerr) || nerr.Code != "E_NLD1_MISSING_SYMBOL_DELTA" {
		t.Fatalf("expected E_NLD1_MISSING_SYMBOL_DELTA for base decl target, got %v", err)
	}
}

func TestDiffFuzzBatch(t *testing.T) {
	casesPath := os.Getenv("NOBLE_DIFF_FUZZ_CASES_JSON")
	outPath := os.Getenv("NOBLE_DIFF_FUZZ_OUT_JSON")
	if casesPath == "" || outPath == "" {
		t.Skip("set NOBLE_DIFF_FUZZ_CASES_JSON and NOBLE_DIFF_FUZZ_OUT_JSON for differential fuzz batch")
	}
	raw, err := os.ReadFile(casesPath)
	if err != nil {
		t.Fatalf("read cases json: %v", err)
	}
	type fuzzCase struct {
		ID           string  `json:"id"`
		NpkgPath     string  `json:"npkg_path"`
		ManifestPath string  `json:"manifest_path"`
		TargetIsa    *string `json:"target_isa"`
	}
	type fuzzVerdict struct {
		ID       string `json:"id"`
		Accepted bool   `json:"accepted"`
		Code     string `json:"code"`
		Panicked bool   `json:"panicked"`
		Message  string `json:"message"`
	}
	var cases []fuzzCase
	if err := json.Unmarshal(raw, &cases); err != nil {
		t.Fatalf("unmarshal cases json: %v", err)
	}
	verdicts := make([]fuzzVerdict, 0, len(cases))
	for _, c := range cases {
		npkgBytes, err := os.ReadFile(c.NpkgPath)
		if err != nil {
			t.Fatalf("%s: read npkg: %v", c.ID, err)
		}
		manifestBytes, err := os.ReadFile(c.ManifestPath)
		if err != nil {
			t.Fatalf("%s: read manifest: %v", c.ID, err)
		}
		targetIsa := ""
		if c.TargetIsa != nil {
			targetIsa = *c.TargetIsa
		}
		v := fuzzVerdict{ID: c.ID}
		func() {
			defer func() {
				if r := recover(); r != nil {
					v.Panicked = true
					v.Code = "PANIC"
					v.Message = "recovered panic"
				}
			}()
			_, verr := VerifyWithPinnedManifest(npkgBytes, manifestBytes, targetIsa)
			if verr == nil {
				v.Accepted = true
			} else {
				var nerr *Error
				if errors.As(verr, &nerr) {
					v.Code = nerr.Code
					v.Message = nerr.Message
				} else {
					v.Panicked = true
					v.Code = "NON_NPKG_ERROR"
					v.Message = verr.Error()
				}
			}
		}()
		verdicts = append(verdicts, v)
	}
	outBytes, err := json.Marshal(verdicts)
	if err != nil {
		t.Fatalf("marshal verdicts: %v", err)
	}
	if err := os.WriteFile(outPath, outBytes, 0o600); err != nil {
		t.Fatalf("write verdicts: %v", err)
	}
}
