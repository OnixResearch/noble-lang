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
	Kind     string `json:"kind"`
	Offset   int    `json:"offset"`
	Mask     byte   `json:"mask"`
	Len      int    `json:"len"`
	BytesHex string `json:"bytes_hex"`
}

type divergenceExpectation struct {
	DivergenceID       string `json:"divergence_id"`
	ObservedAccept     bool   `json:"observed_accept"`
	ObservedErrorClass string `json:"observed_error_class"`
}

type conformanceVector struct {
	ID                   string                           `json:"id"`
	Category             string                           `json:"category"`
	Description          string                           `json:"description"`
	NpkgFile             string                           `json:"npkg_file"`
	ManifestFile         string                           `json:"manifest_file"`
	TargetIsa            *string                          `json:"target_isa"`
	Mutation             *conformanceMutation             `json:"mutation"`
	PostAuthLookupSymbol *string                          `json:"post_auth_lookup_symbol"`
	ExpectedAccept       bool                             `json:"expected_accept"`
	ApplicableVerifiers  []string                         `json:"applicable_verifiers"`
	ExpectedErrorClass   *string                          `json:"expected_error_class"`
	VerifierDivergences  map[string]divergenceExpectation `json:"verifier_divergences"`
}

type conformanceSuite struct {
	Schema  string              `json:"schema"`
	Vectors []conformanceVector `json:"vectors"`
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
	"unpinned_symbol_lookup":    {"E_NPKG_UNPINNED_SYMBOL"},
	"witness_missing":           {"E_NPKG_WITNESS_MISSING"},
	"witness_hash_mismatch":     {"E_NPKG_WITNESS_HASH_MISMATCH"},
	"duplicate_json_key":        {"E_NPKG_MANIFEST_DUPLICATE_KEY"},
	"too_short":                 {"E_NPKG_TOO_SHORT"},
	"length_mismatch":           {"E_NPKG_LENGTH_MISMATCH"},
	"bad_magic":                 {"E_NPKG_BAD_MAGIC"},
	"padding_tamper":            {"E_NPKG_PADDING_TAMPER"},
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
	if len(suite.Vectors) < 20 {
		t.Fatalf("expected >= 20 conformance vectors, got %d", len(suite.Vectors))
	}

	applicableRan := 0
	divergenceChecked := 0

	for _, vec := range suite.Vectors {
		applies := slices.Contains(vec.ApplicableVerifiers, conformanceVerifierID)
		div, hasDiv := vec.VerifierDivergences[conformanceVerifierID]
		if !applies && !hasDiv {
			t.Fatalf("%s: vector must either apply to %s or declare a verifier_divergence", vec.ID, conformanceVerifierID)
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

		if applies {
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
		} else {
			divergenceChecked++
			if div.ObservedAccept {
				t.Fatalf("%s: expected documented rejection divergence", vec.ID)
			}
			_, verifyErr := VerifyWithPinnedManifest(npkgBytes, manifestBytes, targetIsa)
			if verifyErr == nil {
				t.Fatalf("%s: expected documented divergence rejection on %s", vec.ID, conformanceVerifierID)
			}
			assertGoErrorClass(t, vec.ID, verifyErr, div.ObservedErrorClass)
		}
	}

	if applicableRan+divergenceChecked != len(suite.Vectors) {
		t.Fatalf("accounted %d != total %d", applicableRan+divergenceChecked, len(suite.Vectors))
	}
	if applicableRan < 25 {
		t.Fatalf("expected >= 25 direct Go SDK vectors, ran %d", applicableRan)
	}
}
