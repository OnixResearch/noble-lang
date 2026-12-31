package noblenpkg

import (
	"bytes"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"os/exec"
	"strings"
	"testing"
)

func alignUp(v, align int) int {
	rem := v % align
	if rem == 0 {
		return v
	}
	return v + (align - rem)
}

func makeSymtabEntry(name string, off, size, stack uint32, isa string) [128]byte {
	var e [128]byte
	copy(e[0:64], []byte(name))
	binary.LittleEndian.PutUint32(e[64:68], off)
	binary.LittleEndian.PutUint32(e[68:72], size)
	binary.LittleEndian.PutUint32(e[72:76], stack)
	binary.LittleEndian.PutUint32(e[76:80], 0)
	copy(e[80:128], []byte(isa))
	return e
}

func buildNfatPayload(slices []struct {
	wireID uint32
	data   []byte
}) []byte {
	dirEnd := NfatPayloadHeaderSize + len(slices)*NfatSliceRecordSize
	out := make([]byte, dirEnd)
	copy(out[0:8], NfatPayloadMagic[:])
	binary.LittleEndian.PutUint32(out[8:12], uint32(len(slices)))
	binary.LittleEndian.PutUint32(out[12:16], 0)
	for idx, sl := range slices {
		off := alignUp(len(out), 16)
		if off > len(out) {
			out = append(out, make([]byte, off-len(out))...)
		}
		out = append(out, sl.data...)
		rec := NfatPayloadHeaderSize + idx*NfatSliceRecordSize
		binary.LittleEndian.PutUint32(out[rec:rec+4], sl.wireID)
		binary.LittleEndian.PutUint32(out[rec+4:rec+8], 0)
		binary.LittleEndian.PutUint64(out[rec+8:rec+16], uint64(off))
		binary.LittleEndian.PutUint64(out[rec+16:rec+24], uint64(len(sl.data)))
		binary.LittleEndian.PutUint64(out[rec+24:rec+32], 0)
		b3 := Blake3_256(sl.data)
		copy(out[rec+32:rec+64], b3[:])
	}
	return out
}

func buildDemoSymbolReceiptBundleGo(t *testing.T, specID, contractID, abiID, soB3 [32]byte, x86Code []byte) ([]byte, string) {
	t.Helper()
	specHex := hex.EncodeToString(specID[:])
	contractHex := hex.EncodeToString(contractID[:])
	abiHex := hex.EncodeToString(abiID[:])
	soHex := hex.EncodeToString(soB3[:])
	artHex := Blake3_256Hex(x86Code)
	stmtHex := Blake3_256Hex([]byte("go-demo-stmt"))
	claimHex := Blake3_256Hex([]byte("go-demo-claim"))
	rcptHex := Blake3_256Hex([]byte("go-demo-receipt"))

	bundleB3Hex := ComputeSymbolReceiptBundleBlake3Hex(
		SymbolReceiptBundleSchema,
		specHex,
		contractHex,
		abiHex,
		soHex,
		[]SymbolReceiptDigestEntry{
			{
				SymbolName:                "noble_add_u32",
				SpecID:                    specHex,
				AbiID:                     abiHex,
				ArtifactBlake3:            artHex,
				StmtBlake3:                stmtHex,
				ClaimID:                   claimHex,
				IndependentKernelVerified: true,
				ReleaseReceiptBlake3:      rcptHex,
				LmsReceiptSignatureHex:    "",
			},
		},
	)
	raw, err := json.Marshal(map[string]any{
		"schema":            SymbolReceiptBundleSchema,
		"spec_id":           specHex,
		"contract_id":       contractHex,
		"abi_id":            abiHex,
		"so_blake3":         soHex,
		"bundle_blake3":     bundleB3Hex,
		"signature_kind":    "none",
		"lms_signature_hex": "",
		"symbols": []map[string]any{
			{
				"symbol_name":                 "noble_add_u32",
				"spec_id":                     specHex,
				"abi_id":                      abiHex,
				"artifact_blake3":             artHex,
				"stmt_blake3":                 stmtHex,
				"claim_id":                    claimHex,
				"independent_kernel_verified": true,
				"release_receipt_blake3":      rcptHex,
				"lms_receipt_signature_hex":   nil,
			},
		},
	})
	if err != nil {
		t.Fatalf("marshal witness bundle: %v", err)
	}
	return raw, bundleB3Hex
}

func buildDemoNpkgV2(t *testing.T) ([]byte, []byte) {
	t.Helper()
	return buildDemoNpkgV2Opts(t, false, false, nil)
}

type compactElfEntry struct {
	name string
	code []byte
}

func buildCompactEtDynGo(entries []compactElfEntry) []byte {
	const textFoff = 0x240
	const textVaddr = 0x1240
	var text []byte
	type symLayout struct {
		name  string
		vaddr uint64
		size  uint64
	}
	layout := make([]symLayout, 0, len(entries))
	for _, e := range entries {
		layout = append(layout, symLayout{e.name, uint64(textVaddr + len(text)), uint64(len(e.code))})
		text = append(text, e.code...)
	}
	dynstr := []byte{0}
	strOffs := make([]uint32, len(layout))
	for i, s := range layout {
		strOffs[i] = uint32(len(dynstr))
		dynstr = append(dynstr, []byte(s.name)...)
		dynstr = append(dynstr, 0)
	}
	nsyms := 1 + len(layout)
	dynsym := make([]byte, nsyms*24)
	for i, s := range layout {
		b := (i + 1) * 24
		binary.LittleEndian.PutUint32(dynsym[b:b+4], strOffs[i])
		dynsym[b+4] = 0x12
		binary.LittleEndian.PutUint16(dynsym[b+6:b+8], 1)
		binary.LittleEndian.PutUint64(dynsym[b+8:b+16], s.vaddr)
		binary.LittleEndian.PutUint64(dynsym[b+16:b+24], s.size)
	}
	const nbucket = 5
	buckets := make([]uint32, nbucket)
	chains := make([]uint32, nsyms)
	for i, s := range layout {
		b := elfSysvHash([]byte(s.name)) % nbucket
		chains[i+1] = buckets[b]
		buckets[b] = uint32(i + 1)
	}
	hashBuf := make([]byte, (2+nbucket+nsyms)*4)
	binary.LittleEndian.PutUint32(hashBuf[0:4], nbucket)
	binary.LittleEndian.PutUint32(hashBuf[4:8], uint32(nsyms))
	for i, v := range buckets {
		binary.LittleEndian.PutUint32(hashBuf[8+i*4:12+i*4], v)
	}
	for i, v := range chains {
		binary.LittleEndian.PutUint32(hashBuf[8+(nbucket+i)*4:12+(nbucket+i)*4], v)
	}
	const phoff = 64
	hashOff := alignUp(phoff+4*56, 8)
	dynsymOff := alignUp(hashOff+len(hashBuf), 8)
	dynstrOff := alignUp(dynsymOff+len(dynsym), 8)
	dynamicOff := alignUp(dynstrOff+len(dynstr), 8)
	dynEntries := [][2]uint64{
		{4, uint64(hashOff)},
		{5, uint64(dynstrOff)},
		{6, uint64(dynsymOff)},
		{10, uint64(len(dynstr))},
		{11, 24},
		{0, 0},
	}
	dynSz := len(dynEntries) * 16
	roSz := dynamicOff + dynSz
	img := make([]byte, textFoff+len(text))
	copy(img[0:4], elfMagic[:])
	img[4], img[5], img[6] = 2, 1, 1
	binary.LittleEndian.PutUint16(img[16:18], 3)
	binary.LittleEndian.PutUint16(img[18:20], 62)
	binary.LittleEndian.PutUint32(img[20:24], 1)
	binary.LittleEndian.PutUint64(img[32:40], phoff)
	binary.LittleEndian.PutUint16(img[52:54], 64)
	binary.LittleEndian.PutUint16(img[54:56], 56)
	binary.LittleEndian.PutUint16(img[56:58], 4)
	phdrs := []struct {
		pt, pf         uint32
		po, pv, ps, pa uint64
	}{
		{1, 4, 0, 0, uint64(roSz), 0x1000},
		{1, 5, textFoff, textVaddr, uint64(len(text)), 0x1000},
		{2, 4, uint64(dynamicOff), uint64(dynamicOff), uint64(dynSz), 8},
		{0x6474e551, 6, 0, 0, 0, 16},
	}
	for i, ph := range phdrs {
		b := phoff + i*56
		binary.LittleEndian.PutUint32(img[b:b+4], ph.pt)
		binary.LittleEndian.PutUint32(img[b+4:b+8], ph.pf)
		binary.LittleEndian.PutUint64(img[b+8:b+16], ph.po)
		binary.LittleEndian.PutUint64(img[b+16:b+24], ph.pv)
		binary.LittleEndian.PutUint64(img[b+24:b+32], ph.pv)
		binary.LittleEndian.PutUint64(img[b+32:b+40], ph.ps)
		binary.LittleEndian.PutUint64(img[b+40:b+48], ph.ps)
		binary.LittleEndian.PutUint64(img[b+48:b+56], ph.pa)
	}
	copy(img[hashOff:], hashBuf)
	copy(img[dynsymOff:], dynsym)
	copy(img[dynstrOff:], dynstr)
	for i, de := range dynEntries {
		p := dynamicOff + i*16
		binary.LittleEndian.PutUint64(img[p:p+8], de[0])
		binary.LittleEndian.PutUint64(img[p+8:p+16], de[1])
	}
	copy(img[textFoff:], text)
	return img
}

func buildDemoNpkgV2Opts(t *testing.T, extraX86Symbol bool, withValidWitness bool, metadataOverride []byte) ([]byte, []byte) {
	t.Helper()
	x86Code := []byte{0x89, 0xf8, 0x01, 0xf0, 0xc3}
	x86Extra := []byte{0xb8, 0x07, 0x00, 0x00, 0x00, 0xc3}
	armCode := []byte{0x00, 0x00, 0x01, 0x0b, 0xc0, 0x03, 0x5f, 0xd6}

	execText := make([]byte, int(NpkgPageSize)+len(armCode))
	copy(execText[0:], x86Code)
	if extraX86Symbol {
		copy(execText[16:], x86Extra)
	}
	copy(execText[int(NpkgPageSize):], armCode)

	s0 := makeSymtabEntry("noble_add_u32", 0, uint32(len(x86Code)), 0, "x86_64-baseline")
	s1 := makeSymtabEntry("noble_add_u32", uint32(NpkgPageSize), uint32(len(armCode)), 0, "aarch64-neon")
	symCount := uint32(2)
	symtab := append(s0[:], s1[:]...)
	x86ElfEntries := []compactElfEntry{{"noble_add_u32", x86Code}}
	if extraX86Symbol {
		s2 := makeSymtabEntry("smuggled_extra_fn", 16, uint32(len(x86Extra)), 0, "x86_64-baseline")
		symtab = append(symtab, s2[:]...)
		symCount = 3
		x86ElfEntries = append(x86ElfEntries, compactElfEntry{"smuggled_extra_fn", x86Extra})
	}
	x86Slice := buildCompactEtDynGo(x86ElfEntries)
	nfat := buildNfatPayload([]struct {
		wireID uint32
		data   []byte
	}{
		{3, x86Slice},
		{4, armCode},
	})

	specID := Blake3_256([]byte("noble-sdk-go/add_u32/spec"))
	contractID := Blake3_256([]byte("noble-sdk-go/add_u32/contract"))
	abiID := Blake3_256([]byte("noble-sdk-go/add_u32/abi"))

	meta := metadataOverride
	if meta == nil {
		var err error
		meta, err = json.Marshal(map[string]any{
			"schema":      "npkg-fat-metadata/v1",
			"demo":        "sdk-go",
			"spec_id":     hex.EncodeToString(specID[:]),
			"contract_id": hex.EncodeToString(contractID[:]),
			"abi_id":      hex.EncodeToString(abiID[:]),
		})
		if err != nil {
			t.Fatalf("marshal metadata: %v", err)
		}
	}

	var witnessBytes []byte
	var bundleB3Hex string
	if withValidWitness {
		witnessBytes, bundleB3Hex = buildDemoSymbolReceiptBundleGo(t, specID, contractID, abiID, Blake3_256(x86Slice), x86Code)
	}

	out := make([]byte, NpkgHeaderSize)
	symtabOff := len(out)
	out = append(out, symtab...)
	metaOff := alignUp(len(out), 8)
	out = append(out, make([]byte, metaOff-len(out))...)
	out = append(out, meta...)
	execOff := alignUp(len(out), int(NpkgPageSize))
	out = append(out, make([]byte, execOff-len(out))...)
	out = append(out, execText...)
	payOff := alignUp(len(out), int(NpkgPageSize))
	out = append(out, make([]byte, payOff-len(out))...)
	out = append(out, nfat...)
	witnessOff := 0
	if len(witnessBytes) > 0 {
		witnessOff = alignUp(len(out), 8)
		out = append(out, make([]byte, witnessOff-len(out))...)
		out = append(out, witnessBytes...)
	}

	payB3 := Blake3_256(nfat)
	symB3 := Blake3_256(symtab)
	metaB3 := Blake3_256(meta)
	execB3 := Blake3_256(execText)
	witnessB3 := Blake3_256(witnessBytes)
	emptyB3 := Blake3_256(nil)

	flags := NpkgFlagHasExecText | NpkgFlagElfDyn | NpkgFlagFatMultiIsa
	if len(witnessBytes) > 0 {
		flags |= NpkgFlagHasWitness
	}
	copy(out[0:8], NpkgMagicV2[:])
	binary.LittleEndian.PutUint32(out[8:12], NpkgVersionV2)
	binary.LittleEndian.PutUint32(out[12:16], flags)
	copy(out[16:48], specID[:])
	copy(out[48:80], contractID[:])
	copy(out[80:112], abiID[:])
	copy(out[112:144], payB3[:])
	binary.LittleEndian.PutUint64(out[144:152], uint64(symtabOff))
	binary.LittleEndian.PutUint32(out[152:156], symCount)
	binary.LittleEndian.PutUint32(out[156:160], uint32(NpkgSymtabEntrySize))
	binary.LittleEndian.PutUint64(out[160:168], uint64(metaOff))
	binary.LittleEndian.PutUint64(out[168:176], uint64(len(meta)))
	binary.LittleEndian.PutUint64(out[176:184], uint64(payOff))
	binary.LittleEndian.PutUint64(out[184:192], uint64(len(nfat)))
	binary.LittleEndian.PutUint64(out[192:200], uint64(execOff))
	binary.LittleEndian.PutUint64(out[200:208], uint64(len(execText)))
	binary.LittleEndian.PutUint64(out[208:216], uint64(witnessOff))
	binary.LittleEndian.PutUint64(out[216:224], uint64(len(witnessBytes)))
	binary.LittleEndian.PutUint64(out[240:248], uint64(len(out)))
	binary.LittleEndian.PutUint64(out[248:256], 0)
	copy(out[256:288], symB3[:])
	copy(out[288:320], metaB3[:])
	copy(out[320:352], payB3[:])
	copy(out[352:384], execB3[:])
	copy(out[384:416], witnessB3[:])
	copy(out[416:448], emptyB3[:])
	hdrB3 := Blake3_256(out[:NpkgHeaderHashCovered])
	copy(out[480:512], hdrB3[:])

	var manifestObj map[string]any
	if len(witnessBytes) > 0 {
		manifestObj = map[string]any{
			"schema":                 SchemaPinnedManifestV2,
			"witness":                "symbol_receipts",
			"symbol_receipts_blake3": bundleB3Hex,
			"abi_id":                 hex.EncodeToString(abiID[:]),
			"contract_id":            hex.EncodeToString(contractID[:]),
			"symbols": map[string]any{
				"noble_add_u32": map[string]any{
					"spec_id":         hex.EncodeToString(specID[:]),
					"artifact_blake3": Blake3_256Hex(x86Code),
					"exec_offset":     0,
				},
			},
		}
	} else {
		manifestObj = map[string]any{
			"schema":      SchemaPinnedManifestV2,
			"witness":     "none",
			"abi_id":      hex.EncodeToString(abiID[:]),
			"contract_id": hex.EncodeToString(contractID[:]),
			"symbols": map[string]any{
				"noble_add_u32": map[string]any{
					"artifact_blake3": Blake3_256Hex(x86Code),
					"exec_offset":     0,
				},
			},
		}
	}
	manifestBytes, err := json.Marshal(manifestObj)
	if err != nil {
		t.Fatalf("marshal manifest: %v", err)
	}
	return out, manifestBytes
}

func TestPureGoBlake3MatchesVectorsAndB3sum(t *testing.T) {
	if got := Blake3_256Hex(nil); got != "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262" {
		t.Fatalf("empty BLAKE3 mismatch: %s", got)
	}
	if got := Blake3_256Hex([]byte("abc")); got != "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85" {
		t.Fatalf("abc BLAKE3 mismatch: %s", got)
	}
	if b3Path, err := exec.LookPath("b3sum"); err == nil {
		for _, length := range []int{64, 1024, 1025, 2048, 10240} {
			buf := make([]byte, length)
			for i := range buf {
				buf[i] = byte(i % 251)
			}
			cmd := exec.Command(b3Path, "--no-names", "-")
			cmd.Stdin = bytes.NewReader(buf)
			out, err := cmd.Output()
			if err != nil {
				t.Fatalf("b3sum failed: %v", err)
			}
			want := strings.TrimSpace(string(out))
			if got := Blake3_256Hex(buf); got != want {
				t.Fatalf("BLAKE3 mismatch at len=%d: got %s want %s", length, got, want)
			}
		}
	}
}

func TestVerifyNpkgV2AndSelectIsaSlice(t *testing.T) {
	npkgBytes, manifestBytes := buildDemoNpkgV2(t)
	auth, err := VerifyWithPinnedManifest(npkgBytes, manifestBytes, "x86_64-baseline")
	if err != nil {
		t.Fatalf("expected valid npkg v2, got: %v", err)
	}
	if auth.TrustLevel != HonestTrustLevel {
		t.Fatalf("unexpected trust level: %s", auth.TrustLevel)
	}
	if auth.LeanProofReplayed {
		t.Fatalf("LeanProofReplayed must be false for keyless pin verification")
	}
	if auth.Package.FormatName != "fat_multi_isa_v2" || len(auth.Package.FatSlices) != 2 {
		t.Fatalf("unexpected package format/slices: %s (%d)", auth.Package.FormatName, len(auth.Package.FatSlices))
	}
	sl, ok := auth.Package.SelectIsaSlice([]string{"x86_64-avx512vl", "x86_64-baseline"})
	if !ok || sl.IsaProfile != "x86_64-baseline" {
		t.Fatalf("expected x86_64-baseline slice, got %v %v", ok, sl)
	}
}

func TestOneBitTamperAndManifestControlsFailClosed(t *testing.T) {
	npkgBytes, manifestBytes := buildDemoNpkgV2(t)
	pkg, err := VerifyStructural(npkgBytes)
	if err != nil {
		t.Fatalf("structural setup failed: %v", err)
	}

	assertErrCode := func(name string, gotErr error, wantCode string) {
		t.Helper()
		var nerr *Error
		if !errors.As(gotErr, &nerr) {
			t.Fatalf("%s: expected *Error(%s), got %v", name, wantCode, gotErr)
		}
		if nerr.Code != wantCode {
			t.Fatalf("%s: got code %s, want %s (%s)", name, nerr.Code, wantCode, nerr.Message)
		}
	}

	// 1. 1-bit flip in header
	badHdr := append([]byte(nil), npkgBytes...)
	badHdr[20] ^= 0x01
	_, err = VerifyWithPinnedManifest(badHdr, manifestBytes, "x86_64-baseline")
	assertErrCode("header 1-bit tamper", err, "E_NPKG_HEADER_HASH_MISMATCH")

	// 2. 1-bit flip in exec_text
	badExec := append([]byte(nil), npkgBytes...)
	badExec[int(NpkgPageSize)] ^= 0x01
	_, err = VerifyWithPinnedManifest(badExec, manifestBytes, "x86_64-baseline")
	assertErrCode("exec_text 1-bit tamper", err, "E_NPKG_SECTION_HASH_MISMATCH")

	// 3. 1-bit flip in zero-padding gap
	badPad := append([]byte(nil), npkgBytes...)
	badPad[int(NpkgPageSize)-1] ^= 0x01
	_, err = VerifyWithPinnedManifest(badPad, manifestBytes, "x86_64-baseline")
	assertErrCode("padding gap 1-bit tamper", err, "E_NPKG_PADDING_TAMPER")

	// 4. 1-bit flip in NFAT payload
	badPay := append([]byte(nil), npkgBytes...)
	badPay[len(badPay)-1] ^= 0x01
	_, err = VerifyWithPinnedManifest(badPay, manifestBytes, "x86_64-baseline")
	assertErrCode("payload 1-bit tamper", err, "E_NPKG_SECTION_HASH_MISMATCH")

	// 5. v1 manifest rejected fail-closed
	v1Manifest := []byte(`{"schema":"noble-pinned-spec-manifest/v1","symbols":{"noble_add_u32":"` + hex.EncodeToString(pkg.SpecID[:]) + `"}}`)
	_, err = VerifyWithPinnedManifest(npkgBytes, v1Manifest, "x86_64-baseline")
	assertErrCode("v1 manifest rejected", err, "E_NPKG_PINNED_SPEC_V1_REJECTED")

	// 6. Duplicate JSON key rejected
	dupManifest := []byte(`{"schema":"noble-pinned-spec-manifest/v2","schema":"noble-pinned-spec-manifest/v2","symbols":{}}`)
	_, err = VerifyWithPinnedManifest(npkgBytes, dupManifest, "x86_64-baseline")
	assertErrCode("duplicate JSON key", err, "E_NPKG_MANIFEST_DUPLICATE_KEY")

	// 7. Displaced exec_offset rejected
	displaced := bytes.Replace(manifestBytes, []byte(`"exec_offset":0`), []byte(`"exec_offset":16`), 1)
	_, err = VerifyWithPinnedManifest(npkgBytes, displaced, "x86_64-baseline")
	assertErrCode("displaced exec_offset", err, "E_NPKG_PIN_OFFSET_MISMATCH")

	// 8. 1-char tampered artifact_blake3 rejected
	x86Hex := Blake3_256Hex([]byte{0x89, 0xf8, 0x01, 0xf0, 0xc3})
	badChar := "1"
	if x86Hex[0] == '1' {
		badChar = "0"
	}
	tampered := bytes.Replace(manifestBytes, []byte(x86Hex), []byte(badChar+x86Hex[1:]), 1)
	_, err = VerifyWithPinnedManifest(npkgBytes, tampered, "x86_64-baseline")
	assertErrCode("tampered artifact_blake3", err, "E_NPKG_PIN_MISMATCH")
}

func TestBijectionPinnedLookupAndSymbolReceiptsWitnessControls(t *testing.T) {
	assertErrCode := func(name string, gotErr error, wantCode string) {
		t.Helper()
		var nerr *Error
		if !errors.As(gotErr, &nerr) {
			t.Fatalf("%s: expected *Error(%s), got %v", name, wantCode, gotErr)
		}
		if nerr.Code != wantCode {
			t.Fatalf("%s: got code %s, want %s (%s)", name, nerr.Code, wantCode, nerr.Message)
		}
	}

	// 1. Extra unpinned symbol in .npkg for selected ISA MUST fail closed
	extraNpkg, extraManifest := buildDemoNpkgV2Opts(t, true, false, nil)
	_, err := VerifyWithPinnedManifest(extraNpkg, extraManifest, "x86_64-baseline")
	assertErrCode("extra unpinned symbol", err, "E_NPKG_PINNED_SPEC_MISSING")

	// 2. LookupPinnedSymbol rejects unpinned symbol & cross-ISA lookup
	npkgBytes, manifestBytes := buildDemoNpkgV2(t)
	auth, err := VerifyWithPinnedManifest(npkgBytes, manifestBytes, "x86_64-baseline")
	if err != nil {
		t.Fatalf("expected valid npkg: %v", err)
	}
	sym, err := auth.LookupPinnedSymbol("noble_add_u32", "")
	if err != nil || sym.Isa != "x86_64-baseline" || sym.ExecOffset != 0 {
		t.Fatalf("expected pinned x86_64-baseline symbol at offset 0, got %+v err=%v", sym, err)
	}
	_, err = auth.LookupPinnedSymbol("noble_add_u32", "aarch64-neon")
	assertErrCode("wrong ISA lookup", err, "E_NPKG_UNPINNED_SYMBOL")
	_, err = auth.LookupPinnedSymbol("unpinned_symbol", "")
	assertErrCode("unpinned symbol lookup", err, "E_NPKG_UNPINNED_SYMBOL")

	// 3. witness == "symbol_receipts" with empty container witness MUST fail closed
	pkgEmptyW, err := VerifyStructural(npkgBytes)
	if err != nil {
		t.Fatalf("structural parse failed: %v", err)
	}
	emptyReceiptsManifest, err := json.Marshal(map[string]any{
		"schema":                 SchemaPinnedManifestV2,
		"witness":                "symbol_receipts",
		"symbol_receipts_blake3": Blake3_256Hex([]byte("expected-receipts")),
		"symbols": map[string]any{
			"noble_add_u32": map[string]any{
				"spec_id":         hex.EncodeToString(pkgEmptyW.SpecID[:]),
				"artifact_blake3": Blake3_256Hex([]byte{0x89, 0xf8, 0x01, 0xf0, 0xc3}),
				"exec_offset":     0,
			},
		},
	})
	if err != nil {
		t.Fatalf("marshal empty receipts manifest: %v", err)
	}
	_, err = VerifyWithPinnedManifest(npkgBytes, emptyReceiptsManifest, "x86_64-baseline")
	assertErrCode("empty symbol_receipts witness", err, "E_NPKG_WITNESS_MISSING")

	// 4. witness == "symbol_receipts" with structured bundle passes; raw section digest & tampered digest fail closed
	wNpkg, wManifest := buildDemoNpkgV2Opts(t, false, true, nil)
	authW, err := VerifyWithPinnedManifest(wNpkg, wManifest, "x86_64-baseline")
	if err != nil {
		t.Fatalf("expected valid symbol_receipts witness: %v", err)
	}
	if authW.TrustLevel != HonestTrustLevel || authW.LeanProofReplayed {
		t.Fatalf("unexpected trust posture on witness-verified package")
	}

	var parsedW map[string]any
	if err := json.Unmarshal(wManifest, &parsedW); err != nil {
		t.Fatalf("unmarshal wManifest: %v", err)
	}
	bundleHex := parsedW["symbol_receipts_blake3"].(string)

	// Raw BLAKE3(witness_bytes) MUST fail closed
	rawWManifest := bytes.Replace(wManifest, []byte(bundleHex), []byte(Blake3_256Hex(authW.Package.WitnessBytes)), 1)
	_, err = VerifyWithPinnedManifest(wNpkg, rawWManifest, "x86_64-baseline")
	assertErrCode("raw witness section digest rejected", err, "E_NPKG_WITNESS_HASH_MISMATCH")

	badWChar := "1"
	if bundleHex[0] == '1' {
		badWChar = "0"
	}
	badWManifest := bytes.Replace(wManifest, []byte(bundleHex), []byte(badWChar+bundleHex[1:]), 1)
	_, err = VerifyWithPinnedManifest(wNpkg, badWManifest, "x86_64-baseline")
	assertErrCode("mismatched symbol_receipts_blake3", err, "E_NPKG_WITNESS_HASH_MISMATCH")

	// 5. witness == "none" against non-empty witness section MUST fail closed
	_, err = VerifyWithPinnedManifest(wNpkg, manifestBytes, "x86_64-baseline")
	assertErrCode("witness=none rejects non-empty witness", err, "E_NPKG_UNEXPECTED_WITNESS")

	// 6. Duplicate JSON key in metadata MUST fail closed
	dupMetaNpkg, dupMetaManifest := buildDemoNpkgV2Opts(t, false, false, []byte(`{"schema":"npkg-fat-metadata/v1","schema":"npkg-fat-metadata/v1"}`))
	_, err = VerifyWithPinnedManifest(dupMetaNpkg, dupMetaManifest, "x86_64-baseline")
	assertErrCode("metadata duplicate key rejected", err, "E_NPKG_METADATA_DUPLICATE_KEY")

	// 7. Metadata spec_id mismatch vs header MUST fail closed
	badMetaNpkg, badMetaManifest := buildDemoNpkgV2Opts(t, false, false, []byte(`{"spec_id":"`+strings.Repeat("00", 32)+`"}`))
	_, err = VerifyWithPinnedManifest(badMetaNpkg, badMetaManifest, "x86_64-baseline")
	assertErrCode("metadata spec_id mismatch rejected", err, "E_NPKG_METADATA_ID_MISMATCH")

	// 8. Nonexistent targetIsa MUST fail closed with E_NPKG_ISA_SLICE_NOT_FOUND
	_, err = VerifyWithPinnedManifest(npkgBytes, manifestBytes, "wasm32")
	assertErrCode("nonexistent targetIsa rejected", err, "E_NPKG_ISA_SLICE_NOT_FOUND")
}

func TestRiscv64WireIDAndNpkgV3AbiRejectsLegacy(t *testing.T) {
	if got := isaWireIDToName[6]; got != "riscv64" {
		t.Fatalf("expected wire_id 6 = riscv64, got %q", got)
	}
	if got := isaNameToWireID["riscv64"]; got != 6 {
		t.Fatalf("expected riscv64 wire_id = 6, got %d", got)
	}
	libPath := DiscoverVerifiedAbiLib("")
	if libPath == "" {
		t.Skip("libnoble_verify_abi not built")
	}
	v2Bytes, _ := buildDemoNpkgV2(t)
	baseNdjson := []byte(
		`{"meta":{"format":{"version":"3.1.0"}}}` + "\n" +
			`{"in":1,"str":{"pre":0,"str":"NobleBaseId"}}` + "\n" +
			`{"in":2,"str":{"pre":0,"str":"P"}}` + "\n" +
			`{"in":3,"str":{"pre":0,"str":"h"}}` + "\n" +
			`{"ie":0,"sort":0}` + "\n" +
			`{"ie":1,"bvar":0}` + "\n" +
			`{"ie":2,"bvar":1}` + "\n" +
			`{"ie":3,"forallE":{"binderInfo":"default","body":2,"name":3,"type":1}}` + "\n" +
			`{"ie":4,"forallE":{"binderInfo":"default","body":3,"name":2,"type":0}}` + "\n" +
			`{"ie":5,"lam":{"binderInfo":"default","body":1,"name":3,"type":1}}` + "\n" +
			`{"ie":6,"lam":{"binderInfo":"default","body":5,"name":2,"type":0}}` + "\n" +
			`{"thm":{"levelParams":[],"name":1,"type":4,"value":6}}` + "\n",
	)
	_, err := VerifyNpkgV3ViaVerifiedAbi(v2Bytes, baseNdjson, VerifyNpkgV3Options{LibPath: libPath})
	if err == nil {
		t.Fatalf("expected legacy v2 container to be rejected by VerifyNpkgV3ViaVerifiedAbi")
	}
	var nerr *Error
	if !errors.As(err, &nerr) || nerr.Code != "E_NPKG_LEGACY_UNREPLAYED_RETIRED" {
		t.Fatalf("expected E_NPKG_LEGACY_UNREPLAYED_RETIRED, got %v", err)
	}
}

func TestOpenAdmittedAndAdmitNpkgV3FailClosedGuards(t *testing.T) {
	v2Bytes, _ := buildDemoNpkgV2(t)
	baseNdjson := []byte(`{"meta":{"format":{"version":"3.1.0"}}}` + "\n")
	pin := bytes.Repeat([]byte{0x42}, 32)
	stmt := ExpectedStatementBinding{
		ISA:                  "x86_64-baseline",
		Symbol:               "demo_fn",
		StmtJSON:             `{"kind":"sort","level":0}`,
		CodeDef:              "NobleDemo.x86Code",
		MeaningClosureBlake3: pin,
		CodeLayout:           CodeLayoutFlatU8,
	}
	dummyPk := bytes.Repeat([]byte{0x11}, LmsPubkeyBytes)
	dummySig := bytes.Repeat([]byte{0x22}, 64)

	assertCode := func(label string, err error, want string) {
		t.Helper()
		if err == nil {
			t.Fatalf("%s: expected error %s, got nil", label, want)
		}
		var nerr *Error
		if !errors.As(err, &nerr) || nerr.Code != want {
			t.Fatalf("%s: expected %s, got %v", label, want, err)
		}
	}

	_, err := OpenAdmitted(v2Bytes, baseNdjson, nil, OpenAdmittedOptions{LmsPubkey: dummyPk, LmsSignature: dummySig})
	assertCode("empty statements", err, "E_NPKG_V3_UNBOUND_STATEMENT")

	_, err = OpenAdmitted(v2Bytes, baseNdjson, []ExpectedStatementBinding{stmt}, OpenAdmittedOptions{})
	assertCode("keyless auth refused", err, "E_NPKG_V3_UNAUTHENTICATED")

	badBind := stmt
	badBind.CodeDef = ""
	_, err = OpenAdmitted(v2Bytes, baseNdjson, []ExpectedStatementBinding{badBind}, OpenAdmittedOptions{LmsPubkey: dummyPk, LmsSignature: dummySig})
	assertCode("missing code_def refused", err, "E_NPKG_V3_BINDING_REQUIRED")

	badPin := stmt
	badPin.MeaningClosureBlake3 = []byte{1, 2, 3}
	_, err = OpenAdmitted(v2Bytes, baseNdjson, []ExpectedStatementBinding{badPin}, OpenAdmittedOptions{LmsPubkey: dummyPk, LmsSignature: dummySig})
	assertCode("short meaning closure pin refused", err, "E_ABI_INVALID_ARG")

	// Closed/nil handle guard.
	var closedHandle AdmittedNpkgHandle
	closedHandle.closed = true
	_, err = closedHandle.LookupSymbol("zero_fn")
	assertCode("closed handle lookup refused", err, "E_ADMITTED_HANDLE_CLOSED")
	_, err = closedHandle.CallScalar6("zero_fn", 0, 0, 0, 0, 0, 0)
	assertCode("closed handle call refused", err, "E_ADMITTED_HANDLE_CLOSED")

	libPath := DiscoverVerifiedAbiLib("")
	if libPath != "" {
		_, err = OpenAdmitted(v2Bytes, baseNdjson, []ExpectedStatementBinding{stmt}, OpenAdmittedOptions{
			LmsPubkey:    dummyPk,
			LmsSignature: dummySig,
			LibPath:      libPath,
		})
		assertCode("live ABI rejects legacy v2 in OpenAdmitted", err, "E_NPKG_LEGACY_UNREPLAYED_RETIRED")

		_, err = AdmitNpkgV3(v2Bytes, baseNdjson, []ExpectedStatementBinding{stmt}, OpenAdmittedOptions{
			LmsPubkey:    dummyPk,
			LmsSignature: dummySig,
			LibPath:      libPath,
		})
		assertCode("live ABI rejects legacy v2 in AdmitNpkgV3", err, "E_NPKG_LEGACY_UNREPLAYED_RETIRED")

		// Forged generational u64 handle MUST fail closed cleanly through the live C-ABI table.
		abiHandle, abiErr := loadVerifiedAbiHandle(libPath)
		if abiErr != nil {
			t.Fatalf("loadVerifiedAbiHandle failed: %v", abiErr)
		}
		forged := &AdmittedNpkgHandle{
			abi:      abiHandle,
			handleID: 0xdeadbeefcafebabe,
		}
		_, err = forged.LookupSymbol("zero_fn")
		assertCode("forged handle lookup rejected", err, "E_ABI_INVALID_ARG")
		_, err = forged.CallScalar6("zero_fn", 0, 0, 0, 0, 0, 0)
		assertCode("forged handle call rejected", err, "E_ABI_INVALID_ARG")
		err = forged.Close()
		assertCode("forged handle close rejected", err, "E_ABI_INVALID_ARG")
	}
}
