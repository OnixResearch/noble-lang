-- Copyright 2026 OnixResearch / Noble contributors
-- SPDX-License-Identifier: Apache-2.0
import X86.Decode.Encodable
import X86.Encode.Portable
import X86.Insn.General.Arithmetic
import X86.Insn.General.BitOps
import X86.Insn.General.Move
import X86.Insn.General.Shift
import X86.Insn.Simd.SimdInt
import X86.Insn.Simd.SimdMove
import X86.Insn.Simd.SimdShuffle
import X86.Proofs.Instances
import Oracle.ManualLock

/-!
# Offline Non-TCB x86-64 Differential Oracle Engine (`Oracle.Engine`)

Provides:
1. Prefix-consuming instruction stream decoding over Apache-2.0 `X86.decode`
   with explicit fail-closed failure classification (`invalid`, `tooLong`,
   `unmodelled`, `mayReject <Choice>`, `reserved <Choice>`, `truncated`).
2. Cross-vendor (`Intel` + `AMD`) exact `X86.decodeBytes` equality AND
   `X86.portableEncodings` verification on every instruction in a kernel byte image.
3. Single-instruction semantic step differential execution over `X86.Insn.*.run`
   for scalar general, bit-manipulation (BMI1/BSWAP), shift/rotate, and AVX2/AVX-512VL
   SIMD instructions in 64-bit long mode.
-/

namespace Oracle.Engine

open X86
open Oracle.ManualLock

/-! ## Hex & Byte Utilities -/

def u8ToByte (u : UInt8) : Byte := BitVec.ofNat 8 u.toNat

def u8ListToBytes (us : List UInt8) : List Byte := us.map u8ToByte

private def hexDigit (n : Nat) : Char :=
  match n &&& 0x0f with
  | 0  => '0' | 1  => '1' | 2  => '2' | 3  => '3'
  | 4  => '4' | 5  => '5' | 6  => '6' | 7  => '7'
  | 8  => '8' | 9  => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _  => 'f'

def bytesToHex (bs : List Byte) : String :=
  String.ofList <| bs.foldr (fun b acc =>
    hexDigit (b.toNat >>> 4) :: hexDigit (b.toNat &&& 0x0f) :: acc) []

private def hexNibble? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

def parseHexBytes (raw : String) : Except String (List Byte) := do
  let filtered := raw.toList.filter (fun c => !c.isWhitespace && c != ',' && c != '_')
  let rec go (cs : List Char) (acc : List Byte) : Except String (List Byte) :=
    match cs with
    | [] => .ok acc.reverse
    | '0' :: 'x' :: rest | '0' :: 'X' :: rest => go rest acc
    | h :: l :: rest =>
      match hexNibble? h, hexNibble? l with
      | some hi, some lo => go rest (BitVec.ofNat 8 (hi * 16 + lo) :: acc)
      | _, _ => .error s!"E_BAD_HEX: invalid hex byte `{h}{l}`"
    | [c] => .error s!"E_BAD_HEX: odd number of hex digits ending in `{c}`"
  termination_by cs.length
  go filtered []

/-! ## Manual-Only Feature Profiles & Dialects -/

def featuresScalar64 : List Feature := [
  .cmov, .sse, .sse2
]

def featuresAvx2Bmi1 : List Feature := [
  .cmov, .sse, .sse2, .sse3, .ssse3, .sse41, .sse42,
  .popcnt, .xsave, .osxsave, .avx, .avx2, .bmi1, .bmi2
]

def featuresAvx512VL : List Feature :=
  featuresAvx2Bmi1 ++ [.avx512f, .avx512vl, .avx512bw, .avx512dq]

/-- Construct a manual-only baseline dialect (Intel baseline, extended across both vendors
    by `portableEncodings`). Accepts ONLY `OracleEvidenceMode.manualOnly`. -/
def mkBaselineDialect (_mode : OracleEvidenceMode) (features : List Feature) : Decode.Dialect :=
  Encode.baseline .long64 features

/-- Construct a manual-only vendor-specific dialect (`Intel` or `AMD`). -/
def mkVendorDialect (mode : OracleEvidenceMode) (v : Vendor) (features : List Feature) :
    Decode.Dialect :=
  let base := mkBaselineDialect mode features
  { base with cpu := { base.cpu with vendor := v } }

/-! ## Fail-Closed Prefix Decoder & Stream Auditor -/

def choiceLabel : Choice → String
  | .zeroingIgnored => "zeroingIgnored (AMD erratum 1339)"
  | .broadcastIgnored => "broadcastIgnored (AMD erratum 1339)"
  | .storeEvexBitIgnored => "storeEvexBitIgnored (AMD erratum 1339)"
  | .highVectorIgnored => "highVectorIgnored"
  | .scalarVexLength => "scalarVexLength"
  | .clwbUnderVex => "clwbUnderVex"
  | .udSkipsOperand => "udSkipsOperand"
  | .systemPrefixIgnored => "systemPrefixIgnored"
  | .kernelPrefixIgnored => "kernelPrefixIgnored"
  | .waitPrefixIgnored => "waitPrefixIgnored"
  | .xcrPrefixIgnored => "xcrPrefixIgnored"
  | .pkruPrefixIgnored => "pkruPrefixIgnored"
  | .clzeroPrefixIgnored => "clzeroPrefixIgnored"
  | .rdpruPrefixIgnored => "rdpruPrefixIgnored"
  | _ => "otherChoice"

def instrFamily : Instr → String
  | .move _ => "move"
  | .exchange _ => "exchange"
  | .stack _ => "stack"
  | .arithmetic _ => "arithmetic"
  | .shift _ => "shift"
  | .bitOps _ => "bitOps"
  | .branch _ => "branch"
  | .far _ => "far"
  | .string _ => "string"
  | .port _ => "port"
  | .flag _ => "flag"
  | .segment _ => "segment"
  | .cache _ => "cache"
  | .x87 _ => "x87"
  | .mmxMove _ => "mmxMove"
  | .simdMove _ => "simdMove"
  | .simdInt _ => "simdInt"
  | .simdCompare _ => "simdCompare"
  | .simdShuffle _ => "simdShuffle"
  | .opmask _ => "opmask"
  | .simdFloat _ => "simdFloat"
  | .simdMath _ => "simdMath"
  | .simdConvert _ => "simdConvert"
  | .crypto _ => "crypto"
  | .amx _ => "amx"
  | .state _ => "state"
  | .system _ => "system"
  | .privileged _ => "privileged"
  | .wait _ => "wait"
  | .tsx _ => "tsx"
  | .cet _ => "cet"
  | .uintr _ => "uintr"
  | .vmx _ => "vmx"
  | .svm _ => "svm"
  | .confidential _ => "confidential"

inductive DecodeFailure where
  | invalid
  | tooLong
  | unmodelled
  | mayReject (choice : Choice)
  | reserved (choice : Choice)
  | truncated (consumedBytes : Nat)

def DecodeFailure.describe : DecodeFailure → String
  | .invalid => "E_DECODE_INVALID (#UD)"
  | .tooLong => "E_DECODE_TOO_LONG (>15 bytes, #GP)"
  | .unmodelled => "E_DECODE_UNMODELLED"
  | .mayReject c => s!"E_DECODE_NON_PORTABLE_CHOICE (mayReject: {choiceLabel c})"
  | .reserved c => s!"E_DECODE_RESERVED_CHOICE (reserved: {choiceLabel c})"
  | .truncated n => s!"E_DECODE_TRUNCATED (EOF after {n} byte(s))"

/-- Consume one instruction from the head of `bs` using `X86.Decode.Parser`, failing closed on
    any `#UD`, `#GP`, unmodelled extension, choice-dependent quirk (`mayReject`/`reserved`),
    or unexpected EOF. -/
def decodePrefix {α : Type} (p : Decode.Parser α) (bs : List Byte) :
    Except DecodeFailure (α × List Byte × List Byte) :=
  let rec go (parser : Decode.Parser α) (rem : List Byte) (acc : List Byte) :
      Except DecodeFailure (α × List Byte × List Byte) :=
    match parser with
    | .ret a => .ok (a, acc.reverse, rem)
    | .invalid => .error .invalid
    | .tooLong => .error .tooLong
    | .unmodelled => .error .unmodelled
    | .mayReject c _ => .error (.mayReject c)
    | .reserved c _ => .error (.reserved c)
    | .next k =>
      match rem with
      | [] => .error (.truncated acc.length)
      | b :: rest => go (k b) rest (b :: acc)
  go p bs []

structure DecodedInsnReport where
  offset : Nat
  bytes : List Byte
  family : String
  intelDecodeOk : Bool
  amdDecodeOk : Bool
  vendorAgree : Bool
  portableEncodingOk : Bool

structure StreamAuditReport where
  name : String
  totalBytes : Nat
  decodedInsns : Nat
  portableInsns : Nat
  ok : Bool
  failureOffset : Option Nat := none
  failureBytesHex : String := ""
  failureReason : String := ""
  familyCounts : List (String × Nat) := []

private def bumpFamily (counts : List (String × Nat)) (fam : String) : List (String × Nat) :=
  match counts with
  | [] => [(fam, 1)]
  | (k, v) :: rest =>
    if k == fam then (k, v + 1) :: rest
    else (k, v) :: bumpFamily rest fam

/-- Check a single decoded instruction against Intel `decodeBytes`, AMD `decodeBytes`,
    and `portableEncodings` under the baseline dialect. -/
def checkSingleInsnPortability
    (mode : OracleEvidenceMode)
    (features : List Feature)
    (insnBytes : List Byte) : Except String (Instr × Bool) := do
  let baseD := mkBaselineDialect mode features
  let intelD := mkVendorDialect mode .intel features
  let amdD := mkVendorDialect mode .amd features
  -- First run prefix parser on both vendors to surface exact choice/invalid/truncated reason.
  let (iIntel, consIntel, remIntel) ←
    match decodePrefix (decode intelD) insnBytes with
    | .ok r => .ok r
    | .error e => .error s!"intel {e.describe} on {bytesToHex insnBytes}"
  if !remIntel.isEmpty then
    throw s!"E_TRAILING_BYTES: intel parser left {remIntel.length} trailing byte(s)"
  let (iAmd, _consAmd, remAmd) ←
    match decodePrefix (decode amdD) insnBytes with
    | .ok r => .ok r
    | .error e => .error s!"amd {e.describe} on {bytesToHex insnBytes}"
  if !remAmd.isEmpty then
    throw s!"E_TRAILING_BYTES: amd parser left {remAmd.length} trailing byte(s)"
  -- Confirm exact `X86.decodeBytes` parity on both vendors.
  let decI := decodeBytes intelD consIntel
  let decA := decodeBytes amdD consIntel
  if decI != some iIntel then
    throw s!"E_DECODEBYTES_MISMATCH: intel decodeBytes disagreed on {bytesToHex consIntel}"
  if decA != some iAmd then
    throw s!"E_DECODEBYTES_MISMATCH: amd decodeBytes disagreed on {bytesToHex consIntel}"
  if iIntel != iAmd then
    throw s!"E_VENDOR_DIVERGENCE: Intel and AMD decoded different Instr ASTs for {bytesToHex consIntel}"
  -- Verify cross-vendor + forward-compatible portability via `X86.portableEncodings`.
  let portables := portableEncodings baseD iIntel
  let isPortable := portables.contains consIntel
  if !isPortable then
    throw s!"E_NON_PORTABLE_ENCODING: bytes {bytesToHex consIntel} ({instrFamily iIntel}) not in portableEncodings"
  .ok (iIntel, isPortable)

/-- Audit an entire contiguous kernel byte stream: EVERY instruction must decode cleanly
    under BOTH Intel and AMD `decodeBytes` (with identical `Instr` AST and zero `mayReject`/
    `reserved` vendor quirks) AND belong to `X86.portableEncodings`. -/
def auditByteStream
    (mode : OracleEvidenceMode)
    (name : String)
    (features : List Feature)
    (bytes : List Byte) : StreamAuditReport :=
  let baseD := mkBaselineDialect mode features
  let intelD := mkVendorDialect mode .intel features
  let amdD := mkVendorDialect mode .amd features
  let total := bytes.length
  let rec loop (rem : List Byte) (offset : Nat) (nDec nPort : Nat)
      (fams : List (String × Nat)) (fuel : Nat) : StreamAuditReport :=
    match fuel with
    | 0 =>
      { name, totalBytes := total, decodedInsns := nDec, portableInsns := nPort, ok := false,
        failureOffset := some offset, failureBytesHex := bytesToHex (rem.take 15),
        failureReason := "E_AUDIT_FUEL_EXHAUSTED", familyCounts := fams }
    | fuel' + 1 =>
      match rem with
      | [] =>
        { name, totalBytes := total, decodedInsns := nDec, portableInsns := nPort, ok := true,
          familyCounts := fams }
      | _ =>
        match decodePrefix (decode intelD) rem with
        | .error e =>
          { name, totalBytes := total, decodedInsns := nDec, portableInsns := nPort, ok := false,
            failureOffset := some offset, failureBytesHex := bytesToHex (rem.take 15),
            failureReason := s!"intel {e.describe}", familyCounts := fams }
        | .ok (iIntel, consBytes, rest) =>
          if consBytes.isEmpty then
            { name, totalBytes := total, decodedInsns := nDec, portableInsns := nPort, ok := false,
              failureOffset := some offset, failureBytesHex := bytesToHex (rem.take 15),
              failureReason := "E_ZERO_LENGTH_INSN", familyCounts := fams }
          else
            match decodeBytes intelD consBytes, decodeBytes amdD consBytes with
            | some di, some da =>
              if di != iIntel || da != iIntel then
                { name, totalBytes := total, decodedInsns := nDec, portableInsns := nPort, ok := false,
                  failureOffset := some offset, failureBytesHex := bytesToHex consBytes,
                  failureReason := "E_VENDOR_DECODE_DIVERGENCE", familyCounts := fams }
              else
                let portOk := (portableEncodings baseD iIntel).contains consBytes
                if !portOk then
                  { name, totalBytes := total, decodedInsns := nDec + 1, portableInsns := nPort, ok := false,
                    failureOffset := some offset, failureBytesHex := bytesToHex consBytes,
                    failureReason := s!"E_NON_PORTABLE_ENCODING ({instrFamily iIntel})",
                    familyCounts := bumpFamily fams (instrFamily iIntel) }
                else
                  loop rest (offset + consBytes.length) (nDec + 1) (nPort + 1)
                    (bumpFamily fams (instrFamily iIntel)) fuel'
            | _, none =>
              let amdReason :=
                match decodePrefix (decode amdD) consBytes with
                | .error e => e.describe
                | .ok _ => "E_AMD_DECODEBYTES_NONE"
              { name, totalBytes := total, decodedInsns := nDec, portableInsns := nPort, ok := false,
                failureOffset := some offset, failureBytesHex := bytesToHex consBytes,
                failureReason := s!"amd rejected ({amdReason})", familyCounts := fams }
            | none, _ =>
              { name, totalBytes := total, decodedInsns := nDec, portableInsns := nPort, ok := false,
                failureOffset := some offset, failureBytesHex := bytesToHex consBytes,
                failureReason := "E_INTEL_DECODEBYTES_NONE", familyCounts := fams }
  loop bytes 0 0 0 [] (total + 1)

/-! ## Single-Instruction Semantic Step Differential Engine (`X86.Insn.*.run`) -/

/-- Clean 64-bit long-mode `Regs` with AVX2 + AVX-512 (`OSFXSR | OSXSAVE`, `XCR0 = 0xE7`)
    enabled for pure single-instruction register/SIMD differential stepping. -/
def long64Regs
    (gprs : List (Gpr × Bits 64) := [])
    (vecs : List (VReg × Bits 512) := [])
    (masks : List (KReg × Bits 64) := [])
    (rip : Bits 64 := 0x1000#64) : Regs :=
  let data := Segment.flatData (.ofBits 0x10#16) ring0
  let gprTbl := gprs.foldl (fun t (r, v) => t.set r v) (Table.const 0#64)
  let vecTbl := vecs.foldl (fun t (r, v) => t.set r v) (Table.const 0#512)
  let maskTbl := masks.foldl (fun t (r, v) => t.set r v) (Table.const 0#64)
  { gpr := gprTbl
    vec := vecTbl
    mask := maskTbl
    rip := rip
    flags := .ofBits 0#64
    systemFlags := .ofBits 0#64
    mxcsr := .initial
    pkru := 0#32
    ssp := 0#64
    x87 := .initial
    tiles := .initial
    cs := .flatCode64 (.ofBits 0x08#16) ring0
    ss := data, ds := data, es := data, fs := data, gs := data
    ldtr := .empty (.null ring0)
    tr := ⟨⟨.null ring0, ⟨0#64, 0xFFFF#32⟩, 0x8B#16⟩, .b32⟩
    gdtr := ⟨0#64, 0xFFFF#16⟩
    idtr := ⟨0#64, 0xFFFF#16⟩
    cpl := ring0
    cr0 := Cr0.ofBits 0x80000011#64    -- PE | ET | PG
    cr2 := 0#64
    cr3 := .ofBits 0#64
    cr4 := Cr4.ofBits 0x00040620#64    -- PAE | OSFXSR | OSXMMEXCPT | OSXSAVE
    cr8 := 0#4
    xcr0 := (Xcr0.ofBits 0xE7#64).get rfl -- x87 | SSE | AVX | opmask | ZMM_Hi256 | Hi16_ZMM
    efer := .known 0x500#64            -- LME | LMA
    debug := .initial
    xss := 0#64
    xfd := 0#64
    xfdErr := 0#64
    pkrs := 0#32
    uintr := .initial
    virt := .initial
    pasid := 0#64
    userMsrCtl := 0#64
    star := Star.ofBits 0#64
    lstar := 0#64
    cstar := 0#64
    fmask := 0#64
    kernelGsBase := 0#64
    sysenter := ⟨.null ring0, 0#64, 0#64, 0#16⟩
    tscAux := 0#32
    tscAdjust := 0#64
    cet := .initial
    fred := .initial
    pat := 0x0007040600070406#64
    hidden := .initial }

/-- Dispatch the pure register/SIMD instruction families shimmed in `tools/x86-oracle-ci/`. -/
def runShimmedInstr : Instr → Option (Sem Unit)
  | .arithmetic i => some i.run
  | .move i => some i.run
  | .shift i => some i.run
  | .bitOps i => some i.run
  | .simdInt i => some i.run
  | .simdShuffle i => some i.run
  | .simdMove i => some i.run
  | _ => none

/-- Deterministically evaluate a pure register-only `Prog Regs` tree (no memory I/O). -/
def evalPureProg (p : Prog Regs) (fuel : Nat := 256) : Except String Regs :=
  match fuel with
  | 0 => .error "E_STEP_FUEL_EXHAUSTED"
  | fuel' + 1 =>
    match p with
    | .ret r => .ok r
    | .exit (.raise _) => .error "E_STEP_RAISED_EXCEPTION"
    | .exit (.stop _) => .error "E_STEP_STOPPED"
    | .exit .resume => .error "E_STEP_RESUME"
    | .exit (.stuck _) => .error "E_STEP_STUCK_UNMODELLED"
    | .ask (.any _) k => evalPureProg (k 0) fuel'
    | .ask (.choice _) k => evalPureProg (k false) fuel'
    | .ask (.persist _) k => evalPureProg (k ()) fuel'
    | .ask _ _ => .error "E_STEP_NON_PURE_REQUEST"

/-- Decode exact bytes under `mode` + `features`, verify cross-vendor portability, and
    execute one architectural step through `X86.Insn.*.run` starting from `r0`. -/
def decodeAndStepReg
    (mode : OracleEvidenceMode)
    (features : List Feature)
    (bytes : List Byte)
    (r0 : Regs) : Except String (Instr × Regs) := do
  let (inst, _) ← checkSingleInsnPortability mode features bytes
  let some sem := runShimmedInstr inst
    | throw s!"E_STEP_FAMILY_UNSHIMMED: `{instrFamily inst}` not in pure-step subset"
  let cpu := (mkBaselineDialect mode features).cpu
  let rStart := { r0 with rip := r0.rip + BitVec.ofNat 64 bytes.length }
  let rEnd ← evalPureProg (Sem.run sem cpu rStart)
  .ok (inst, rEnd)

end Oracle.Engine
