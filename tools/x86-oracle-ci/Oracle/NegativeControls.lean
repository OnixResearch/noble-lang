-- Copyright 2026 OnixResearch / Noble contributors
-- SPDX-License-Identifier: Apache-2.0
import Oracle.Engine
import Oracle.ManualLock

/-!
# Fail-Closed Negative Controls (`Oracle.NegativeControls`)

Every negative control MUST be rejected fail-closed by the oracle. If ANY negative
control is unexpectedly accepted, the entire oracle CI run fails with non-zero exit code.

Controls covered:
- `(a1)` AMD erratum-1339 non-portable EVEX zeroing prefix (`EVEX.z=1, aaa=0` on `vprord`)
- `(a2)` AMD erratum-1339 non-portable EVEX broadcast prefix (`EVEX.b=1` on reg-reg `vpaddd`)
- `(b1)` Invalid 64-bit opcode (`0x06` legacy `PUSH ES`, `#UD` in long64 mode)
- `(b2)` Invalid/unmodelled 3-byte opcode (`0x0F 0x38 0xFF 0xC0`)
- `(c1)` Truncated EVEX prefix (`62 F1 65 08` EOF before opcode/ModRM/imm8)
- `(c2)` Truncated `mov rax, imm64` (`48 B8 D4 FF FF` EOF mid-immediate)
- `(d1)` Forbidden `measured` chip profile config (`measured`, `measured:zen5`)
- `(d2)` Forbidden `with*` narrowing configs (`withOrderedShootdowns`, `withCurrentCode`,
         `withExactTraps`, `withOrderedStartup`)
- `(d3)` Static source-scanner rejection of synthetic file injecting `X86.Chip.Claim`,
         `withOrderedShootdowns`, and `Evidence.measured`
-/

namespace Oracle.NegativeControls

open X86
open Oracle.ManualLock
open Oracle.Engine

structure NegControlResult where
  id : String
  description : String
  rejectedFailClosed : Bool
  intelDetail : String
  amdDetail : String
  oracleReason : String

private def runByteNegControl
    (id desc : String)
    (features : List Feature)
    (rawBytes : List UInt8) : NegControlResult :=
  let bs := u8ListToBytes rawBytes
  let intelD := mkVendorDialect .manualOnly .intel features
  let amdD := mkVendorDialect .manualOnly .amd features
  let intelPrefix :=
    match decodePrefix (decode intelD) bs with
    | .ok _ => "UNEXPECTED_ACCEPT"
    | .error e => e.describe
  let amdPrefix :=
    match decodePrefix (decode amdD) bs with
    | .ok _ => "UNEXPECTED_ACCEPT"
    | .error e => e.describe
  let decIntelNone := (decodeBytes intelD bs).isNone
  let decAmdNone := (decodeBytes amdD bs).isNone
  let report := auditByteStream .manualOnly id features bs
  let rejected := (!report.ok) && decIntelNone && decAmdNone
  { id := id
    description := desc
    rejectedFailClosed := rejected
    intelDetail := intelPrefix
    amdDetail := amdPrefix
    oracleReason := if report.ok then "UNEXPECTED_ACCEPT" else report.failureReason }

private def runConfigNegControl (id desc token : String) : NegControlResult :=
  match validateOracleConfig token with
  | .ok _ =>
    { id, description := desc, rejectedFailClosed := false,
      intelDetail := "n/a", amdDetail := "n/a", oracleReason := "UNEXPECTED_ACCEPT" }
  | .error err =>
    { id, description := desc, rejectedFailClosed := true,
      intelDetail := "config-gate", amdDetail := "config-gate", oracleReason := err }

private def runSourceScanNegControl : NegControlResult :=
  let synthetic :=
    "import X86.Chip.Claim\n" ++
    "def badProfile := Profile.withOrderedShootdowns (Profile.withCurrentCode Profile.all)\n" ++
    "def badEv := Evidence.measured\n"
  let hits := scanLeanSourceForbidden "synthetic_neg_control.lean" synthetic
  let rejected := hits.length ≥ 4
  { id := "NEG-D3-source-scan"
    description := "Static source scan rejects injected X86.Chip.Claim + withOrderedShootdowns + withCurrentCode + measured"
    rejectedFailClosed := rejected
    intelDetail := "static-scan"
    amdDetail := "static-scan"
    oracleReason := if rejected then s!"E_SOURCE_SCAN_REJECTED ({hits.length} violations caught)"
                    else s!"UNEXPECTED_ACCEPT (only {hits.length} hits)" }

def runAllNegativeControls : List NegControlResult := [
  -- (a1) AMD erratum-1339 EVEX zeroing (z=1) on unmasked EVEX vmovd xmm0, eax
  runByteNegControl
    "NEG-A1a-erratum1339-evex-zeroing-vmovd"
    "AMD erratum-1339 non-portable EVEX.z=1 on unmasked vmovd xmm0, eax (62 f1 7d 88 6e c0)"
    featuresAvx512VL
    [0x62, 0xF1, 0x7D, 0x88, 0x6E, 0xC0],

  -- (a1b) AMD erratum-1339 EVEX zeroing (z=1) mutated directly from resp_index_lf_avx512 vpcmpeqb
  runByteNegControl
    "NEG-A1b-erratum1339-evex-zeroing-vpcmpeqb"
    "AMD erratum-1339 non-portable EVEX.z=1 on resp_index vpcmpeqb k1, zmm1, zmm0 (62 f1 75 c8 74 c8)"
    featuresAvx512VL
    [0x62, 0xF1, 0x75, 0xC8, 0x74, 0xC8],

  -- (a1c) Non-portable EVEX zeroing (z=1, aaa=0) mutated directly from noble_blake3_compress vprord
  runByteNegControl
    "NEG-A1c-evex-zeroing-k0-vprord"
    "Invalid EVEX.z=1 with aaa=0 mutated from noble_blake3_compress vprord (62 f1 65 88 72 c3 10)"
    featuresAvx512VL
    [0x62, 0xF1, 0x65, 0x88, 0x72, 0xC3, 0x10],

  -- (a2) AMD erratum-1339 EVEX broadcast (b=1) on register-register vpaddd
  runByteNegControl
    "NEG-A2-erratum1339-evex-broadcast"
    "AMD erratum-1339 non-portable EVEX.b=1 broadcast bit on reg-reg vpaddd (62 f1 75 18 fe c2)"
    featuresAvx512VL
    [0x62, 0xF1, 0x75, 0x18, 0xFE, 0xC2],

  -- (b1) Invalid 64-bit opcode (0x06 = legacy PUSH ES, #UD in 64-bit mode)
  runByteNegControl
    "NEG-B1-invalid-opcode-64bit"
    "Invalid opcode in 64-bit long mode: 0x06 (legacy PUSH ES)"
    featuresScalar64
    [0x06],

  -- (b2) Invalid/unmodelled map 0F38 opcode (0x0F 0x38 0xFF 0xC0)
  runByteNegControl
    "NEG-B2-invalid-0f38-opcode"
    "Invalid/unmodelled 3-byte 0F38 opcode (0f 38 ff c0)"
    featuresAvx512VL
    [0x0F, 0x38, 0xFF, 0xC0],

  -- (c1) Truncated EVEX prefix (missing opcode/ModRM/imm8)
  runByteNegControl
    "NEG-C1-truncated-evex"
    "Truncated EVEX prefix EOF before opcode/ModRM (62 f1 65 08)"
    featuresAvx512VL
    [0x62, 0xF1, 0x65, 0x08],

  -- (c2) Truncated mov rax, imm64 (missing 5 immediate bytes)
  runByteNegControl
    "NEG-C2-truncated-mov-imm64"
    "Truncated mov rax, imm64 EOF mid-immediate (48 b8 d4 ff ff)"
    featuresScalar64
    [0x48, 0xB8, 0xD4, 0xFF, 0xFF],

  -- (d1) Forbidden `measured` chip profile
  runConfigNegControl
    "NEG-D1a-config-measured"
    "Forbidden `measured` chip profile rejected by manual-only config gate"
    "measured",
  runConfigNegControl
    "NEG-D1b-config-measured-zen5"
    "Forbidden `measured:zen5` chip profile rejected by manual-only config gate"
    "measured:zen5",

  -- (d2) Forbidden `with*` narrowing combinators
  runConfigNegControl
    "NEG-D2a-config-withOrderedShootdowns"
    "Forbidden `withOrderedShootdowns` narrowing rejected by manual-only config gate"
    "withOrderedShootdowns",
  runConfigNegControl
    "NEG-D2b-config-withCurrentCode"
    "Forbidden `withCurrentCode` narrowing rejected by manual-only config gate"
    "withCurrentCode",
  runConfigNegControl
    "NEG-D2c-config-withExactTraps"
    "Forbidden `withExactTraps` narrowing rejected by manual-only config gate"
    "withExactTraps",
  runConfigNegControl
    "NEG-D2d-config-withOrderedStartup"
    "Forbidden `withOrderedStartup` narrowing rejected by manual-only config gate"
    "withOrderedStartup",

  -- (d3) Static source-scanner rejection of synthetic injected non-manual Lean source
  runSourceScanNegControl
]

end Oracle.NegativeControls
