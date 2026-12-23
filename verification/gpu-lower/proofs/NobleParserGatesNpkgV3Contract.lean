/-
  NobleParserGatesNpkgV3Contract.lean
  ===================================
  Consumer-Owned `.npkg` v3 Code-Bound ISA-Refinement Contracts for Noble's 4 Constant-Time
  Reflective Parser Gate Standards:
    1. IETF RFC 9112 (`rfc9112_http1`)  — HTTP/1.1 anti-smuggling gate (`89 B` x86-64)
    2. IETF RFC 1035 (`rfc1035_dns`)    — DNS backward-pointer compression-loop gate (`85 B` x86-64)
    3. IETF RFC 8949 (`rfc8949_cbor`)   — Canonical CBOR structural gate (`134 B` x86-64)
    4. ITU-T X.690   (`x690_asn1_der`)  — Canonical ASN.1 DER TLV gate (`148 B` x86-64)

  CRITICAL CODE-BINDING INVARIANT:
  Every consumer predicate (`Rfc9112Http1GateRefinesStd`, `Rfc1035DnsGateRefinesStd`,
  `Rfc8949CborGateRefinesStd`, `X690Asn1DerGateRefinesStd`) is parameterized strictly by
  `codeBytes : List UInt8` and NEVER references the concrete candidate byte definition or its
  `ExecCert` record, so `DeltaCodeBinding` keeps the candidate bytes strictly inside the
  untrusted `NLD1` delta and cryptographically pins `BLAKE3(codeBytes) == BLAKE3(npkg.exec_text)`.

  Verification Discipline:
  - ZERO new `inductive`/`structure` declarations (`lean-core-uniqueness` clean).
  - ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
  - `#print axioms` strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
  - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
    and `leanchecker-paranoid --fresh`.
-/

import NobleBaseDefs
import NobleReflectiveExecCertSem
import NobleReflectiveParseByteProof
import NobleCborCanonByteProof
import NobleAsn1DerByteProof

namespace NobleParserGatesNpkgV3Contract

open NobleBaseDefs
open NobleReflectiveExecCertSem
open NobleReflectiveParseByteProof
open NobleCborCanonByteProof
open NobleAsn1DerByteProof

/-- Consumer-owned entry-state precondition for a read-only `byteLen`-byte struct passed in `rdi`
    with `8`-byte static stack usage. Equivalent by `rfl` to `ValidEntryState` for any cert with
    `memBounds := [{ baseReg := .rdi, byteLen := byteLen, isWritable := false }]` and
    `staticStackBytes := 8`, WITHOUT referencing the candidate's `codeBytes`. -/
def ParserGateEntryPre (byteLen : Nat) (st0 : MachineState) : Prop :=
  st0.pc = 0 ∧
  st0.halted = false ∧
  st0.maxStack ≤ 8 ∧
  (∀ b ∈ ([{ baseReg := .rdi, byteLen := byteLen, isWritable := false }] : List MemBoundSpec),
    ∀ disp : Nat, disp + 8 ≤ b.byteLen →
      let addr :=
        if disp == 0 then st0.gprs.get b.baseReg
        else st0.gprs.get b.baseReg + BitVec.ofNat 64 disp
      inAnyRangeSpanB addr 8 st0.readable = true ∧
      (b.isWritable = true → inAnyRangeSpanB addr 8 st0.writable = true))

/-- Consumer-owned `.npkg` v3 code-bound refinement contract for `rfc9112_http1`. -/
def Rfc9112Http1GateRefinesStd (codeBytes : List UInt8) : Prop :=
  (∀ st0 : MachineState, ParserGateEntryPre 40 st0 →
    ∃ stF tr,
      execMachineBytes codeBytes 28 st0 = some (stF, tr) ∧
      stF.halted = true ∧
      stF.gprs.get .rax = http1SmugglingGateSpec
        (readU64 st0.mem st0.gprs.rdi) (readU64 st0.mem (st0.gprs.rdi + 8#64))
        (readU64 st0.mem (st0.gprs.rdi + 16#64)) (readU64 st0.mem (st0.gprs.rdi + 24#64))
        (readU64 st0.mem (st0.gprs.rdi + 32#64)) ∧
      (∀ r : Gpr, r.isCalleeSaved = true → stF.gprs.get r = st0.gprs.get r) ∧
      stF.maxStack ≤ 64 ∧ tr = http1GateCtTrace st0.gprs.rdi) ∧
  CtSecretIndependent
    (fun (x y : { st : MachineState // ParserGateEntryPre 40 st }) =>
      publicGprsEq [.rdi] x.val y.val)
    (fun x => (execMachineBytes codeBytes 28 x.val).map Prod.snd)

/-- Proved 89-byte x86-64 RFC 9112 anti-smuggling gate satisfies `Rfc9112Http1GateRefinesStd`. -/
theorem rfc9112_http1_gate_refines_std :
    Rfc9112Http1GateRefinesStd NobleReflectiveParseByteProof.http1SmugglingGateCodeBytes :=
  http1_smuggling_gate_reflective_verified

/-- Consumer-owned `.npkg` v3 code-bound refinement contract for `rfc1035_dns`. -/
def Rfc1035DnsGateRefinesStd (codeBytes : List UInt8) : Prop :=
  (∀ st0 : MachineState, ParserGateEntryPre 40 st0 →
    ∃ stF tr,
      execMachineBytes codeBytes 26 st0 = some (stF, tr) ∧
      stF.halted = true ∧
      stF.gprs.get .rax = dnsPtrLoopGateSpec
        (readU64 st0.mem st0.gprs.rdi) (readU64 st0.mem (st0.gprs.rdi + 8#64))
        (readU64 st0.mem (st0.gprs.rdi + 16#64)) (readU64 st0.mem (st0.gprs.rdi + 24#64))
        (readU64 st0.mem (st0.gprs.rdi + 32#64)) ∧
      (∀ r : Gpr, r.isCalleeSaved = true → stF.gprs.get r = st0.gprs.get r) ∧
      stF.maxStack ≤ 64 ∧ tr = dnsGateCtTrace st0.gprs.rdi) ∧
  CtSecretIndependent
    (fun (x y : { st : MachineState // ParserGateEntryPre 40 st }) =>
      publicGprsEq [.rdi] x.val y.val)
    (fun x => (execMachineBytes codeBytes 26 x.val).map Prod.snd)

/-- Proved 85-byte x86-64 RFC 1035 pointer-loop gate satisfies `Rfc1035DnsGateRefinesStd`. -/
theorem rfc1035_dns_gate_refines_std :
    Rfc1035DnsGateRefinesStd NobleReflectiveParseByteProof.dnsPtrLoopGateCodeBytes :=
  dns_ptr_loop_gate_reflective_verified

/-- Consumer-owned `.npkg` v3 code-bound refinement contract for `rfc8949_cbor`. -/
def Rfc8949CborGateRefinesStd (codeBytes : List UInt8) : Prop :=
  (∀ st0 : MachineState, ParserGateEntryPre 56 st0 →
    ∃ stF tr,
      execMachineBytes codeBytes 42 st0 = some (stF, tr) ∧
      stF.halted = true ∧
      stF.gprs.get .rax = cborCanonGateSpec
        (readU64 st0.mem st0.gprs.rdi) (readU64 st0.mem (st0.gprs.rdi + 8#64))
        (readU64 st0.mem (st0.gprs.rdi + 16#64)) (readU64 st0.mem (st0.gprs.rdi + 24#64))
        (readU64 st0.mem (st0.gprs.rdi + 32#64)) (readU64 st0.mem (st0.gprs.rdi + 40#64))
        (readU64 st0.mem (st0.gprs.rdi + 48#64)) ∧
      (∀ r : Gpr, r.isCalleeSaved = true → stF.gprs.get r = st0.gprs.get r) ∧
      stF.maxStack ≤ 64 ∧ tr = cborCanonCtTrace st0.gprs.rdi) ∧
  CtSecretIndependent
    (fun (x y : { st : MachineState // ParserGateEntryPre 56 st }) =>
      publicGprsEq [.rdi] x.val y.val)
    (fun x => (execMachineBytes codeBytes 42 x.val).map Prod.snd)

/-- Proved 134-byte x86-64 RFC 8949 canonical CBOR gate satisfies `Rfc8949CborGateRefinesStd`. -/
theorem rfc8949_cbor_gate_refines_std :
    Rfc8949CborGateRefinesStd NobleCborCanonByteProof.cborCanonGateCodeBytes :=
  cbor_canon_gate_reflective_verified

/-- Consumer-owned `.npkg` v3 code-bound refinement contract for `x690_asn1_der`. -/
def X690Asn1DerGateRefinesStd (codeBytes : List UInt8) : Prop :=
  (∀ st0 : MachineState, ParserGateEntryPre 56 st0 →
    ∃ stF tr,
      execMachineBytes codeBytes 46 st0 = some (stF, tr) ∧
      stF.halted = true ∧
      stF.gprs.get .rax = asn1DerGateSpec
        (readU64 st0.mem st0.gprs.rdi) (readU64 st0.mem (st0.gprs.rdi + 8#64))
        (readU64 st0.mem (st0.gprs.rdi + 16#64)) (readU64 st0.mem (st0.gprs.rdi + 24#64))
        (readU64 st0.mem (st0.gprs.rdi + 32#64)) (readU64 st0.mem (st0.gprs.rdi + 40#64))
        (readU64 st0.mem (st0.gprs.rdi + 48#64)) ∧
      (∀ r : Gpr, r.isCalleeSaved = true → stF.gprs.get r = st0.gprs.get r) ∧
      stF.maxStack ≤ 64 ∧ tr = asn1DerCtTrace st0.gprs.rdi) ∧
  CtSecretIndependent
    (fun (x y : { st : MachineState // ParserGateEntryPre 56 st }) =>
      publicGprsEq [.rdi] x.val y.val)
    (fun x => (execMachineBytes codeBytes 46 x.val).map Prod.snd)

/-- Proved 148-byte x86-64 ITU-T X.690 DER gate satisfies `X690Asn1DerGateRefinesStd`. -/
theorem x690_asn1_der_gate_refines_std :
    X690Asn1DerGateRefinesStd NobleAsn1DerByteProof.asn1DerGateCodeBytes :=
  asn1_der_gate_reflective_verified

end NobleParserGatesNpkgV3Contract
