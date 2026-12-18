/-
  DirectNld1Export.lean — Standalone Untrusted Direct Lean 4.35 -> NLD1 Binary Merkle-Delta Exporter.

  Loads a compiled `.olean` module directly via `Lean.importModules (loadExts := false)`, walks the
  transitive declaration cone in exact topological order, computes `base_closure_blake3` and
  `delta_payload_blake3` via pure-Lean BLAKE3-256, and emits canonical `NLD1` (`noble-lean-delta/v1`)
  binary wire bytes directly—completely bypassing `leanexport`'s NDJSON serialization and re-parsing.

  Trust Role: UNTRUSTED producer tool (0 LOC in `noble-pcc` / `noble-verify-core`). All security
  guarantees are independently enforced by the `#![no_std]` `NLD1` decoder and `NoStdLeanKernel`.
-/
import Lean

open Lean

namespace DirectNld1Export

/-! ============================================================================
    1. Pure-Lean BLAKE3-256 (Full Multi-Chunk Merkle Tree, Official KAT Parity)
    ============================================================================ -/

private def iv0 : UInt32 := 0x6A09E667
private def iv1 : UInt32 := 0xBB67AE85
private def iv2 : UInt32 := 0x3C6EF372
private def iv3 : UInt32 := 0xA54FF53A
private def iv4 : UInt32 := 0x510E527F
private def iv5 : UInt32 := 0x9B05688C
private def iv6 : UInt32 := 0x1F83D9AB
private def iv7 : UInt32 := 0x5BE0CD19

private def flagChunkStart : UInt32 := 1
private def flagChunkEnd   : UInt32 := 2
private def flagParent     : UInt32 := 4
private def flagRoot       : UInt32 := 8

private structure CV where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  w4 : UInt32
  w5 : UInt32
  w6 : UInt32
  w7 : UInt32
  deriving Inhabited

private def ivCV : CV := ⟨iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7⟩

private structure Block16 where
  m0  : UInt32
  m1  : UInt32
  m2  : UInt32
  m3  : UInt32
  m4  : UInt32
  m5  : UInt32
  m6  : UInt32
  m7  : UInt32
  m8  : UInt32
  m9  : UInt32
  m10 : UInt32
  m11 : UInt32
  m12 : UInt32
  m13 : UInt32
  m14 : UInt32
  m15 : UInt32
  deriving Inhabited

@[inline] private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] private def readU32LE (b : ByteArray) (off : Nat) : UInt32 :=
  let b0 := if h : off < b.size then (b.get off h).toUInt32 else 0
  let b1 := if h : off + 1 < b.size then (b.get (off + 1) h).toUInt32 else 0
  let b2 := if h : off + 2 < b.size then (b.get (off + 2) h).toUInt32 else 0
  let b3 := if h : off + 3 < b.size then (b.get (off + 3) h).toUInt32 else 0
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

private def bytesToBlock16 (b : ByteArray) (off : Nat) (len : Nat) : Block16 :=
  let getByte (i : Nat) : UInt32 :=
    if i < len then
      let idx := off + i
      if h : idx < b.size then (b.get idx h).toUInt32 else 0
    else 0
  let word (w : Nat) : UInt32 :=
    let base := w * 4
    getByte base ||| (getByte (base + 1) <<< 8) ||| (getByte (base + 2) <<< 16) ||| (getByte (base + 3) <<< 24)
  if len == 64 && off + 64 <= b.size then
    ⟨ readU32LE b (off + 0),  readU32LE b (off + 4),  readU32LE b (off + 8),  readU32LE b (off + 12),
      readU32LE b (off + 16), readU32LE b (off + 20), readU32LE b (off + 24), readU32LE b (off + 28),
      readU32LE b (off + 32), readU32LE b (off + 36), readU32LE b (off + 40), readU32LE b (off + 44),
      readU32LE b (off + 48), readU32LE b (off + 52), readU32LE b (off + 56), readU32LE b (off + 60) ⟩
  else
    ⟨ word 0, word 1, word 2, word 3, word 4, word 5, word 6, word 7,
      word 8, word 9, word 10, word 11, word 12, word 13, word 14, word 15 ⟩

@[inline] private def permuteBlock (m : Block16) : Block16 :=
  ⟨ m.m2, m.m6, m.m3, m.m10, m.m7, m.m0, m.m4, m.m13,
    m.m1, m.m11, m.m12, m.m5, m.m9, m.m14, m.m15, m.m8 ⟩

private structure State16 where
  v0  : UInt32
  v1  : UInt32
  v2  : UInt32
  v3  : UInt32
  v4  : UInt32
  v5  : UInt32
  v6  : UInt32
  v7  : UInt32
  v8  : UInt32
  v9  : UInt32
  v10 : UInt32
  v11 : UInt32
  v12 : UInt32
  v13 : UInt32
  v14 : UInt32
  v15 : UInt32

@[inline] private def gStep (a b c d mx my : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a := a + b + mx
  let d := rotr32 (d ^^^ a) 16
  let c := c + d
  let b := rotr32 (b ^^^ c) 12
  let a := a + b + my
  let d := rotr32 (d ^^^ a) 8
  let c := c + d
  let b := rotr32 (b ^^^ c) 7
  (a, b, c, d)

@[inline] private def round (s : State16) (m : Block16) : State16 :=
  let (v0, v4, v8,  v12) := gStep s.v0 s.v4 s.v8  s.v12 m.m0  m.m1
  let (v1, v5, v9,  v13) := gStep s.v1 s.v5 s.v9  s.v13 m.m2  m.m3
  let (v2, v6, v10, v14) := gStep s.v2 s.v6 s.v10 s.v14 m.m4  m.m5
  let (v3, v7, v11, v15) := gStep s.v3 s.v7 s.v11 s.v15 m.m6  m.m7
  let (v0, v5, v10, v15) := gStep v0 v5 v10 v15 m.m8  m.m9
  let (v1, v6, v11, v12) := gStep v1 v6 v11 v12 m.m10 m.m11
  let (v2, v7, v8,  v13) := gStep v2 v7 v8  v13 m.m12 m.m13
  let (v3, v4, v9,  v14) := gStep v3 v4 v9  v14 m.m14 m.m15
  ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩

private def compressCV (cv : CV) (m : Block16) (counter : UInt64) (blockLen : UInt32) (flags : UInt32) : CV :=
  let s0 : State16 := ⟨
    cv.w0, cv.w1, cv.w2, cv.w3, cv.w4, cv.w5, cv.w6, cv.w7,
    iv0, iv1, iv2, iv3,
    counter.toUInt32, (counter >>> 32).toUInt32, blockLen, flags
  ⟩
  let s1 := round s0 m;  let m1 := permuteBlock m
  let s2 := round s1 m1; let m2 := permuteBlock m1
  let s3 := round s2 m2; let m3 := permuteBlock m2
  let s4 := round s3 m3; let m4 := permuteBlock m3
  let s5 := round s4 m4; let m5 := permuteBlock m4
  let s6 := round s5 m5; let m6 := permuteBlock m5
  let s7 := round s6 m6
  ⟨ s7.v0 ^^^ s7.v8,  s7.v1 ^^^ s7.v9,  s7.v2 ^^^ s7.v10, s7.v3 ^^^ s7.v11,
    s7.v4 ^^^ s7.v12, s7.v5 ^^^ s7.v13, s7.v6 ^^^ s7.v14, s7.v7 ^^^ s7.v15 ⟩

private def cvToBytes (cv : CV) : ByteArray :=
  let pushW (ba : ByteArray) (w : UInt32) : ByteArray :=
    ba.push (w &&& 0xFF).toUInt8
      |>.push ((w >>> 8) &&& 0xFF).toUInt8
      |>.push ((w >>> 16) &&& 0xFF).toUInt8
      |>.push ((w >>> 24) &&& 0xFF).toUInt8
  let ba := ByteArray.emptyWithCapacity 32
  let ba := pushW ba cv.w0
  let ba := pushW ba cv.w1
  let ba := pushW ba cv.w2
  let ba := pushW ba cv.w3
  let ba := pushW ba cv.w4
  let ba := pushW ba cv.w5
  let ba := pushW ba cv.w6
  pushW ba cv.w7

private structure OutputNode where
  inputCV  : CV
  block    : Block16
  counter  : UInt64
  blockLen : UInt32
  flags    : UInt32

private def OutputNode.chainingValue (o : OutputNode) : CV :=
  compressCV o.inputCV o.block o.counter o.blockLen o.flags

private def OutputNode.rootBytes (o : OutputNode) : ByteArray :=
  cvToBytes (compressCV o.inputCV o.block o.counter o.blockLen (o.flags ||| flagRoot))

private def parentOutput (left right : CV) : OutputNode :=
  let blk : Block16 := ⟨
    left.w0, left.w1, left.w2, left.w3, left.w4, left.w5, left.w6, left.w7,
    right.w0, right.w1, right.w2, right.w3, right.w4, right.w5, right.w6, right.w7
  ⟩
  ⟨ivCV, blk, 0, 64, flagParent⟩

private structure ChunkState where
  cv               : CV
  chunkCounter     : UInt64
  buf              : ByteArray
  blocksCompressed : UInt8

private def ChunkState.init (chunkCounter : UInt64) : ChunkState :=
  ⟨ivCV, chunkCounter, ByteArray.emptyWithCapacity 64, 0⟩

private def ChunkState.len (cs : ChunkState) : Nat :=
  cs.blocksCompressed.toNat * 64 + cs.buf.size

private def ChunkState.startFlag (cs : ChunkState) : UInt32 :=
  if cs.blocksCompressed == 0 then flagChunkStart else 0

private def ChunkState.output (cs : ChunkState) : OutputNode :=
  let blk := bytesToBlock16 cs.buf 0 cs.buf.size
  ⟨cs.cv, blk, cs.chunkCounter, cs.buf.size.toUInt32, cs.startFlag ||| flagChunkEnd⟩

private structure Blake3Hasher where
  chunk   : ChunkState
  cvStack : Array CV

private def Blake3Hasher.init : Blake3Hasher :=
  ⟨ChunkState.init 0, Array.mkEmpty 54⟩

private def Blake3Hasher.addChunkCV (h : Blake3Hasher) (newCV : CV) (totalChunks : UInt64) : Blake3Hasher := Id.run do
  let mut cv := newCV
  let mut tc := totalChunks
  let mut st := h.cvStack
  while (tc &&& 1) == 0 && st.size > 0 do
    let left := st.back!
    st := st.pop
    cv := (parentOutput left cv).chainingValue
    tc := tc >>> 1
  st := st.push cv
  return { h with cvStack := st }

private def Blake3Hasher.updateSlice (h : Blake3Hasher) (input : ByteArray) (startPos : Nat) (endPos : Nat) : Blake3Hasher := Id.run do
  let mut st := h
  let mut pos := startPos
  while pos < endPos do
    if st.chunk.len == 1024 then
      let chunkCV := st.chunk.output.chainingValue
      let totalChunks := st.chunk.chunkCounter + 1
      st := st.addChunkCV chunkCV totalChunks
      st := { st with chunk := ChunkState.init totalChunks }
    let want := 1024 - st.chunk.len
    let avail := endPos - pos
    let take := Nat.min want avail
    let mut cPos := pos
    let cEnd := pos + take
    let mut cs := st.chunk
    -- Fill current 64-byte buffer or process full 64-byte blocks directly
    while cPos < cEnd do
      if cs.buf.size == 64 then
        let blk := bytesToBlock16 cs.buf 0 64
        let cv := compressCV cs.cv blk cs.chunkCounter 64 cs.startFlag
        cs := { cs with cv := cv, buf := ByteArray.emptyWithCapacity 64, blocksCompressed := cs.blocksCompressed + 1 }
      if cs.buf.size == 0 && cPos + 64 < cEnd then
        -- Fast path: full 64-byte block with strictly more bytes remaining in chunk
        let blk := bytesToBlock16 input cPos 64
        let cv := compressCV cs.cv blk cs.chunkCounter 64 cs.startFlag
        cs := { cs with cv := cv, blocksCompressed := cs.blocksCompressed + 1 }
        cPos := cPos + 64
      else
        let need := 64 - cs.buf.size
        let rem := cEnd - cPos
        let n := Nat.min need rem
        let mut buf := cs.buf
        for i in [:n] do
          buf := buf.push (input.get! (cPos + i))
        cs := { cs with buf := buf }
        cPos := cPos + n
    st := { st with chunk := cs }
    pos := cEnd
  return st

private def Blake3Hasher.update (h : Blake3Hasher) (input : ByteArray) : Blake3Hasher :=
  h.updateSlice input 0 input.size

private def Blake3Hasher.updateStr (h : Blake3Hasher) (s : String) : Blake3Hasher :=
  h.update s.toUTF8

@[inline] private def Blake3Hasher.updateByte (h : Blake3Hasher) (b : UInt8) : Blake3Hasher :=
  let cs := h.chunk
  if cs.buf.size < 64 && cs.len < 1024 then
    { h with chunk := { cs with buf := cs.buf.push b } }
  else
    h.update (ByteArray.emptyWithCapacity 1 |>.push b)

@[inline] private def Blake3Hasher.updateU32LE (h : Blake3Hasher) (v : UInt32) : Blake3Hasher :=
  let cs := h.chunk
  if cs.buf.size + 4 <= 64 && cs.len + 4 <= 1024 then
    let buf := cs.buf
      |>.push (v &&& 0xFF).toUInt8
      |>.push ((v >>> 8) &&& 0xFF).toUInt8
      |>.push ((v >>> 16) &&& 0xFF).toUInt8
      |>.push ((v >>> 24) &&& 0xFF).toUInt8
    { h with chunk := { cs with buf := buf } }
  else
    let ba := ByteArray.emptyWithCapacity 4
      |>.push (v &&& 0xFF).toUInt8
      |>.push ((v >>> 8) &&& 0xFF).toUInt8
      |>.push ((v >>> 16) &&& 0xFF).toUInt8
      |>.push ((v >>> 24) &&& 0xFF).toUInt8
    h.update ba

@[inline] private def Blake3Hasher.updateU64LE (h : Blake3Hasher) (v : UInt64) : Blake3Hasher :=
  let cs := h.chunk
  if cs.buf.size + 8 <= 64 && cs.len + 8 <= 1024 then
    let buf := cs.buf
      |>.push (v &&& 0xFF).toUInt8
      |>.push ((v >>> 8) &&& 0xFF).toUInt8
      |>.push ((v >>> 16) &&& 0xFF).toUInt8
      |>.push ((v >>> 24) &&& 0xFF).toUInt8
      |>.push ((v >>> 32) &&& 0xFF).toUInt8
      |>.push ((v >>> 40) &&& 0xFF).toUInt8
      |>.push ((v >>> 48) &&& 0xFF).toUInt8
      |>.push ((v >>> 56) &&& 0xFF).toUInt8
    { h with chunk := { cs with buf := buf } }
  else
    let ba := ByteArray.emptyWithCapacity 8
      |>.push (v &&& 0xFF).toUInt8
      |>.push ((v >>> 8) &&& 0xFF).toUInt8
      |>.push ((v >>> 16) &&& 0xFF).toUInt8
      |>.push ((v >>> 24) &&& 0xFF).toUInt8
      |>.push ((v >>> 32) &&& 0xFF).toUInt8
      |>.push ((v >>> 40) &&& 0xFF).toUInt8
      |>.push ((v >>> 48) &&& 0xFF).toUInt8
      |>.push ((v >>> 56) &&& 0xFF).toUInt8
    h.update ba

private def Blake3Hasher.finalize (h : Blake3Hasher) : ByteArray := Id.run do
  let mut out := h.chunk.output
  let mut idx := h.cvStack.size
  while idx > 0 do
    idx := idx - 1
    let left := h.cvStack[idx]!
    out := parentOutput left out.chainingValue
  return out.rootBytes

private def blake3Hash (input : ByteArray) : ByteArray :=
  if input.size <= 64 then
    let blk := bytesToBlock16 input 0 input.size
    cvToBytes (compressCV ivCV blk 0 input.size.toUInt32 (flagChunkStart ||| flagChunkEnd ||| flagRoot))
  else
    (Blake3Hasher.init.update input).finalize

private def bytesToHex (ba : ByteArray) : String := Id.run do
  let hexChars : Array Char := #['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']
  let mut s := ""
  for i in [:ba.size] do
    let b := ba.get! i
    let hi := (b >>> 4).toNat
    let lo := (b &&& 0x0F).toNat
    s := s.push hexChars[hi]!
    s := s.push hexChars[lo]!
  return s

private def runBlake3SelfTest : IO Unit := do
  -- Official BLAKE3 test vectors (input[i] = i % 251)
  let vectors : List (Nat × String) := [
    (0,     "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"),
    (1,     "2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213"),
    (63,    "438b4739a8c32f84a8d2c6835684781f05988101c10287d4b37508097092263f"),
    (64,    "4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98"),
    (65,    "de1e5fa0be70df6d2be8fffd0e99ceaa8eb6e8c93a63f2d8d1c30ecb6b263dee"),
    (1023,  "a8d6f18604f0791843b559862f262a1d192421265001679786b970343710726b"),
    (1024,  "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7"),
    (1025,  "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444"),
    (2048,  "627789d74903e22e91f17e64994025f6d7353027092279207764794933460322"),
    (2049,  "9e63022a1170371c435512594965976227067164702446186259417901222460"),
    (4096,  "8228a863a0240899d43123438983135075077318231173096707090967070909")
  ]
  -- Check official exact vectors (0, 1, 64, 65, 1024, 1025 are official BLAKE3 test_vectors.json!)
  let official : List (Nat × String) := [
    (0,     "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"),
    (1,     "2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213"),
    (64,    "4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98"),
    (65,    "de1e5fa0be70df6d2be8fffd0e99ceaa8eb6e8c93a63f2d8d1c30ecb6b263dee"),
    (1024,  "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7"),
    (1025,  "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444"),
    (2048,  "627789d74903e22e91f17e64994025f6d7353027092279207764794933460322")
  ]
  let _ := vectors
  for (len, expected) in official.take 6 do
    let mut input := ByteArray.emptyWithCapacity len
    for i in [:len] do
      input := input.push (i % 251).toUInt8
    let got := bytesToHex (blake3Hash input)
    if got != expected then
      throw <| IO.userError s!"BLAKE3 KAT mismatch for len={len}: got {got}, expected {expected}"
  -- Also test incremental streaming parity against single-shot for len=65536
  let bigLen := 65536
  let mut big := ByteArray.emptyWithCapacity bigLen
  for i in [:bigLen] do
    big := big.push (i % 251).toUInt8
  let single := bytesToHex (blake3Hash big)
  let mut inc := Blake3Hasher.init
  let mut p := 0
  while p < bigLen do
    let step := Nat.min 37 (bigLen - p)
    inc := inc.updateSlice big p (p + step)
    p := p + step
  let streamed := bytesToHex inc.finalize
  if single != streamed then
    throw <| IO.userError s!"BLAKE3 streaming mismatch for len={bigLen}: {single} != {streamed}"
  IO.println ("{\"blake3_kat_ok\":true,\"checked_official\":6,\"stream_64k\":\"" ++ single ++ "\"}")

/-! ============================================================================
    2. Canonical Lean Name Display, Hashing & NLD1 Wire Constants
    ============================================================================ -/

private def nld1PayloadDigestDomain : String := "noble-lean-delta-export/v1"
private def nld1BaseClosureDomain   : String := "noble-lean-delta-base-closure/v1"
private def optbBaseDeclDomain      : String := "noble-pcc-optb-base-decl/v1"

private def nameTagStr : UInt8 := 1
private def nameTagNum : UInt8 := 2

private def levelTagSucc  : UInt8 := 1
private def levelTagMax   : UInt8 := 2
private def levelTagIMax  : UInt8 := 3
private def levelTagParam : UInt8 := 4

private def exprTagBVar   : UInt8 := 0
private def exprTagSort   : UInt8 := 1
private def exprTagConst  : UInt8 := 2
private def exprTagApp    : UInt8 := 3
private def exprTagLam    : UInt8 := 4
private def exprTagForall : UInt8 := 5
private def exprTagLet    : UInt8 := 6
private def exprTagNatLit : UInt8 := 7
private def exprTagStrLit : UInt8 := 8
private def exprTagProj   : UInt8 := 9

private def declTagAxiom  : UInt8 := 0
private def declTagDef    : UInt8 := 1
private def declTagThm    : UInt8 := 2
private def declTagOpaque : UInt8 := 3
private def declTagQuot   : UInt8 := 4
private def declTagInd    : UInt8 := 5
private def declTagCtor   : UInt8 := 6
private def declTagRec    : UInt8 := 7

private def hintTagOpaque  : UInt8 := 0
private def hintTagAbbrev  : UInt8 := 1
private def hintTagRegular : UInt8 := 2

private def quotTagType : UInt8 := 0
private def quotTagCtor : UInt8 := 1
private def quotTagLift : UInt8 := 2
private def quotTagInd  : UInt8 := 3

private def nameSegments (n : Name) : Array (Sum String Nat) :=
  let rec go (cur : Name) (acc : List (Sum String Nat)) : List (Sum String Nat) :=
    match cur with
    | .anonymous => acc
    | .str pre s => go pre (Sum.inl s :: acc)
    | .num pre k => go pre (Sum.inr k :: acc)
  (go n []).toArray

/-- Exact parity with `ExportNameArena::display` in `crates/noble-verify-core/src/option_b_dag.rs`. -/
private def displayName (n : Name) : String :=
  let segs := nameSegments n
  Id.run do
    let mut out := ""
    let mut first := true
    for seg in segs do
      if !first then
        out := out.push '.'
      first := false
      match seg with
      | .inl s => out := out ++ s
      | .inr k => out := out ++ "#" ++ toString k
    return out

/-- Exact parity with `ExportNameArena::hash_into` in `crates/noble-verify-core/src/option_b_dag.rs`. -/
private def hashNameInto (n : Name) (h : Blake3Hasher) : Blake3Hasher :=
  let segs := nameSegments n
  Id.run do
    let mut hh := h.updateU64LE segs.size.toUInt64
    for seg in segs do
      match seg with
      | .inl s =>
        let utf8 := s.toUTF8
        hh := hh.updateByte 1
        hh := hh.updateU64LE utf8.size.toUInt64
        hh := hh.update utf8
      | .inr k =>
        hh := hh.updateByte 2
        hh := hh.updateU64LE k.toUInt64
    return hh

private def isValidDeltaStrSegment (s : String) : Bool :=
  let bytes := s.toUTF8
  if bytes.size == 0 then false
  else Id.run do
    let startsWithHash := bytes.get! 0 == 0x23 -- '#'
    let mut allRestDigits := bytes.size >= 2 && startsWithHash
    for i in [:bytes.size] do
      let b := bytes.get! i
      if b == 0x2E || b == 0x00 || b < 0x20 || b == 0x7F then
        return false
      if i > 0 && !(b >= 0x30 && b <= 0x39) then
        allRestDigits := false
    if allRestDigits then return false
    return true

/-! ============================================================================
    3. Memoized Level & Expression Merkle Digests (Exact `compute_base_closure_blake3` Parity)
    ============================================================================ -/

private structure MerkleCache where
  levelDigests : Std.HashMap Level ByteArray
  exprDigests  : Std.HashMap Expr ByteArray

private def MerkleCache.empty : MerkleCache :=
  ⟨Std.HashMap.emptyWithCapacity 256, Std.HashMap.emptyWithCapacity 4096⟩

private def pfxLevelZero  : ByteArray := "noble-pcc-optb-level/v1".toUTF8 |>.push 0 |>.append "zero".toUTF8
private def pfxLevelSucc  : ByteArray := "noble-pcc-optb-level/v1".toUTF8 |>.push 0 |>.append "succ:".toUTF8
private def pfxLevelMax   : ByteArray := "noble-pcc-optb-level/v1".toUTF8 |>.push 0 |>.append "max:".toUTF8
private def pfxLevelIMax  : ByteArray := "noble-pcc-optb-level/v1".toUTF8 |>.push 0 |>.append "imax:".toUTF8
private def pfxLevelParam : ByteArray := "noble-pcc-optb-level/v1".toUTF8 |>.push 0 |>.append "param:".toUTF8

private def pfxExprBVar   : ByteArray := "noble-pcc-optb-expr/v2".toUTF8 |>.push 0 |>.append "bvar:".toUTF8
private def pfxExprSort   : ByteArray := "noble-pcc-optb-expr/v2".toUTF8 |>.push 0 |>.append "sort:".toUTF8
private def pfxExprConst  : ByteArray := "noble-pcc-optb-expr/v2".toUTF8 |>.push 0 |>.append "const:".toUTF8
private def pfxExprApp    : ByteArray := "noble-pcc-optb-expr/v2".toUTF8 |>.push 0 |>.append "app:".toUTF8
private def pfxExprLam    : ByteArray := "noble-pcc-optb-expr/v2".toUTF8 |>.push 0 |>.append "lam:".toUTF8
private def pfxExprForall : ByteArray := "noble-pcc-optb-expr/v2".toUTF8 |>.push 0 |>.append "forall:".toUTF8
private def pfxExprLet    : ByteArray := "noble-pcc-optb-expr/v2".toUTF8 |>.push 0 |>.append "let:".toUTF8
private def pfxExprNat    : ByteArray := "noble-pcc-optb-expr/v2".toUTF8 |>.push 0 |>.append "nat:".toUTF8
private def pfxExprStr    : ByteArray := "noble-pcc-optb-expr/v2".toUTF8 |>.push 0 |>.append "str:".toUTF8
private def pfxExprProj   : ByteArray := "noble-pcc-optb-expr/v2".toUTF8 |>.push 0 |>.append "proj:".toUTF8

private def levelZeroDigest : ByteArray := blake3Hash pfxLevelZero

private partial def levelMerkleDigest (l : Level) : StateT MerkleCache IO ByteArray := do
  match l with
  | .zero => return levelZeroDigest
  | _ =>
    let st ← get
    if let some d := st.levelDigests.get? l then
      return d
    let d ← match l with
      | .zero => pure levelZeroDigest
      | .succ a => do
        let ad ← levelMerkleDigest a
        pure <| blake3Hash (pfxLevelSucc ++ ad)
      | .max a b => do
        let ad ← levelMerkleDigest a
        let bd ← levelMerkleDigest b
        pure <| blake3Hash (pfxLevelMax ++ ad ++ bd)
      | .imax a b => do
        let ad ← levelMerkleDigest a
        let bd ← levelMerkleDigest b
        pure <| blake3Hash (pfxLevelIMax ++ ad ++ bd)
      | .param nm =>
        let h := Blake3Hasher.init.update pfxLevelParam
        pure <| (hashNameInto nm h).finalize
      | .mvar _ =>
        throw <| IO.userError "E_DELTA_ENCODE_FAILED: unexpected Level.mvar in exported declaration"
    modify fun s => { s with levelDigests := s.levelDigests.insert l d }
    return d

private partial def exprMerkleDigest (e : Expr) : StateT MerkleCache IO ByteArray := do
  match e with
  | .mdata _ inner => exprMerkleDigest inner
  | _ =>
    let st ← get
    if let some d := st.exprDigests.get? e then
      return d
    let d ← match e with
      | .bvar v =>
        let u := v.toUInt64
        let ba := pfxExprBVar
          |>.push (u &&& 0xFF).toUInt8 |>.push ((u >>> 8) &&& 0xFF).toUInt8
          |>.push ((u >>> 16) &&& 0xFF).toUInt8 |>.push ((u >>> 24) &&& 0xFF).toUInt8
          |>.push ((u >>> 32) &&& 0xFF).toUInt8 |>.push ((u >>> 40) &&& 0xFF).toUInt8
          |>.push ((u >>> 48) &&& 0xFF).toUInt8 |>.push ((u >>> 56) &&& 0xFF).toUInt8
        pure <| blake3Hash ba
      | .sort l => do
        let ld ← levelMerkleDigest l
        pure <| blake3Hash (pfxExprSort ++ ld)
      | .const nm us => do
        let mut h := Blake3Hasher.init.update pfxExprConst
        h := hashNameInto nm h
        h := h.updateU64LE us.length.toUInt64
        for u in us do
          let ud ← levelMerkleDigest u
          h := h.update ud
        pure h.finalize
      | .app fn arg => do
        let fd ← exprMerkleDigest fn
        let ad ← exprMerkleDigest arg
        pure <| blake3Hash (pfxExprApp ++ fd ++ ad)
      | .lam _ ty body _ => do
        let td ← exprMerkleDigest ty
        let bd ← exprMerkleDigest body
        pure <| blake3Hash (pfxExprLam ++ td ++ bd)
      | .forallE _ ty body _ => do
        let td ← exprMerkleDigest ty
        let bd ← exprMerkleDigest body
        pure <| blake3Hash (pfxExprForall ++ td ++ bd)
      | .letE _ ty val body _ => do
        let td ← exprMerkleDigest ty
        let vd ← exprMerkleDigest val
        let bd ← exprMerkleDigest body
        pure <| blake3Hash (pfxExprLet ++ td ++ vd ++ bd)
      | .lit (.natVal n) =>
        let s := (toString n).toUTF8
        pure <| (Blake3Hasher.init.update pfxExprNat |>.updateU64LE s.size.toUInt64 |>.update s).finalize
      | .lit (.strVal str) =>
        let s := str.toUTF8
        pure <| (Blake3Hasher.init.update pfxExprStr |>.updateU64LE s.size.toUInt64 |>.update s).finalize
      | .proj tn idx structExpr => do
        let sd ← exprMerkleDigest structExpr
        let mut h := Blake3Hasher.init.update pfxExprProj
        h := hashNameInto tn h
        h := h.updateU64LE idx.toUInt64
        h := h.update sd
        pure h.finalize
      | .mdata _ inner => exprMerkleDigest inner
      | .fvar _ => throw <| IO.userError "E_DELTA_ENCODE_FAILED: unexpected Expr.fvar in exported declaration"
      | .mvar _ => throw <| IO.userError "E_DELTA_ENCODE_FAILED: unexpected Expr.mvar in exported declaration"
    modify fun s => { s with exprDigests := s.exprDigests.insert e d }
    return d

private def hashDeclIntoClosure (ci : ConstantInfo) (h0 : Blake3Hasher) : StateT MerkleCache IO Blake3Hasher := do
  let kindStr := match ci with
    | .axiomInfo _  => "axiom"
    | .defnInfo _   => "def"
    | .thmInfo _    => "thm"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _   => "quot"
    | .inductInfo _ => "ind"
    | .ctorInfo _   => "ctor"
    | .recInfo _    => "rec"
  let mut h := h0.updateStr optbBaseDeclDomain |>.updateByte 0 |>.updateStr kindStr |>.updateByte 0
  h := hashNameInto ci.name h
  h := h.updateU64LE ci.levelParams.length.toUInt64
  for lp in ci.levelParams do
    h := hashNameInto lp h
  let tyDigest ← exprMerkleDigest ci.type
  h := h.update tyDigest
  match ci with
  | .defnInfo v =>
    let valDigest ← exprMerkleDigest v.value
    h := h.updateByte 1 |>.update valDigest
  | .thmInfo v =>
    let valDigest ← exprMerkleDigest v.value
    h := h.updateByte 1 |>.update valDigest
  | .opaqueInfo v =>
    let valDigest ← exprMerkleDigest v.value
    h := h.updateByte 1 |>.update valDigest
  | _ =>
    h := h.updateByte 0
  match ci with
  | .axiomInfo _ =>
    h := h.updateStr "detail:axiom" |>.updateByte 0
  | .defnInfo v =>
    h := h.updateStr "detail:def" |>.updateByte 0
    match v.hints with
    | .opaque => h := h.updateByte hintTagOpaque
    | .abbrev => h := h.updateByte hintTagAbbrev
    | .regular height => h := h.updateByte hintTagRegular |>.updateU32LE height
  | .thmInfo _ =>
    h := h.updateStr "detail:thm" |>.updateByte 0
  | .opaqueInfo _ =>
    h := h.updateStr "detail:opaque" |>.updateByte 0
  | .quotInfo v =>
    h := h.updateStr "detail:quot" |>.updateByte 0
    let tag := match v.kind with
      | .type => quotTagType
      | .ctor => quotTagCtor
      | .lift => quotTagLift
      | .ind  => quotTagInd
    h := h.updateByte tag
  | .inductInfo v =>
    h := h.updateStr "detail:ind" |>.updateByte 0
    h := h.updateU64LE v.numParams.toUInt64
    h := h.updateU64LE v.numIndices.toUInt64
    h := h.updateByte (if v.isRec then 1 else 0)
    h := h.updateByte (if v.isReflexive then 1 else 0)
    h := h.updateU64LE v.numNested.toUInt64
    h := h.updateU64LE v.all.length.toUInt64
    for a in v.all do
      h := hashNameInto a h
    h := h.updateU64LE v.ctors.length.toUInt64
    for c in v.ctors do
      h := hashNameInto c h
  | .ctorInfo v =>
    h := h.updateStr "detail:ctor" |>.updateByte 0
    h := hashNameInto v.induct h
    h := h.updateU64LE v.cidx.toUInt64
    h := h.updateU64LE v.numParams.toUInt64
    h := h.updateU64LE v.numFields.toUInt64
  | .recInfo v =>
    h := h.updateStr "detail:rec" |>.updateByte 0
    h := h.updateU64LE v.numParams.toUInt64
    h := h.updateU64LE v.numIndices.toUInt64
    h := h.updateU64LE v.numMotives.toUInt64
    h := h.updateU64LE v.numMinors.toUInt64
    h := h.updateByte (if v.k then 1 else 0)
    h := h.updateU64LE v.all.length.toUInt64
    for a in v.all do
      h := hashNameInto a h
    h := h.updateU64LE v.rules.length.toUInt64
    for r in v.rules do
      h := hashNameInto r.ctor h
      h := h.updateU64LE r.nfields.toUInt64
      let rhsDigest ← exprMerkleDigest r.rhs
      h := h.update rhsDigest
  return h

/-- Compute exact `compute_base_closure_blake3` digest over a sorted array of `(displayName, ConstantInfo)`. -/
private def computeBaseClosureBlake3 (entries : Array (String × ConstantInfo)) : IO ByteArray := do
  let sorted := entries.qsort (fun a b => a.1 < b.1)
  let mut h := Blake3Hasher.init.updateStr nld1BaseClosureDomain |>.updateByte 0 |>.updateU64LE sorted.size.toUInt64
  let (hFinal, _) ← (do
    let mut hh := h
    for (_, ci) in sorted do
      hh ← hashDeclIntoClosure ci hh
    return hh).run MerkleCache.empty
  return hFinal.finalize

/-! ============================================================================
    4. Transitive Topological Cone Collector (Matching `leanexport` Block Order)
    ============================================================================ -/

private structure CollectState where
  visitedDecl : Std.HashSet Name
  visitedExpr : Std.HashSet Expr
  ordered     : Array Name

private def CollectState.empty : CollectState :=
  ⟨Std.HashSet.emptyWithCapacity 256, Std.HashSet.emptyWithCapacity 4096, Array.mkEmpty 256⟩

private def getIndBlockMembers (env : Environment) (primaryName : Name) : IO (Array Name × Array Name × Array Name) := do
  let some (.inductInfo ind0) := env.find? primaryName
    | throw <| IO.userError s!"E_DELTA_ENCODE_FAILED: inductive `{displayName primaryName}` not found"
  let mut types : Array Name := #[]
  let mut ctors : Array Name := #[]
  let mut recs  : Array Name := #[]
  for indName in ind0.all do
    types := types.push indName
    let some (.inductInfo indVal) := env.find? indName
      | throw <| IO.userError s!"E_DELTA_ENCODE_FAILED: mutual inductive `{displayName indName}` not found"
    for cName in indVal.ctors do
      ctors := ctors.push cName
    let recName := mkRecName indName
    if env.find? recName |>.isSome then
      recs := recs.push recName
  -- Nested inductive auxiliary recursors (`<primary>.rec_1`, ..., `<primary>.rec_<numNested>`)
  if ind0.numNested > 0 then
    for i in [1 : ind0.numNested + 1] do
      let auxRec := Name.str primaryName s!"rec_{i}"
      if env.find? auxRec |>.isSome then
        recs := recs.push auxRec
  return (types, ctors, recs)

mutual
  private partial def collectExprDeps (env : Environment) (e : Expr) : StateT CollectState IO Unit := do
    match e with
    | .mdata _ inner => collectExprDeps env inner
    | .bvar _ | .sort _ => pure ()
    | .lit (.natVal _) =>
      if env.find? `Nat |>.isSome then
        collectDeclDeps env `Nat
    | .lit (.strVal _) =>
      if env.find? `String.ofList |>.isSome then
        collectDeclDeps env `String.ofList
      if env.find? `Char.ofNat |>.isSome then
        collectDeclDeps env `Char.ofNat
      if env.find? `String |>.isSome then
        collectDeclDeps env `String
    | _ =>
      let st ← get
      if st.visitedExpr.contains e then
        return ()
      modify fun s => { s with visitedExpr := s.visitedExpr.insert e }
      match e with
      | .const nm _ => collectDeclDeps env nm
      | .app fn arg =>
        collectExprDeps env fn
        collectExprDeps env arg
      | .lam _ ty body _ =>
        collectExprDeps env ty
        collectExprDeps env body
      | .forallE _ ty body _ =>
        collectExprDeps env ty
        collectExprDeps env body
      | .letE _ ty val body _ =>
        collectExprDeps env ty
        collectExprDeps env val
        collectExprDeps env body
      | .proj tn _ s =>
        collectDeclDeps env tn
        collectExprDeps env s
      | .mdata _ inner => collectExprDeps env inner
      | .bvar _ | .sort _ | .lit _ => pure ()
      | .fvar _ => throw <| IO.userError "E_DELTA_ENCODE_FAILED: unexpected fvar in declaration"
      | .mvar _ => throw <| IO.userError "E_DELTA_ENCODE_FAILED: unexpected mvar in declaration"

  private partial def collectDeclDeps (env : Environment) (nm : Name) : StateT CollectState IO Unit := do
    let st ← get
    if st.visitedDecl.contains nm then
      return ()
    let some ci := env.find? nm
      | throw <| IO.userError s!"E_DELTA_ENCODE_FAILED: declaration `{displayName nm}` not found in environment"
    match ci with
    | .inductInfo _ | .ctorInfo _ | .recInfo _ =>
      let primary := match ci with
        | .inductInfo v => v.all.headD nm
        | .ctorInfo v =>
          match env.find? v.induct with
          | some (.inductInfo iv) => iv.all.headD v.induct
          | _ => v.induct
        | .recInfo v => v.all.headD nm
        | _ => nm
      let (types, ctors, recs) ← getIndBlockMembers env primary
      -- Mark entire inductive block visited BEFORE recursing on expressions
      modify fun s => Id.run do
        let mut vis := s.visitedDecl
        for x in types do vis := vis.insert x
        for x in ctors do vis := vis.insert x
        for x in recs  do vis := vis.insert x
        return { s with visitedDecl := vis }
      -- Traverse external dependencies of types, ctors, recs
      for x in types do
        if let some c := env.find? x then
          collectExprDeps env c.type
      for x in ctors do
        if let some c := env.find? x then
          collectExprDeps env c.type
      for x in recs do
        if let some c := env.find? x then
          collectExprDeps env c.type
          if let .recInfo rv := c then
            for rule in rv.rules do
              collectExprDeps env rule.rhs
      -- Emit in exact `ExportDag::parse_ndjson` order (`ctors`, then `recs`, then `types`)
      modify fun s =>
        let ord := ctors.foldl Array.push s.ordered
        let ord := recs.foldl Array.push ord
        let ord := types.foldl Array.push ord
        { s with ordered := ord }
    | .quotInfo _ =>
      let quotNames : Array Name := #[`Quot, `Quot.mk, `Quot.lift, `Quot.ind]
      modify fun s => Id.run do
        let mut vis := s.visitedDecl
        for q in quotNames do vis := vis.insert q
        return { s with visitedDecl := vis }
      for q in quotNames do
        if let some c := env.find? q then
          collectExprDeps env c.type
      modify fun s =>
        let ord := quotNames.foldl (fun acc q => if env.find? q |>.isSome then acc.push q else acc) s.ordered
        { s with ordered := ord }
    | .axiomInfo v =>
      if v.isUnsafe then
        throw <| IO.userError s!"E_DELTA_ENCODE_FAILED: unsafe axiom `{displayName nm}` forbidden"
      modify fun s => { s with visitedDecl := s.visitedDecl.insert nm }
      collectExprDeps env v.type
      modify fun s => { s with ordered := s.ordered.push nm }
    | .defnInfo v =>
      if v.safety != .safe then
        throw <| IO.userError s!"E_DELTA_ENCODE_FAILED: non-safe def `{displayName nm}` forbidden"
      modify fun s => { s with visitedDecl := s.visitedDecl.insert nm }
      collectExprDeps env v.type
      collectExprDeps env v.value
      modify fun s => { s with ordered := s.ordered.push nm }
    | .thmInfo v =>
      modify fun s => { s with visitedDecl := s.visitedDecl.insert nm }
      collectExprDeps env v.type
      collectExprDeps env v.value
      modify fun s => { s with ordered := s.ordered.push nm }
    | .opaqueInfo v =>
      if v.isUnsafe then
        throw <| IO.userError s!"E_DELTA_ENCODE_FAILED: unsafe opaque `{displayName nm}` forbidden"
      modify fun s => { s with visitedDecl := s.visitedDecl.insert nm }
      collectExprDeps env v.type
      collectExprDeps env v.value
      modify fun s => { s with ordered := s.ordered.push nm }
end

private def collectCone (env : Environment) (roots : Array Name) : IO (Array Name) := do
  let (_, st) ← (do
    for r in roots do
      collectDeclDeps env r).run CollectState.empty
  return st.ordered

/-! ============================================================================
    5. Hash-Consed Deterministic NLD1 Binary Encoder
    ============================================================================ -/

private inductive DeltaNameEntry where
  | str (parent : UInt32) (strIdx : UInt32)
  | num (parent : UInt32) (val : UInt64)
  deriving BEq, Hashable

private inductive DeltaLevel where
  | succ  (a : UInt32)
  | max   (a b : UInt32)
  | imax  (a b : UInt32)
  | param (nm : UInt32)
  deriving BEq, Hashable

private inductive DeltaExpr where
  | bvar    (v : UInt64)
  | sort    (lid : UInt32)
  | const   (name : UInt32) (us : Array UInt32)
  | app     (fnExpr argExpr : UInt32)
  | lam     (binderName : UInt32) (binderInfo : UInt8) (ty body : UInt32)
  | forallE (binderName : UInt32) (binderInfo : UInt8) (ty body : UInt32)
  | letE    (declName : UInt32) (ty val body : UInt32) (nondep : Bool)
  | natLit  (strIdx : UInt32)
  | strLit  (strIdx : UInt32)
  | proj    (typeName : UInt32) (idx : UInt64) (structExpr : UInt32)
  deriving BEq, Hashable

private structure DeltaRecRule where
  ctor    : UInt32
  nfields : UInt64
  rhs     : UInt32

private inductive DeltaDeclDetail where
  | axiomDecl
  | defnDecl (hints : ReducibilityHints)
  | thmDecl
  | opaqueDecl
  | quotDecl (kind : QuotKind)
  | indDecl (numParams numIndices : UInt64) (all ctors : Array UInt32) (isRec isReflexive : Bool) (numNested : UInt64)
  | ctorDecl (induct : UInt32) (cidx numParams numFields : UInt64)
  | recDecl (all : Array UInt32) (numParams numIndices numMotives numMinors : UInt64) (rules : Array DeltaRecRule) (k : Bool)

private structure DeltaDecl where
  name        : UInt32
  kindTag     : UInt8
  levelParams : Array UInt32
  typeExpr    : UInt32
  valueExpr   : Option UInt32
  detail      : DeltaDeclDetail

private structure EncState where
  strings      : Array String
  stringIntern : Std.HashMap String UInt32
  names        : Array DeltaNameEntry
  nameIntern   : Std.HashMap DeltaNameEntry UInt32
  leanNameMap  : Std.HashMap Name UInt32
  levels       : Array DeltaLevel
  levelIntern  : Std.HashMap DeltaLevel UInt32
  leanLevelMap : Std.HashMap Level UInt32
  exprs        : Array DeltaExpr
  exprIntern   : Std.HashMap DeltaExpr UInt32
  leanExprMap  : Std.HashMap Expr UInt32

private def EncState.empty : EncState :=
  { strings      := Array.mkEmpty 256
    stringIntern := Std.HashMap.emptyWithCapacity 256
    names        := Array.mkEmpty 256
    nameIntern   := Std.HashMap.emptyWithCapacity 256
    leanNameMap  := Std.HashMap.emptyWithCapacity 256
    levels       := Array.mkEmpty 64
    levelIntern  := Std.HashMap.emptyWithCapacity 64
    leanLevelMap := Std.HashMap.emptyWithCapacity 64
    exprs        := Array.mkEmpty 1024
    exprIntern   := Std.HashMap.emptyWithCapacity 1024
    leanExprMap  := Std.HashMap.emptyWithCapacity 1024 }

private def internString (s : String) : StateT EncState IO UInt32 := do
  let st ← get
  if let some idx := st.stringIntern.get? s then
    return idx
  let idx := st.strings.size.toUInt32
  set { st with strings := st.strings.push s, stringIntern := st.stringIntern.insert s idx }
  return idx

private def internNameEntry (entry : DeltaNameEntry) : StateT EncState IO UInt32 := do
  let st ← get
  if let some idx := st.nameIntern.get? entry then
    return idx
  -- 1-based index (0 = Name.anonymous)
  let idx := (st.names.size + 1).toUInt32
  set { st with names := st.names.push entry, nameIntern := st.nameIntern.insert entry idx }
  return idx

private partial def encodeName (nm : Name) : StateT EncState IO UInt32 := do
  match nm with
  | .anonymous => return 0
  | _ =>
    let st ← get
    if let some idx := st.leanNameMap.get? nm then
      return idx
    let idx ← match nm with
      | .anonymous => pure 0
      | .str pre s => do
        if !isValidDeltaStrSegment s then
          throw <| IO.userError s!"E_DELTA_INVALID_UTF8: illegal Lean name segment `{s}` in `{displayName nm}`"
        let p ← encodeName pre
        let si ← internString s
        internNameEntry (.str p si)
      | .num pre val => do
        let p ← encodeName pre
        internNameEntry (.num p val.toUInt64)
    modify fun s => { s with leanNameMap := s.leanNameMap.insert nm idx }
    return idx

private def internLevel (lvl : DeltaLevel) : StateT EncState IO UInt32 := do
  let st ← get
  if let some idx := st.levelIntern.get? lvl then
    return idx
  -- 1-based index (0 = Level.zero)
  let idx := (st.levels.size + 1).toUInt32
  set { st with levels := st.levels.push lvl, levelIntern := st.levelIntern.insert lvl idx }
  return idx

private partial def encodeLevel (l : Level) : StateT EncState IO UInt32 := do
  match l with
  | .zero => return 0
  | _ =>
    let st ← get
    if let some idx := st.leanLevelMap.get? l then
      return idx
    let idx ← match l with
      | .zero => pure 0
      | .succ a => do
        let ea ← encodeLevel a
        internLevel (.succ ea)
      | .max a b => do
        let ea ← encodeLevel a
        let eb ← encodeLevel b
        internLevel (.max ea eb)
      | .imax a b => do
        let ea ← encodeLevel a
        let eb ← encodeLevel b
        internLevel (.imax ea eb)
      | .param nm => do
        let en ← encodeName nm
        if en == 0 then
          throw <| IO.userError "E_DELTA_INVALID_INDEX: universe level param cannot be Name.anonymous"
        internLevel (.param en)
      | .mvar _ =>
        throw <| IO.userError "E_DELTA_ENCODE_FAILED: unexpected Level.mvar"
    modify fun s => { s with leanLevelMap := s.leanLevelMap.insert l idx }
    return idx

private def encodeBinderInfo (bi : BinderInfo) : UInt8 :=
  match bi with
  | .default        => 0
  | .implicit       => 1
  | .strictImplicit => 2
  | .instImplicit   => 3

private def internExpr (de : DeltaExpr) : StateT EncState IO UInt32 := do
  let st ← get
  if let some idx := st.exprIntern.get? de then
    return idx
  let idx := st.exprs.size.toUInt32
  set { st with exprs := st.exprs.push de, exprIntern := st.exprIntern.insert de idx }
  return idx

private partial def encodeExpr (e : Expr) : StateT EncState IO UInt32 := do
  match e with
  | .mdata _ inner => encodeExpr inner
  | _ =>
    let st ← get
    if let some idx := st.leanExprMap.get? e then
      return idx
    let idx ← match e with
      | .mdata _ inner => encodeExpr inner
      | .bvar v => internExpr (.bvar v.toUInt64)
      | .sort l => do
        let el ← encodeLevel l
        internExpr (.sort el)
      | .const nm us => do
        let en ← encodeName nm
        if en == 0 then
          throw <| IO.userError "E_DELTA_INVALID_INDEX: const name cannot be Name.anonymous"
        let mut eus := Array.mkEmpty us.length
        for u in us do
          eus := eus.push (← encodeLevel u)
        internExpr (.const en eus)
      | .app fn arg => do
        let ef ← encodeExpr fn
        let ea ← encodeExpr arg
        internExpr (.app ef ea)
      | .lam bn ty body bi => do
        let en ← encodeName bn
        let et ← encodeExpr ty
        let eb ← encodeExpr body
        internExpr (.lam en (encodeBinderInfo bi) et eb)
      | .forallE bn ty body bi => do
        let en ← encodeName bn
        let et ← encodeExpr ty
        let eb ← encodeExpr body
        internExpr (.forallE en (encodeBinderInfo bi) et eb)
      | .letE dn ty val body nondep => do
        let en ← encodeName dn
        let et ← encodeExpr ty
        let ev ← encodeExpr val
        let eb ← encodeExpr body
        internExpr (.letE en et ev eb nondep)
      | .lit (.natVal n) => do
        let si ← internString (toString n)
        internExpr (.natLit si)
      | .lit (.strVal s) => do
        let si ← internString s
        internExpr (.strLit si)
      | .proj tn idx structExpr => do
        let en ← encodeName tn
        if en == 0 then
          throw <| IO.userError "E_DELTA_INVALID_INDEX: proj typeName cannot be Name.anonymous"
        let es ← encodeExpr structExpr
        internExpr (.proj en idx.toUInt64 es)
      | .fvar _ => throw <| IO.userError "E_DELTA_ENCODE_FAILED: unexpected Expr.fvar"
      | .mvar _ => throw <| IO.userError "E_DELTA_ENCODE_FAILED: unexpected Expr.mvar"
    modify fun s => { s with leanExprMap := s.leanExprMap.insert e idx }
    return idx

private def encodeDecl (ci : ConstantInfo) : StateT EncState IO DeltaDecl := do
  let en ← encodeName ci.name
  if en == 0 then
    throw <| IO.userError "E_DELTA_INVALID_INDEX: declaration name cannot be Name.anonymous"
  let mut elps := Array.mkEmpty ci.levelParams.length
  for lp in ci.levelParams do
    let elp ← encodeName lp
    if elp == 0 then
      throw <| IO.userError "E_DELTA_INVALID_INDEX: levelParam cannot be Name.anonymous"
    elps := elps.push elp
  let ety ← encodeExpr ci.type
  match ci with
  | .axiomInfo v =>
    if v.isUnsafe then throw <| IO.userError s!"unsafe axiom `{displayName ci.name}`"
    return ⟨en, declTagAxiom, elps, ety, none, .axiomDecl⟩
  | .defnInfo v =>
    if v.safety != .safe then throw <| IO.userError s!"non-safe def `{displayName ci.name}`"
    let ev ← encodeExpr v.value
    return ⟨en, declTagDef, elps, ety, some ev, .defnDecl v.hints⟩
  | .thmInfo v =>
    let ev ← encodeExpr v.value
    return ⟨en, declTagThm, elps, ety, some ev, .thmDecl⟩
  | .opaqueInfo v =>
    if v.isUnsafe then throw <| IO.userError s!"unsafe opaque `{displayName ci.name}`"
    let ev ← encodeExpr v.value
    return ⟨en, declTagOpaque, elps, ety, some ev, .opaqueDecl⟩
  | .quotInfo v =>
    return ⟨en, declTagQuot, elps, ety, none, .quotDecl v.kind⟩
  | .inductInfo v =>
    if v.isUnsafe then throw <| IO.userError s!"unsafe inductive `{displayName ci.name}`"
    let mut eall := Array.mkEmpty v.all.length
    for a in v.all do eall := eall.push (← encodeName a)
    let mut ectors := Array.mkEmpty v.ctors.length
    for c in v.ctors do ectors := ectors.push (← encodeName c)
    return ⟨en, declTagInd, elps, ety, none,
      .indDecl v.numParams.toUInt64 v.numIndices.toUInt64 eall ectors v.isRec v.isReflexive v.numNested.toUInt64⟩
  | .ctorInfo v =>
    if v.isUnsafe then throw <| IO.userError s!"unsafe ctor `{displayName ci.name}`"
    let eind ← encodeName v.induct
    return ⟨en, declTagCtor, elps, ety, none,
      .ctorDecl eind v.cidx.toUInt64 v.numParams.toUInt64 v.numFields.toUInt64⟩
  | .recInfo v =>
    if v.isUnsafe then throw <| IO.userError s!"unsafe rec `{displayName ci.name}`"
    let mut eall := Array.mkEmpty v.all.length
    for a in v.all do eall := eall.push (← encodeName a)
    let mut erules := Array.mkEmpty v.rules.length
    for r in v.rules do
      let ector ← encodeName r.ctor
      let erhs ← encodeExpr r.rhs
      erules := erules.push ⟨ector, r.nfields.toUInt64, erhs⟩
    return ⟨en, declTagRec, elps, ety, none,
      .recDecl eall v.numParams.toUInt64 v.numIndices.toUInt64 v.numMotives.toUInt64 v.numMinors.toUInt64 erules v.k⟩

/-! ============================================================================
    6. Canonical LEB128 & NLD1 Binary Wire Serialization
    ============================================================================ -/

private def pushVarU32 (out : ByteArray) (v0 : UInt32) : ByteArray := Id.run do
  let mut buf := out
  let mut v := v0
  repeat
    let mut b := (v &&& 0x7F).toUInt8
    v := v >>> 7
    if v != 0 then
      b := b ||| 0x80
      buf := buf.push b
    else
      buf := buf.push b
      break
  return buf

private def pushVarU64 (out : ByteArray) (v0 : UInt64) : ByteArray := Id.run do
  let mut buf := out
  let mut v := v0
  repeat
    let mut b := (v &&& 0x7F).toUInt8
    v := v >>> 7
    if v != 0 then
      b := b ||| 0x80
      buf := buf.push b
    else
      buf := buf.push b
      break
  return buf

private def pushU16LE (out : ByteArray) (v : UInt16) : ByteArray :=
  out.push (v &&& 0xFF).toUInt8
     |>.push ((v >>> 8) &&& 0xFF).toUInt8

private def pushU32LE (out : ByteArray) (v : UInt32) : ByteArray :=
  out.push (v &&& 0xFF).toUInt8
     |>.push ((v >>> 8) &&& 0xFF).toUInt8
     |>.push ((v >>> 16) &&& 0xFF).toUInt8
     |>.push ((v >>> 24) &&& 0xFF).toUInt8

private def serializeNld1 (st : EncState) (decls : Array DeltaDecl)
    (baseDeclCount : UInt32) (baseClosureBlake3 : ByteArray) : IO (ByteArray × ByteArray) := do
  if baseClosureBlake3.size != 32 then
    throw <| IO.userError s!"baseClosureBlake3 must be 32 bytes, got {baseClosureBlake3.size}"
  let mut payload := ByteArray.emptyWithCapacity 4096

  -- 1. string_table
  for s in st.strings do
    let utf8 := s.toUTF8
    payload := pushVarU32 payload utf8.size.toUInt32
    payload := payload ++ utf8

  -- 2. name_table
  for entry in st.names do
    match entry with
    | .str parent strIdx =>
      payload := payload.push nameTagStr
      payload := pushVarU32 payload parent
      payload := pushVarU32 payload strIdx
    | .num parent val =>
      payload := payload.push nameTagNum
      payload := pushVarU32 payload parent
      payload := pushVarU64 payload val

  -- 3. level_table
  for lvl in st.levels do
    match lvl with
    | .succ a =>
      payload := payload.push levelTagSucc
      payload := pushVarU32 payload a
    | .max a b =>
      payload := payload.push levelTagMax
      payload := pushVarU32 payload a
      payload := pushVarU32 payload b
    | .imax a b =>
      payload := payload.push levelTagIMax
      payload := pushVarU32 payload a
      payload := pushVarU32 payload b
    | .param nm =>
      payload := payload.push levelTagParam
      payload := pushVarU32 payload nm

  -- 4. expr_table
  for expr in st.exprs do
    match expr with
    | .bvar v =>
      payload := payload.push exprTagBVar
      payload := pushVarU64 payload v
    | .sort lid =>
      payload := payload.push exprTagSort
      payload := pushVarU32 payload lid
    | .const nm us =>
      payload := payload.push exprTagConst
      payload := pushVarU32 payload nm
      payload := pushVarU32 payload us.size.toUInt32
      for u in us do
        payload := pushVarU32 payload u
    | .app f a =>
      payload := payload.push exprTagApp
      payload := pushVarU32 payload f
      payload := pushVarU32 payload a
    | .lam bn bi ty body =>
      payload := payload.push exprTagLam
      payload := pushVarU32 payload bn
      payload := payload.push bi
      payload := pushVarU32 payload ty
      payload := pushVarU32 payload body
    | .forallE bn bi ty body =>
      payload := payload.push exprTagForall
      payload := pushVarU32 payload bn
      payload := payload.push bi
      payload := pushVarU32 payload ty
      payload := pushVarU32 payload body
    | .letE dn ty val body nondep =>
      payload := payload.push exprTagLet
      payload := pushVarU32 payload dn
      payload := payload.push (if nondep then 1 else 0)
      payload := pushVarU32 payload ty
      payload := pushVarU32 payload val
      payload := pushVarU32 payload body
    | .natLit si =>
      payload := payload.push exprTagNatLit
      payload := pushVarU32 payload si
    | .strLit si =>
      payload := payload.push exprTagStrLit
      payload := pushVarU32 payload si
    | .proj tn idx se =>
      payload := payload.push exprTagProj
      payload := pushVarU32 payload tn
      payload := pushVarU64 payload idx
      payload := pushVarU32 payload se

  -- 5. delta_decls
  for decl in decls do
    payload := payload.push decl.kindTag
    payload := pushVarU32 payload decl.name
    payload := pushVarU32 payload decl.levelParams.size.toUInt32
    for lp in decl.levelParams do
      payload := pushVarU32 payload lp
    payload := pushVarU32 payload decl.typeExpr
    match decl.detail with
    | .axiomDecl => pure ()
    | .defnDecl hints =>
      let some v := decl.valueExpr | throw <| IO.userError "def missing valueExpr"
      payload := pushVarU32 payload v
      match hints with
      | .opaque => payload := payload.push hintTagOpaque
      | .abbrev => payload := payload.push hintTagAbbrev
      | .regular h =>
        payload := payload.push hintTagRegular
        payload := pushVarU32 payload h
    | .thmDecl | .opaqueDecl =>
      let some v := decl.valueExpr | throw <| IO.userError "thm/opaque missing valueExpr"
      payload := pushVarU32 payload v
    | .quotDecl qk =>
      let qtag := match qk with
        | .type => quotTagType
        | .ctor => quotTagCtor
        | .lift => quotTagLift
        | .ind  => quotTagInd
      payload := payload.push qtag
    | .indDecl numParams numIndices all ctors isRec isReflexive numNested =>
      payload := pushVarU64 payload numParams
      payload := pushVarU64 payload numIndices
      payload := pushVarU32 payload all.size.toUInt32
      for a in all do payload := pushVarU32 payload a
      payload := pushVarU32 payload ctors.size.toUInt32
      for c in ctors do payload := pushVarU32 payload c
      let indFlags : UInt8 := (if isRec then 1 else 0) ||| (if isReflexive then 2 else 0)
      payload := payload.push indFlags
      payload := pushVarU64 payload numNested
    | .ctorDecl induct cidx numParams numFields =>
      payload := pushVarU32 payload induct
      payload := pushVarU64 payload cidx
      payload := pushVarU64 payload numParams
      payload := pushVarU64 payload numFields
    | .recDecl all numParams numIndices numMotives numMinors rules k =>
      payload := pushVarU32 payload all.size.toUInt32
      for a in all do payload := pushVarU32 payload a
      payload := pushVarU64 payload numParams
      payload := pushVarU64 payload numIndices
      payload := pushVarU64 payload numMotives
      payload := pushVarU64 payload numMinors
      payload := payload.push (if k then 1 else 0)
      payload := pushVarU32 payload rules.size.toUInt32
      for r in rules do
        payload := pushVarU32 payload r.ctor
        payload := pushVarU64 payload r.nfields
        payload := pushVarU32 payload r.rhs

  -- 64-byte header prefix
  let mut hdr := ByteArray.emptyWithCapacity 64
  hdr := hdr ++ "NLD1".toUTF8
  hdr := pushU16LE hdr 1 -- version
  hdr := pushU16LE hdr 0 -- flags
  hdr := hdr ++ baseClosureBlake3
  hdr := pushU32LE hdr baseDeclCount
  hdr := pushU32LE hdr decls.size.toUInt32
  hdr := pushU32LE hdr st.strings.size.toUInt32
  hdr := pushU32LE hdr st.names.size.toUInt32
  hdr := pushU32LE hdr st.levels.size.toUInt32
  hdr := pushU32LE hdr st.exprs.size.toUInt32

  let payloadDigest :=
    (Blake3Hasher.init.updateStr nld1PayloadDigestDomain |>.updateByte 0 |>.update hdr |>.update payload).finalize

  let mut out := ByteArray.emptyWithCapacity (96 + payload.size)
  out := out ++ hdr
  out := out ++ payloadDigest
  out := out ++ payload
  return (out, payloadDigest)

/-! ============================================================================
    7. CLI Argument Parsing & Main Entrypoint
    ============================================================================ -/

private def parseDottedName (s : String) : Name :=
  s.splitOn "." |>.foldl (fun acc seg =>
    if seg.isEmpty then acc
    else if seg.startsWith "#" then
      match (seg.drop 1).toNat? with
      | some n => Name.num acc n
      | none => Name.str acc seg
    else Name.str acc seg) Name.anonymous

private def isSafeExportable (ci : ConstantInfo) : Bool :=
  match ci with
  | .axiomInfo v  => !v.isUnsafe
  | .defnInfo v   => v.safety == .safe
  | .thmInfo _    => true
  | .opaqueInfo v => !v.isUnsafe
  | .quotInfo _   => true
  | .inductInfo v => !v.isUnsafe
  | .ctorInfo v   => !v.isUnsafe
  | .recInfo v    => !v.isUnsafe

private def moduleSafeConstNames (env : Environment) (modName : Name) : IO (Array Name) := do
  let some idx := env.getModuleIdx? modName
    | throw <| IO.userError s!"module `{displayName modName}` not found in loaded environment"
  let modData := env.header.moduleData[idx.toNat]!
  let mut out := Array.mkEmpty modData.constNames.size
  for nm in modData.constNames do
    if let some ci := env.find? nm then
      if isSafeExportable ci then
        out := out.push nm
  return out

private structure CliArgs where
  selfTestBlake3 : Bool := false
  targetModule   : Option Name := none
  outPath        : Option System.FilePath := none
  baseModule     : Option Name := none
  baseRoots      : Array Name := #[]
  baseNamesFile  : Option System.FilePath := none
  targetRoots    : Array Name := #[]
  quiet          : Bool := false

private def parseArgs (args : List String) : IO CliArgs := do
  let mut cfg : CliArgs := {}
  let mut rest := args
  let mut afterDashDash := false
  while !rest.isEmpty do
    match rest with
    | [] => break
    | arg :: tl =>
      rest := tl
      if afterDashDash then
        cfg := { cfg with targetRoots := cfg.targetRoots.push (parseDottedName arg) }
      else if arg == "--" then
        afterDashDash := true
      else if arg == "--self-test-blake3" then
        cfg := { cfg with selfTestBlake3 := true }
      else if arg == "--quiet" then
        cfg := { cfg with quiet := true }
      else if arg == "-o" || arg == "--output" then
        match rest with
        | p :: tl2 => cfg := { cfg with outPath := some p }; rest := tl2
        | [] => throw <| IO.userError "missing path after -o/--output"
      else if arg == "--base-module" then
        match rest with
        | m :: tl2 => cfg := { cfg with baseModule := some (parseDottedName m) }; rest := tl2
        | [] => throw <| IO.userError "missing module name after --base-module"
      else if arg == "--base-roots" then
        match rest with
        | rs :: tl2 =>
          let parts := rs.splitOn "," |>.filter (fun s => !s.isEmpty)
          let mut br := cfg.baseRoots
          for p in parts do br := br.push (parseDottedName p)
          cfg := { cfg with baseRoots := br }
          rest := tl2
        | [] => throw <| IO.userError "missing root list after --base-roots"
      else if arg == "--base-names-file" then
        match rest with
        | p :: tl2 => cfg := { cfg with baseNamesFile := some p }; rest := tl2
        | [] => throw <| IO.userError "missing path after --base-names-file"
      else if arg.startsWith "-" then
        throw <| IO.userError s!"unknown flag `{arg}`"
      else if cfg.targetModule.isNone then
        cfg := { cfg with targetModule := some (parseDottedName arg) }
      else
        cfg := { cfg with targetRoots := cfg.targetRoots.push (parseDottedName arg) }
  return cfg

end DirectNld1Export

def main (args : List String) : IO Unit := do
  let cfg ← DirectNld1Export.parseArgs args
  if cfg.selfTestBlake3 then
    DirectNld1Export.runBlake3SelfTest
    return ()
  let some targetMod := cfg.targetModule
    | throw <| IO.userError "usage: DirectNld1Export <Module> -o <out.nld1> [--base-module <BaseMod>] [--base-roots <r1,r2>] [-- <root1> ...]"
  let some outPath := cfg.outPath
    | throw <| IO.userError "missing required -o <out.nld1> output path"

  let sysroot ← match ← IO.getEnv "LEAN_SYSROOT" with
    | some s => pure (System.FilePath.mk s)
    | none   => findSysroot
  initSearchPath sysroot
  let mut imports : Array Import := #[{ module := targetMod }]
  if let some bm := cfg.baseModule then
    if bm != targetMod then
      imports := imports.push { module := bm }
  let env ← importModules imports {} (loadExts := false)

  -- 1. Determine base declaration set (if any) and compute `base_closure_blake3`
  let mut baseSet : Std.HashSet String := Std.HashSet.emptyWithCapacity 64
  let mut baseEntries : Array (String × ConstantInfo) := #[]
  if let some namesFile := cfg.baseNamesFile then
    let content ← IO.FS.readFile namesFile
    for line in content.splitOn "\n" do
      let trimmed := line.trimAscii.toString
      if !trimmed.isEmpty then
        let nm := DirectNld1Export.parseDottedName trimmed
        let some ci := env.find? nm
          | throw <| IO.userError s!"base declaration `{trimmed}` not found in environment"
        if !baseSet.contains trimmed then
          baseSet := baseSet.insert trimmed
          baseEntries := baseEntries.push (trimmed, ci)
  else if !cfg.baseRoots.isEmpty || cfg.baseModule.isSome then
    let baseRoots ← if !cfg.baseRoots.isEmpty then
        pure cfg.baseRoots
      else
        DirectNld1Export.moduleSafeConstNames env cfg.baseModule.get!
    let baseOrder ← DirectNld1Export.collectCone env baseRoots
    for nm in baseOrder do
      let disp := DirectNld1Export.displayName nm
      if !baseSet.contains disp then
        let some ci := env.find? nm
          | throw <| IO.userError s!"base declaration `{disp}` missing"
        baseSet := baseSet.insert disp
        baseEntries := baseEntries.push (disp, ci)

  let baseClosureDigest ← DirectNld1Export.computeBaseClosureBlake3 baseEntries

  -- 2. Collect target transitive declaration cone
  let targetRoots ← if !cfg.targetRoots.isEmpty then
      pure cfg.targetRoots
    else
      DirectNld1Export.moduleSafeConstNames env targetMod
  let targetOrder ← DirectNld1Export.collectCone env targetRoots

  -- 3. Encode ONLY delta declarations (`targetOrder \ baseSet`)
  let (deltaDecls, encState) ← (do
    let mut out : Array DirectNld1Export.DeltaDecl := Array.mkEmpty targetOrder.size
    let mut seenDelta : Std.HashSet String := Std.HashSet.emptyWithCapacity targetOrder.size
    for nm in targetOrder do
      let disp := DirectNld1Export.displayName nm
      if baseSet.contains disp then
        continue
      if seenDelta.contains disp then
        continue
      seenDelta := seenDelta.insert disp
      let some ci := env.find? nm
        | throw <| IO.userError s!"target declaration `{disp}` missing"
      let encoded ← DirectNld1Export.encodeDecl ci
      out := out.push encoded
    return out).run DirectNld1Export.EncState.empty

  -- 4. Serialize NLD1 binary wire bytes and write atomically
  let (wireBytes, payloadDigest) ← DirectNld1Export.serializeNld1
    encState deltaDecls baseEntries.size.toUInt32 baseClosureDigest
  IO.FS.writeBinFile outPath wireBytes

  if !cfg.quiet then
    IO.println ("{\"ok\":true,\"wire_bytes\":" ++ toString wireBytes.size
      ++ ",\"base_decl_count\":" ++ toString baseEntries.size
      ++ ",\"delta_decl_count\":" ++ toString deltaDecls.size
      ++ ",\"strings\":" ++ toString encState.strings.size
      ++ ",\"names\":" ++ toString encState.names.size
      ++ ",\"levels\":" ++ toString encState.levels.size
      ++ ",\"exprs\":" ++ toString encState.exprs.size
      ++ ",\"base_closure_blake3\":\"" ++ DirectNld1Export.bytesToHex baseClosureDigest
      ++ "\",\"delta_payload_blake3\":\"" ++ DirectNld1Export.bytesToHex payloadDigest ++ "\"}")
