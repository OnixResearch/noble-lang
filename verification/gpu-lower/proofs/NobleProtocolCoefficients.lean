import NobleProtocolPath

/-! Check both scalar loops in blocks of at most 32 iterations. The final
store and exit path use the full child semantics for selection/verification. -/
namespace NobleProtocolExecution.Checkpoints
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

private def kemStore := before kemZero (afterNTT kemInverseCall) 20

private theorem kem_block32 : iterB kemZero kemStore 17 2 0 32 = true := by decide +kernel

private theorem kem_toStore32 : Path kemZero 576
    (coeff kemStore 2 0) (coeff kemStore 2 32) :=
  @iter kemZero kemStore 17 2 0 32 kem_block32

private theorem kem_block64 : iterB kemZero kemStore 17 2 32 32 = true := by decide +kernel

private theorem kem_toStore64 : Path kemZero 1152
    (coeff kemStore 2 0) (coeff kemStore 2 64) :=
  @Path.join kemZero 576 576 (coeff kemStore 2 0)
    (coeff kemStore 2 32) (coeff kemStore 2 64) kem_toStore32
    (@iter kemZero kemStore 17 2 32 32 kem_block64)

private theorem kem_block96 : iterB kemZero kemStore 17 2 64 32 = true := by decide +kernel

private theorem kem_toStore96 : Path kemZero 1728
    (coeff kemStore 2 0) (coeff kemStore 2 96) :=
  @Path.join kemZero 1152 576 (coeff kemStore 2 0)
    (coeff kemStore 2 64) (coeff kemStore 2 96) kem_toStore64
    (@iter kemZero kemStore 17 2 64 32 kem_block96)

private theorem kem_block128 : iterB kemZero kemStore 17 2 96 32 = true := by decide +kernel

private theorem kem_toStore128 : Path kemZero 2304
    (coeff kemStore 2 0) (coeff kemStore 2 128) :=
  @Path.join kemZero 1728 576 (coeff kemStore 2 0)
    (coeff kemStore 2 96) (coeff kemStore 2 128) kem_toStore96
    (@iter kemZero kemStore 17 2 96 32 kem_block128)

private theorem kem_block160 : iterB kemZero kemStore 17 2 128 32 = true := by decide +kernel

private theorem kem_toStore160 : Path kemZero 2880
    (coeff kemStore 2 0) (coeff kemStore 2 160) :=
  @Path.join kemZero 2304 576 (coeff kemStore 2 0)
    (coeff kemStore 2 128) (coeff kemStore 2 160) kem_toStore128
    (@iter kemZero kemStore 17 2 128 32 kem_block160)

private theorem kem_block192 : iterB kemZero kemStore 17 2 160 32 = true := by decide +kernel

private theorem kem_toStore192 : Path kemZero 3456
    (coeff kemStore 2 0) (coeff kemStore 2 192) :=
  @Path.join kemZero 2880 576 (coeff kemStore 2 0)
    (coeff kemStore 2 160) (coeff kemStore 2 192) kem_toStore160
    (@iter kemZero kemStore 17 2 160 32 kem_block192)

private theorem kem_block224 : iterB kemZero kemStore 17 2 192 32 = true := by decide +kernel

private theorem kem_toStore224 : Path kemZero 4032
    (coeff kemStore 2 0) (coeff kemStore 2 224) :=
  @Path.join kemZero 3456 576 (coeff kemStore 2 0)
    (coeff kemStore 2 192) (coeff kemStore 2 224) kem_toStore192
    (@iter kemZero kemStore 17 2 192 32 kem_block224)

private theorem kem_block255 : iterB kemZero kemStore 17 2 224 31 = true := by decide +kernel

private theorem kem_toStore255 : Path kemZero 4590
    (coeff kemStore 2 0) (coeff kemStore 2 255) :=
  @Path.join kemZero 4032 558 (coeff kemStore 2 0)
    (coeff kemStore 2 224) (coeff kemStore 2 255) kem_toStore224
    (@iter kemZero kemStore 17 2 224 31 kem_block255)

theorem kem_suffix (p : Path kemZero 35 (entry kemZero) (afterNTT kemInverseCall)) :
    Complete kemZero 4669 := by
  have front : Path kemZero 20 (afterNTT kemInverseCall) kemStore :=
    @gap kemZero 20 (afterNTT kemInverseCall) (by decide +kernel)
  exact @complete_coeffs kemZero 55 kemStore 2 4590 23
    (p.join front) (by decide +kernel) kem_toStore255 kem_placed
    (by decide +kernel) (by decide +kernel)

private def dsaStore := before dsaZero (afterNTT dsaInverseCall) 17

private theorem dsa_block32 : iterB dsaZero dsaStore 14 4 0 32 = true := by decide +kernel

private theorem dsa_toStore32 : Path dsaZero 480
    (coeff dsaStore 4 0) (coeff dsaStore 4 32) :=
  @iter dsaZero dsaStore 14 4 0 32 dsa_block32

private theorem dsa_block64 : iterB dsaZero dsaStore 14 4 32 32 = true := by decide +kernel

private theorem dsa_toStore64 : Path dsaZero 960
    (coeff dsaStore 4 0) (coeff dsaStore 4 64) :=
  @Path.join dsaZero 480 480 (coeff dsaStore 4 0)
    (coeff dsaStore 4 32) (coeff dsaStore 4 64) dsa_toStore32
    (@iter dsaZero dsaStore 14 4 32 32 dsa_block64)

private theorem dsa_block96 : iterB dsaZero dsaStore 14 4 64 32 = true := by decide +kernel

private theorem dsa_toStore96 : Path dsaZero 1440
    (coeff dsaStore 4 0) (coeff dsaStore 4 96) :=
  @Path.join dsaZero 960 480 (coeff dsaStore 4 0)
    (coeff dsaStore 4 64) (coeff dsaStore 4 96) dsa_toStore64
    (@iter dsaZero dsaStore 14 4 64 32 dsa_block96)

private theorem dsa_block128 : iterB dsaZero dsaStore 14 4 96 32 = true := by decide +kernel

private theorem dsa_toStore128 : Path dsaZero 1920
    (coeff dsaStore 4 0) (coeff dsaStore 4 128) :=
  @Path.join dsaZero 1440 480 (coeff dsaStore 4 0)
    (coeff dsaStore 4 96) (coeff dsaStore 4 128) dsa_toStore96
    (@iter dsaZero dsaStore 14 4 96 32 dsa_block128)

private theorem dsa_block160 : iterB dsaZero dsaStore 14 4 128 32 = true := by decide +kernel

private theorem dsa_toStore160 : Path dsaZero 2400
    (coeff dsaStore 4 0) (coeff dsaStore 4 160) :=
  @Path.join dsaZero 1920 480 (coeff dsaStore 4 0)
    (coeff dsaStore 4 128) (coeff dsaStore 4 160) dsa_toStore128
    (@iter dsaZero dsaStore 14 4 128 32 dsa_block160)

private theorem dsa_block192 : iterB dsaZero dsaStore 14 4 160 32 = true := by decide +kernel

private theorem dsa_toStore192 : Path dsaZero 2880
    (coeff dsaStore 4 0) (coeff dsaStore 4 192) :=
  @Path.join dsaZero 2400 480 (coeff dsaStore 4 0)
    (coeff dsaStore 4 160) (coeff dsaStore 4 192) dsa_toStore160
    (@iter dsaZero dsaStore 14 4 160 32 dsa_block192)

private theorem dsa_block224 : iterB dsaZero dsaStore 14 4 192 32 = true := by decide +kernel

private theorem dsa_toStore224 : Path dsaZero 3360
    (coeff dsaStore 4 0) (coeff dsaStore 4 224) :=
  @Path.join dsaZero 2880 480 (coeff dsaStore 4 0)
    (coeff dsaStore 4 192) (coeff dsaStore 4 224) dsa_toStore192
    (@iter dsaZero dsaStore 14 4 192 32 dsa_block224)

private theorem dsa_block255 : iterB dsaZero dsaStore 14 4 224 31 = true := by decide +kernel

private theorem dsa_toStore255 : Path dsaZero 3825
    (coeff dsaStore 4 0) (coeff dsaStore 4 255) :=
  @Path.join dsaZero 3360 465 (coeff dsaStore 4 0)
    (coeff dsaStore 4 224) (coeff dsaStore 4 255) dsa_toStore224
    (@iter dsaZero dsaStore 14 4 224 31 dsa_block255)

theorem dsa_suffix (p : Path dsaZero 34 (entry dsaZero) (afterNTT dsaInverseCall)) :
    Complete dsaZero 3896 := by
  have front : Path dsaZero 17 (afterNTT dsaInverseCall) dsaStore :=
    @gap dsaZero 17 (afterNTT dsaInverseCall) (by decide +kernel)
  exact @complete_coeffs dsaZero 51 dsaStore 4 3825 19
    (p.join front) (by decide +kernel) dsa_toStore255 dsa_placed
    (by decide +kernel) (by decide +kernel)

end NobleProtocolExecution.Checkpoints
