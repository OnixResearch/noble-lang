import NobleTransformCall
import NobleProtocolCoefficients
import NobleKemTransformRuns
import NobleDsaTransformRuns

/-! Closed whole-image executions including all four transform calls and the
scalar selection/verification call. These theorems concern the specified
vectors only; nonzero test vectors in NobleProtocolVectors are separate tests. -/
namespace NobleProtocolExecution.Checkpoints
open NobleNttAvx2SimdByteProof (mlkem1024NttAvx2Bytes mlDsa87NttAvx2Bytes)
open NobleWholeProtocolCryptoByteProof (offMlKem1024Ntt offMlDsa87Ntt)
set_option maxHeartbeats 160000000
set_option maxRecDepth 65536

private theorem kemLayout : X86_64CallLinkSem.hasBytesAt image offMlKem1024Ntt mlkem1024NttAvx2Bytes := by
  unfold X86_64CallLinkSem.hasBytesAt; rfl

private theorem kemLeft_path : Path kemZero 1 kemLeftCall (afterNTT kemLeftCall) :=
  @transform_path kemZero kemLeftCall offMlKem1024Ntt mlkem1024NttAvx2Bytes
    kemLeft0 kemLeft14 6871 rfl rfl kemLayout rfl rfl kemLeft_run
    (by decide +kernel) (by decide +kernel)

private theorem kemRight_path : Path kemZero 1 kemRightCall (afterNTT kemRightCall) :=
  @transform_path kemZero kemRightCall offMlKem1024Ntt mlkem1024NttAvx2Bytes
    kemRight0 kemRight3 1228 rfl rfl kemLayout rfl rfl kemRight_run
    (by decide +kernel) (by decide +kernel)

private theorem kemProduct_path : Path kemZero 1 kemProductCall (afterNTT kemProductCall) :=
  @transform_path kemZero kemProductCall offMlKem1024Ntt mlkem1024NttAvx2Bytes
    kemProduct0 kemProduct11 5128 rfl rfl kemLayout rfl rfl kemProduct_run
    (by decide +kernel) (by decide +kernel)

private theorem kemInverse_path : Path kemZero 1 kemInverseCall (afterNTT kemInverseCall) :=
  @transform_path kemZero kemInverseCall offMlKem1024Ntt mlkem1024NttAvx2Bytes
    kemInverse0 kemInverse4 1655 rfl rfl kemLayout rfl rfl kemInverse_run
    (by decide +kernel) (by decide +kernel)

private theorem kemPrefix : Path kemZero 35 (entry kemZero) (afterNTT kemInverseCall) := by
  have step0 : Path kemZero 17 (entry kemZero) kemLeftCall :=
    @gap kemZero 17 (entry kemZero) (by decide +kernel)
  have step1 : Path kemZero 5 (afterNTT kemLeftCall) kemRightCall :=
    @gap kemZero 5 (afterNTT kemLeftCall) (by decide +kernel)
  have step2 : Path kemZero 4 (afterNTT kemRightCall) kemProductCall :=
    @gap kemZero 4 (afterNTT kemRightCall) (by decide +kernel)
  have step3 : Path kemZero 5 (afterNTT kemProductCall) kemInverseCall :=
    @gap kemZero 5 (afterNTT kemProductCall) (by decide +kernel)
  exact ((((step0.join kemLeft_path).join (step1.join kemRight_path)).join (step2.join kemProduct_path)).join (step3.join kemInverse_path))

theorem kem_sample : Complete kemZero 4669 :=
  kem_suffix kemPrefix

private theorem dsaLayout : X86_64CallLinkSem.hasBytesAt image offMlDsa87Ntt mlDsa87NttAvx2Bytes := by
  unfold X86_64CallLinkSem.hasBytesAt; rfl

private theorem dsaLeft_path : Path dsaZero 1 dsaLeftCall (afterNTT dsaLeftCall) :=
  @transform_path dsaZero dsaLeftCall offMlDsa87Ntt mlDsa87NttAvx2Bytes
    dsaLeft0 dsaLeft25 12719 rfl rfl dsaLayout rfl rfl dsaLeft_run
    (by decide +kernel) (by decide +kernel)

private theorem dsaRight_path : Path dsaZero 1 dsaRightCall (afterNTT dsaRightCall) :=
  @transform_path dsaZero dsaRightCall offMlDsa87Ntt mlDsa87NttAvx2Bytes
    dsaRight0 dsaRight7 3233 rfl rfl dsaLayout rfl rfl dsaRight_run
    (by decide +kernel) (by decide +kernel)

private theorem dsaProduct_path : Path dsaZero 1 dsaProductCall (afterNTT dsaProductCall) :=
  @transform_path dsaZero dsaProductCall offMlDsa87Ntt mlDsa87NttAvx2Bytes
    dsaProduct0 dsaProduct3 1174 rfl rfl dsaLayout rfl rfl dsaProduct_run
    (by decide +kernel) (by decide +kernel)

private theorem dsaInverse_path : Path dsaZero 1 dsaInverseCall (afterNTT dsaInverseCall) :=
  @transform_path dsaZero dsaInverseCall offMlDsa87Ntt mlDsa87NttAvx2Bytes
    dsaInverse0 dsaInverse9 4279 rfl rfl dsaLayout rfl rfl dsaInverse_run
    (by decide +kernel) (by decide +kernel)

private theorem dsaPrefix : Path dsaZero 34 (entry dsaZero) (afterNTT dsaInverseCall) := by
  have step0 : Path dsaZero 16 (entry dsaZero) dsaLeftCall :=
    @gap dsaZero 16 (entry dsaZero) (by decide +kernel)
  have step1 : Path dsaZero 5 (afterNTT dsaLeftCall) dsaRightCall :=
    @gap dsaZero 5 (afterNTT dsaLeftCall) (by decide +kernel)
  have step2 : Path dsaZero 4 (afterNTT dsaRightCall) dsaProductCall :=
    @gap dsaZero 4 (afterNTT dsaRightCall) (by decide +kernel)
  have step3 : Path dsaZero 5 (afterNTT dsaProductCall) dsaInverseCall :=
    @gap dsaZero 5 (afterNTT dsaProductCall) (by decide +kernel)
  exact ((((step0.join dsaLeft_path).join (step1.join dsaRight_path)).join (step2.join dsaProduct_path)).join (step3.join dsaInverse_path))

theorem dsa_sample : Complete dsaZero 3896 :=
  dsa_suffix dsaPrefix

end NobleProtocolExecution.Checkpoints

#print axioms NobleProtocolExecution.Checkpoints.kem_sample
#print axioms NobleProtocolExecution.Checkpoints.dsa_sample
