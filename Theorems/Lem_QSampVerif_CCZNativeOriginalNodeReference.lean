import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeAfterUse
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderJointReference
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderPlacedInput
import Theorems.Lem_QSampVerif_NativeAdaptiveEffect

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection NativeFixedTranscript Distillation
open scoped Classical Matrix Kronecker

private abbrev Width (v : ℕ) := 36*(3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)
private abbrev Place (v ambient : ℕ) := Fin 78 × Fin (3*7^v) ↪ Fin ambient

/-- The original full native syndrome reply and all its measured Pauli
coefficients conserve exactly the joint input reference. -/
theorem originalSyndromeResponse_reference {v ambient n : ℕ} (place : Place v ambient)
    (cap : ℕ) (step : RoundStep n) (msg : Str)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (Ω : Matrix (RegisterBasis v 42 × AmbientPacketReference place)
      (RegisterBasis v 42 × AmbientPacketReference place) ℂ) :
    let W := nativeOriginalSyndromePrepare place
    let K := G * Wᴴ
    (∑ raw : Qubits step.outW.length, ∑ q : Word v × Word v,
      refMass Ω (nativePacketResponsePauli step (nativeOriginalSyndromeSelector v cap) msg K raw q)) =
      refMass (Wᴴ * extendMeasuredReference (Width v) Ω * W) G := by
  intro W K
  have h := nativePacketResponsePauli_reference step (nativeOriginalSyndromeSelector v cap) msg K Ω
  dsimp only at h
  rw [h]
  unfold refMass K extendMeasuredReference
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

private theorem answerOperator_conjugation_trace {n : ℕ} (step : RoundStep n) (msg : Str)
    (Ω : Matrix (Qubits n) (Qubits n) ℂ) :
    ∑ raw : Qubits step.outW.length, ((answerOperator step msg raw)*Ω*(answerOperator step msg raw)ᴴ).trace.re =
      Ω.trace.re := by
  let A := answerOperator step msg
  have h (raw : Qubits step.outW.length) : (A raw * Ω * (A raw)ᴴ).trace.re =
      (Ω * ((A raw)ᴴ * A raw)).trace.re := by
    rw [Matrix.trace_mul_cycle,Matrix.trace_mul_comm]
  simp only [show answerOperator step msg = A from rfl,h,← Complex.re_sum,← Matrix.trace_sum,← Matrix.mul_sum]
  rw [show (∑ x, (A x)ᴴ * A x) = 1 from answerOperator_gram step msg,Matrix.mul_one]

/-- The original inverse-CNOT answer preserves the exact carried
reference budget after summing its full raw reply. Its actual command
need not request an authenticated measured packet. -/
theorem originalInverseDecoderResponse_reference {v n ambient depth : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (step : RoundStep n) (msg : Str)
    (G : Matrix (Qubits n) (RegisterBasis v 42 × AmbientPacketReference (P.syndromePlace node member)) ℂ)
    (Ω : Matrix (OriginalDecoderBasis v (P.OriginalDecoderRetainedBasis node member) 0)
      (OriginalDecoderBasis v (P.OriginalDecoderRetainedBasis node member) 0) ℂ) :
    let W := P.originalDecoderFullSyndromePrepare node member
    (∑ raw : Qubits step.outW.length, refMass Ω (answerOperator step msg raw * G * Wᴴ)) =
      refMass (Wᴴ * Ω * W) G := by
  intro W
  unfold refMass
  let D := G * (Wᴴ * Ω * W) * Gᴴ
  have h (raw : Qubits step.outW.length) :
      (((answerOperator step msg raw * G * Wᴴ) * Ω * (answerOperator step msg raw * G * Wᴴ)ᴴ).trace).re =
        ((answerOperator step msg raw * D * (answerOperator step msg raw)ᴴ).trace).re := by
    simp only [D,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  simp only [h]
  exact answerOperator_conjugation_trace step msg D

end QSampVerif.TriorthogonalCCZ
