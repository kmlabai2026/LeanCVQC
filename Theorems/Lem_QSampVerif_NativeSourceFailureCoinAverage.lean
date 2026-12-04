import Theorems.Lem_QSampVerif_NativeSourceTestCoinAverage
import Theorems.Lem_QSampVerif_HNNativeFailurePlacement

set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 1750000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped BigOperators Classical Matrix

/-- The counted bad projector before averaging the original two
cryptographic seed blocks. The following reentry is trace preserving
when the copied answer and literal second raw reply are forgotten. -/
noncomputable def nativeBadMassAtKeys {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first second : RoundStep n)
    (decode : RSPFirstDecoder) (anchor : Fin 9) (axes : Fin 9 → Axis) (ψ : QState n)
    (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) : ℝ :=
  let question := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
  let keys := S.gen κ L (List.ofFn g)
  let packet := tup [keys.2,S.enc κ keys.1 question (List.ofFn e)]
  ∑ u : Qubits first.outW.length,
    let lab := compiledCHSHFirstLabel S κ L (Question.frameWidth 9) (g,e,u) question decode
    bornWeight ((1 - canonicalPreparationProjector (Qubits n) axes lab) *ᵥ
      (sourceSignedDilation second anchor *ᵥ response (some first) packet ψ u))

/-- Forgetting the exact original first ciphertext outcomes and averaging
their independent generation and encryption coins recovers the physical
failure effect used by the rigidity inequality. -/
theorem nativeBadMassAtKeys_average {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first second : RoundStep n)
    (decode : RSPFirstDecoder) (anchor : Fin 9) (axes : Fin 9 → Axis) (ψ : QState n) :
    (rspFairAverage fun g => rspFairAverage fun e => nativeBadMassAtKeys S κ L first second decode anchor axes ψ g e) =
      sourceEffectValue (physicalSourceBadEffect S κ L first second decode anchor axes) ψ := by
  rw [physicalSourceBadEffect_value]
  let w := Question.frameWidth 9
  let c := ((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ w)⁻¹
  let q := (preparationQuestion 9 axes).fixedCode w
  let lab (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ w)) (u : Qubits first.outW.length) :=
    compiledCHSHFirstLabel S κ L w (g,e,u) q decode
  let input (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ w)) (u : Qubits first.outW.length) :=
    let keys := S.gen κ L (List.ofFn g)
    response (some first) (tup [keys.2,S.enc κ keys.1 q (List.ofFn e)]) ψ u
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hScale (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ w)) (u : Qubits first.outW.length) :
      bornWeight (physicalBadAmplitude axes (lab g e u)
        (sourceSignedDilation second anchor *ᵥ compiledCHSHFirstState S κ L w first q ψ (g,e,u))) =
      c * bornWeight ((1 - canonicalPreparationProjector (Qubits n) axes (lab g e u)) *ᵥ
        (sourceSignedDilation second anchor *ᵥ input g e u)) := by
    rw [physicalBadAmplitude_bornWeight]
    have hFirst : compiledCHSHFirstState S κ L w first q ψ (g,e,u) = (Real.sqrt c : ℂ) • input g e u := rfl
    rw [hFirst,Matrix.mulVec_smul,Matrix.mulVec_smul,bornWeight_scaleSqrt c hc]
  unfold physicalSourceFailure
  simp only [nativeBadMassAtKeys,rspFairAverage,Finset.mul_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro u _
  exact (mul_assoc ..).symm.trans (hScale g e u).symm

end QSampVerif.HNTest.NativeLabel
