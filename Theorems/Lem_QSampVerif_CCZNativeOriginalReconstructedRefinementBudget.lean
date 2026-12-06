import Theorems.Lem_QSampVerif_CCZNativeOriginalReconstructedDecoderBudget
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderRefinementBudget

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Bank (v : ℕ) := OriginalDecoderRetainedPacket → Report v
private abbrev Tape (v : ℕ) := ∀ k : Fin (14*10),
  (Fin ((nativeUseLayerGroup k).width v) → ZMod 2) ×
  (Fin ((nativeUseLayerGroup k).width v) → ZMod 2)

private theorem decoderRow_trace {A : Type*} [Fintype A] (ψ : A → ℂ) :
    (amplitudeDensity ψ).trace.re = nativePlainMass ψ := by
  simp only [nativePlainMass,amplitudeDensity,Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- All strict decoded labels of the original one-bad Bell bank share
one uniform retained-key weight bound, including the exact trap test. -/
theorem originalDecoderReconstructed_allLabels_uniformBound {v ambient : ℕ} {R : Type} {O : Type*}
    [Fintype R] [DecidableEq R] [Fintype O]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields ambient)
    (d : OriginalDecoderPauliTape v) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) (u : Tape v)
    (syn : SyndromeRegisters (Pad (Positions v))) (η : R → ℂ)
    (G : Matrix O (OriginalDecoderPadReference v R) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (j : Fin 11 × Fin 2) :
    let E := originalDecoderRetainedReportEquiv v R
    let P (o : OriginalDecoderOutsidePads v) := originalDecoderRetainedPad π o (1 : Matrix R R ℂ)
    let ξ := originalDecoderReconstructedRows π bad syn η
    let q := originalDecoderAbsolutePauliTape d
    (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹ *
      (∑ o : OriginalDecoderOutsidePads v, ∑ decoded : Fin 11 → BellLabel,
        (originalDecoderLiteralClearDensity π cap F decoded q ξ (G * P o)).trace.re) ≤
      if (oneBadReadSupport v split bad u syn (originalDecoderHistoryPads q) (.inr j)).map π.symm.toEmbedding ⊆
          (oneBadReadBasis (split := split) (bad := bad) (.inr j)).unchecked then
        refMass ((liveReference (Bank v) (amplitudeDensity η)).submatrix E E) G
      else 0 := by
  intro E P ξ q
  let c := (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹
  let D := Fin 11 → BellLabel
  let Y (b : D) := OriginalDecoderLabelOutcomes π cap F b
  let ξ₁ := originalDecoderReconstructedRows π bad syn (fun _ : Unit => 1)
  let row (b : D) (y : Y b) := originalDecoderLiteralClearRow π cap F b q ξ₁ y
  let A := originalDecoderRetainedReportEquiv v Unit
  let f (b : D) (y : Y b) (a : Bank v) := row b y (A.symm (a,()))
  by_cases hTest : (oneBadReadSupport v split bad u syn (originalDecoderHistoryPads q) (.inr j)).map π.symm.toEmbedding ⊆
      (oneBadReadBasis (split := split) (bad := bad) (.inr j)).unchecked
  · rw [if_pos hTest]
    have hφ (b : D) (y : Y b) : originalDecoderLiteralClearRow π cap F b q ξ y =
        fun a => f b y (E a).1 * η (E a).2 := by
      funext a
      exact originalDecoderReconstructedLiteralClearRow_tensor π cap F b d bad syn η y a
    have hTerm (o : OriginalDecoderOutsidePads v) (b : D) :
        (originalDecoderLiteralClearDensity π cap F b q ξ (G * P o)).trace.re =
          ∑ y : Y b, nativePlainMass (G *ᵥ (P o *ᵥ fun a => f b y (E a).1 * η (E a).2)) := by
      rw [originalDecoderLiteralClearDensity_rows]
      simp only [Matrix.trace_sum,Complex.re_sum,hφ,Matrix.mulVec_mulVec,decoderRow_trace]
      rfl
    have hBound := originalDecoderLiteralClearRows_totalMass_le π cap F q ξ₁
    simp only [ξ₁,originalDecoderReconstructedRows_weight,norm_one,one_pow,Fintype.sum_unique] at hBound
    have hLocal (b : D) (y : Y b) : nativePlainMass (f b y) = nativePlainMass (row b y) := by
      change (∑ a : Bank v, ‖row b y (A.symm (a,()))‖ ^ 2) = ∑ x, ‖row b y x‖ ^ 2
      rw [← Equiv.sum_comp A.symm (fun x => ‖row b y x‖ ^ 2),Fintype.sum_prod_type]
      simp only [Fintype.sum_unique,PUnit.default_eq_unit]
    let μ := refMass ((liveReference (Bank v) (amplitudeDensity η)).submatrix E E) G
    have hRef : 0 ≤ μ := by
      have h := originalDecoderRetainedPad_referenceMass π (fun _ : Bank v => (1 : ℂ)) η G
      dsimp only at h
      change _ = nativePlainMass (fun _ : Bank v => (1 : ℂ)) * μ at h
      rw [← mul_le_mul_iff_left₀ (show 0 < nativePlainMass (fun _ : Bank v => (1 : ℂ)) by
        simp [nativePlainMass]),mul_comm μ,← h,zero_mul]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    let value (o : OriginalDecoderOutsidePads v) (b : D) (y : Y b) :=
      nativePlainMass (G *ᵥ (P o *ᵥ fun a => f b y (E a).1 * η (E a).2))
    have hAverage (b : D) (y : Y b) : c * (∑ o : OriginalDecoderOutsidePads v, value o b y) =
        nativePlainMass (row b y) * μ := by
      rw [← hLocal]
      exact originalDecoderRetainedPad_referenceMass π (f b y) η G
    simp only [hTerm]
    change c * (∑ o : OriginalDecoderOutsidePads v, ∑ b : D, ∑ y : Y b, value o b y) ≤ μ
    rw [Finset.sum_comm,Finset.mul_sum]
    have hSwap (b : D) : (∑ o : OriginalDecoderOutsidePads v, ∑ y : Y b, value o b y) =
        ∑ y : Y b, ∑ o : OriginalDecoderOutsidePads v, value o b y := Finset.sum_comm
    simp only [hSwap,Finset.mul_sum,hAverage,← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right hBound hRef).trans_eq (one_mul _)
  · rw [if_neg hTest]
    have hZero (o : OriginalDecoderOutsidePads v) (b : D) :
        originalDecoderLiteralClearDensity π cap F b q ξ (G * P o) = 0 :=
      originalDecoderReconstructedRows_trapZero π cap F b d split bad u syn η (G * P o) hWidth j hTest
    simp only [hZero,Matrix.trace_zero,Complex.zero_re,Finset.sum_const_zero,mul_zero,le_refl]

end QSampVerif.TriorthogonalCCZ
