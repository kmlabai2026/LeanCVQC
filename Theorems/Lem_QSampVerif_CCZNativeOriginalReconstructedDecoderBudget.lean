import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderInputMass
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderPassiveFactor
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderRetainedMass
import Theorems.Lem_QSampVerif_CCZNativeOriginalReconstructedTrap

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev W (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))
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

/-- The literal one-bad Bell bank, with its original retained key
uniform, spends at most the incoming fixed joint reference mass.
An effective trap hit at any of the two original Bell rows sets it to zero. -/
theorem originalDecoderReconstructed_uniformBound {v ambient : ℕ} {R : Type} {O : Type*}
    [Fintype R] [DecidableEq R] [Fintype O]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields ambient)
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) (u : Tape v)
    (syn : SyndromeRegisters (Pad (Positions v))) (η : R → ℂ)
    (G : Matrix O (OriginalDecoderPadReference v R) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (j : Fin 11 × Fin 2) :
    let E := originalDecoderRetainedReportEquiv v R
    let P (o : OriginalDecoderOutsidePads v) := originalDecoderRetainedPad π o (1 : Matrix R R ℂ)
    let ξ := originalDecoderReconstructedRows π bad syn η
    let q := originalDecoderAbsolutePauliTape d
    (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹ *
      (∑ o : OriginalDecoderOutsidePads v,
        (originalDecoderLiteralClearDensity π cap F decoded q ξ (G * P o)).trace.re) ≤
      if (oneBadReadSupport v split bad u syn (originalDecoderHistoryPads q) (.inr j)).map π.symm.toEmbedding ⊆
          (oneBadReadBasis (split := split) (bad := bad) (.inr j)).unchecked then
        refMass ((liveReference (Bank v) (amplitudeDensity η)).submatrix E E) G
      else 0 := by
  intro E P ξ q
  let c := (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹
  let path := originalDecoderLiteralReadPath cap F π decoded
  let raw i := path.select i (path.raw i)
  let test (i : ℕ) (_ : W v) := path.accept i
  let Y := FutureUseOutcomes (fun _ => 1*(3*7^v+3*7^v)) raw test 0 11
  let ξ₁ := originalDecoderReconstructedRows π bad syn (fun _ : Unit => 1)
  let row (y : Y) := originalDecoderLiteralClearRow π cap F decoded q ξ₁ y
  let A := originalDecoderRetainedReportEquiv v Unit
  let f (y : Y) (a : Bank v) := row y (A.symm (a,()))
  by_cases hTest : (oneBadReadSupport v split bad u syn (originalDecoderHistoryPads q) (.inr j)).map π.symm.toEmbedding ⊆
      (oneBadReadBasis (split := split) (bad := bad) (.inr j)).unchecked
  · rw [if_pos hTest]
    have hφ (y : Y) : originalDecoderLiteralClearRow π cap F decoded q ξ y =
        fun a => f y (E a).1 * η (E a).2 := by
      funext a
      exact originalDecoderReconstructedLiteralClearRow_tensor π cap F decoded d bad syn η y a
    have hTerm (o : OriginalDecoderOutsidePads v) :
        (originalDecoderLiteralClearDensity π cap F decoded q ξ (G * P o)).trace.re =
          ∑ y : Y, nativePlainMass (G *ᵥ (P o *ᵥ fun a => f y (E a).1 * η (E a).2)) := by
      rw [originalDecoderLiteralClearDensity_rows]
      simp only [Matrix.trace_sum,Complex.re_sum,hφ,Matrix.mulVec_mulVec,decoderRow_trace]
      rfl
    have hBound := originalDecoderLiteralClearRetired_norm_le π cap F decoded q ξ₁
    dsimp only at hBound
    simp only [originalDecoderRetiredClearColumn_norm,ξ₁,originalDecoderReconstructedRows_weight,
      norm_one,one_pow,Fintype.sum_unique] at hBound
    have hLocal (y : Y) : nativePlainMass (f y) = ∑ x : OriginalDecoderPadReference v Unit, ‖row y x‖ ^ 2 := by
      change (∑ a : Bank v, ‖row y (A.symm (a,()))‖ ^ 2) = _
      rw [← Equiv.sum_comp A.symm (fun x => ‖row y x‖ ^ 2),Fintype.sum_prod_type]
      simp only [Fintype.sum_unique,PUnit.default_eq_unit]
    have hRef : 0 ≤ refMass ((liveReference (Bank v) (amplitudeDensity η)).submatrix E E) G := by
      have h := originalDecoderRetainedPad_referenceMass π (fun _ : Bank v => (1 : ℂ)) η G
      dsimp only at h
      rw [← mul_le_mul_iff_right₀ (show 0 < nativePlainMass (fun _ : Bank v => (1 : ℂ)) by
        simp [nativePlainMass])]
      rw [← h,mul_zero]
      apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      apply Finset.sum_nonneg
      intro o _
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [hTerm]
    rw [Finset.sum_comm,Finset.mul_sum]
    have hAverage (y : Y) : c * (∑ o : OriginalDecoderOutsidePads v,
        nativePlainMass (G *ᵥ (P o *ᵥ fun a => f y (E a).1 * η (E a).2))) =
        nativePlainMass (f y) * refMass ((liveReference (Bank v) (amplitudeDensity η)).submatrix E E) G :=
      originalDecoderRetainedPad_referenceMass π (f y) η G
    change (∑ y : Y, c * _) ≤ _
    simp only [hAverage,← Finset.sum_mul,hLocal]
    exact (mul_le_mul_of_nonneg_right hBound hRef).trans_eq (one_mul _)
  · rw [if_neg hTest]
    have hZero (o : OriginalDecoderOutsidePads v) :
        originalDecoderLiteralClearDensity π cap F decoded q ξ (G * P o) = 0 :=
      originalDecoderReconstructedRows_trapZero π cap F decoded d split bad u syn η (G * P o) hWidth j hTest
    simp only [hZero,Matrix.trace_zero,Complex.zero_re,Finset.sum_const_zero,mul_zero,le_refl]

end QSampVerif.TriorthogonalCCZ
