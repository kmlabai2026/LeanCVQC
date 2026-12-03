import Theorems.Lem_QSampVerif_NativeSourcePolarizedReplay
import Theorems.Lem_QSampVerif_NativeRetainedSecondInstrument

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice
open scoped Classical Matrix

/-- The answer ket on the retained basis is the same cleared native
record used by the inverse extraction and second raw reply circuit. -/
theorem retainedRecordedKet_chart {n : ℕ} (v : Qubits 9) (ψ : QState (regularTagWidth n)) :
    retainedRecordedKet v ψ ∘ retainedLayoutBasis n = resetMarkedReport v ψ := by
  funext x
  simp only [Function.comp_apply,retainedRecordedKet,Equiv.symm_apply_apply,resetMarkedReport,reportSlice]
  have h : (∀ i, x ((retainedLabelLayout n).report i) = false) ↔
      x ∘ (retainedLabelLayout n).report = (fun _ => false) := ⟨funext,fun eq i => congrFun eq i⟩
  simp only [h]

private theorem reindexRecordedDyad {A B : Type*} (e : A ≃ B) (ψ φ : A → ℂ) :
    Matrix.reindex e e (Matrix.vecMulVec ψ (star φ)) =
      Matrix.vecMulVec (ψ ∘ e.symm) (star (φ ∘ e.symm)) := by
  ext x y
  rfl

/-- A fresh reconstructed label and the original second raw report
yield the exact native dyad for any pair of incoming chart amplitudes.
Both measured records keep their original meaning. -/
theorem nativeSourceRecordedLabel_second_cross {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (word : Layered (regularTagWidth n)) (message : Str) (label : Qubits 9) (raw : Qubits B.outW.length)
    (ψ φ : QState (regularTagWidth n)) :
    let X := nativeWordChannel word (Matrix.vecMulVec ψ (star φ))
    let e := (retainedLayoutBasis n).symm
    let T := (nativeMarkedSecondLinear B anchor message raw).toMatrix'
    let left := nativeMarkedSecondLinear B anchor message raw (resetMarkedReport label (runLayered word ψ))
    let right := nativeMarkedSecondLinear B anchor message raw (resetMarkedReport label (runLayered word φ))
    T * Matrix.reindex e e (retainedAnswerBlock label X) * Tᴴ =
      Matrix.vecMulVec left (star right) := by
  intro X e T left right
  unfold X e T left right
  rw [nativeWordChannel_dyad,retainedAnswerBlock_vecMulVec,reindexRecordedDyad]
  simp only [Equiv.symm_symm,retainedRecordedKet_chart,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]
  have h (z : QState (regularTagWidth n)) :
      (nativeMarkedSecondLinear B anchor message raw).toMatrix' *ᵥ z = nativeMarkedSecondLinear B anchor message raw z := by
    rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  rw [h,h]

/-- In the old-label case the output record is already saved, and the
same original second response acts directly on the live chart. -/
theorem nativeSourceOldLabel_second_cross {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (word : Layered (regularTagWidth n)) (message : Str) (raw : Qubits B.outW.length)
    (ψ φ : QState (regularTagWidth n)) :
    let X := nativeWordChannel word (Matrix.vecMulVec ψ (star φ))
    let T := (nativeMarkedSecondLinear B anchor message raw).toMatrix'
    let left := nativeMarkedSecondLinear B anchor message raw (runLayered word ψ)
    let right := nativeMarkedSecondLinear B anchor message raw (runLayered word φ)
    T * X * Tᴴ = Matrix.vecMulVec left (star right) := by
  intro X T left right
  unfold X T left right
  rw [nativeWordChannel_dyad,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]
  have h (z : QState (regularTagWidth n)) :
      (nativeMarkedSecondLinear B anchor message raw).toMatrix' *ᵥ z = nativeMarkedSecondLinear B anchor message raw z := by
    rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  rw [h,h]

end QSampVerif.HNTest.NativeLabel
