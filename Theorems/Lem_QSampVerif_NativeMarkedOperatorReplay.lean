import Theorems.Lem_QSampVerif_NativeMarkedChronological
import Theorems.Lem_QSampVerif_HNNativeDefectOperators

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice ExtendedPauli
open scoped Matrix

/-- The literal recorded amplitudes used by the marked compiler are the
same rectangular Kraus side operators used by the defect expansion. -/
theorem signedBranch_eq_nativeDefectSide {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (good : Bool) (r : SourceRecord S κ L first) (input : QState n) :
    let lab := oldSourceLabel S κ L first axes decode r
    let question := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let ψ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first question input r
    (fun p => MarkedKeepLayout.signedBranch next anchor (axes, preparationBits lab) true good ψ
      ((retainedLayoutBasis n).symm p)) = nativeDefectSideOperator S κ L first next anchor axes decode good r *ᵥ input := by
  let lab := oldSourceLabel S κ L first axes decode r
  let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
  let ψ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r
  let u := sourceSignedDilation next anchor *ᵥ ψ
  let raw := retainedSignedDataChart n u
  let C := defectCircuit (retainedDefectLayout n (preparationBits lab)) axes
  change (fun p => MarkedKeepLayout.signedBranch next anchor (axes, preparationBits lab) true good ψ
    ((retainedLayoutBasis n).symm p)) = _
  rw [← nativeDefectSideOperator_physical]
  funext p
  let x := (retainedLayoutBasis n).symm p
  change MarkedKeepLayout.signedBranch next anchor (axes, preparationBits lab) true good ψ x =
    if x (retainedDefectWire n) then 0 else runLayered C raw (Function.update x (retainedDefectWire n) good)
  have hRun := retainedDefectCircuit_slice axes (preparationBits lab) raw (retainedSignedDataChart_clean u) good x
  by_cases hx : x (retainedDefectWire n) = true
  · simp only [MarkedKeepLayout.signedBranch, hx, if_true]
  · have hFalse : x (retainedDefectWire n) = false := Bool.eq_false_of_not_eq_true hx
    have hRestored : Function.update x (retainedDefectWire n) false = x := Function.update_eq_self_iff.mpr hFalse.symm
    simp only [MarkedKeepLayout.signedBranch, hx, if_true]
    exact ((congrArg _ hRestored).symm.trans hRun.symm)

/-- Both sides of each bilinear defect term retain the same exact raw
first-answer record, with independent incoming amplitudes. -/
theorem signedBranch_crossTerm {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (left right : Bool) (r : SourceRecord S κ L first) (input reference : QState n) :
    let lab := oldSourceLabel S κ L first axes decode r
    let question := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let branch (good : Bool) (ψ : QState n) := fun p =>
      MarkedKeepLayout.signedBranch next anchor (axes, preparationBits lab) true good
        (compiledCHSHFirstState S κ L (Question.frameWidth 9) first question ψ r) ((retainedLayoutBasis n).symm p)
    Matrix.vecMulVec (branch left input) (star (branch right reference)) =
      nativeDefectSideOperator S κ L first next anchor axes decode left r * Matrix.vecMulVec input (star reference) *
        (nativeDefectSideOperator S κ L first next anchor axes decode right r)ᴴ := by
  dsimp only
  rw [signedBranch_eq_nativeDefectSide S κ L first next anchor axes decode left r input,
    signedBranch_eq_nativeDefectSide S κ L first next anchor axes decode right r reference,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

end QSampVerif.HNTest.NativeLabel
