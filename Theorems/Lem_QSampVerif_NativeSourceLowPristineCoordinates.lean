import Theorems.Lem_QSampVerif_NativeSourceLowPathResampling

set_option autoImplicit false
set_option maxRecDepth 10300
set_option maxHeartbeats 3800000

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical

variable {P : Prover} {S : QFHEScheme} {κ L : ℕ} {windows : RSPKeepWindows}
variable {family : Fin windows.before.length → Option SourceDefectFamily}

/-- Inverse-chart coordinates inserted into the low raw path are
exactly the pristine labels used by the physical orientation history.
The original computation axis and the unchecked coordinates stay fixed. -/
theorem withFreshLabels_pristineCoordinates (p : NativeSourceLowFixedPath P S κ L windows family)
    {r : ℕ} [NeZero r] {I : Fin (r*r) → Type*} (x : NativeSourceOrientationHistory S κ L P.n r I)
    (marks : Finset (RSPTagVertex r)) (order : RSPTagVertex r ≃ Fin windows.before.length)
    (hMarks : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
    (base : NativeSourcePristineChoice r marks) (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (hBase : ∀ v : NativeSourcePristineSite r marks, let row := keptAtTagVertex r x.log x.kept v.val
      (∀ j : Fin 8, row.axes j.succ = (base v).1 j) ∧ row.label = (base v).2)
    (request : ℕ → RSPAttemptRequest) :
    let e := nativeSourcePristineLabelEquiv r marks
    let z := e.symm ((a,(e base).1.2),(e base).2)
    let fresh := (nativeSourceLowFreshLabelsPristineOfOrder marks order family hMarks).symm (fun v => (z v).2)
    let q := p.withFreshLabels request fresh
    (∀ v : NativeSourcePristineSite r marks,
      let axis : Fin 9 → Axis := Fin.cons ((keptAtTagVertex r x.log x.kept v.val).axes 0) (z v).1
      sourceRequestAxes (request (windows.before.get (order v.val)).2) = axis) →
    ∀ v : NativeSourcePristineSite r marks, ∀ j : Fin 9,
      (sourceRequestAxes (request (windows.before.get (order v.val)).2) j,
        nativeSourceLowActiveKeptLabel (family (order v.val)) (q.raw (order v.val)).2 j) = x.labels marks a v.val j := by
  intro e z fresh q hAxes v j
  have hComp (u : NativeSourcePristineSite r marks) : (base u).2 0 = (keptAtTagVertex r x.log x.kept u.val).label 0 :=
    (congrFun (hBase u).2 0).symm
  have hTags (u : NativeSourcePristineTagPort r marks) :
      ((base u.1).1 u.2,(base u.1).2 u.2.succ) = rspTagPrivateLabel r x.log (u.1.val,u.2) := by
    rw [rspTagPrivateLabel_kept r x.log x.kept]
    exact Prod.ext ((hBase u.1).1 u.2).symm ((congrFun (hBase u.1).2 u.2.succ).symm)
  have hNone : family (order v.val) = none := by
    have hNo : ¬ (family (order v.val)).isSome = true := by
      intro h
      exact v.property (by simpa only [Equiv.symm_apply_apply] using (hMarks (order v.val)).mp h)
    cases hf : family (order v.val) with
    | none => rfl
    | some f => exact False.elim (hNo (by rw [hf]; rfl))
  have hRead := p.withFreshLabels_raw_label request fresh (order v.val) hNone
  have hBit := nativeSourceLowFreshLabelsPristineOfOrder_fill marks order family hMarks (fun v => (z v).2) v hNone
  have hWord : nativeSourceLowActiveKeptLabel (family (order v.val)) (q.raw (order v.val)).2 = (z v).2 := hRead.trans hBit
  rw [hAxes v,hWord]
  exact x.labels_pristineAssignment marks base a hComp hTags v j

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath
