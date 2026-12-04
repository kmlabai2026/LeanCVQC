import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCipherBudget

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

private abbrev clock (plans : List MBQCCopyPlan) (k : ℕ) := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2

private theorem referenceLayout_at (plans : List MBQCCopyPlan) (S : Type*) {k : ℕ} (hk : k < mbqcPlanEdgeRounds plans) :
    let i := mbqcOriginalEdgeCopy plans hk
    let r := clock plans k
    let R := MBQCOriginalRosterRest plans S k i
    mbqcOriginalRosterReferenceLayout plans S k =
      rosterLayoutPullback (mbqcOriginalRosterEdgeBefore plans S hk) (mbqcOriginalRosterEdgeAfter plans S hk)
        (mbqcOriginalCopyReferenceLayout plans[i].shape.rows plans[i].shape.columns R r) := by
  intro i r R
  rw [mbqcOriginalRosterReferenceLayout,dif_pos hk]

/-- The graph expansion's measured Pauli word is exactly the budget
history's native label on this original whole-roster transition. -/
noncomputable def mbqcOriginalRosterBudgetLabel (plans : List MBQCCopyPlan) (S : Type*)
    {k : ℕ} (hk : k < mbqcPlanEdgeRounds plans) :
    MBQCOriginalRosterCutWord plans hk × MBQCOriginalRosterCutWord plans hk ≃ (mbqcOriginalRosterReferenceLayout plans S k).Label :=
  let i := mbqcOriginalEdgeCopy plans hk
  let r := clock plans k
  let rows := plans[i].shape.rows
  let cols := plans[i].shape.columns
  let R := MBQCOriginalRosterRest plans S k i
  let L := mbqcOriginalCopyReferenceLayout rows cols R r
  let E := mbqcOriginalRosterEdgeBefore plans S hk
  let F := mbqcOriginalRosterEdgeAfter plans S hk
  let toWord := Equiv.cast (congrArg (fun m => NativeMeasuredWord m × NativeMeasuredWord m)
    ((mbqcOriginalCopyReferenceWidth rows cols R r).symm))
  let toBudget := Equiv.cast (congrArg NativeMBQCReferenceLayout.Label (referenceLayout_at plans S hk).symm)
  ((toWord.trans L.labelWordEquiv.symm).trans (rosterLayoutPullbackLabel E F L)).trans toBudget

/-- The original physical inverse attached to the public angle at one
native graph cut, in the complete joint reference chart. -/
noncomputable def mbqcOriginalRosterBudgetUndo (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    {k : ℕ} (hk : k < mbqcPlanEdgeRounds plans) (a : MBQCOriginalRosterCutAngle plans hk) :
    Matrix (MBQCOriginalRosterBasis plans S k) (MBQCOriginalRosterBasis plans S k) ℂ :=
  let i := mbqcOriginalEdgeCopy plans hk
  let r := clock plans k
  let rows := plans[i].shape.rows
  let cols := plans[i].shape.columns
  let R := MBQCOriginalRosterRest plans S k i
  let _ : Fintype R := Fintype.ofFinite _
  let E := mbqcOriginalRosterEdgeBefore plans S hk
  let A := mbqcOriginalCopyAngles rows cols r 1 (a,())
  let V := mbqcOriginalCopyPlacedUndo rows cols R (mbqcOriginalCopyAngleAt rows cols A) (fun _ => 0) r
  V.submatrix E E

theorem mbqcOriginalRosterBudgetUndo_isometry (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    {k : ℕ} (hk : k < mbqcPlanEdgeRounds plans) (a : MBQCOriginalRosterCutAngle plans hk) :
    let U := mbqcOriginalRosterBudgetUndo plans S hk a
    Uᴴ * U = 1 := by
  intro U
  let i := mbqcOriginalEdgeCopy plans hk
  let r := clock plans k
  let rows := plans[i].shape.rows
  let cols := plans[i].shape.columns
  let R := MBQCOriginalRosterRest plans S k i
  let _ : Fintype R := Fintype.ofFinite _
  let E := mbqcOriginalRosterEdgeBefore plans S hk
  let A := mbqcOriginalCopyAngles rows cols r 1 (a,())
  let V := mbqcOriginalCopyPlacedUndo rows cols R (mbqcOriginalCopyAngleAt rows cols A) (fun _ => 0) r
  have hLocal := mbqcOriginalCopyPlacedUndo_isometry rows cols R (mbqcOriginalCopyAngleAt rows cols A) (fun _ => 0) r
  have hV : Vᴴ * V = 1 := by
    ext p q
    have hEntry := congrArg (fun M : Matrix (MBQCOriginalCopyBasis rows cols R r) (MBQCOriginalCopyBasis rows cols R r) ℂ => M p q) hLocal
    by_cases hEq : p = q
    · simpa only [Matrix.one_apply,if_pos hEq] using hEntry
    · simpa only [Matrix.one_apply,if_neg hEq] using hEntry
  change (V.submatrix E E)ᴴ * (V.submatrix E E) = 1
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,hV,Matrix.submatrix_one_equiv]

private theorem directBranch_layout_transport {n : ℕ} {A B : Type*} [Fintype A]
    {L L' : NativeMBQCReferenceLayout A B} (h : L = L') (s : RoundStep n) (cap : ℕ) (msg : Str)
    (G : Matrix (Qubits n) A ℂ) (U : Matrix A A ℂ) (q : L.Label) (raw : Qubits s.outW.length) :
    L.directBranch s cap msg G U q raw = L'.directBranch s cap msg G U ((Equiv.cast (congrArg NativeMBQCReferenceLayout.Label h)) q) raw := by
  subst L'
  rfl

/-- Each actual original graph density coefficient occurs at its exact
round in the common reference-budget operator. -/
theorem mbqcOriginalRosterCutAt_cipher_budget {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n)
    (a : MBQCOriginalRosterCutAngle plans hk) (raw : Qubits s.outW.length) (G : Matrix (Qubits n) (MBQCOriginalRosterBasis plans S k) ℂ)
    (q : MBQCOriginalRosterCutWord plans hk × MBQCOriginalRosterCutWord plans hk) :
    let D := mbqcOriginalRosterCutAt plans S hk cap mode s
    let U := mbqcOriginalRosterBudgetUndo plans S hk a
    D.cipher raw a G q = (mbqcOriginalRosterReferenceLayout plans S k).directBranch s cap (D.message a) G U
      (mbqcOriginalRosterBudgetLabel plans S hk q) raw := by
  intro D U
  let i := mbqcOriginalEdgeCopy plans hk
  let r := clock plans k
  let rows := plans[i].shape.rows
  let cols := plans[i].shape.columns
  let R := MBQCOriginalRosterRest plans S k i
  let _ : Fintype R := Fintype.ofFinite _
  let L := mbqcOriginalCopyReferenceLayout rows cols R r
  let E := mbqcOriginalRosterEdgeBefore plans S hk
  let F := mbqcOriginalRosterEdgeAfter plans S hk
  let A := mbqcOriginalCopyAngles rows cols r 1 (a,())
  let V := mbqcOriginalCopyPlacedUndo rows cols R (mbqcOriginalCopyAngleAt rows cols A) (fun _ => 0) r
  let Q := Equiv.cast (congrArg (fun m => NativeMeasuredWord m × NativeMeasuredWord m)
    ((mbqcOriginalCopyReferenceWidth rows cols R r).symm))
  let msg := D.message a
  let p := rosterLayoutPullbackLabel E F L (L.labelWordEquiv.symm (Q q))
  let localLayout := rosterLayoutPullback E F L
  let budget := mbqcOriginalRosterReferenceLayout plans S k
  have hLayout : localLayout = budget := (referenceLayout_at plans S hk).symm
  let rBudget : budget.Label := Equiv.cast (congrArg NativeMBQCReferenceLayout.Label hLayout) p
  have hLabel : rBudget = mbqcOriginalRosterBudgetLabel plans S hk q := rfl
  have hLocal : D.cipher raw a G q = localLayout.directBranch s cap msg G (V.submatrix E E) p raw :=
    mbqcOriginalRosterCutAt_cipher_reference plans hk cap mode s a raw G q
  calc
    _ = localLayout.directBranch s cap msg G (V.submatrix E E) p raw := hLocal
    _ = budget.directBranch s cap msg G (V.submatrix E E) rBudget raw :=
      directBranch_layout_transport hLayout s cap msg G (V.submatrix E E) p raw
    _ = _ := congrArg (fun p => budget.directBranch s cap msg G U p raw) hLabel

end QSampVerif
