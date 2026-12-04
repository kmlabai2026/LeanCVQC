import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCutData
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCoefficient

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

private abbrev clock (plans : List MBQCCopyPlan) (k : ℕ) := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
private noncomputable abbrev active {k : ℕ} (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) :=
  plans[mbqcOriginalEdgeCopy plans hk]
abbrev MBQCOriginalRosterCutAngle {k : ℕ} (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) :=
  mbqcOriginalCopyPublicAngle (active plans hk).shape.rows (active plans hk).shape.columns (clock plans k)
abbrev MBQCOriginalRosterCutWord {k : ℕ} (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) :=
  NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth (active plans hk).shape.rows (active plans hk).shape.columns (clock plans k))

/-- Every original ciphertext cut uses its public angle and the full
native prover reply independently of its private clear-copy choices. -/
theorem mbqcOriginalRosterCutAt_cipher_common {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (left right : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n)
    (a : MBQCOriginalRosterCutAngle plans hk) (raw : Qubits s.outW.length) (G : Matrix (Qubits n) (MBQCOriginalRosterBasis plans S k) ℂ)
    (q : MBQCOriginalRosterCutWord plans hk × MBQCOriginalRosterCutWord plans hk) :
    let L := mbqcOriginalRosterCutAt plans S hk cap left s
    let R := mbqcOriginalRosterCutAt plans S hk cap right s
    L.message a = R.message a ∧ L.cipher raw a G q = R.cipher raw a G q := ⟨rfl,rfl⟩

/-- The ciphertext row of a graph term is exactly the original direct
native response on the joint reference layout and its public inverse. -/
theorem mbqcOriginalRosterCutAt_cipher_reference {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n)
    (a : MBQCOriginalRosterCutAngle plans hk) (raw : Qubits s.outW.length) (G : Matrix (Qubits n) (MBQCOriginalRosterBasis plans S k) ℂ)
    (q : MBQCOriginalRosterCutWord plans hk × MBQCOriginalRosterCutWord plans hk) :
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
    let reindex := Equiv.cast (congrArg (fun m => NativeMeasuredWord m × NativeMeasuredWord m)
      ((mbqcOriginalCopyReferenceWidth rows cols R r).symm))
    let msg := mbqcOriginalCopyPublicMessage rows cols A r
    let U := mbqcOriginalCopyPlacedUndo rows cols R (mbqcOriginalCopyAngleAt rows cols A) (fun _ => 0) r
    let q' := L.labelWordEquiv.symm (reindex q)
    (mbqcOriginalRosterCutAt plans S hk cap mode s).cipher raw a G q =
      (rosterLayoutPullback E F L).directBranch s cap msg G (U.submatrix E E) (rosterLayoutPullbackLabel E F L q') raw := by
  intro i r rows cols R _ L E F A reindex msg U q'
  change (L.directBranch s cap msg (G.submatrix id E.symm) U q' raw).submatrix id F = _
  exact (rosterLayoutPullback_directBranch E F L s cap msg G U q' raw).symm

end QSampVerif
