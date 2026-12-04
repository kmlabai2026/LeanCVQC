import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalPads
import Theorems.Lem_QSampVerif_NativeMBQCOriginalKeyCut
import Theorems.Lem_QSampVerif_NativeMBQCOriginalKeyCut

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Classical

private abbrev Rows (plans : List MBQCCopyPlan) := Σ j : Fin plans.length, Fin plans[j].shape.rows

/-- The original complete last-column register in the public copy and
row coordinates, with all native spectators kept in place. -/
noncomputable def mbqcOriginalRosterTerminalFlatEquiv (plans : List MBQCCopyPlan) (S : Type*) {k : ℕ}
    (hk : mbqcPlanEdgeRounds plans ≤ k) (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns) :
    MBQCOriginalRosterBasis plans S k ≃ (Rows plans → Bool) × S :=
  ((Equiv.piCongrRight (fun j : Fin plans.length =>
    Equiv.arrowCongr (mbqcOriginalRosterTerminalVertex plans hk j (hCols j)) (Equiv.refl Bool))).trans
    (Equiv.piCurry (fun (j : Fin plans.length) (_ : Fin plans[j].shape.rows) => Bool)).symm).prodCongr (Equiv.refl S)

/-- The original retired graph pad table uses exactly the same single
row indices as the public terminal conversion schedule. -/
noncomputable def mbqcOriginalRosterTerminalFlatKeys (plans : List MBQCCopyPlan) {k : ℕ}
    (hk : mbqcPlanEdgeRounds plans ≤ k) (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns) :
    MBQCOriginalRosterKeys plans k ≃ (Rows plans → Key) :=
  (Equiv.piCongrRight (fun j : Fin plans.length =>
    Equiv.arrowCongr (mbqcOriginalRosterTerminalVertex plans hk j (hCols j)) (Equiv.refl Key))).trans
      (Equiv.piCurry (fun (j : Fin plans.length) (_ : Fin plans[j].shape.rows) => Key)).symm

/-- The exact original pad matrix before terminal conversion is the
complete row bank in physical copy order with its original keys. -/
theorem mbqcOriginalRosterTerminalFlat_pad {plans : List MBQCCopyPlan} {S : Type*} {k : ℕ}
    (hk : mbqcPlanEdgeRounds plans ≤ k) (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (key : MBQCOriginalRosterKeys plans k) (aux : Matrix S S ℂ) :
    let E := mbqcOriginalRosterTerminalFlatEquiv plans S hk hCols
    let p := mbqcOriginalRosterTerminalFlatKeys plans hk hCols key
    mbqcOriginalRosterPadBank key aux = (mbqcOriginalPadBank p aux).submatrix E E := by
  exact mbqcOriginalRosterPadBank_reindex (plans := plans) (k := k) (S := S) (fun j => Fin plans[j].shape.rows)
    (fun j => mbqcOriginalRosterTerminalVertex plans hk j (hCols j)) key aux

/-- Each terminal key is a binary pad and one independent public
correction on exactly its original ordered last-column row. -/
noncomputable def mbqcOriginalRosterTerminalPauliKeyCut (plans : List MBQCCopyPlan) {k : ℕ}
    (hk : mbqcPlanEdgeRounds plans ≤ k) (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns) :
    MBQCOriginalRosterKeys plans k ≃ (Rows plans → ZMod 2 × ZMod 2) × (Rows plans → ZMod 4) :=
  (mbqcOriginalRosterTerminalFlatKeys plans hk hCols).trans (mbqcOriginalTerminalKeyCut (Rows plans))

end QSampVerif
