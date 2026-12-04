import Theorems.Lem_QSampVerif_RSPCheckedTagLog
import Theorems.Lem_QSampVerif_NativeSourceTagHistoryRecords

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical

/-- A complete source log is determined by its tests, chronological
retained attempt indices, computation labels, and graph tag table. -/
theorem RSPAttemptLog.ext_complete {r : ℕ} [NeZero r] (x y : RSPAttemptLog)
    (hx : x.retained.length = r*r) (hy : y.retained.length = r*r)
    (hAttempts : x.attempts = y.attempts) (hTests : x.tests = y.tests) (hWins : x.wins = y.wins)
    (hRetained : ∀ v : RSPTagVertex r,
      let a := keptAtTagVertex r x hx.ge v
      let b := keptAtTagVertex r y hy.ge v
      a.attempt = b.attempt ∧ a.axes 0 = b.axes 0 ∧ a.label 0 = b.label 0)
    (hTags : ∀ p, rspTagPrivateLabel r x p = rspTagPrivateLabel r y p) : x = y := by
  have hKept (v : RSPTagVertex r) : keptAtTagVertex r x hx.ge v = keptAtTagVertex r y hy.ge v := by
    let a := keptAtTagVertex r x hx.ge v
    let b := keptAtTagVertex r y hy.ge v
    have hBase : a.attempt = b.attempt ∧ a.axes 0 = b.axes 0 ∧ a.label 0 = b.label 0 := hRetained v
    have hPort (i : Fin 8) : (a.axes i.succ,a.label i.succ) = (b.axes i.succ,b.label i.succ) :=
      (rspTagPrivateLabel_kept r x hx.ge (v,i)).symm.trans ((hTags (v,i)).trans (rspTagPrivateLabel_kept r y hy.ge (v,i)))
    have hAxis : a.axes = b.axes := funext fun i =>
      Fin.cases hBase.2.1 (fun j => congrArg Prod.fst (hPort j)) i
    have hLabel : a.label = b.label := funext fun i =>
      Fin.cases hBase.2.2 (fun j => congrArg Prod.snd (hPort j)) i
    change a = b
    rcases a with ⟨i,a,u⟩
    rcases b with ⟨j,b,w⟩
    simp only at hBase hAxis hLabel
    rw [hBase.1,hAxis,hLabel]
  have hRows : x.retained.reverse = y.retained.reverse := by
    apply List.ext_getElem
    · simp only [List.length_reverse,hx,hy]
    · intro i hi hj
      let rank : Fin (r*r) := ⟨i,by simpa only [List.length_reverse,hx] using hi⟩
      let v := (rspTagVertexOrder r).symm rank
      have hRank : (rspTagVertexOrder r v).val = i := congrArg Fin.val ((rspTagVertexOrder r).apply_symm_apply rank)
      have hX : keptAtTagVertex r x hx.ge v = x.retained.reverse[i] := by
        apply congrArg x.retained.reverse.get
        exact Fin.ext hRank
      have hY : keptAtTagVertex r y hy.ge v = y.retained.reverse[i] := by
        apply congrArg y.retained.reverse.get
        exact Fin.ext hRank
      exact hX.symm.trans ((hKept v).trans hY)
  have hRows' : x.retained = y.retained := List.reverse_injective hRows
  cases x
  cases y
  simp only at hAttempts hTests hWins hRows'
  subst_vars
  rfl

end QSampVerif.HNTest
