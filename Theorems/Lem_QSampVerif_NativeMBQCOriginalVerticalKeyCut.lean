import Theorems.Lem_QSampVerif_NativeMBQCOriginalVerticalTransport

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8400

namespace QSampVerif

open MBQCPadWord
open scoped Classical

private abbrev Live (rows cols : ℕ) (done : List BrickworkEdge) := MBQCOriginalLiveVertex rows cols done
private abbrev At (rows cols k : ℕ) := Live rows cols ((brickworkEdges rows cols).take k)

private def pairedCZEquiv : Key × Key ≃ Key × Key :=
  (Equiv.prodAssoc _ _ _).trans (updateCZEquiv.trans (Equiv.prodAssoc _ _ _).symm)

private theorem pairedCZ_involutive : Function.Involutive (fun p : Key × Key => mbqcCZKeys p.1 p.2) := by
  intro p
  exact pairedCZEquiv.symm_apply_apply p

theorem mbqcOriginalVerticalUpdatedKeys_pair {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (old : At rows cols k → Key) :
    let top := mbqcOriginalVerticalEndpoints h 0
    let bottom := mbqcOriginalVerticalEndpoints h 1
    let update := mbqcOriginalVerticalUpdatedKeys h old
    (update top,update bottom) = mbqcCZKeys (old top) (old bottom) := by
  intro top bottom update
  have hNe : bottom ≠ top := by
    intro eq
    have he := congrArg (fun v : At rows cols k => v.val.1.val) eq
    change r+1 = r+0 at he
    omega
  let p := mbqcCZKeys (old top) (old bottom)
  let q := Function.update (Function.update old top p.1) bottom p.2
  change (q top,q bottom) = p
  rw [show q top = p.1 by simp only [q,Function.update_of_ne hNe.symm,Function.update_self],
    show q bottom = p.2 by simp only [q,Function.update_self]]

private theorem verticalUpdatedKeys_involutive {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    Function.Involutive (mbqcOriginalVerticalUpdatedKeys h) := by
  intro key
  let top := mbqcOriginalVerticalEndpoints h 0
  let bottom := mbqcOriginalVerticalEndpoints h 1
  let next := mbqcOriginalVerticalUpdatedKeys h key
  let done := mbqcOriginalVerticalUpdatedKeys h next
  have hOne : (next top,next bottom) = mbqcCZKeys (key top) (key bottom) := mbqcOriginalVerticalUpdatedKeys_pair h key
  have hTwo : (done top,done bottom) = mbqcCZKeys (next top) (next bottom) := mbqcOriginalVerticalUpdatedKeys_pair h next
  have hP : (done top,done bottom) = (key top,key bottom) :=
    hTwo.trans ((congrArg (fun p : Key × Key => mbqcCZKeys p.1 p.2) hOne).trans
      (pairedCZ_involutive (key top,key bottom)))
  funext v
  by_cases hz : v = top
  · subst v
    exact congrArg Prod.fst hP
  by_cases hm : v = bottom
  · subst v
    exact congrArg Prod.snd hP
  have hAway (old : At rows cols k → Key) : mbqcOriginalVerticalUpdatedKeys h old v = old v := by
    let p := mbqcCZKeys (old top) (old bottom)
    change Function.update (Function.update old top p.1) bottom p.2 v = old v
    rw [Function.update_of_ne hm,Function.update_of_ne hz]
  exact (hAway next).trans (hAway key)

private theorem vertical_prefix {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    (brickworkEdges rows cols).take (k+1) =
      (brickworkEdges rows cols).take k ++ [.vertical r c] := by
  obtain ⟨hk,he⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.take_succ_eq_append_getElem hk,he]

/-- The original vertical CZ sends a bijective update of the complete
live pad table to the very same physical vertices at the next cut. -/
noncomputable def mbqcOriginalVerticalKeyCut {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    (At rows cols k → Key) ≃ (At rows cols (k+1) → Key) :=
  let retain := (Equiv.cast (congrArg (Live rows cols) (vertical_prefix h))).trans
    (mbqcOriginalLive_vertical rows cols ((brickworkEdges rows cols).take k) r c)
  (verticalUpdatedKeys_involutive h).toPerm.trans (Equiv.arrowCongr retain.symm (Equiv.refl Key))

end QSampVerif
