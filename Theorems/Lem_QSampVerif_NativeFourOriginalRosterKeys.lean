import Theorems.Lem_QSampVerif_NativeFourOriginalRosterClear

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9800

namespace QSampVerif.Distillation

open scoped Classical

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Order (d : ℕ) := fourTreeNodeOrder d

/-- The private keys on the retained words of the original roster. -/
abbrev FourOriginalRosterKeys {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) :=
  ∀ j, FourOriginalTreeKeys d (width j) (fourOriginalRosterProgress d k j)

/-- Peel the measured pad at the addressed physical Four node while
leaving all other jobs' key coordinates exactly in place. -/
noncomputable def fourOriginalRosterKeyAtCut {jobs d k : ℕ} (width : Fin jobs → ℕ)
    (pattern : ∀ j, Fin (width j) → Bool) (h : k < jobs*(Order d).length) :
    FourOriginalRosterKeys d width k ≃ FourOriginalRosterKeys d width (k+1) × Key (3*width (fourOriginalRosterJob h)) :=
  let j := fourOriginalRosterJob h
  let r := k%(Order d).length
  let book := FourOriginalTreeKeys d (width j)
  let result := (Equiv.cast (congrArg book (fourOriginalRosterProgress_current h))).trans
    ((fourOriginalKeyAtCut (pattern j) r (fourOriginalRosterNodeRange h)).trans
      ((Equiv.cast (congrArg book (fourOriginalRosterProgress_next h).symm)).prodCongr (Equiv.refl _)))
  let other := Equiv.piCongrRight (fun i : {i : Fin jobs // i ≠ j} =>
    Equiv.cast (congrArg (FourOriginalTreeKeys d (width i.val)) (fourOriginalRosterProgress_away h i.val i.property).symm))
  let swap : ((book (fourOriginalRosterProgress d (k+1) j) × Key (3*width j)) ×
      (∀ i : {i : Fin jobs // i ≠ j}, FourOriginalTreeKeys d (width i.val) (fourOriginalRosterProgress d (k+1) i.val))) ≃
      (book (fourOriginalRosterProgress d (k+1) j) ×
        (∀ i : {i : Fin jobs // i ≠ j}, FourOriginalTreeKeys d (width i.val) (fourOriginalRosterProgress d (k+1) i.val))) ×
        Key (3*width j) :=
    { toFun := fun row => ((row.1.1,row.2),row.1.2)
      invFun := fun row => ((row.1.1,row.2),row.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let before := Equiv.piSplitAt j (fun i => FourOriginalTreeKeys d (width i) (fourOriginalRosterProgress d k i))
  let after := Equiv.piSplitAt j (fun i => FourOriginalTreeKeys d (width i) (fourOriginalRosterProgress d (k+1) i))
  (before.trans (result.prodCongr other)).trans (swap.trans (after.symm.prodCongr (Equiv.refl _)))

theorem fourOriginalRosterKeyAtCut_active {jobs d k : ℕ} (width : Fin jobs → ℕ)
    (pattern : ∀ j, Fin (width j) → Bool) (h : k < jobs*(Order d).length) (key : FourOriginalRosterKeys d width k) :
    let j := fourOriginalRosterJob h
    let book := FourOriginalTreeKeys d (width j)
    let input := cast (congrArg book (fourOriginalRosterProgress_current h)) (key j)
    let pair := fourOriginalKeyAtCut (pattern j) (k%(Order d).length) (fourOriginalRosterNodeRange h) input
    let cut := fourOriginalRosterKeyAtCut width pattern h key
    cast (congrArg book (fourOriginalRosterProgress_next h)) (cut.1 j) = pair.1 ∧ cut.2 = pair.2 := by
  intro j book input pair cut
  constructor
  · simp only [j, cut, fourOriginalRosterKeyAtCut, Equiv.trans_apply, Equiv.prodCongr_apply,
      Prod.map_fst, Prod.map_snd, Equiv.coe_fn_mk, Equiv.piSplitAt_symm_apply,
      dite_true, Equiv.cast_apply, cast_cast, cast_eq]
    rfl
  · rfl

theorem fourOriginalRosterKeyAtCut_away {jobs d k : ℕ} (width : Fin jobs → ℕ)
    (pattern : ∀ j, Fin (width j) → Bool) (h : k < jobs*(Order d).length) (key : FourOriginalRosterKeys d width k)
    (i : Fin jobs) (hi : i ≠ fourOriginalRosterJob h) :
    (fourOriginalRosterKeyAtCut width pattern h key).1 i =
      cast (congrArg (FourOriginalTreeKeys d (width i)) (fourOriginalRosterProgress_away h i hi).symm) (key i) := by
  simp only [fourOriginalRosterKeyAtCut, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map_fst, Equiv.coe_fn_mk, Equiv.piSplitAt_symm_apply, dif_neg hi,
    Prod.map_snd, Equiv.piCongrRight_apply]
  rfl

end QSampVerif.Distillation
