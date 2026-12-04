import Theorems.Lem_QSampVerif_NativeMBQCOriginalHorizontalPairPads

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Classical

private abbrev W := Fin 1 → ZMod 2
private abbrev Old (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)
private abbrev New (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take (k+1))
private abbrev Rest {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) :=
  {v : New rows cols k // v ≠ mbqcOriginalHorizontalRight h}

private noncomputable def horizontalOldKeySplit {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) :
    (Old rows cols k → Key) ≃ Key × Key × (Rest h → Key) :=
  let left := mbqcOriginalHorizontalLeft h
  let j := mbqcOriginalHorizontalRight h
  let vertices := (mbqcOriginalHorizontalSurvivors h).trans
    (Equiv.subtypeEquivRight fun _ => not_congr Subtype.val_injective.eq_iff)
  let e := (Equiv.arrowCongr vertices.symm (Equiv.refl Key)).trans (Equiv.funSplitAt j Key)
  (Equiv.funSplitAt left Key).trans ((Equiv.refl Key).prodCongr e)

private def openingWithReference (S : Type*) :
    ((Key × Key × S) × Bool × Bool) ≃ MBQCHorizontalOpening × S where
  toFun p := (⟨p.1.1,p.1.2.1,p.2.1,p.2.2⟩,p.1.2.2)
  invFun p := ((p.1.left,p.1.right,p.2),p.1.mask,p.1.raw)
  left_inv := by rintro ⟨⟨l,r,s⟩,m,a⟩; rfl
  right_inv := by rintro ⟨⟨l,r,m,a⟩,s⟩; rfl

private def regroupOpening (S : Type*) :
    ((ZMod 8 × Key × (W × W) × W) × S) ≃ ((Key × S) × ZMod 8 × (W × W) × W) where
  toFun x := ((x.1.2.1,x.2),x.1.1,x.1.2.2)
  invFun x := ((x.2.1,x.1.1,x.2.2),x.1.2)
  left_inv := by rintro ⟨⟨δ,k,p,d⟩,s⟩; rfl
  right_inv := by rintro ⟨⟨k,s⟩,δ,p,d⟩; rfl

/-- Reindex the entire original live MBQC pad table across a horizontal
cut. The surviving pad table, public angle, measured-pad label and
decoded bit are complete independent coordinates of the old keys, mask
and projected raw reply, with all untouched pads carried identically. -/
noncomputable def mbqcOriginalHorizontalKeyCut {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (mode : MBQCHorizontalMode) :
    ((Old rows cols k → Key) × Bool × Bool) ≃
      ((New rows cols k → Key) × ZMod 8 × (W × W) × W) :=
  let S := Rest h → Key
  ((horizontalOldKeySplit h).prodCongr (Equiv.refl _)).trans
    ((openingWithReference S).trans (((mbqcOriginalHorizontalOpeningEquiv mode).symm.prodCongr (Equiv.refl S)).trans
      ((regroupOpening S).trans (((Equiv.funSplitAt (mbqcOriginalHorizontalRight h) Key).symm).prodCongr (Equiv.refl _)))))

/-- The inverse cut exposes exactly the original private opening of its
two physical endpoints, and every untouched pad is the actual same
entry of the surviving live table. -/
theorem mbqcOriginalHorizontalKeyCut_inverse {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (mode : MBQCHorizontalMode)
    (p : New rows cols k → Key) (δ : ZMod 8) (q : W × W) (d : W) :
    let old := (mbqcOriginalHorizontalKeyCut h mode).symm (p,δ,q,d)
    let opening := mbqcOriginalHorizontalOpening mode δ (p (mbqcOriginalHorizontalRight h)) q d
    old.1 (mbqcOriginalHorizontalLeft h) = opening.left ∧
      mbqcOriginalHorizontalRightKey h old.1 = opening.right ∧
      old.2 = (opening.mask,opening.raw) ∧
      ∀ i : Rest h, mbqcOriginalHorizontalSurvivorKeys h old.1 i.val = p i.val := by
  intro old opening
  let A := mbqcOriginalHorizontalSurvivors h
  let l := mbqcOriginalHorizontalLeft h
  let right := mbqcOriginalHorizontalRight h
  let e := horizontalOldKeySplit h
  have hOld : old.1 = e.symm (opening.left,opening.right,fun j => p j.val) := rfl
  have hData : old.2 = (opening.mask,opening.raw) := rfl
  have he : e old.1 = (opening.left,opening.right,fun j => p j.val) := by
    rw [hOld,e.apply_symm_apply]
  change (old.1 l,mbqcOriginalHorizontalRightKey h old.1,(fun j : Rest h => old.1 (A j.val).val)) =
    (opening.left,opening.right,fun j => p j.val) at he
  exact ⟨congrArg Prod.fst he,congrArg (fun t => t.2.1) he,hData,
    fun i => congrFun (congrArg (fun t => t.2.2) he) i⟩

/-- The actual whole original key rearrangement sends the same command
and updates the live key and private check used by the controller. -/
theorem mbqcOriginalHorizontalKeyCut_replay {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (mode : MBQCHorizontalMode)
    (p : New rows cols k → Key) (δ : ZMod 8) (q : W × W) (d : W) :
    let old := (mbqcOriginalHorizontalKeyCut h mode).symm (p,δ,q,d)
    let left := old.1 (mbqcOriginalHorizontalLeft h)
    let right := mbqcOriginalHorizontalRightKey h old.1
    let pass := match mode with | .real _ => true | .trap checked => !checked || decide (d 0 = 0)
    mbqcHorizontalInstruction mode left right old.2.1 = δ ∧
      (old.2.2.toNat : ZMod 2) = (d+q.1) 0 ∧
      mbqcHorizontalResult mode left right old.2.1 old.2.2 = (p (mbqcOriginalHorizontalRight h),pass) := by
  intro old left right pass
  obtain ⟨hL,hR,hRaw,_⟩ := mbqcOriginalHorizontalKeyCut_inverse h mode p δ q d
  change left = _ at hL
  change right = _ at hR
  change old.2 = _ at hRaw
  rw [hL,hR,hRaw]
  have he := mbqcOriginalHorizontalOpening_data mode δ (p (mbqcOriginalHorizontalRight h)) q d
  exact ⟨he.1,he.2.2.1,he.2.2.2⟩

/-- Every live terminal key downgrades by a bijective coordinate change
to the original binary pad and its independent public correction. -/
noncomputable def mbqcOriginalTerminalKeyCut (I : Type*) :
    (I → Key) ≃ (I → ZMod 2 × ZMod 2) × (I → ZMod 4) :=
  (Equiv.piCongrRight (fun _ : I => downgradeKeyEquiv)).trans
    { toFun := fun v => (fun i => ((v i).1,(v i).2.1),fun i => (v i).2.2)
      invFun := fun v i => ((v.1 i).1,(v.1 i).2,v.2 i)
      left_inv := fun v => funext (fun i => Prod.ext rfl (Prod.eta (v i).2))
      right_inv := fun v => Prod.ext (funext (fun i => Prod.eta (v.1 i))) rfl }

end QSampVerif
