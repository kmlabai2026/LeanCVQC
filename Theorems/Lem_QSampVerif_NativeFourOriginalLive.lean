import Theorems.Lem_QSampVerif_NativeFourTreeFrontier

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace QSampVerif.Distillation

open scoped Classical

/-- A live leaf of the original bottom-up order is a selected physical
word not already measured by any completed node. The indices stay in
the original disclosed leaf order. -/
def FourOriginalLiveLeaf {depth : ℕ} (done : List (FourTreeNode depth)) :=
  {l : Fin (4^depth) // ∀ a ∈ done, ∀ j : Fin 3, a.childLeaf j.succ ≠ l}

theorem fourOriginalLiveLeaf_node {depth : ℕ} {before after : List (FourTreeNode depth)}
    {node : FourTreeNode depth} (hOrder : fourTreeNodeOrder depth = before ++ node::after) (i : Fin 4) :
    ∀ a ∈ before, ∀ j : Fin 3, a.childLeaf j.succ ≠ node.childLeaf i := by
  intro a ha j he
  have hPair := List.pairwise_append.mp (hOrder ▸ (fourTreeNodeOrder_pairwise (depth := depth)))
  have hEarlier := hPair.2.2 a ha node List.mem_cons_self
  rcases lt_or_eq_of_le hEarlier.2 with hlt | heq
  · exact Fin.succ_ne_zero j (FourTreeNode.childLeaf_survivor_of_higher hlt j.succ i he)
  · exact Set.disjoint_left.mp (FourTreeNode.childLeaf_disjoint_level heq hEarlier.1) ⟨j.succ,he⟩ ⟨i,rfl⟩

/-- The actual next child words in the original order are still live
at the physical cut. -/
def fourOriginalNodeLiveEmbedding {depth : ℕ} {before after : List (FourTreeNode depth)}
    {node : FourTreeNode depth} (hOrder : fourTreeNodeOrder depth = before ++ node::after) :
    Fin 4 ↪ FourOriginalLiveLeaf before where
  toFun i := ⟨node.childLeaf i,fourOriginalLiveLeaf_node hOrder i⟩
  inj' _a _b h := node.childLeaf.injective (congrArg Subtype.val h)

/-- Remove one original measured packet without renumbering any other
selected leaf. The surviving child and every previously untouched
reference coordinate remain at their original indices. -/
def fourOriginalLiveLeaf_after {depth : ℕ} (before : List (FourTreeNode depth)) (node : FourTreeNode depth) :
    FourOriginalLiveLeaf (before ++ [node]) ≃
      {l : FourOriginalLiveLeaf before // ∀ j : Fin 3, node.childLeaf j.succ ≠ l.val} where
  toFun l := ⟨⟨l.val,fun a ha => l.property a (List.mem_append_left _ ha)⟩,
    l.property node (List.mem_append_right _ List.mem_cons_self)⟩
  invFun l := ⟨l.val.val,fun a ha => by
    rcases List.mem_append.mp ha with h | h
    · exact l.val.property a h
    · rw [List.mem_singleton.mp h]
      exact l.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem fourOriginalLeaf_zero_notMeasured {depth : ℕ} (node : FourTreeNode depth) (j : Fin 3) :
    node.childLeaf j.succ ≠ 0 := by
  intro h
  have h := congrArg Fin.val h
  change node.2.val*4^(node.1.val+1)+(j.val+1)*4^node.1.val = 0 at h
  have hPos : 0 < (j.val+1)*4^node.1.val := Nat.mul_pos (Nat.zero_lt_succ _) (by positivity)
  omega

private theorem fourOriginalLeaf_nonzero_measured {depth : ℕ} (l : Fin (4^depth)) (hl : l ≠ 0) :
    ∃ node : FourTreeNode depth, ∃ j : Fin 3, node.childLeaf j.succ = l := by
  induction depth with
  | zero =>
    have h : l.val < 1 := by simpa only [pow_zero] using l.isLt
    exact (hl (Fin.ext (show l.val = 0 from by omega))).elim
  | succ k ih =>
    have hBound : l.val < 4^k*4 := by simpa only [pow_succ] using l.isLt
    let u : Fin (4^k) := ⟨l.val/4,(Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mpr hBound⟩
    have hSplit := Nat.mod_add_div l.val 4
    by_cases h : l.val%4 = 0
    · have hu : u ≠ 0 := by
        intro hZero
        have hVal := congrArg Fin.val hZero
        change l.val/4 = 0 at hVal
        apply hl
        apply Fin.ext
        change l.val = 0
        omega
      obtain ⟨a,j,hChild⟩ := ih u hu
      let height : Fin (k+1) := a.1.succ
      have hHeight : k+1-(height.val+1) = k-(a.1.val+1) := by
        change k+1-(a.1.val+1+1) = k-(a.1.val+1)
        omega
      let lifted : FourTreeNode (k+1) := ⟨height,Fin.cast (congrArg (4^·) hHeight.symm) a.2⟩
      refine ⟨lifted,j,Fin.ext ?_⟩
      have hU := congrArg Fin.val hChild
      change a.2.val*4^(a.1.val+1)+(j.val+1)*4^a.1.val = l.val/4 at hU
      change a.2.val*4^(a.1.val+1+1)+(j.val+1)*4^(a.1.val+1) = l.val
      calc
        _ = (a.2.val*4^(a.1.val+1)+(j.val+1)*4^a.1.val)*4 := by
          rw [pow_succ (4 : ℕ) (a.1.val+1),pow_succ (4 : ℕ) a.1.val]
          ring
        _ = _ := by rw [hU]; omega
    · let digit : Fin 3 := ⟨l.val%4-1,by have hm := Nat.mod_lt l.val (by decide : 0 < 4); omega⟩
      let first : Fin (k+1) := 0
      let node : FourTreeNode (k+1) := ⟨first,Fin.cast (by simp [first]) u⟩
      refine ⟨node,digit,Fin.ext ?_⟩
      change (l.val/4)*4^(0+1)+(l.val%4-1+1)*4^0 = l.val
      simp only [Nat.zero_add,pow_one,pow_zero,Nat.mul_one]
      omega

/-- The completed original schedule leaves exactly the originally
selected first leaf, including at depth zero. -/
def fourOriginalLiveLeaf_done (depth : ℕ) : FourOriginalLiveLeaf (fourTreeNodeOrder depth) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨0,fun a _ j => fourOriginalLeaf_zero_notMeasured a j⟩
  left_inv l := by
    apply Subtype.ext
    by_contra h
    obtain ⟨a,j,he⟩ := fourOriginalLeaf_nonzero_measured l.val (Ne.symm h)
    exact l.property a (fourTreeNodeOrder_mem a) j he
  right_inv _ := rfl

/-- Other live words are unchanged at the actual original cut. -/
abbrev FourOriginalUntouched {depth : ℕ} (before : List (FourTreeNode depth)) (node : FourTreeNode depth) :=
  {l : FourOriginalLiveLeaf before // l.val ∉ Set.range node.childLeaf}

/-- The live words at the original cut split into the literal four
ordered children and the carried spectator words. -/
noncomputable def fourOriginalBeforeSplit {depth : ℕ} {before after : List (FourTreeNode depth)} {node : FourTreeNode depth}
    (hOrder : fourTreeNodeOrder depth = before ++ node::after) :
    FourOriginalLiveLeaf before ≃ Fin 4 ⊕ FourOriginalUntouched before node :=
  let E := fourOriginalNodeLiveEmbedding hOrder
  let first : Fin 4 ≃ {l : FourOriginalLiveLeaf before // l.val ∈ Set.range node.childLeaf} :=
    { toFun := fun i => ⟨E i,⟨i,rfl⟩⟩
      invFun := fun x => x.property.choose
      left_inv := fun i => node.childLeaf.injective (show node.childLeaf (⟨i,rfl⟩ : (E i).val ∈ Set.range node.childLeaf).choose =
        node.childLeaf i from (⟨i,rfl⟩ : (E i).val ∈ Set.range node.childLeaf).choose_spec)
      right_inv := fun l => Subtype.ext (Subtype.ext l.property.choose_spec) }
  (Equiv.sumCompl (fun l : FourOriginalLiveLeaf before => l.val ∈ Set.range node.childLeaf)).symm.trans
    (first.symm.sumCongr (Equiv.refl _))

/-- The survivor and every uninvolved live word keep their original
addresses through this cut. -/
noncomputable def fourOriginalAfterSplit {depth : ℕ} {before after : List (FourTreeNode depth)} {node : FourTreeNode depth}
    (hOrder : fourTreeNodeOrder depth = before ++ node::after) :
    (Unit ⊕ FourOriginalUntouched before node) ≃ FourOriginalLiveLeaf (before ++ [node]) := by
  let E := fourOriginalNodeLiveEmbedding hOrder
  let enter (l : FourOriginalLiveLeaf before) (h : ∀ j : Fin 3, node.childLeaf j.succ ≠ l.val) :
      FourOriginalLiveLeaf (before ++ [node]) :=
    (fourOriginalLiveLeaf_after before node).symm ⟨l,h⟩
  let f : Unit ⊕ FourOriginalUntouched before node → FourOriginalLiveLeaf (before ++ [node]) :=
    Sum.elim (fun _ => enter (E 0) (fun j h => Fin.succ_ne_zero j (node.childLeaf.injective h)))
      (fun l => enter l.val (fun j h => l.property ⟨j.succ,h⟩))
  apply Equiv.ofBijective f
  constructor
  · intro a b he
    have hv := congrArg Subtype.val he
    cases a with
    | inl a =>
      cases b with
      | inl b => rfl
      | inr b =>
        exact False.elim (b.property ⟨0,hv⟩)
    | inr a =>
      cases b with
      | inl b =>
        exact False.elim (a.property ⟨0,hv.symm⟩)
      | inr b =>
        exact congrArg Sum.inr (Subtype.ext (Subtype.ext hv))
  · intro l
    let beforeLeaf := ((fourOriginalLiveLeaf_after before node) l).val
    by_cases h : l.val ∈ Set.range node.childLeaf
    · obtain ⟨i,hi⟩ := h
      have hZero : i = 0 := by
        refine Fin.cases (motive := fun t => node.childLeaf t = l.val → t = 0)
          (fun _ => rfl) (fun j hj => ?_) i hi
        exact False.elim (l.property node (List.mem_append_right _ List.mem_cons_self) j hj)
      refine ⟨.inl (),Subtype.ext ?_⟩
      exact (congrArg node.childLeaf hZero).symm.trans hi
    · exact ⟨.inr ⟨beforeLeaf,h⟩,rfl⟩

end QSampVerif.Distillation
