import Theorems.Lem_QSampVerif_NativeFourOriginalClearFrontier

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 9500

namespace QSampVerif.Distillation

open FourOriginalClearFrontier
open scoped Classical

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m
private abbrev Reports (n : ℕ) := Fin 3 → Word n

/-- The original defective leaves of the aligned subtree stored at its
first physical address. -/
def originalFourIntervalFaults {d : ℕ} (bad : Fin (4^d) → Bool) (first height : ℕ) : Finset (Fin (4^d)) :=
  Finset.univ.filter (fun i => bad i = true ∧ first ≤ i.val ∧ i.val < first+4^height)

/-- Every marked live word has enough original defective leaves to
support a bad subtree at its current chronological height. -/
def FourOriginalClearFrontier.SupportBound {d n : ℕ} {pattern : Fin n → Bool} {V : AddSubgroup (Word n)} {s : ℂ}
    {before : List (FourTreeNode d)} (F : FourOriginalClearFrontier pattern V s before)
    (fault : Fin (4^d) → Bool) : Prop :=
  ∀ l, F.bad l = true → 2^fourOriginalLeafHeight before l.val ≤
    (originalFourIntervalFaults fault l.val.val (fourOriginalLeafHeight before l.val)).card

private theorem originalFourChildFaults_mem {d : ℕ} (bad : Fin (4^d) → Bool) (node : FourTreeNode d) (j : Fin 4) :
    originalFourIntervalFaults bad (node.childLeaf j).val node.1.val ⊆
      originalFourIntervalFaults bad (node.childLeaf 0).val (node.1.val+1) := by
  intro l hl
  have ⟨hBad,hLow,hHigh⟩ := (Finset.mem_filter.mp hl).2
  have hBase : (node.childLeaf 0).val = node.2.val*4^(node.1.val+1) := by
    change node.2.val*4^(node.1.val+1)+0*4^node.1.val = _
    simp
  have hChild : (node.childLeaf j).val = node.2.val*4^(node.1.val+1)+j.val*4^node.1.val := rfl
  have hTop : j.val*4^node.1.val+4^node.1.val ≤ 4^(node.1.val+1) := by
    rw [← Nat.succ_mul,pow_succ']
    exact Nat.mul_le_mul_right _ j.isLt
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,hBad,by omega,by omega⟩

private theorem originalFourChildFaults_disjoint {d : ℕ} (bad : Fin (4^d) → Bool) (node : FourTreeNode d)
    {i j : Fin 4} (h : i ≠ j) :
    Disjoint (originalFourIntervalFaults bad (node.childLeaf i).val node.1.val)
      (originalFourIntervalFaults bad (node.childLeaf j).val node.1.val) := by
  have lower {a b : Fin 4} (hab : a < b) :
      Disjoint (originalFourIntervalFaults bad (node.childLeaf a).val node.1.val)
        (originalFourIntervalFaults bad (node.childLeaf b).val node.1.val) := by
    apply Finset.disjoint_left.mpr
    intro l ha hb
    have hua := (Finset.mem_filter.mp ha).2.2.2
    have hlb := (Finset.mem_filter.mp hb).2.2.1
    have hStep : a.val*4^node.1.val+4^node.1.val ≤ b.val*4^node.1.val := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hab
    change l.val < node.2.val*4^(node.1.val+1)+a.val*4^node.1.val+4^node.1.val at hua
    change node.2.val*4^(node.1.val+1)+b.val*4^node.1.val ≤ l.val at hlb
    omega
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact lower hlt
  · exact (lower hgt).symm

/-- The two marked children of any bad parent charge disjoint original
intervals. Untouched physical words keep their earlier charge. -/
theorem FourOriginalClearFrontier.supportBound_advance {d n : ℕ} {pattern : Fin n → Bool}
    {V : AddSubgroup (Word n)} {s : ℂ} {before after : List (FourTreeNode d)} {node : FourTreeNode d}
    (F : FourOriginalClearFrontier pattern V s before) (hOrder : fourTreeNodeOrder d = before ++ node::after)
    (q : Key (3*n)) (r : Reports n) (fault : Fin (4^d) → Bool) (h : F.SupportBound fault) :
    (F.advance hOrder q r).SupportBound fault := by
  let E := fourOriginalNodeLiveEmbedding hOrder
  let A := fourOriginalAfterSplit hOrder
  intro l hl
  change (Sum.elim (fun _ : Unit => parentBad (fun j => F.bad (E j)))
    (fun u : FourOriginalUntouched before node => F.bad u.val) (A.symm l)) = true at hl
  have hAddr := A.apply_symm_apply l
  cases hc : A.symm l with
  | inl u =>
    rw [hc] at hl hAddr
    have hP : parentBad (fun j => F.bad (E j)) = true := hl
    have hZero : l.val = node.childLeaf 0 := (congrArg Subtype.val hAddr).symm
    have ht : fourOriginalLeafHeight (before ++ [node]) l.val = node.1.val+1 := by
      simp only [fourOriginalLeafHeight,List.foldl_append,List.foldl_cons,List.foldl_nil,hZero,if_true]
    rw [ht,hZero]
    let badChildren := Finset.univ.filter (fun j : Fin 4 => F.bad (E j) = true)
    have hcard : 2 ≤ badChildren.card := of_decide_eq_true hP
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hcard
    have hChild (u : Fin 4) (hu : u ∈ badChildren) :
        2^node.1.val ≤ (originalFourIntervalFaults fault (node.childLeaf u).val node.1.val).card := by
      have hn := h (E u) (Finset.mem_filter.mp hu).2
      change 2^fourOriginalLeafHeight before (node.childLeaf u) ≤
        (originalFourIntervalFaults fault (node.childLeaf u).val (fourOriginalLeafHeight before (node.childLeaf u))).card at hn
      rwa [fourOriginalLeafHeight_child hOrder u] at hn
    have hI := hChild i hi
    have hJ := hChild j hj
    have hUnion := Finset.card_le_card (Finset.union_subset (originalFourChildFaults_mem fault node i)
      (originalFourChildFaults_mem fault node j))
    rw [Finset.card_union_of_disjoint (originalFourChildFaults_disjoint fault node hij)] at hUnion
    rw [pow_succ]
    omega
  | inr u =>
    rw [hc] at hl hAddr
    have hBad : F.bad u.val = true := hl
    have hLeaf : l.val = u.val.val := (congrArg Subtype.val hAddr).symm
    have hAway : node.childLeaf 0 ≠ l.val := fun e => u.property ⟨0,e.trans hLeaf⟩
    have ht : fourOriginalLeafHeight (before ++ [node]) l.val = fourOriginalLeafHeight before l.val := by
      simp only [fourOriginalLeafHeight,List.foldl_append,List.foldl_cons,List.foldl_nil,if_neg hAway]
    rw [ht,hLeaf]
    exact h u.val hBad

/-- A first-level mark requires its own originally selected leaf fault. -/
theorem FourOriginalClearFrontier.supportBound_initial {d n : ℕ} {pattern : Fin n → Bool}
    {V : AddSubgroup (Word n)} {s : ℂ} (F : FourOriginalClearFrontier (depth := d) pattern V s [])
    (fault : Fin (4^d) → Bool) (h : ∀ l, F.bad l = true → fault l.val = true) : F.SupportBound fault := by
  intro l hl
  change 1 ≤ (originalFourIntervalFaults fault l.val.val 0).card
  exact Finset.card_pos.mpr ⟨l.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h l hl,le_rfl,by simp⟩⟩

/-- The completed first physical output is clean under the paper's
exact lower threshold of original defective leaves. -/
theorem FourOriginalClearFrontier.supportBound_terminal {d n : ℕ} {pattern : Fin n → Bool}
    {V : AddSubgroup (Word n)} {s : ℂ} (F : FourOriginalClearFrontier pattern V s (fourTreeNodeOrder d))
    (fault : Fin (4^d) → Bool) (h : F.SupportBound fault)
    (hLow : (Finset.univ.filter (fun j => fault j = true)).card < 2^d)
    (l : FourOriginalLiveLeaf (fourTreeNodeOrder d)) : F.bad l = false := by
  cases hb : F.bad l
  · rfl
  exfalso
  have hLeaf : l.val = 0 := congrArg Subtype.val ((fourOriginalLiveLeaf_done d).symm_apply_apply l).symm
  have hBound := h l hb
  rw [hLeaf,fourOriginalLeafHeight_root] at hBound
  have hSubset : originalFourIntervalFaults fault 0 d ⊆ Finset.univ.filter (fun j => fault j = true) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2.1⟩
  exact (Nat.not_le_of_lt hLow) (hBound.trans (Finset.card_le_card hSubset))

end QSampVerif.Distillation
