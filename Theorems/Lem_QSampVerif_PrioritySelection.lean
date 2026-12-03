import Theorems.Lem_QSampVerif_PriorityShuffleTape

set_option autoImplicit false

namespace QSampVerif

open scoped BigOperators

variable {n k : ℕ}

private theorem card_initialSegment (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
  have h : Fintype.card {i : Fin n // i.val < k} = Fintype.card (Fin k) := Fintype.card_congr
    { toFun := fun i => ⟨i.val.val,i.property⟩
      invFun := fun i => ⟨Fin.castLE hk i,i.isLt⟩
      left_inv := fun i => Subtype.ext (Fin.ext rfl)
      right_inv := fun i => Fin.ext rfl }
  simpa only [Fintype.card_subtype,Fintype.card_fin] using h

/-- Choose exactly `k` positions by taking the first `k` ranks of the
private permutation. The membership word is in public position order. -/
def permutationSelection (hk : k ≤ n) (π : Equiv.Perm (Fin n)) : FixedSelection n k :=
  ⟨fun i => decide ((π i).val < k),by
    rw [selectionCount_eq_card]
    simp only [decide_eq_true_eq]
    exact (Finset.card_bijective π π.bijective (fun i => by simp :
      ∀ i, i ∈ Finset.univ.filter (fun j => (π j).val < k) ↔ π i ∈ Finset.univ.filter (fun j => j.val < k))).trans
      (card_initialSegment hk)⟩

private theorem card_selected (w : FixedSelection n k) :
    Fintype.card {i : Fin n // w.val i = true} = k := by
  rw [Fintype.card_subtype,← selectionCount_eq_card]
  exact w.property

private theorem card_unselected (w : FixedSelection n k) :
    Fintype.card {i : Fin n // ¬ w.val i = true} = n-k := by
  have h := Fintype.card_congr (Equiv.sumCompl (fun i : Fin n => w.val i = true))
  rw [Fintype.card_sum,Fintype.card_fin,card_selected w] at h
  omega

private noncomputable def selectionRelabel (w z : FixedSelection n k) : Equiv.Perm (Fin n) :=
  (Equiv.sumCompl (fun i : Fin n => w.val i = true)).symm.trans
    ((Equiv.sumCongr
      (Fintype.equivOfCardEq ((card_selected w).trans (card_selected z).symm))
      (Fintype.equivOfCardEq ((card_unselected w).trans (card_unselected z).symm))).trans
      (Equiv.sumCompl (fun i : Fin n => z.val i = true)))

private theorem selectionRelabel_membership (w z : FixedSelection n k) (i : Fin n) :
    z.val (selectionRelabel w z i) = w.val i := by
  by_cases h : w.val i = true
  · rw [h]
    unfold selectionRelabel
    simp only [Equiv.trans_apply]
    rw [Equiv.sumCompl_symm_apply_of_pos (p := fun i => w.val i = true) h]
    exact ((Fintype.equivOfCardEq ((card_selected w).trans (card_selected z).symm)) ⟨i,h⟩).property
  · rw [Bool.eq_false_of_not_eq_true h]
    apply Bool.eq_false_of_not_eq_true
    unfold selectionRelabel
    simp only [Equiv.trans_apply]
    rw [Equiv.sumCompl_symm_apply_of_neg (p := fun i => w.val i = true) h]
    exact ((Fintype.equivOfCardEq ((card_unselected w).trans (card_unselected z).symm)) ⟨i,h⟩).property

private theorem selectionFiber_count_eq (hk : k ≤ n) (w z : FixedSelection n k) :
    Fintype.card {π : Equiv.Perm (Fin n) // permutationSelection hk π = w} =
      Fintype.card {π : Equiv.Perm (Fin n) // permutationSelection hk π = z} := by
  let σ := selectionRelabel z w
  have hMap (π : Equiv.Perm (Fin n)) (h : permutationSelection hk π = w) :
      permutationSelection hk (σ.trans π) = z := by
    apply Subtype.ext
    funext i
    change (permutationSelection hk π).val (σ i) = z.val i
    rw [h]
    exact selectionRelabel_membership z w i
  have hInv (π : Equiv.Perm (Fin n)) (h : permutationSelection hk π = z) :
      permutationSelection hk (σ.symm.trans π) = w := by
    apply Subtype.ext
    funext i
    change (permutationSelection hk π).val (σ.symm i) = w.val i
    rw [h]
    have h' := selectionRelabel_membership z w (σ.symm i)
    change w.val (σ (σ.symm i)) = _ at h'
    rw [σ.apply_symm_apply] at h'
    exact h'.symm
  exact Fintype.card_congr
    { toFun := fun π => ⟨σ.trans π.val,hMap π.val π.property⟩
      invFun := fun π => ⟨σ.symm.trans π.val,hInv π.val π.property⟩
      left_inv := fun π => Subtype.ext (by ext i; simp)
      right_inv := fun π => Subtype.ext (by ext i; simp) }

noncomputable def permutationSelectionKernel (hk : k ≤ n) (π : Equiv.Perm (Fin n)) (w : FixedSelection n k) : ℝ := by
  classical
  exact if permutationSelection hk π = w then 1 else 0

theorem permutationSelectionKernel_nonneg (hk : k ≤ n) (π : Equiv.Perm (Fin n)) (w : FixedSelection n k) :
    0 ≤ permutationSelectionKernel hk π w := by
  unfold permutationSelectionKernel
  split <;> norm_num

theorem permutationSelectionKernel_sum (hk : k ≤ n) (π : Equiv.Perm (Fin n)) :
    ∑ w, permutationSelectionKernel hk π w = 1 := by
  classical
  simp [permutationSelectionKernel]

/-- Uniform permutations give the exact uniform fixed-size trap set. -/
theorem permutationSelection_uniform (hk : k ≤ n) :
    applyFiniteKernel (fun _ => 1/(n.factorial : ℝ)) (permutationSelectionKernel hk) =
      fun _ => 1/(n.choose k : ℝ) := by
  classical
  let f := permutationSelection hk
  let count (w : FixedSelection n k) := (Finset.univ.filter fun π => f π = w).card
  have hEq (w z : FixedSelection n k) : count w = count z := by
    simpa only [Fintype.card_subtype] using selectionFiber_count_eq hk w z
  have hCard : Fintype.card (FixedSelection n k) = n.choose k :=
    (Fintype.card_congr (selectionRank n k)).trans (Fintype.card_fin _)
  have hTotal : (∑ w : FixedSelection n k, count w) = n.factorial := by
    rw [← Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (f := f) (fun w _ => Finset.mem_univ (f w)),
      Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  funext w
  have hw : (n.choose k : ℝ) * (count w : ℝ) = (n.factorial : ℝ) := by
    have h : n.choose k * count w = n.factorial := by
      rw [← hTotal]
      simp only [hEq _ w,Finset.sum_const,Finset.card_univ,hCard,nsmul_eq_mul]
      rfl
    exact_mod_cast h
  simp only [applyFiniteKernel,permutationSelectionKernel,mul_ite,mul_one,mul_zero,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul]
  change (count w : ℝ) * (1/(n.factorial : ℝ)) = 1/(n.choose k : ℝ)
  have hN : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hK : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  field_simp
  linarith

/-- The same fixed-tape construction samples the trap set with the
permutation's error bound, including the paper's half-size case. -/
theorem prioritySelection_tv_le {α : Type*} [LinearOrder α] [Fintype α] [Nonempty α] (hk : k ≤ n) :
    finiteTvDist (applyFiniteKernel (priorityLaw α n) (permutationSelectionKernel hk))
      (fun _ => 1/(n.choose k : ℝ)) ≤ (n : ℝ)^2 / Fintype.card α := by
  rw [← permutationSelection_uniform hk]
  apply (finiteTvDist_applyFiniteKernel_le _ _ _ (permutationSelectionKernel_nonneg hk)
    (permutationSelectionKernel_sum hk)).trans
  simpa only [Fintype.card_perm,Fintype.card_fin] using (priorityLaw_tv_le (α := α) (n := n)).trans
    (priorityCollision_le (α := α) (n := n))

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Translate the shuffle's unary rank table into the fixed-size trap mask. -/
theorem permutationSelectionWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n k : ℕ) (hk : k ≤ n) (π : Equiv.Perm (Fin n)),
      f (tup [unary k,tup (List.ofFn fun i => unary (π i).val)]) = List.ofFn (permutationSelection hk π).val := by
  obtain ⟨less,hLess,hl⟩ := ifLt (argument (1 : Fin 2)) (argument 0) (constant 1) (constant 0)
  obtain ⟨bit,hBit,hb⟩ := FiniteStateReadout.bounded_polytime 1 (fun w => [w.getD 0 false])
  obtain ⟨share,hShare,hs⟩ := TupleSharedHeader.prependHeader_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let splice (w : Str) := selfDelim (field 0 w) ++ field 1 w
  have hSplice : PolyTimeComputable splice := (StringTransducers.selfDelim_polytime.comp (hField 0)).append (hField 1)
  obtain ⟨rows,hRows,hr⟩ := StackMachineComposition.TupleMap.map_polytime (hBit.comp hLess)
  refine ⟨rows ∘ share ∘ splice,hRows.comp (hShare.comp hSplice),?_⟩
  intro n k hk π
  let fields := List.ofFn fun i => unary (π i).val
  let w := tup [unary k,tup fields]
  have hPacket : splice w = selfDelim (unary k) ++ tup fields := by
    change selfDelim (field 0 w) ++ field 1 w = _
    rw [show field 0 w = unary k from hF 0 ![unary k,tup fields],
      show field 1 w = tup fields from hF 1 ![unary k,tup fields]]
  have hCell (i : Fin n) : bit (less (tup [unary k,unary (π i).val])) = [(permutationSelection hk π).val i] := by
    rw [show less (tup [unary k,unary (π i).val]) = _ from hl ![k,(π i).val]]
    change bit (unary (if (π i).val < k then 1 else 0)) = _
    by_cases h : (π i).val < k
    · rw [if_pos h,hb _ (by decide)]
      simp [permutationSelection,h,unary]
    · rw [if_neg h,hb _ (by decide)]
      simp [permutationSelection,h,unary]
  change rows (share (splice w)) = _
  rw [hPacket,hs,hr]
  simp only [fields,List.ofFn_eq_map,List.flatMap_map,Function.comp_apply,hCell]
  induction List.finRange n with
  | nil => rfl
  | cons i is ih => simp only [List.flatMap_cons,List.singleton_append,List.map_cons,ih]

end QSampVerif
