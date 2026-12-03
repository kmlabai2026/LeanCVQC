import Theorems.Lem_QSampVerif_ShuffleSampling

set_option autoImplicit false

namespace QSampVerif

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- Break priority collisions by the original position, so every tape
defines a permutation. -/
def priorityBefore (a : Fin n → α) (i j : Fin n) : Prop :=
  a i < a j ∨ a i = a j ∧ i < j

instance (a : Fin n → α) (i j : Fin n) : Decidable (priorityBefore a i j) :=
  inferInstanceAs (Decidable (_ ∨ _ ∧ _))

theorem priorityBefore_irrefl (a : Fin n → α) (i : Fin n) : ¬ priorityBefore a i i := by
  simp [priorityBefore]

theorem priorityBefore_trans (a : Fin n → α) {i j k : Fin n} (h : priorityBefore a i j)
    (h' : priorityBefore a j k) : priorityBefore a i k := by
  rcases h with h | ⟨h,e⟩
  · rcases h' with h' | ⟨h',_⟩
    · exact Or.inl (h.trans h')
    · exact Or.inl (h.trans_le h'.le)
  · rcases h' with h' | ⟨h',e'⟩
    · exact Or.inl (h.le.trans_lt h')
    · exact Or.inr ⟨h.trans h',e.trans e'⟩

theorem priorityBefore_total (a : Fin n → α) {i j : Fin n} (h : i ≠ j) :
    priorityBefore a i j ∨ priorityBefore a j i := by
  rcases lt_trichotomy (a i) (a j) with hA | hA | hA
  · exact Or.inl (Or.inl hA)
  · exact (lt_or_gt_of_ne h).imp (fun h => Or.inr ⟨hA,h⟩) (fun h => Or.inr ⟨hA.symm,h⟩)
  · exact Or.inr (Or.inl hA)

def priorityRank (a : Fin n → α) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j => priorityBefore a j i)).card

theorem priorityRank_lt_of_before (a : Fin n → α) {i j : Fin n} (h : priorityBefore a i j) :
    priorityRank a i < priorityRank a j := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro k hk
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
    exact priorityBefore_trans a hk h
  · intro heq
    have hj : i ∈ Finset.univ.filter (fun k => priorityBefore a k j) := by simpa using h
    rw [← heq] at hj
    exact priorityBefore_irrefl a i (by simpa using hj)

theorem priorityRank_lt (a : Fin n → α) (i : Fin n) : priorityRank a i < n := by
  have h := Finset.card_lt_card (s := Finset.univ.filter (fun j => priorityBefore a j i))
    (t := Finset.univ) (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun he =>
      priorityBefore_irrefl a i (by have h := Finset.mem_univ i; rw [← he] at h; simpa using h)⟩)
  simpa [priorityRank] using h

/-- The permutation sends each position to its rank among the priorities. -/
noncomputable def priorityOrder (a : Fin n → α) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => ⟨priorityRank a i,priorityRank_lt a i⟩) (Finite.injective_iff_bijective.mp (by
    intro i j he
    by_contra h
    have hv : priorityRank a i = priorityRank a j := congrArg Fin.val he
    rcases priorityBefore_total a h with hi | hj
    · exact (priorityRank_lt_of_before a hi).ne hv
    · exact (priorityRank_lt_of_before a hj).ne hv.symm))

@[simp] theorem priorityOrder_val (a : Fin n → α) (i : Fin n) : (priorityOrder a i).val = priorityRank a i := rfl

private theorem priorityBefore_of_injective {a : Fin n → α} (ha : Function.Injective a) (i j : Fin n) :
    priorityBefore a i j ↔ a i < a j := by
  constructor
  · rintro (h | ⟨he,h⟩)
    · exact h
    · exact (h.ne (ha he)).elim
  · exact Or.inl

theorem priorityOrder_precomp {a : Fin n → α} (ha : Function.Injective a) (π : Equiv.Perm (Fin n)) :
    priorityOrder (a ∘ π) = π.trans (priorityOrder a) := by
  ext i
  simp only [priorityOrder_val,Equiv.trans_apply,priorityRank]
  apply Finset.card_bijective π π.bijective
  intro j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,priorityBefore_of_injective (ha.comp π.injective),
    priorityBefore_of_injective ha,Function.comp_apply]

private def distinctPriorityFiber (α : Type*) [LinearOrder α] (π : Equiv.Perm (Fin n)) :=
  {a : Fin n → α // Function.Injective a ∧ priorityOrder a = π}

private def distinctPriorityFiberEquiv (π ρ : Equiv.Perm (Fin n)) :
    distinctPriorityFiber α π ≃ distinctPriorityFiber α ρ where
  toFun a := ⟨a.val ∘ (ρ.trans π.symm),a.property.1.comp (ρ.trans π.symm).injective,by
    rw [priorityOrder_precomp a.property.1,a.property.2,Equiv.trans_assoc,Equiv.symm_trans_self,Equiv.trans_refl]⟩
  invFun a := ⟨a.val ∘ (π.trans ρ.symm),a.property.1.comp (π.trans ρ.symm).injective,by
    rw [priorityOrder_precomp a.property.1,a.property.2,Equiv.trans_assoc,Equiv.symm_trans_self,Equiv.trans_refl]⟩
  left_inv a := by apply Subtype.ext; funext i; simp [Function.comp_def]
  right_inv a := by apply Subtype.ext; funext i; simp [Function.comp_def]

theorem distinctPriority_count_eq [Fintype α] (π ρ : Equiv.Perm (Fin n)) :
    Nat.card {a : Fin n → α // Function.Injective a ∧ priorityOrder a = π} =
      Nat.card {a : Fin n → α // Function.Injective a ∧ priorityOrder a = ρ} :=
  Nat.card_congr (distinctPriorityFiberEquiv π ρ)

section Distribution

variable [Fintype α]

open scoped BigOperators

noncomputable def priorityCollision (α : Type*) [LinearOrder α] [Fintype α] (n : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun a : Fin n → α => ¬ Function.Injective a)).card : ℝ) / Fintype.card (Fin n → α)

noncomputable def priorityLaw (α : Type*) [LinearOrder α] [Fintype α] (n : ℕ) (π : Equiv.Perm (Fin n)) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun a : Fin n → α => priorityOrder a = π)).card : ℝ) / Fintype.card (Fin n → α)

/-- Away from collisions every permutation receives the same mass.
The colliding tapes account for the entire deviation from a uniform shuffle. -/
theorem priorityLaw_tv_le [Nonempty α] :
    finiteTvDist (priorityLaw α n) (fun _ => 1/(Fintype.card (Equiv.Perm (Fin n)) : ℝ)) ≤ priorityCollision α n := by
  classical
  let good := Finset.univ.filter (fun a : Fin n → α => Function.Injective a)
  let bad := Finset.univ.filter (fun a : Fin n → α => ¬ Function.Injective a)
  let c (s : Finset (Fin n → α)) (π : Equiv.Perm (Fin n)) := (s.filter (fun a => priorityOrder a = π)).card
  let total := (Fintype.card (Fin n → α) : ℝ)
  let k := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hTotal : 0 < total := by dsimp [total]; exact_mod_cast Fintype.card_pos
  have hK : 0 < k := by dsimp [k]; exact_mod_cast Fintype.card_pos
  have hSum (s : Finset (Fin n → α)) : (∑ π : Equiv.Perm (Fin n), (c s π : ℝ)) = s.card := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := priorityOrder) (s := s) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  have hEq (π ρ : Equiv.Perm (Fin n)) : c good π = c good ρ := by
    have h := distinctPriority_count_eq (α := α) π ρ
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype] at h
    simpa only [c,good,Finset.filter_filter,and_comm] using h
  have hGood (π : Equiv.Perm (Fin n)) : (c good π : ℝ) = good.card/k := by
    apply (eq_div_iff hK.ne').mpr
    rw [← hSum good]
    simp only [hEq _ π,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,k,mul_comm]
  have hSplit (s : Finset (Fin n → α)) :
      (s.filter (fun a => Function.Injective a)).card + (s.filter (fun a => ¬ Function.Injective a)).card = s.card :=
    Finset.card_filter_add_card_filter_not (fun a => Function.Injective a)
  have hGB : (good.card : ℝ) + bad.card = total := by
    change (good.card : ℝ) + bad.card = (Fintype.card (Fin n → α) : ℝ)
    exact_mod_cast (by simpa only [Finset.card_univ] using hSplit (Finset.univ : Finset (Fin n → α)))
  have hLaw (π : Equiv.Perm (Fin n)) : priorityLaw α n π = (c good π+c bad π : ℝ)/total := by
    unfold priorityLaw
    congr 1
    exact_mod_cast (by
      simpa only [c,good,bad,Finset.filter_filter,and_comm] using (hSplit (Finset.univ.filter (fun a => priorityOrder a = π))).symm)
  have hUniform : 1/k = (good.card/k+bad.card/k)/total := by
    rw [← add_div,hGB]
    field_simp
  have hPoint (π : Equiv.Perm (Fin n)) : |priorityLaw α n π - 1/k| ≤ (c bad π : ℝ)/total + bad.card/k/total := by
    rw [hLaw π,hGood π,hUniform]
    have hCancel : (good.card/k+c bad π)/total - (good.card/k+bad.card/k)/total =
        (c bad π : ℝ)/total - bad.card/k/total := by ring
    rw [hCancel]
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ (c bad π : ℝ)/total by positivity,show 0 ≤ (bad.card : ℝ)/k/total by positivity]
  rw [finiteTvDist,one_div_mul_eq_div]
  change (∑ π, |priorityLaw α n π - 1/k|) / 2 ≤ (bad.card : ℝ)/total
  calc
    _ ≤ (∑ π : Equiv.Perm (Fin n), ((c bad π : ℝ)/total + bad.card/k/total)) / 2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun π _ => hPoint π) (by norm_num)
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_div,hSum bad,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change (bad.card / total + k * (bad.card / k / total)) / 2 = _
      field_simp
      ring

private def priorityPairEquiv (i j : Fin n) (h : i ≠ j) :
    (Fin n → α) ≃ {a : Fin n → α // a i = a j} × α where
  toFun a := ⟨⟨Function.update a j (a i),by simp [h]⟩,a j⟩
  invFun a := Function.update a.1.val j a.2
  left_inv a := by
    funext k
    by_cases hk : k = j <;> simp [hk]
  right_inv a := by
    apply Prod.ext
    · apply Subtype.ext
      funext k
      by_cases hk : k = j <;> simp [hk,h,a.1.property]
    · simp

private theorem priorityPair_card (i j : Fin n) (h : i ≠ j) :
    (Fintype.card {a : Fin n → α // a i = a j} : ℝ) * Fintype.card α = Fintype.card (Fin n → α) := by
  have he := Fintype.card_congr (priorityPairEquiv (α := α) i j h)
  rw [Fintype.card_prod] at he
  exact_mod_cast he.symm

/-- Each distinct pair collides with probability `1 / card α`.
The quadratic union bound will use `α = Fin (2^b)` on independent fair words. -/
theorem priorityCollision_le [Nonempty α] : priorityCollision α n ≤ (n : ℝ)^2 / Fintype.card α := by
  classical
  let bad := Finset.univ.filter (fun a : Fin n → α => ¬ Function.Injective a)
  let pairs := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  let fiber (p : Fin n × Fin n) := Finset.univ.filter (fun a : Fin n → α => a p.1 = a p.2)
  let T := (Fintype.card (Fin n → α) : ℝ)
  let m := (Fintype.card α : ℝ)
  have hT : 0 < T := by dsimp [T]; exact_mod_cast Fintype.card_pos
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos
  have hSub : bad ⊆ pairs.biUnion fiber := by
    intro a ha
    have hInj := (Finset.mem_filter.mp ha).2
    simp only [Function.Injective,not_forall] at hInj
    obtain ⟨i,j,he,hn⟩ := hInj
    exact Finset.mem_biUnion.mpr ⟨(i,j),by simp [pairs,hn],by simp [fiber,he]⟩
  have hFiber (p : Fin n × Fin n) (hp : p ∈ pairs) : (fiber p).card / T = 1/m := by
    have hd : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have h := priorityPair_card (α := α) p.1 p.2 hd
    rw [Fintype.card_subtype] at h
    change (fiber p).card * m = T at h
    apply (div_eq_iff hT.ne').mpr
    rw [← h]
    field_simp
  have hPair : pairs.card ≤ n^2 := by
    have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin n × Fin n))) (fun p => p.1 ≠ p.2)
    simpa only [pairs,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,pow_two] using h
  change (bad.card : ℝ)/T ≤ (n : ℝ)^2/m
  calc
    _ ≤ (∑ p ∈ pairs, ((fiber p).card : ℝ))/T :=
      div_le_div_of_nonneg_right (by exact_mod_cast (Finset.card_le_card hSub).trans (Finset.card_biUnion_le)) hT.le
    _ = (pairs.card : ℝ)/m := by
      rw [Finset.sum_div,Finset.sum_congr rfl hFiber,Finset.sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hPair) hm.le

end Distribution

end QSampVerif
