import Theorems.Lem_QSampVerif_CCZNativeOriginalWeightedFirstHigh

set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 7400

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms
open scoped Classical

private def originalVisibleSnocEquiv (A : Type*) (k : ℕ) : ((Fin k → A) × A) ≃ (Fin (k+1) → A) where
  toFun p := Fin.snoc p.1 p.2
  invFun p := (Fin.init p,p (Fin.last k))
  left_inv p := Prod.ext (Fin.init_snoc (α := fun _ => A) p.2 p.1) (Fin.snoc_last (α := fun _ => A) p.2 p.1)
  right_inv := Fin.snoc_init_self

/-- The total clear refinement weights under one fixed original
ciphertext history. Keeping the whole history preserves correlations
among subsequent native commands, pads and retained parent columns. -/
noncomputable def originalCCZSurvivingWeight {A H Code : Type*} [Fintype H]
    (initial : Code → H → ℝ)
    (refineAt : (k : ℕ) → (Fin k → A) → A → Code → H → H → ℝ) :
    (k : ℕ) → (Fin k → A) → Code → H → ℝ
  | 0, _, c, a => initial c a
  | k+1, p, c, a =>
    ∑ b, originalCCZSurvivingWeight initial refineAt k (Fin.init p) c b *
      refineAt k (Fin.init p) (p (Fin.last k)) c b a

theorem originalCCZSurvivingWeight_snoc {A H Code : Type*} [Fintype H]
    (initial : Code → H → ℝ) (refineAt : (k : ℕ) → (Fin k → A) → A → Code → H → H → ℝ)
    (k : ℕ) (p : Fin k → A) (a : A) (c : Code) (b : H) :
    originalCCZSurvivingWeight initial refineAt (k+1) (Fin.snoc p a) c b =
      ∑ h, originalCCZSurvivingWeight initial refineAt k p c h * refineAt k p a c h b := by
  simp only [originalCCZSurvivingWeight,Fin.init_snoc,Fin.snoc_last]

/-- The clear weights at a fixed ciphertext prefix are nonnegative and
sum to at most one for each code separately. -/
theorem originalCCZSurvivingWeight_subprobability {A H Code : Type*} [Fintype H]
    (initial : Code → H → ℝ) (refineAt : (k : ℕ) → (Fin k → A) → A → Code → H → H → ℝ)
    (hInitial : ∀ c, (∀ a, 0 ≤ initial c a) ∧ ∑ a, initial c a ≤ 1)
    (hStep : ∀ k p a c b, (∀ h, 0 ≤ refineAt k p a c b h) ∧ ∑ h, refineAt k p a c b h ≤ 1)
    (k : ℕ) (p : Fin k → A) (c : Code) :
    (∀ a, 0 ≤ originalCCZSurvivingWeight initial refineAt k p c a) ∧
      ∑ a, originalCCZSurvivingWeight initial refineAt k p c a ≤ 1 := by
  induction k with
  | zero => exact hInitial c
  | succ k ih =>
    let q := Fin.init p
    let a := p (Fin.last k)
    obtain ⟨hp,hq⟩ := ih q
    have he : p = Fin.snoc q a := (Fin.snoc_init_self p).symm
    rw [he]
    simp only [originalCCZSurvivingWeight_snoc]
    refine ⟨fun b => Finset.sum_nonneg fun h _ => mul_nonneg (hp h) ((hStep k q a c h).1 b),?_⟩
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun h _ => by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hStep k q a c h).2 (hp h)).trans_eq (mul_one _)).trans hq

/-- At each original node, its literal accepted continuation is the
sum of the still-clean refinement and the first-high contribution at
that cut. This chronological identity keeps the whole output function. -/
theorem originalCCZSurvivingReadout_step {A H Code O : Type*} [Fintype A] [Fintype H]
    (initial : Code → H → ℝ) (refineAt : (k : ℕ) → (Fin k → A) → A → Code → H → H → ℝ)
    (read high : (k : ℕ) → (Fin k → A) → Code → H → O → ℝ)
    (k : ℕ) (c : Code)
    (hReplay : ∀ p h o, read k p c h o = high k p c h o +
      ∑ a : A, ∑ b : H, refineAt k p a c h b * read (k+1) (Fin.snoc p a) c b o)
    (o : O) :
    let W := originalCCZSurvivingWeight initial refineAt
    (∑ p, ∑ h, W k p c h * read k p c h o) =
      (∑ p, ∑ h, W k p c h * high k p c h o) +
        ∑ p, ∑ h, W (k+1) p c h * read (k+1) p c h o := by
  intro W
  have hNext (p : Fin k → A) :
      (∑ h : H, W k p c h * (∑ a : A, ∑ b : H, refineAt k p a c h b * read (k+1) (Fin.snoc p a) c b o)) =
        ∑ a : A, ∑ b : H, W (k+1) (Fin.snoc p a) c b * read (k+1) (Fin.snoc p a) c b o := by
    simp only [Finset.mul_sum,originalCCZSurvivingWeight_snoc,W,Finset.sum_mul,← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_comm
  simp only [hReplay,mul_add,Finset.sum_add_distrib,hNext]
  apply congrArg (_ + ·)
  rw [← (originalVisibleSnocEquiv A k).sum_comp (fun p => ∑ h, W (k+1) p c h * read (k+1) p c h o),
    Fintype.sum_prod_type]
  rfl

/-- Stop at the first high original node or reach the exact remaining
readout. Both terms still use all of their actual subsequent commands. -/
theorem originalCCZChronologicalReadout_decompose {A H Code O : Type*} [Fintype A] [Fintype H]
    (initial : Code → H → ℝ) (refineAt : (k : ℕ) → (Fin k → A) → A → Code → H → H → ℝ)
    (read high : (k : ℕ) → (Fin k → A) → Code → H → O → ℝ)
    (steps : ℕ) (c : Code)
    (hReplay : ∀ k < steps, ∀ p h o, read k p c h o = high k p c h o +
      ∑ a : A, ∑ b : H, refineAt k p a c h b * read (k+1) (Fin.snoc p a) c b o)
    (o : O) :
    let W := originalCCZSurvivingWeight initial refineAt
    (∑ h, initial c h * read 0 Fin.elim0 c h o) =
      (∑ k ∈ Finset.range steps, ∑ p, ∑ h, W k p c h * high k p c h o) +
        ∑ p, ∑ h, W steps p c h * read steps p c h o := by
  intro W
  induction steps with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,zero_add,
      Fintype.sum_unique (fun p : Fin 0 → A => ∑ h, W 0 p c h * read 0 p c h o)]
    rw [Subsingleton.elim (default : Fin 0 → A) Fin.elim0]
    rfl
  | succ steps ih =>
    rw [ih (fun k hk => hReplay k (Nat.lt_succ_of_lt hk)),Finset.sum_range_succ,add_assoc]
    apply congrArg (_ + ·)
    exact originalCCZSurvivingReadout_step initial refineAt read high steps c (hReplay steps (Nat.lt_succ_self _)) o

end QSampVerif.TriorthogonalCCZ
