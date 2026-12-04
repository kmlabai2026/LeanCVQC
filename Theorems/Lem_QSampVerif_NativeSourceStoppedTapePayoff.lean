import Theorems.Lem_QSampVerif_NativeSourceStoppedMarkLaw

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest.NativeLabel

open FiniteDyadicRounding
open scoped Classical

/-- The tape contributes to the stopped remainder only when it has the
designated number of marks and every marked position supplies a family. -/
noncomputable def nativeStoppedTapePayoff {K : ℕ} (d : ℕ)
    (payoff : (A : Finset (Fin K)) → (↥A → SourceDefectFamily) → ℝ)
    (tape : Fin K → Bool × Option SourceDefectFamily) : ℝ :=
  let A := Finset.univ.filter fun i => (tape i).1 = true
  if A.card = d then
    if h : ∀ i : ↥A, (tape i.val).2.isSome = true then
      payoff A (fun i => (tape i.val).2.get (h i))
    else 0
  else 0

private theorem nativeStoppedTapePayoff_sum {K : ℕ} (d : ℕ)
    (payoff : (A : Finset (Fin K)) → (↥A → SourceDefectFamily) → ℝ)
    (tape : Fin K → Bool × Option SourceDefectFamily) :
    nativeStoppedTapePayoff d payoff tape =
      ∑ A ∈ (Finset.univ : Finset (Fin K)).powersetCard d, ∑ f : ↥A → SourceDefectFamily,
        if (∀ i, (tape i).1 = decide (i ∈ A)) ∧ (∀ i : ↥A, (tape i.val).2 = some (f i)) then
          payoff A f else 0 := by
  let A := Finset.univ.filter fun i : Fin K => (tape i).1 = true
  have hMark (B : Finset (Fin K)) : (∀ i, (tape i).1 = decide (i ∈ B)) ↔ A = B := by
    constructor
    · intro h
      ext i
      simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,h i,decide_eq_true_eq]
    · rintro rfl i
      cases h : (tape i).1 <;> simp [A,h]
  let sets := (Finset.univ : Finset (Fin K)).powersetCard d
  have hIn : A ∈ sets ↔ A.card = d := by simp [sets,Finset.mem_powersetCard]
  simp only [hMark]
  by_cases hSize : A.card = d
  · rw [Finset.sum_eq_single A]
    · simp only [true_and,nativeStoppedTapePayoff,A,if_pos hSize]
      by_cases hDraw : ∀ i : ↥A, (tape i.val).2.isSome = true
      · rw [dif_pos hDraw]
        let f : ↥A → SourceDefectFamily := fun i => (tape i.val).2.get (hDraw i)
        have hF (i : ↥A) : (tape i.val).2 = some (f i) := (Option.some_get (hDraw i)).symm
        rw [Finset.sum_eq_single f,if_pos hF]
        · intro g _ hg
          apply if_neg
          intro h
          apply hg
          funext i
          exact Option.some.inj ((h i).symm.trans (hF i))
        · simp
      · rw [dif_neg hDraw]
        symm
        apply Finset.sum_eq_zero
        intro g _
        apply if_neg
        intro h
        exact hDraw (fun i => by simp [h i])
    · intro B _ hB
      simp [show A ≠ B from Ne.symm hB]
    · exact fun h => (h (hIn.mpr hSize)).elim
  · simp only [nativeStoppedTapePayoff,A,if_neg hSize]
    symm
    apply Finset.sum_eq_zero
    intro B hB
    have hNe : A ≠ B := fun he => hSize (hIn.mp (he.symm ▸ hB))
    change (∑ f : ↥B → SourceDefectFamily,
      if A = B ∧ (∀ i : ↥B, (tape i.val).2 = some (f i)) then payoff B f else 0) = 0
    simp only [hNe,false_and,if_false,Finset.sum_const_zero]

/-- Averaging the same stopped payoff over the normalized tape exactly
recovers the absolute source-expansion coefficients. -/
theorem nativeStoppedTapePayoff_exact_expectation {K : ℕ} (d : ℕ) (r : ℝ)
    (payoff : (A : Finset (Fin K)) → (↥A → SourceDefectFamily) → ℝ) :
    (∑ tape : Fin K → Bool × Option SourceDefectFamily,
      (∏ i, sourceMarkCoin r (tape i).1 * sourceDefectFamilyLaw (tape i).2) *
        nativeStoppedTapePayoff d payoff tape) =
      ∑ A ∈ (Finset.univ : Finset (Fin K)).powersetCard d, ∑ f : ↥A → SourceDefectFamily,
        (r^d * (1-r)^(K-d) / (63 : ℝ)^d) * |∏ i : ↥A, sourceDefectCoefficient (f i)| * payoff A f := by
  let p (tape : Fin K → Bool × Option SourceDefectFamily) :=
    ∏ i, sourceMarkCoin r (tape i).1 * sourceDefectFamilyLaw (tape i).2
  simp_rw [nativeStoppedTapePayoff_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A hA
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  let left (tape : Fin K → Bool × Option SourceDefectFamily) := p tape *
    (if (∀ i, (tape i).1 = decide (i ∈ A)) ∧ (∀ i : ↥A, (tape i.val).2 = some (f i)) then payoff A f else 0)
  let right (pair : (Fin K → Bool) × (Fin K → Option SourceDefectFamily)) :=
    p (fun i => (pair.1 i,pair.2 i)) *
      (if (∀ i, pair.1 i = decide (i ∈ A)) ∧ (∀ i : ↥A, pair.2 i.val = some (f i)) then payoff A f else 0)
  have he : (∑ tape, left tape) = ∑ pair, right pair :=
    Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin K) (fun _ => Bool) (fun _ => Option SourceDefectFamily))
      left right (fun _ => rfl)
  change (∑ tape, left tape) = _
  rw [he,Fintype.sum_prod_type_right]
  simp only [right]
  have hInner (families : Fin K → Option SourceDefectFamily) :
      (∑ marks : Fin K → Bool, p (fun i => (marks i,families i)) *
        (if (∀ i, marks i = decide (i ∈ A)) ∧ (∀ i : ↥A, families i.val = some (f i)) then
          payoff A f else 0)) =
        (if ∀ i : ↥A, families i.val = some (f i) then
          (∏ i : Fin K, sourceMarkCoin r (decide (i ∈ A)) * sourceDefectFamilyLaw (families i))
        else 0) * payoff A f := by
    let marks (i : Fin K) := decide (i ∈ A)
    by_cases h : ∀ i : ↥A, families i.val = some (f i)
    · rw [if_pos h,Finset.sum_eq_single marks]
      · rw [if_pos (show (∀ i, marks i = decide (i ∈ A)) ∧
          (∀ i : ↥A, families i.val = some (f i)) from ⟨fun _ => rfl,h⟩)]
      · intro other _ ho
        rw [if_neg (fun he => ho (funext he.1)),mul_zero]
      · simp
    · have hNo (marks : Fin K → Bool) : ¬((∀ i, marks i = decide (i ∈ A)) ∧
          (∀ i : ↥A, families i.val = some (f i))) := fun he => h he.2
      simp only [if_neg h,if_neg (hNo _),mul_zero,zero_mul,Finset.sum_const_zero]
  simp_rw [hInner,← Finset.sum_mul]
  rw [nativeStoppedMarkedTape_mass A (Finset.mem_powersetCard.mp hA).2 f r]

end QSampVerif.HNTest.NativeLabel
