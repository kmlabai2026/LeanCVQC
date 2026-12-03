import Theorems.Lem_QSampVerif_FiniteDyadicRounding

set_option autoImplicit false

namespace QSampVerif.FiniteDyadicRounding

private def sigmaSuccEquiv {n : ℕ} (weight : Fin (n + 1) → ℕ) :
    Fin (weight 0) ⊕ (Σ i : Fin n, Fin (weight i.succ)) ≃ (Σ i : Fin (n + 1), Fin (weight i)) where
  toFun := Sum.elim (fun j => ⟨0, j⟩) (fun p => ⟨p.1.succ, p.2⟩)
  invFun := fun p => Fin.cases (motive := fun i => Fin (weight i) →
    Fin (weight 0) ⊕ (Σ i : Fin n, Fin (weight i.succ)))
      Sum.inl (fun i j => Sum.inr ⟨i, j⟩) p.1 p.2
  left_inv := by
    intro p
    cases p <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    cases i using Fin.cases <;> rfl

/-- The dyadic bins can be assigned consecutive integer intervals. No
table indexed by the whole exponentially sized ticket space is needed. -/
def intervalTicket : (n : ℕ) → (weight : Fin n → ℕ) → Fin (∑ i, weight i) ≃ Σ i : Fin n, Fin (weight i)
  | 0, weight =>
    let E : IsEmpty (Fin (∑ i : Fin 0, weight i)) := by
      rw [Finset.sum_eq_zero (fun i _ => i.elim0)]
      infer_instance
    @Equiv.equivOfIsEmpty _ _ E ⟨fun p => p.1.elim0⟩
  | n + 1, weight =>
    (finCongr (Fin.sum_univ_succ weight)).trans
      (finSumFinEquiv.symm.trans
        ((Equiv.sumCongr (Equiv.refl _) (intervalTicket n (fun i => weight i.succ))).trans (sigmaSuccEquiv weight)))

/-- Cumulative lower endpoint of one category interval. -/
def intervalStart : (n : ℕ) → (Fin n → ℕ) → Fin n → ℕ
  | 0, _, i => i.elim0
  | n + 1, weight, i =>
    Fin.cases 0 (fun j => weight 0 + intervalStart n (fun k => weight k.succ) j) i

theorem intervalTicket_symm_value (n : ℕ) (weight : Fin n → ℕ) (i : Fin n) (j : Fin (weight i)) :
    ((intervalTicket n weight).symm ⟨i, j⟩).val = intervalStart n weight i + j.val := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases (motive := fun i => ∀ j : Fin (weight i),
      ((intervalTicket (n + 1) weight).symm ⟨i, j⟩).val = intervalStart (n + 1) weight i + j.val) ?_ ?_ i j
    · intro j
      change j.val = 0 + j.val
      omega
    · intro i j
      change weight 0 + ((intervalTicket n (fun k => weight k.succ)).symm ⟨i, j⟩).val =
        (weight 0 + intervalStart n (fun k => weight k.succ) i) + j.val
      rw [ih]
      omega

theorem intervalTicket_select_iff (n : ℕ) (weight : Fin n → ℕ) (x : Fin (∑ i, weight i)) (i : Fin n) :
    (intervalTicket n weight x).1 = i ↔
      intervalStart n weight i ≤ x.val ∧ x.val < intervalStart n weight i + weight i := by
  let e := intervalTicket n weight
  constructor
  · intro hi
    change (e x).1 = i at hi
    have he := congrArg Fin.val (e.symm_apply_apply x)
    generalize h : e x = q at hi he
    rcases q with ⟨a, b⟩
    change a = i at hi
    subst a
    have ho := intervalTicket_symm_value n weight i b
    change (e.symm ⟨i, b⟩).val = _ at ho
    have hb := b.isLt
    omega
  · rintro ⟨hl, hr⟩
    let j : Fin (weight i) := ⟨x.val - intervalStart n weight i, by omega⟩
    have h : e.symm ⟨i, j⟩ = x := by
      apply Fin.ext
      rw [intervalTicket_symm_value n weight i j]
      change intervalStart n weight i + (x.val - intervalStart n weight i) = x.val
      omega
    rw [← h, Equiv.apply_symm_apply]

end QSampVerif.FiniteDyadicRounding
