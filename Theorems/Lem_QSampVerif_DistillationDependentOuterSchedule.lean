import Theorems.Lem_QSampVerif_DistillationOuterSchedule

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix Kronecker MatrixOrder ComplexOrder

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m
private abbrev CutLabel (m : ℕ → ℕ) (R : ℕ → Type*) (k : ℕ) := Key (m k) × R k

private def extendCutLabel (J : ℕ → Type*) (k : ℕ) :
    ((∀ j : Fin k, J j) × J k) ≃ (∀ j : Fin (k + 1), J j) where
  toFun p := Fin.snoc (α := fun j : Fin (k + 1) => J j) p.1 p.2
  invFun p := (Fin.init p,p (Fin.last k))
  left_inv p := Prod.ext (Fin.init_snoc (α := fun j : Fin (k + 1) => J j) p.2 p.1)
    (Fin.snoc_last (α := fun j : Fin (k + 1) => J j) p.2 p.1)
  right_inv := Fin.snoc_init_self

/-- A collective outer mass bound for a history whose next report or
Pauli-label type can change at each cut. -/
theorem joint_outer_history_budget_dependent (J : ℕ → Type*) [∀ k, Fintype (J k)]
    (mass : ∀ k, (∀ j : Fin k, J j) → ℝ)
    (rounds : ℕ)
    (step : ∀ k, k < rounds → ∀ p : ∀ j : Fin k, J j, (∑ t : J k,
      mass (k + 1) (Fin.snoc (α := fun j : Fin (k + 1) => J j) p t)) ≤ mass k p) :
    (∑ p : ∀ j : Fin rounds, J j, mass rounds p) ≤ mass 0 (fun j => j.elim0) := by
  have bound (k : ℕ) (hk : k ≤ rounds) :
      (∑ p : ∀ j : Fin k, J j, mass k p) ≤ mass 0 (fun j => j.elim0) := by
    induction k with
    | zero =>
      simp only [Fintype.sum_unique]
      rw [Subsingleton.elim (default : ∀ j : Fin 0, J j) (fun j => j.elim0)]
    | succ k ih =>
      rw [← Equiv.sum_comp (extendCutLabel J k) (mass (k + 1)), Fintype.sum_prod_type]
      exact (Finset.sum_le_sum fun p _ => step k hk p).trans (ih (Nat.le_of_succ_le hk))
  exact bound rounds (Nat.le_refl rounds)

/-- The complete adaptive outer reference budget for different measured word
widths and raw-record spaces at different cuts. Raw reports remain in the
history index alongside the actual Fourier coefficients. -/
theorem corrected_live_dependent_schedule_budget {rounds : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S]
    (m : ℕ → ℕ) (L R : ℕ → Type*) [∀ k, Fintype (L k)] [∀ k, DecidableEq (L k)]
    [∀ k, Fintype (R k)]
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef)
    (split : ∀ k, k < rounds → L k ≃ Word (m k) × L (k + 1))
    (U : ∀ k, Matrix (L k) (L k) ℂ)
    (hU : ∀ k, (U k)ᴴ * U k = 1) (hU' : ∀ k, U k * (U k)ᴴ = 1)
    (G : ∀ k, (∀ j : Fin k, CutLabel m R j) → Matrix (L k × S) (L k × S) ℂ)
    (M : ∀ k, (∀ j : Fin k, CutLabel m R j) →
      Matrix (Word (m k) × (R k × (L (k + 1) × S))) (Word (m k) × (L (k + 1) × S)) ℂ)
    (hM : ∀ k p, IsKrausContraction (M k p))
    (correction : ∀ k, (∀ j : Fin k, CutLabel m R j) →
      Key (m k) → R k → Matrix (L (k + 1)) (L (k + 1)) ℂ)
    (hCorrection : ∀ k p q r, correction k p q r * (correction k p q r)ᴴ = 1)
    (hReplay : ∀ k (hk : k < rounds) (p : ∀ j : Fin k, CutLabel m R j) q r,
      let W := liveTransport (S := S) (split k hk) (U k)
      G (k + 1) (Fin.snoc (α := fun j : Fin (k + 1) => CutLabel m R j) p (q,r)) =
        retainedPauliResidual (M k p * (W * G k p * Wᴴ)) q r *
          (correction k p q r ⊗ₖ (1 : Matrix S S ℂ))) :
    (∑ p : ∀ j : Fin rounds, CutLabel m R j, refMass (liveReference (L rounds) Ω) (G rounds p)) ≤
      refMass (liveReference (L 0) Ω) (G 0 (fun j => j.elim0)) := by
  let J := CutLabel m R
  let w (k : ℕ) (p : ∀ j : Fin k, J j) := refMass (liveReference (L k) Ω) (G k p)
  have hStep (k : ℕ) (hk : k < rounds) (p : ∀ j : Fin k, J j) :
      (∑ t : J k, w (k + 1) (extendCutLabel J k (p,t))) ≤ w k p := by
    rw [Fintype.sum_prod_type]
    simp only [w, extendCutLabel, Equiv.coe_fn_mk, hReplay k hk p]
    exact corrected_live_reference_step Ω hΩ (split k hk) (U k) (hU k) (hU' k) (G k p)
      (M k p) (hM k p) (correction k p) (hCorrection k p)
  exact joint_outer_history_budget_dependent J w rounds hStep

end QSampVerif.Distillation
