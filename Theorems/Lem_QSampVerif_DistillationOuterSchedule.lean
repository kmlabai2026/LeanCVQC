import Theorems.Lem_QSampVerif_DistillationLiveReference

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix Kronecker MatrixOrder ComplexOrder

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m

private theorem liveReference_pos {L S : Type*} [Fintype L] [Finite S] [DecidableEq L]
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef) : (liveReference L Ω).PosSemidef := by
  let d : ℝ := (Fintype.card L : ℝ)⁻¹
  have hd : (d : ℂ) = (Fintype.card L : ℂ)⁻¹ := by simp [d]
  have hScale : d • (1 : Matrix L L ℂ) = (Fintype.card L : ℂ)⁻¹ • (1 : Matrix L L ℂ) := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, hd, smul_eq_mul]
  rw [liveReference, ← hScale]
  exact (Matrix.PosSemidef.one.smul (by positivity : 0 ≤ d)).kronecker hΩ

private theorem corrected_reference_mass {L S B : Type*}
    [Fintype L] [Fintype S] [Fintype B] [DecidableEq L] [DecidableEq S]
    (Ω : Matrix S S ℂ) (K : Matrix B (L × S) ℂ) (Q : Matrix L L ℂ) (hQ : Q * Qᴴ = 1) :
    refMass (liveReference L Ω) (K * (Q ⊗ₖ (1 : Matrix S S ℂ))) =
      refMass (liveReference L Ω) K := by
  let U := Q ⊗ₖ (1 : Matrix S S ℂ)
  change refMass (liveReference L Ω) (K * U) = _
  have h := liveReference_unitary Q hQ Ω
  unfold refMass
  rw [Matrix.conjTranspose_mul]
  have he : K * U * liveReference L Ω * (Uᴴ * Kᴴ) =
      K * (U * liveReference L Ω * Uᴴ) * Kᴴ := by simp only [Matrix.mul_assoc]
  rw [he, show U * liveReference L Ω * Uᴴ = liveReference L Ω from h]

/-- One live-wire round consumes its prescribed block and preserves the joint
reference budget, also after absorbing any report-dependent unitary byproduct. -/
theorem corrected_live_reference_step {m : ℕ} {L₀ L S R : Type*}
    [Fintype L₀] [Fintype L] [Fintype S] [Fintype R]
    [DecidableEq L₀] [DecidableEq L] [DecidableEq S]
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef) (split : L₀ ≃ Word m × L)
    (U : Matrix L₀ L₀ ℂ) (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (G : Matrix (L₀ × S) (L₀ × S) ℂ)
    (M : Matrix (Word m × (R × (L × S))) (Word m × (L × S)) ℂ) (hM : IsKrausContraction M)
    (correction : Key m → R → Matrix L L ℂ)
    (hCorrection : ∀ q r, correction q r * (correction q r)ᴴ = 1) :
    let W := liveTransport (S := S) split U
    let newOp := fun q r => retainedPauliResidual (M * (W * G * Wᴴ)) q r *
      (correction q r ⊗ₖ (1 : Matrix S S ℂ))
    (∑ q : Key m, ∑ r : R, refMass (liveReference L Ω) (newOp q r)) ≤ refMass (liveReference L₀ Ω) G := by
  dsimp only
  simp only [corrected_reference_mass Ω _ _ (hCorrection _ _)]
  exact outerResidual_joint_reference_transport _ (liveTransport_isometry split U hU) G M hM
    (liveReference L Ω) (liveReference_pos Ω hΩ) (liveReference L₀ Ω)
    (liveTransport_reference split U hU' Ω)

private def splitHistory {J : Type*} (h : ℕ) : ((Fin h → J) × J) ≃ (Fin (h + 1) → J) where
  toFun q := Fin.snoc q.1 q.2
  invFun q := (Fin.init q, q (Fin.last h))
  left_inv q := Prod.ext (Fin.init_snoc (α := fun _ => J) q.2 q.1)
    (Fin.snoc_last (α := fun _ => J) q.2 q.1)
  right_inv := Fin.snoc_init_self

/-- The paper's joint outer budget along an entire live-wire schedule. Each actual
history step transports the incoming residual, applies a complete contractive map,
twirls its consumed block, keeps its raw report, and absorbs a unitary correction. -/
theorem corrected_live_schedule_budget {m rounds : ℕ} {S R : Type*} [Fintype S] [Fintype R] [DecidableEq S]
    (L : ℕ → Type*) [∀ k, Fintype (L k)] [∀ k, DecidableEq (L k)]
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef)
    (split : ∀ k, k < rounds → L k ≃ Word m × L (k + 1))
    (U : ∀ k, Matrix (L k) (L k) ℂ)
    (hU : ∀ k, (U k)ᴴ * U k = 1) (hU' : ∀ k, U k * (U k)ᴴ = 1)
    (G : ∀ k, (Fin k → Key m × R) → Matrix (L k × S) (L k × S) ℂ)
    (M : ∀ k, (Fin k → Key m × R) →
      Matrix (Word m × (R × (L (k + 1) × S))) (Word m × (L (k + 1) × S)) ℂ)
    (hM : ∀ k p, IsKrausContraction (M k p))
    (correction : ∀ k, (Fin k → Key m × R) → Key m → R → Matrix (L (k + 1)) (L (k + 1)) ℂ)
    (hCorrection : ∀ k p q r, correction k p q r * (correction k p q r)ᴴ = 1)
    (hReplay : ∀ k (hk : k < rounds) (p : Fin k → Key m × R) q r,
      let W := liveTransport (S := S) (split k hk) (U k)
      G (k + 1) (Fin.snoc p (q, r)) =
        retainedPauliResidual (M k p * (W * G k p * Wᴴ)) q r *
          (correction k p q r ⊗ₖ (1 : Matrix S S ℂ))) :
    (∑ p : Fin rounds → Key m × R, refMass (liveReference (L rounds) Ω) (G rounds p)) ≤
      refMass (liveReference (L 0) Ω) (G 0 Fin.elim0) := by
  let w := fun k p => refMass (liveReference (L k) Ω) (G k p)
  have hStep (k : ℕ) (hk : k < rounds) (p : Fin k → Key m × R) :
      (∑ t : Key m × R, w (k + 1) (Fin.snoc p t)) ≤ w k p := by
    rw [Fintype.sum_prod_type]
    simp only [w, hReplay k hk p]
    exact corrected_live_reference_step Ω hΩ (split k hk) (U k) (hU k) (hU' k) (G k p)
      (M k p) (hM k p) (correction k p) (hCorrection k p)
  have hAll (k : ℕ) (hk : k ≤ rounds) : (∑ p : Fin k → Key m × R, w k p) ≤ w 0 Fin.elim0 := by
    induction k with
    | zero =>
      simp only [Fintype.sum_unique]
      rw [Subsingleton.elim (default : Fin 0 → Key m × R) Fin.elim0]
    | succ k ih =>
      rw [← Equiv.sum_comp (splitHistory k) (w (k + 1)), Fintype.sum_prod_type]
      exact (Finset.sum_le_sum fun p _ => hStep k hk p).trans (ih (Nat.le_of_succ_le hk))
  exact hAll rounds (Nat.le_refl rounds)

end QSampVerif.Distillation
