import Theorems.Lem_QSampVerif_DistillationRetainedReport
import Theorems.Lem_QSampVerif_FactorizableAttack

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix Kronecker MatrixOrder ComplexOrder

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m

/-- Project a consumed register onto its original measurement-basis word. -/
def measuredWordSlice {m : ℕ} {A : Type*} [DecidableEq A] (y : Word m) :
    Matrix A (Word m × A) ℂ :=
  Matrix.of fun a x => if x.1 = y ∧ x.2 = a then 1 else 0

/-- The residual map recorded in a fixed outer Pauli and retained-report history.
It does not inspect the verifier's decoded measurement word. -/
noncomputable def retainedPauliResidual {m : ℕ} {A R B : Type*}
    (M : Matrix (Word m × (R × B)) (Word m × A) ℂ) (q : Key m) (r : R) : Matrix B A ℂ :=
  (measuredPauliCoeff M q).submatrix (fun b => (r, b)) id

/-- Each retained report branch separates into the fixed residual map and a
physical word projection translated by the measured Pauli. -/
theorem retainedDecodedPauliBranch_factor {m : ℕ} {A R B : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix (Word m × (R × B)) (Word m × A) ℂ) (y : Word m) (q : Key m) (r : R) :
    (retainedDecodedPauliBranch (measuredPauliCoeff M) y q).submatrix (fun b => (r, b)) id =
      PauliBinary.sign (q.2 ⬝ᵥ (y + q.1)) •
        (retainedPauliResidual M q r * measuredWordSlice (y + q.1)) := by
  ext b x
  have hMul : (retainedPauliResidual M q r * measuredWordSlice (y + q.1) : Matrix B (Word m × A) ℂ) b x =
      ∑ a : A, measuredPauliCoeff M q (r, b) a * (if x.1 = y + q.1 ∧ x.2 = a then 1 else 0) := rfl
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, hMul, retainedDecodedPauliBranch,
    Matrix.of_apply, id_eq]
  by_cases hx : x.1 = y + q.1
  · simp [hx, mul_ite, Finset.sum_ite_eq]
  · simp [hx]

/-- The paper's reference state with an independent maximally mixed measured block. -/
noncomputable def extendMeasuredReference (m : ℕ) {A : Type*} (Ω : Matrix A A ℂ) :
    Matrix (Word m × A) (Word m × A) ℂ :=
  (((Fintype.card (Word m) : ℂ)⁻¹) • (1 : Matrix (Word m) (Word m) ℂ)) ⊗ₖ Ω

theorem extendMeasuredReference_pos {m : ℕ} {A : Type*} [Finite A] (Ω : Matrix A A ℂ)
    (hΩ : Ω.PosSemidef) : (extendMeasuredReference m Ω).PosSemidef := by
  let k : ℝ := (Fintype.card (Word m) : ℝ)⁻¹
  have hk : (k : ℂ) = (Fintype.card (Word m) : ℂ)⁻¹ := by simp [k]
  have hkI : k • (1 : Matrix (Word m) (Word m) ℂ) =
      (Fintype.card (Word m) : ℂ)⁻¹ • (1 : Matrix (Word m) (Word m) ℂ) := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, hk, smul_eq_mul]
  rw [extendMeasuredReference, ← hkI]
  exact (Matrix.PosSemidef.one.smul (by positivity : 0 ≤ k)).kronecker hΩ

theorem extendMeasuredReference_trace {m : ℕ} {A : Type*} [Fintype A] (Ω : Matrix A A ℂ) :
    (extendMeasuredReference m Ω).trace = Ω.trace := by
  simp only [extendMeasuredReference, Matrix.trace_kronecker, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- The sum of the fixed residual weights after one complete contraction is bounded by
its incoming reference weight, with the entire retained report included. -/
theorem outerResidual_reference_budget {m : ℕ} {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (M : Matrix (Word m × B) (Word m × A) ℂ) (hM : IsKrausContraction M)
    (Ω : Matrix A A ℂ) (hΩ : Ω.PosSemidef) :
    (∑ q : Key m, (measuredPauliCoeff M q * Ω * (measuredPauliCoeff M q)ᴴ).trace).re ≤ Ω.trace.re := by
  rw [retainedReport_reference_trace]
  have he := IsKrausContraction.trace_le M hM (extendMeasuredReference m Ω)
    (extendMeasuredReference_pos Ω hΩ)
  rw [extendMeasuredReference_trace] at he
  exact he

private theorem residual_trace_split {m : ℕ} {A R B : Type*} [Fintype A] [Fintype R] [Fintype B]
    (M : Matrix (Word m × (R × B)) (Word m × A) ℂ) (Ω : Matrix A A ℂ) (q : Key m) :
    (∑ r, (retainedPauliResidual M q r * Ω * (retainedPauliResidual M q r)ᴴ).trace) =
      (measuredPauliCoeff M q * Ω * (measuredPauliCoeff M q)ᴴ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
  rfl

/-- The reference budget for one adaptive step, including the incoming joint
ciphertext operator, every new twirled label, and every retained raw report. -/
theorem outerResidual_joint_reference_step {m : ℕ} {A R B : Type*}
    [Fintype A] [Fintype R] [Fintype B] [DecidableEq A]
    (G : Matrix (Word m × A) (Word m × A) ℂ)
    (M : Matrix (Word m × (R × B)) (Word m × A) ℂ) (hM : IsKrausContraction M)
    (Ω : Matrix A A ℂ) (hΩ : Ω.PosSemidef) :
    (∑ q : Key m, ∑ r : R, refMass Ω (retainedPauliResidual (M * G) q r)) ≤
      refMass (extendMeasuredReference m Ω) G := by
  simp only [refMass, ← Complex.re_sum, residual_trace_split, retainedReport_reference_trace]
  let ρ := extendMeasuredReference m Ω
  have hPos : (G * ρ * Gᴴ).PosSemidef :=
    (extendMeasuredReference_pos Ω hΩ).mul_mul_conjTranspose_same G
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ρ, extendMeasuredReference] using
    IsKrausContraction.trace_le M hM (G * ρ * Gᴴ) hPos

/-- Moving a fixed incoming operator through the honest change of coordinates
preserves its reference mass exactly. -/
theorem transported_reference_mass {A C : Type*} [Fintype A] [Fintype C] [DecidableEq C]
    (W : Matrix A C ℂ) (hW : Wᴴ * W = 1) (G : Matrix C C ℂ) (Ω : Matrix C C ℂ) :
    refMass (W * Ω * Wᴴ) (W * G * Wᴴ) = refMass Ω G := by
  unfold refMass
  have hComp :
      (W * G * Wᴴ) * (W * Ω * Wᴴ) * (W * G * Wᴴ)ᴴ =
        W * (G * Ω * Gᴴ) * Wᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = W * G * (Wᴴ * W) * Ω * (Wᴴ * W) * Gᴴ * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by simp only [hW, Matrix.mul_one, Matrix.mul_assoc]
  rw [hComp, Matrix.trace_mul_comm, ← Matrix.mul_assoc Wᴴ W (G * Ω * Gᴴ), hW, Matrix.one_mul]

/-- The adaptive reference step remains valid when the preceding joint residual
is transported through the actual honest gate and split. The transport witness
identifies the product reference in the new measured coordinates. -/
theorem outerResidual_joint_reference_transport {m : ℕ} {A R B C : Type*}
    [Fintype A] [Fintype R] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq C]
    (W : Matrix (Word m × A) C ℂ) (hW : Wᴴ * W = 1) (G : Matrix C C ℂ)
    (M : Matrix (Word m × (R × B)) (Word m × A) ℂ) (hM : IsKrausContraction M)
    (Ω : Matrix A A ℂ) (hΩ : Ω.PosSemidef) (Ω₀ : Matrix C C ℂ)
    (hRef : W * Ω₀ * Wᴴ = extendMeasuredReference m Ω) :
    (∑ q : Key m, ∑ r : R, refMass Ω (retainedPauliResidual (M * (W * G * Wᴴ)) q r)) ≤
      refMass Ω₀ G := by
  refine (outerResidual_joint_reference_step (W * G * Wᴴ) M hM Ω hΩ).trans_eq ?_
  rw [← hRef]
  exact transported_reference_mass W hW G Ω₀

/-- Summing over all complete adaptive outer histories preserves the initial
reference budget whenever each physical round satisfies its reference step. -/
theorem joint_outer_history_budget {I : Type*} [Fintype I] (mass : (h : ℕ) → (Fin h → I) → ℝ)
    (step : ∀ h (p : Fin h → I), (∑ i, mass (h + 1) (Fin.snoc p i)) ≤ mass h p)
    (h : ℕ) : (∑ p : Fin h → I, mass h p) ≤ mass 0 Fin.elim0 := by
  induction h with
  | zero =>
    simp only [Fintype.sum_unique]
    rw [Subsingleton.elim (default : Fin 0 → I) Fin.elim0]
  | succ h ih =>
    let e : ((Fin h → I) × I) ≃ (Fin (h + 1) → I) :=
      { toFun p := Fin.snoc p.1 p.2
        invFun p := (Fin.init p, p (Fin.last h))
        left_inv p := Prod.ext (Fin.init_snoc (α := fun _ => I) p.2 p.1)
          (Fin.snoc_last (α := fun _ => I) p.2 p.1)
        right_inv := Fin.snoc_init_self }
    rw [← Equiv.sum_comp e (mass (h + 1)), Fintype.sum_prod_type]
    exact (Finset.sum_le_sum (fun p _ => step h p)).trans ih

end QSampVerif.Distillation
