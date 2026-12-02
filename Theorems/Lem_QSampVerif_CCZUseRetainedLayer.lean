import Theorems.Lem_QSampVerif_CCZUseTensorFactor
import Theorems.Lem_QSampVerif_FactorizableAttack

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open scoped Matrix Classical Kronecker

/-- Entry of a local retained instrument. The index enumerates hidden consumed
keys or local Kraus labels, after fixing the physical and decoded records. -/
def localUseKernel {I H A B : Type*} [Fintype H] (K : I → H → Matrix B A ℂ)
    (i : I) (u v : B) (x y : A) : ℂ :=
  ∑ z, K i z u x * star (K i z v y)

/-- The disjoint injections' accepted maps at one complete transcript.
The full input may include cross-coordinate entanglement. -/
noncomputable def retainedUseDensity {I H A B : Type*} [Fintype I] [Fintype H] [Fintype A]
    (K : I → H → Matrix B A ℂ) (ρ : Matrix (I → A) (I → A) ℂ) :
    Matrix (I → B) (I → B) ℂ :=
  ∑ z : I → H, tensorCopyKraus K z * ρ * (tensorCopyKraus K z)ᴴ

/-- Independent consumed-key sums factor entrywise, even on an arbitrary entangled
input density. This permits local raw-record identities to replace an entire layer. -/
theorem retainedUseDensity_entries {I H A B : Type*} [Fintype I] [Fintype H] [Fintype A]
    (K : I → H → Matrix B A ℂ) (ρ : Matrix (I → A) (I → A) ℂ) (u v : I → B) :
    retainedUseDensity K ρ u v = ∑ x : I → A, ∑ y : I → A,
      (∏ i, localUseKernel K i (u i) (v i) (x i) (y i)) * ρ x y := by
  classical
  unfold retainedUseDensity
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    tensorCopyKraus, Matrix.of_apply, star_prod, Finset.sum_mul, localUseKernel]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  have h (x : I → A) :
      (∑ z : I → H, ((∏ i, K i (z i) (u i) (x i)) * ρ x y) *
        ∏ i, star (K i (z i) (v i) (y i))) =
        (∏ i, ∑ z : H, K i z (u i) (x i) * star (K i z (v i) (y i))) * ρ x y := by
    rw [Fintype.prod_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.prod_mul_distrib]
    ring
  simp only [h]

/-- The product instrument while retaining untouched prover memory or quantum reference. -/
noncomputable def retainedUseDensityReference {I H A B R : Type*}
    [Fintype I] [Fintype H] [Fintype A] [Fintype R] [DecidableEq R]
    (K : I → H → Matrix B A ℂ) (ρ : Matrix ((I → A) × R) ((I → A) × R) ℂ) :
    Matrix ((I → B) × R) ((I → B) × R) ℂ :=
  ∑ z : I → H, let M := tensorCopyKraus K z ⊗ₖ (1 : Matrix R R ℂ)
    M * ρ * Mᴴ

theorem retainedUseDensityReference_entry {I H A B R : Type*}
    [Fintype I] [Fintype H] [Fintype A] [Fintype R] [DecidableEq R]
    (K : I → H → Matrix B A ℂ) (ρ : Matrix ((I → A) × R) ((I → A) × R) ℂ)
    (u v : I → B) (r s : R) :
    retainedUseDensityReference K ρ (u,r) (v,s) =
      retainedUseDensity K (Matrix.of fun x y => ρ (x,r) (y,s)) u v := by
  simp only [retainedUseDensityReference, retainedUseDensity, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro z _
  let M := tensorCopyKraus K z
  change (((M ⊗ₖ (1 : Matrix R R ℂ)) * ρ) * (M ⊗ₖ (1 : Matrix R R ℂ))ᴴ) (u,r) (v,s) =
    (M * (Matrix.of fun x y => ρ (x,r) (y,s)) * Mᴴ) u v
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.of_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, if_true, ite_mul, zero_mul]

/-- The same single residual, with arbitrary access to the untouched reference, can
consume the complete ciphertext and every raw record after the local comparisons. -/
theorem retainedUseDensityReference_keepReports {Report Label I H J A B R C : Type*}
    [Fintype Label] [Fintype I] [DecidableEq I] [Fintype H] [Fintype J] [Fintype A] [Fintype B] [Fintype R] [DecidableEq R]
    (actual : Report → Label → I → H → Matrix B A ℂ)
    (ideal : Report → Label → I → J → Matrix B A ℂ)
    (w : Report → Label → I → ℂ) (residual : Report → Matrix C ((I → B) × R) ℂ)
    (h : ∀ a b i u v x y,
      localUseKernel (actual a b) i u v x y = w a b i * localUseKernel (ideal a b) i u v x y)
    (ρ : Matrix ((I → A) × R) ((I → A) × R) ℂ) (a : Report) :
    (∑ b, residual a * retainedUseDensityReference (actual a b) ρ * (residual a)ᴴ) =
      ∑ b, (∏ i, w a b i) • (residual a * retainedUseDensityReference (ideal a b) ρ * (residual a)ᴴ) := by
  apply Finset.sum_congr rfl
  intro b _
  have hDensity : retainedUseDensityReference (actual a b) ρ =
      (∏ i, w a b i) • retainedUseDensityReference (ideal a b) ρ := by
    ext ⟨u,r⟩ ⟨v,s⟩
    simp only [retainedUseDensityReference_entry, retainedUseDensity_entries,
      Matrix.smul_apply, smul_eq_mul, h, Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]
  rw [hDensity, Matrix.mul_smul, Matrix.smul_mul]

/-- Retain the actual local family at the distinguished coordinate. -/
def keepBadUse {I K : Type*} [DecidableEq I] (bad : I) (actual honest : I → K) (i : I) : K :=
  if i = bad then actual i else honest i

/-- The clean coordinates supply scalar weights; the faulty coordinate is retained as an operator. -/
noncomputable def oneBadUseWeight {I : Type*} [DecidableEq I]
    (bad : I) (passes : I → Prop) (w : I → ℂ) (i : I) : ℂ :=
  if i = bad then 1 else if passes i then w i else 0

/-- The single distinguished coordinate contributes unit weight before its fault is analyzed. -/
theorem oneBad_use_weight {I : Type*} [Fintype I] [DecidableEq I]
    (bad : I) (passes : I → Prop) (w : I → ℂ) :
    (∏ i, oneBadUseWeight bad passes w i) =
      if ∀ i, i ≠ bad → passes i then ∏ i ∈ (Finset.univ : Finset I).erase bad, w i else 0 := by
  unfold oneBadUseWeight
  by_cases hb : ∀ i, i ≠ bad → passes i
  · rw [if_pos hb, ← Finset.mul_prod_erase _ _ (Finset.mem_univ bad)]
    simp only [if_true, one_mul]
    apply Finset.prod_congr rfl
    intro i hi
    have hi' := (Finset.mem_erase.mp hi).1
    simp only [hi', if_false, hb i hi', if_true]
  · rw [if_neg hb]
    push Not at hb
    obtain ⟨i, hi, hf⟩ := hb
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hf])

/-- At each raw record, replace all clean local accepted maps while preserving the
faulty map and the original global ciphertext residual. Use `I := Fin 14` for the CCZ layer. -/
theorem retainedUseDensityReference_keepBad {Report Label I H A B R C : Type*}
    [Fintype Label] [Fintype I] [DecidableEq I] [Fintype H] [Fintype A] [Fintype B]
    [Fintype R] [DecidableEq R]
    (actual honest : Report → Label → I → H → Matrix B A ℂ)
    (bad : I) (passes : Report → Label → I → Prop) (w : Report → Label → I → ℂ)
    (residual : Report → Matrix C ((I → B) × R) ℂ)
    (h : ∀ a b i, i ≠ bad → ∀ u v x y,
      localUseKernel (actual a b) i u v x y =
        if passes a b i then w a b i * localUseKernel (honest a b) i u v x y else 0)
    (ρ : Matrix ((I → A) × R) ((I → A) × R) ℂ) (a : Report) :
    (∑ b, residual a * retainedUseDensityReference (actual a b) ρ * (residual a)ᴴ) =
      ∑ b, (∏ i, oneBadUseWeight bad (passes a b) (w a b) i) •
        (residual a * retainedUseDensityReference (keepBadUse bad (actual a b) (honest a b)) ρ *
          (residual a)ᴴ) := by
  apply retainedUseDensityReference_keepReports actual
    (fun a b => keepBadUse bad (actual a b) (honest a b))
    (fun a b => oneBadUseWeight bad (passes a b) (w a b)) residual _ ρ a
  intro a b i u v x y
  by_cases hi : i = bad
  · simp only [localUseKernel, keepBadUse, oneBadUseWeight, hi, if_true, one_mul]
  · rw [h a b i hi]
    by_cases hp : passes a b i <;>
      simp only [localUseKernel, keepBadUse, oneBadUseWeight, hi, hp, if_false, if_true, zero_mul]

end QSampVerif.CCZInjection
