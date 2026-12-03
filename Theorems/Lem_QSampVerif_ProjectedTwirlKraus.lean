import Theorems.Lem_QSampVerif_SourceInstrumentComposition

set_option autoImplicit false

namespace QAlgorithms

open scoped Matrix

/-- A fixed reference instrument, then a random unitary, then an orthogonal
outcome projection. The unitary coins and reference record remain incoherent. -/
def projectedTwirlOperator {A B V C R : Type*} [Fintype B]
    (c : ℂ) (P : V → Matrix B B ℂ) (U : C → Matrix B B ℂ) (K : R → Matrix B A ℂ)
    (v : V) (p : C × R) : Matrix B A ℂ :=
  c • (P v * (U p.1 * K p.2))

variable {A B V C R : Type*} [Fintype A] [Fintype B] [Fintype V] [Fintype C] [Fintype R]
  [DecidableEq A] [DecidableEq B]

private theorem sum_projectedTwirlOperator_gram
    (c : ℂ) (P : V → Matrix B B ℂ) (U : C → Matrix B B ℂ) (K : R → Matrix B A ℂ)
    (hP : ∀ v, (P v)ᴴ = P v) (hP₂ : ∀ v, P v * P v = P v)
    (hTotal : ∑ v, P v = 1) (hU : ∀ j, (U j)ᴴ * U j = 1) (p : C × R) :
    (∑ v, (projectedTwirlOperator c P U K v p)ᴴ * projectedTwirlOperator c P U K v p) =
      (star c * c) • ((K p.2)ᴴ * K p.2) := by
  let T := U p.1 * K p.2
  have hTerm (v : V) : (projectedTwirlOperator c P U K v p)ᴴ * projectedTwirlOperator c P U K v p =
      (star c * c) • (Tᴴ * P v * T) := by
    change (c • (P v * T))ᴴ * (c • (P v * T)) = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hP, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.mul_assoc _ (P v), ← Matrix.mul_assoc (P v) (P v), hP₂, ← Matrix.mul_assoc]
  simp only [hTerm, ← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hTotal, Matrix.mul_one]
  congr 1
  simp only [T, Matrix.conjTranspose_mul, Matrix.mul_assoc (K p.2)ᴴ, ← Matrix.mul_assoc (U p.1)ᴴ (U p.1),
    hU, Matrix.one_mul]

/-- Complete projections and normalized unitary coins preserve the normalized
reference Kraus family. -/
theorem projectedTwirlOperator_krausFamily
    (c : ℂ) (P : V → Matrix B B ℂ) (U : C → Matrix B B ℂ) (K : R → Matrix B A ℂ)
    (hP : ∀ v, (P v)ᴴ = P v) (hP₂ : ∀ v, P v * P v = P v)
    (hTotal : ∑ v, P v = 1) (hU : ∀ j, (U j)ᴴ * U j = 1) (hK : IsKrausFamily K)
    (hCoin : (Fintype.card C : ℂ) * (star c * c) = 1) :
    IsKrausFamily (fun p : V × (C × R) => projectedTwirlOperator c P U K p.1 p.2) := by
  unfold IsKrausFamily at hK ⊢
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [sum_projectedTwirlOperator_gram c P U K hP hP₂ hTotal hU]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.smul_sum, hK, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm (star c * c), hCoin, one_smul]

/-- The exact channel law on a given projected answer, on every input density
operator and before any classical acceptance conditions. -/
theorem projectedTwirlOperator_apply
    (c : ℂ) (P : V → Matrix B B ℂ) (U : C → Matrix B B ℂ) (K : R → Matrix B A ℂ)
    (hP : ∀ v, (P v)ᴴ = P v) (v : V) (ρ : Matrix A A ℂ) :
    krausApply (projectedTwirlOperator c P U K v) ρ =
      P v * ((star c * c) • ∑ j, U j * krausApply K ρ * (U j)ᴴ) * P v := by
  have hOne (j : C) (r : R) :
      projectedTwirlOperator c P U K v (j, r) * ρ * (projectedTwirlOperator c P U K v (j, r))ᴴ =
        (star c * c) • (P v * (U j * (K r * ρ * (K r)ᴴ) * (U j)ᴴ) * P v) := by
    simp only [projectedTwirlOperator, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hP,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mul_comm c (star c)]
  unfold krausApply
  rw [Fintype.sum_prod_type]
  simp only [hOne, ← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]

end QAlgorithms
