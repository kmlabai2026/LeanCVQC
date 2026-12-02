import Theorems.Lem_QSampVerif_CompiledRSPRigidity
import Theorems.Lem_QSampVerif_RoundEffects

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private theorem bornWeight_real_smul {A : Type*} [Fintype A] (r : ℝ) (ψ : A → ℂ) :
    bornWeight (r • ψ) = r ^ 2 * bornWeight ψ := by
  simp only [bornWeight, Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

/-- A report sign differs from its prescribed value by twice the projection
onto the disagreeing raw outcomes. The squared norm is four times their mass. -/
theorem RoundStep.responseSign_consistency {n : ℕ} (s : RoundStep n) (m : Str)
    (read : Str → Bool) (expected : Bool) (ψ : QState n) :
    let fixed : ℝ := if expected then -1 else 1
    let agrees (r : Str) := decide (read r = expected)
    bornWeight ((s.responseSign m read - fixed • (1 : Matrix (Qubits n) (Qubits n) ℂ)) *ᵥ ψ) =
      4 * bornWeight ((1 - s.responseEffect m agrees) *ᵥ ψ) := by
  have hTrue : (fun r => decide (read r = true)) = read := by funext r; cases read r <;> rfl
  have hFalse : (fun r => decide (read r = false)) = fun r => !read r := by funext r; cases read r <;> rfl
  cases expected
  · simp only [Bool.false_eq_true, if_false, one_smul, hFalse, s.responseEffect_compl]
    have hEq : s.responseSign m read - 1 = (-2 : ℝ) • (1 - (1 - s.responseEffect m read)) := by
      unfold RoundStep.responseSign
      module
    rw [hEq, Matrix.smul_mulVec, bornWeight_real_smul]
    norm_num
  · simp only [if_true, hTrue]
    have hEq : s.responseSign m read - (-1 : ℝ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) =
        (2 : ℝ) • (1 - s.responseEffect m read) := by
      unfold RoundStep.responseSign
      module
    rw [hEq, Matrix.smul_mulVec, bornWeight_real_smul]
    norm_num

/-- Coarsening a report to a derived bit can only reduce the consistency error. -/
theorem RoundStep.responseSign_label_consistency_le {n : ℕ} (s : RoundStep n) (m : Str)
    (label : Str) (read : Str → Bool) (ψ : QState n) :
    bornWeight ((1 - s.responseEffect m (fun r => decide (read r = read label))) *ᵥ ψ) ≤
      bornWeight ((1 - s.responseEffect m (fun r => decide (r = label))) *ᵥ ψ) := by
  rw [s.responseConsistency_sq, s.responseConsistency_sq]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : List.ofFn a = label
  · simp [ha]
  · simp only [ha, decide_false, Bool.not_false, if_true]
    split
    · exact le_rfl
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The information-theoretic part of the compiled cross-consistency comparison.
For each recorded label, the two signed observables are close on the retained
post-response state whenever the full label and the second sign are reliable. -/
theorem compiledConsistency_observable_le {n : ℕ} (A B : RoundStep n) (a b label : Str)
    (readA readB : Str → Bool) (ψ : QState n) :
    bornWeight ((A.responseSign a readA - B.responseSign b readB) *ᵥ ψ) ≤
      8 * bornWeight ((1 - A.responseEffect a (fun r => decide (r = label))) *ᵥ ψ) +
      8 * bornWeight ((1 - B.responseEffect b (fun r => decide (readB r = readA label))) *ᵥ ψ) := by
  let expected := readA label
  let sgn : ℝ := if expected then -1 else 1
  let I : Matrix (Qubits n) (Qubits n) ℂ := sgn • (1 : Matrix (Qubits n) (Qubits n) ℂ)
  let S₁ := A.responseSign a readA
  let S₂ := B.responseSign b readB
  have hSplit : (S₁ - S₂) *ᵥ ψ = ((S₁ - I) *ᵥ ψ) + -((S₂ - I) *ᵥ ψ) := by
    rw [← Matrix.neg_mulVec, ← Matrix.add_mulVec]
    congr 1
    abel
  have hNeg (v : QState n) : bornWeight (-v) = bornWeight v := by
    simp only [bornWeight, Pi.neg_apply, norm_neg]
  have hA := A.responseSign_consistency a readA expected ψ
  have hB := B.responseSign_consistency b readB expected ψ
  have h := bornWeight_add_le ((S₁ - I) *ᵥ ψ) (-((S₂ - I) *ᵥ ψ))
  rw [← hSplit, hNeg] at h
  change bornWeight ((S₁ - I) *ᵥ ψ) =
    4 * bornWeight ((1 - A.responseEffect a (fun r => decide (readA r = expected))) *ᵥ ψ) at hA
  change bornWeight ((S₂ - I) *ᵥ ψ) =
    4 * bornWeight ((1 - B.responseEffect b (fun r => decide (readB r = expected))) *ᵥ ψ) at hB
  rw [hA, hB] at h
  have hCoarse := A.responseSign_label_consistency_le a label readA ψ
  change bornWeight ((S₁ - S₂) *ᵥ ψ) ≤
      8 * bornWeight ((1 - A.responseEffect a (fun r => decide (r = label))) *ᵥ ψ) +
      8 * bornWeight ((1 - B.responseEffect b (fun r => decide (readB r = expected))) *ᵥ ψ)
  linarith

end QSampVerif
