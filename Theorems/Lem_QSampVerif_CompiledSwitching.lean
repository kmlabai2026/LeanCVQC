import Theorems.Lem_QSampVerif_CompiledConsistency

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def answerSign (b : Bool) : ℂ := if b then -1 else 1

theorem answerSign_xor (x y : Bool) : answerSign (xor x y) = answerSign x * answerSign y := by
  cases x <;> cases y <;> norm_num [answerSign]

theorem bornWeight_answerSign {A : Type*} [Fintype A] (b : Bool) (ψ : A → ℂ) :
    bornWeight (answerSign b • ψ) = bornWeight ψ := by
  cases b <;> simp [answerSign, bornWeight, Pi.smul_apply, smul_eq_mul]

theorem bornWeight_sub_le {A : Type*} [Fintype A] (u v : A → ℂ) :
    bornWeight (u - v) ≤ 2 * bornWeight u + 2 * bornWeight v := by
  simpa only [sub_eq_add_neg, show bornWeight (-v) = bornWeight v by simp [bornWeight, Pi.neg_apply, norm_neg]]
    using bornWeight_add_le u (-v)

/-- On a branch whose answer approximately diagonalizes `U`, the effect of
placing `U` on the right is controlled by the original mass and the branch defect. -/
theorem switching_branch {A B : Type*} [Fintype A] [Fintype B]
    (T : (A → ℂ) →ₗ[ℂ] (B → ℂ)) (U : (A → ℂ) → (A → ℂ)) (ψ : A → ℂ) (b : Bool)
    (M : ℝ) (hNorm : ∀ v, bornWeight (T v) ≤ M * bornWeight v) :
    let d := bornWeight (U ψ - answerSign b • ψ)
    bornWeight (T (U ψ)) ≤ 2 * bornWeight (T ψ) + 2 * M * d ∧
      bornWeight (T ψ) ≤ 2 * bornWeight (T (U ψ)) + 2 * M * d := by
  let v := U ψ - answerSign b • ψ
  have hSub : T v = T (U ψ) - answerSign b • T ψ := by simp [v]
  have hLeft : T (U ψ) = answerSign b • T ψ + T v := by rw [hSub]; abel
  have hRight : answerSign b • T ψ = T (U ψ) - T v := by rw [hSub]; abel
  have hV := hNorm v
  have h₀ := bornWeight_add_le (answerSign b • T ψ) (T v)
  have h₁ := bornWeight_sub_le (T (U ψ)) (T v)
  rw [← hLeft, bornWeight_answerSign] at h₀
  rw [← hRight, bornWeight_answerSign] at h₁
  exact ⟨by linarith, by linarith⟩

/-- The two state switches used by the compiled Clifford proof compare only
averaged second moments. The answer signs enter solely through the consistency defect. -/
theorem compiled_switching {A B R Q : Type*} [Fintype A] [Fintype B] [Fintype R] [Fintype Q]
    (weight : Q → ℝ) (hWeight : ∀ q, 0 ≤ weight q)
    (T : Q → (A → ℂ) →ₗ[ℂ] (B → ℂ)) (U : Q → (A → ℂ) → (A → ℂ))
    (matched : Q → R → A → ℂ) (target : R → A → ℂ) (answer : Q → R → Bool)
    (M ε η₀ η₁ : ℝ) (hM : 0 ≤ M) (hNorm : ∀ q v, bornWeight (T q v) ≤ M * bornWeight v)
    (hDefect : (∑ q, weight q * ∑ r, bornWeight (U q (matched q r) - answerSign (answer q r) • matched q r)) ≤ ε)
    (hPlain : |(∑ q, weight q * ∑ r, bornWeight (T q (matched q r))) -
      (∑ q, weight q * ∑ r, bornWeight (T q (target r)))| ≤ η₀)
    (hMoved : |(∑ q, weight q * ∑ r, bornWeight (T q (U q (matched q r)))) -
      (∑ q, weight q * ∑ r, bornWeight (T q (U q (target r))))| ≤ η₁) :
    (∑ q, weight q * ∑ r, bornWeight (T q (U q (target r)))) ≤
      2 * (∑ q, weight q * ∑ r, bornWeight (T q (target r))) + 2 * M * ε + 2 * η₀ + η₁ ∧
    (∑ q, weight q * ∑ r, bornWeight (T q (target r))) ≤
      2 * (∑ q, weight q * ∑ r, bornWeight (T q (U q (target r)))) + 2 * M * ε + η₀ + 2 * η₁ := by
  let total (f : Q → R → ℝ) : ℝ := ∑ q, weight q * ∑ r, f q r
  have hTotal (f g d : Q → R → ℝ) (h : ∀ q r, f q r ≤ 2 * g q r + 2 * M * d q r) :
      total f ≤ 2 * total g + 2 * M * total d := by
    calc
      _ ≤ total (fun q r => 2 * g q r + 2 * M * d q r) :=
        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => h q r) (hWeight q)
      _ = _ := by
        simp only [total, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        congr 1 <;> refine Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun r _ => ?_)) <;> ring
  have hBranch (q : Q) (r : R) := switching_branch (T q) (U q) (matched q r) (answer q r) M (hNorm q)
  have hMove := hTotal _ _ _ fun q r => (hBranch q r).1
  have hStay := hTotal _ _ _ fun q r => (hBranch q r).2
  have hErr := mul_le_mul_of_nonneg_left hDefect (show 0 ≤ 2 * M by positivity)
  obtain ⟨hP₀, hP₁⟩ := abs_le.mp hPlain
  obtain ⟨hU₀, hU₁⟩ := abs_le.mp hMoved
  dsimp only [total] at hMove hStay
  constructor <;> linarith

/-- The signed defect is exactly four times the measured disagreement mass. -/
theorem RoundStep.responseSign_bit_branch_defect {n : ℕ} (B : RoundStep n) (msg : Str) (expected : Bool)
    (read : Str → Bool) (φ : QState n) :
    bornWeight (B.responseSign msg read *ᵥ φ - answerSign expected • φ) =
      4 * bornWeight ((1 - B.responseEffect msg (fun s => decide (read s = expected))) *ᵥ φ) := by
  have hs := B.responseSign_consistency msg read expected φ
  dsimp only at hs
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hs
  have hScale : ((if expected then (-1 : ℝ) else 1) • φ) = answerSign expected • φ := by
    cases expected <;> simp [answerSign]
  rwa [hScale] at hs

/-- The exact measured label error bounds every derived parity eigenvector
defect, with the same bound for every choice of parity mask. -/
theorem RoundStep.responseSign_branch_defect {n : ℕ} (B : RoundStep n) (msg label : Str) (read : Str → Bool)
    (φ : QState n) :
    bornWeight (B.responseSign msg read *ᵥ φ - answerSign (read label) • φ) ≤
      4 * bornWeight ((1 - B.responseEffect msg (fun s => decide (s = label))) *ᵥ φ) := by
  rw [B.responseSign_bit_branch_defect]
  exact mul_le_mul_of_nonneg_left (B.responseSign_label_consistency_le msg label read φ) (by norm_num)

end QSampVerif
