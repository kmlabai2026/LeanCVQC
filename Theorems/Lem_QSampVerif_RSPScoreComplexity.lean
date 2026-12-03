import Theorems.Lem_QSampVerif_RSPScoreDecision
import Theorems.Lem_QSampVerif_UnaryTupleArithmetic

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity
open UnaryTupleArithmetic

private theorem squareProgram {k : ℕ} {p : (Fin k → ℕ) → ℕ} (h : HasProgram p) :
    HasProgram (fun a => p a ^ 2) := by
  simpa only [pow_two] using UnaryTupleArithmetic.mul h h

theorem rspScoreDecisionOfCounts_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ P N d tests wins : ℕ,
      f (tup [unary P, unary N, unary d, unary tests, unary wins]) =
        unary (rspScoreDecisionOfCounts P N d tests wins).toNat := by
  let left (a : Fin 5 → ℕ) := 8 * a 0 * a 3
  let addends (a : Fin 5 → ℕ) := 192 * a 0 * a 4 + 24 * a 2 ^ 2 * a 1
  let offset (a : Fin 5 → ℕ) := 176 * a 0 * a 3
  have hLeft : HasProgram left := mul (mul (constant 8) (argument 0)) (argument 3)
  have hAddends : HasProgram addends := add
    (mul (mul (constant 192) (argument 0)) (argument 4))
    (mul (mul (constant 24) (squareProgram (argument 2))) (argument 1))
  have hOffset : HasProgram offset := mul (mul (constant 176) (argument 0)) (argument 3)
  have hDecision : HasProgram (fun a : Fin 5 → ℕ =>
      if addends a < offset a then 0
      else if (addends a - offset a) ^ 2 < 2 * left a ^ 2 then 0 else 1) :=
    ifLt hAddends hOffset (constant 0)
      (ifLt (squareProgram (sub hAddends hOffset)) (mul (constant 2) (squareProgram hLeft))
        (constant 0) (constant 1))
  obtain ⟨f, hf, hSpec⟩ := hDecision
  refine ⟨f, hf, fun P N d tests wins => ?_⟩
  let a : Fin 5 → ℕ := ![P, N, d, tests, wins]
  have hInput : input a = tup [unary P, unary N, unary d, unary tests, unary wins] := by rfl
  rw [← hInput, hSpec]
  apply congrArg unary
  change (if 192 * P * wins + 24 * d ^ 2 * N < 176 * P * tests then 0
      else if (192 * P * wins + 24 * d ^ 2 * N - 176 * P * tests) ^ 2 < 2 * (8 * P * tests) ^ 2
      then 0 else 1) = (rspScoreDecisionOfCounts P N d tests wins).toNat
  unfold rspScoreDecisionOfCounts
  split_ifs with h₀ h₁
  · have h : ¬176 * P * tests ≤ 192 * P * wins + 24 * d ^ 2 * N := Nat.not_le_of_gt h₀
    simp [h]
  · have h : ¬2 * (8 * P * tests) ^ 2 ≤ (192 * P * wins + 24 * d ^ 2 * N - 176 * P * tests) ^ 2 :=
      Nat.not_le_of_gt h₁
    simp [h, h₁]
  · simp [h₁, Nat.le_of_not_gt h₀, Nat.le_of_not_gt h₁]

end QSampVerif
