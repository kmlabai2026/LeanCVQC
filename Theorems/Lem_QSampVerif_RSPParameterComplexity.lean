import Theorems.Lem_QSampVerif_RSPVerifierPrefix
import Theorems.Lem_QSampVerif_UnaryVariableDivision

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity UnaryTupleArithmetic

private theorem powerProgram {k : ℕ} {f : (Fin k → ℕ) → ℕ} (h : HasProgram f) (n : ℕ) :
    HasProgram (fun a => f a ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (constant 1 : HasProgram (fun _ : Fin k → ℕ => 1))
  | succ n ih => simpa only [pow_succ] using mul ih h

theorem rspCalibrationNumerator_program :
    HasProgram (fun a : Fin 3 → ℕ => rspCalibrationNumerator (a 0) (a 1) (a 2)) :=
  mul (argument 0) (sub (mul (constant (2 * rspCalibrationScale)) (powerProgram (argument 1) 2))
    (powerProgram (argument 2) 2))

theorem rspKeepNumerator_program :
    HasProgram (fun a : Fin 3 → ℕ => rspKeepNumerator (a 1) (a 2)) :=
  mul (argument 1) (powerProgram (argument 2) 3)

theorem rspKeepDenominator_program :
    HasProgram (fun a : Fin 3 → ℕ => rspKeepDenominator (a 0) (a 1) (a 2)) :=
  powerProgram rspCalibrationNumerator_program 2

theorem rspAttemptCount_program :
    HasProgram (fun a : Fin 3 → ℕ => rspAttemptCount (a 0) (a 1) (a 2)) := by
  let den (a : Fin 3 → ℕ) := (a 2)^3
  have hDen : HasProgram den := powerProgram (argument 2) 3
  have hNumerator := mul (constant 4) (powerProgram rspCalibrationNumerator_program 2)
  have h := UnaryVariableDivision.div (sub (add hNumerator hDen) (constant 1)) hDen
  simpa only [rspAttemptCount, Nat.ceilDiv_eq_add_pred_div, rspKeepDenominator, den] using h

theorem rspAttemptRounds_program :
    HasProgram (fun a : Fin 3 → ℕ => 2 * rspAttemptCount (a 0) (a 1) (a 2) + 1) :=
  add (mul (constant 2) rspAttemptCount_program) (constant 1)

theorem rspGenCoinWidth_program {S : QFHEScheme} (hS : S.Efficient) {k : ℕ}
    {κ depth : (Fin k → ℕ) → ℕ} (hκ : HasProgram κ) (hDepth : HasProgram depth) :
    HasProgram (fun a => S.genCoins (κ a) (depth a)) := by
  obtain ⟨_, _, ⟨gen, hGen, hGenEq⟩, _⟩ := hS
  have hG : HasProgram (fun a : Fin 2 → ℕ => S.genCoins (a 0) (a 1)) := by
    refine ⟨gen, hGen, ?_⟩
    intro a
    change gen (tup [unary (a 0), unary (a 1)]) = _
    exact hGenEq _ _
  apply reindex hG (![κ, depth] : Fin 2 → (Fin k → ℕ) → ℕ)
  intro i
  fin_cases i
  · exact hκ
  · exact hDepth

theorem rspEncCoinWidth_program {S : QFHEScheme} (hS : S.Efficient) {k : ℕ}
    {κ : (Fin k → ℕ) → ℕ} (hκ : HasProgram κ) :
    HasProgram (fun a => S.encCoins (κ a) (Question.frameWidth 9)) := by
  obtain ⟨_, _, _, ⟨enc, hEnc, hEncEq⟩, _⟩ := hS
  have hE : HasProgram (fun a : Fin 2 → ℕ => S.encCoins (a 0) (a 1)) := by
    refine ⟨enc, hEnc, ?_⟩
    intro a
    change enc (tup [unary (a 0), unary (a 1)]) = _
    exact hEncEq _ _
  apply reindex hE (![κ, fun _ => Question.frameWidth 9] : Fin 2 → (Fin k → ℕ) → ℕ)
  intro i
  fin_cases i
  · exact hκ
  · exact constant _

theorem rspAttemptCoinWidth_program {S : QFHEScheme} (hS : S.Efficient) :
    HasProgram (fun a : Fin 3 → ℕ => rspAttemptCoinWidth S (a 0) (a 1) (a 2)) := by
  have hGenProgram : HasProgram (fun a : Fin 3 → ℕ => S.genCoins (a 0) (a 1)) :=
    rspGenCoinWidth_program hS (argument 0) (argument 1)
  have hEncProgram : HasProgram (fun a : Fin 3 → ℕ => S.encCoins (a 0) (Question.frameWidth 9)) :=
    rspEncCoinWidth_program hS (argument 0)
  have hBits : HasProgram (fun a : Fin 3 → ℕ => a 2) := argument 2
  have hTag : HasProgram (fun a : Fin 3 → ℕ => tagSampleBits (a 2)) := add hBits (constant 19)
  exact add (add (add (add (add hBits (add hBits (constant 120))) hTag) (constant 2)) hGenProgram) hEncProgram

/-- The complete tape length and the source round count each have uniform
polynomial-time arithmetic on their original public unary parameters. -/
theorem rspSourceCoinLen_program {S : QFHEScheme} (hS : S.Efficient) :
    HasProgram (fun a : Fin 6 → ℕ =>
      rspAttemptCount (a 0) (a 1) (a 2) * rspAttemptCoinWidth S (a 3) (a 4) (a 5)) := by
  let counts : Fin 3 → (Fin 6 → ℕ) → ℕ := ![fun a => a 0, fun a => a 1, fun a => a 2]
  let sizes : Fin 3 → (Fin 6 → ℕ) → ℕ := ![fun a => a 3, fun a => a 4, fun a => a 5]
  have hCounts (i : Fin 3) : HasProgram (counts i) := by
    fin_cases i
    · exact argument 0
    · exact argument 1
    · exact argument 2
  have hSizes (i : Fin 3) : HasProgram (sizes i) := by
    fin_cases i
    · exact argument 3
    · exact argument 4
    · exact argument 5
  exact mul (reindex rspAttemptCount_program counts hCounts)
    (reindex (rspAttemptCoinWidth_program hS) sizes hSizes)

end QSampVerif.HNTest
