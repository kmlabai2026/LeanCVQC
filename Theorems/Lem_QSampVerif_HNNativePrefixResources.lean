import Theorems.Lem_QSampVerif_HNNativePrefixDriftSubexponential

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeIndependentPrefixes

/-- The prefix's actual widths, instructions, and the following two response
rounds, before independent replication. -/
def sourcePrefixBudget {k d : ℕ} (first B : RoundStep k) (program : Layered d) : ℕ :=
  d + k + first.inW.length + first.outW.length + B.outW.length +
    numInstr first.circ + numInstr B.circ + numInstr program + 3

/-- The no-advice common-event preparation has linear overhead in the number
of copies, counting its concrete selectors and every circuit instruction. -/
theorem nativePrefixLocalSize_le {k d : ℕ} (reps : ℕ) (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) (program : Layered d) (first B : RoundStep k) :
    let ℒ := onBanks reps payload event hSep
    let input := fallbackWire ℒ
    let A := placeSourceRound input first
    let C := placeSourceRound input B
    let prep := circuit ℒ program
    sourceLocalSize A C prep (mixedRigidityGateBudget C) (conjugationGateBudget C) ≤
      66200 * (reps + 1) * sourcePrefixBudget first B program := by
  dsimp only
  let ℒ := onBanks reps payload event hSep
  let input := fallbackWire ℒ
  let A := placeSourceRound input first
  let C := placeSourceRound input B
  let T := sourcePrefixBudget first B program
  let R := (reps + 1) * T
  have hWidth : width reps k d ≤ R := by
    unfold R T
    have hm := Nat.mul_le_mul_left reps (show d + 2 ≤ sourcePrefixBudget first B program by unfold sourcePrefixBudget; omega)
    have hK : k + 1 ≤ sourcePrefixBudget first B program := by unfold sourcePrefixBudget; omega
    unfold width
    rw [Nat.add_mul, one_mul]
    rw [Nat.mul_add reps] at hm
    omega
  have hPrep : numInstr (circuit ℒ program) ≤ 78 * R := by
    rw [circuit_numInstr]
    have ht : numInstr program + 78 + k * 39 ≤ 78 * T := by
      unfold T sourcePrefixBudget
      omega
    calc
      _ ≤ reps * (78 * T) := Nat.mul_le_mul_left _ ht
      _ = 78 * (reps * T) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hRounds : A.inW.length + A.outW.length + numInstr A.circ + numInstr C.circ + C.outW.length ≤ R := by
    simp only [A, C, placeSourceRound, List.length_map, NativeRoutedLookup.embedCircuit_numInstr]
    have hBase : first.inW.length + first.outW.length + numInstr first.circ + numInstr B.circ + B.outW.length ≤ T := by
      unfold T sourcePrefixBudget
      omega
    exact hBase.trans (Nat.le_mul_of_pos_left T (by omega))
  have hPos : 0 < R := by unfold R T sourcePrefixBudget; positivity
  have hSize := sourceAttemptLocalSize_le A C (circuit ℒ program)
  have hSum : width reps k d + A.inW.length + A.outW.length + numInstr A.circ + numInstr C.circ +
      C.outW.length + numInstr (circuit ℒ program) ≤ 80 * R := by omega
  calc
    _ ≤ _ := hSize
    _ ≤ 825 * (80 * R) + 138 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hSum) _
    _ ≤ _ := by
      rw [show 66200 * (reps + 1) * sourcePrefixBudget first B program = 66200 * R by unfold R T; ring]
      omega

/-- Quadratic exponential prefix resources stay on the same scale after
choosing the actual number of repetitions for common-event conditioning. -/
theorem nativeExponentialPrefixLocalSize_le {k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) (program : Layered d) (first B : RoundStep k)
    (μ : ℕ) (hμ : 1 ≤ μ) (simulation eventExponent lossExponent : ℝ)
    (hEvent : 0 ≤ eventExponent) (hLoss : 0 ≤ lossExponent)
    (hBudget : (sourcePrefixBudget first B program : ℝ) ≤ Real.exp (simulation * (μ : ℝ)^2)) :
    let γ := Real.exp (-(eventExponent * (μ : ℝ)^2))
    let ζ := Real.exp (-(lossExponent * (μ : ℝ)^2))
    let reps := sourceRepeatCount γ ζ
    let ℒ := onBanks reps payload event hSep
    let input := fallbackWire ℒ
    let A := placeSourceRound input first
    let C := placeSourceRound input B
    let prep := circuit ℒ program
    (sourceLocalSize A C prep (mixedRigidityGateBudget C) (conjugationGateBudget C) : ℝ) ≤
      Real.exp ((simulation + eventExponent + lossExponent + 66201) * (μ : ℝ)^2) := by
  let γ := Real.exp (-(eventExponent * (μ : ℝ)^2))
  let ζ := Real.exp (-(lossExponent * (μ : ℝ)^2))
  let reps := sourceRepeatCount γ ζ
  let T := sourcePrefixBudget first B program
  have hμR : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hSq : (1 : ℝ) ≤ (μ : ℝ)^2 := by nlinarith
  have hRep := sourceRepeatCount_le_exp eventExponent lossExponent ((μ : ℝ)^2)
    hEvent hLoss (sq_nonneg (μ : ℝ))
  have hOne : (1 : ℝ) ≤ Real.exp ((eventExponent + lossExponent) * (μ : ℝ)^2) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  have hTwo : (2 : ℝ) ≤ Real.exp ((μ : ℝ)^2) :=
    (show (2 : ℝ) ≤ (μ : ℝ)^2 + 1 by linarith).trans (Real.add_one_le_exp _)
  have hReps : (reps : ℝ) + 1 ≤ Real.exp ((eventExponent + lossExponent + 1) * (μ : ℝ)^2) := calc
    _ ≤ 2 * Real.exp ((eventExponent + lossExponent) * (μ : ℝ)^2) := by linarith only [hOne, hRep]
    _ ≤ Real.exp ((μ : ℝ)^2) * Real.exp ((eventExponent + lossExponent) * (μ : ℝ)^2) :=
      mul_le_mul_of_nonneg_right hTwo (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hConstant : (66200 : ℝ) ≤ Real.exp (66200 * (μ : ℝ)^2) :=
    (show (66200 : ℝ) ≤ 66200 * (μ : ℝ)^2 + 1 by linarith).trans (Real.add_one_le_exp _)
  have hp := nativePrefixLocalSize_le reps payload event hSep program first B
  dsimp only
  calc
    _ ≤ (66200 : ℝ) * ((reps : ℝ) + 1) * (T : ℝ) := by exact_mod_cast hp
    _ ≤ Real.exp (66200 * (μ : ℝ)^2) * Real.exp ((eventExponent + lossExponent + 1) * (μ : ℝ)^2) *
        Real.exp (simulation * (μ : ℝ)^2) := by
      gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

end QSampVerif.HNTest.NativeLabel
