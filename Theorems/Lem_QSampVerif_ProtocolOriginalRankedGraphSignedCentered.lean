import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphCentered

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout
open scoped Classical

noncomputable section

private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := Fin (protocolPreparationJobs lam C).length
private abbrev Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)
private abbrev Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length

/-- The original ranked signed mean combines the high graph event
charged on the two actual diagonals with the low polarized native
forest bound, retaining the original exponent and coefficient. -/
theorem originalRankedGraphSigned_centered {R : Type*} [Fintype R] (lam : ℕ) (C : TargetCircuit)
    (row : Roster lam C → R → Output lam C → ℂ) (weight : R → ℝ)
    (high : Jobs lam C → Roster lam C → R → Bool) (d J M distance : ℕ) (h left right : ℝ) :
    let ideal (z : Output lam C) := ((compiledTargetCircuit lam C).outputDist z : ℂ)
    let graphHigh := originalRankedGraphPositiveMean lam C row weight (originalRankedGraphPositiveHigh high)
    let graphLow := originalRankedGraphPositiveMean lam C row weight (fun x r => !(originalRankedGraphPositiveHigh high x r))
    let Y := originalRankedGraphPositiveMean lam C row weight (fun _ _ => true)
    acceptedL1 (centerAccepted ideal graphHigh) ≤ 2*((2*J*Real.exp (-h/16))*Real.sqrt (left*right)) →
    acceptedL1 (centerAccepted ideal graphLow) ≤ 4*16^d*nativeFactorizableError 0 M distance h*Real.sqrt (left*right) →
    acceptedL1 (centerAccepted ideal Y) ≤ 4*16^d*nativeFactorizableError J M distance h*Real.sqrt (left*right) := by
  intro ideal graphHigh graphLow Y hHigh hLow
  let keep := originalRankedGraphPositiveHigh high
  have hY : Y = graphHigh+graphLow := by
    have hSplit (x : Roster lam C) (r : R) :
        (weight r : ℂ) • row x r =
          (if keep x r then (weight r : ℂ) • row x r else 0) +
          (if !keep x r then (weight r : ℂ) • row x r else 0) := by
      cases keep x r <;> simp
    simp only [Y,graphHigh,graphLow,originalRankedGraphPositiveMean,if_true,← smul_add,← Finset.sum_add_distrib]
    apply congrArg ((Fintype.card (Roster lam C) : ℂ)⁻¹ • ·)
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => hSplit x r
  rw [hY,map_add]
  have hTriangle : acceptedL1 (centerAccepted ideal graphHigh + centerAccepted ideal graphLow) ≤
      acceptedL1 (centerAccepted ideal graphHigh) + acceptedL1 (centerAccepted ideal graphLow) := by
    unfold acceptedL1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => norm_add_le _ _
  let graph : ℝ := (2*J*Real.exp (-h/16))*Real.sqrt (left*right)
  have hGraph : 0 ≤ graph := by unfold graph; positivity
  have hFactor : (2 : ℝ) ≤ 4*16^d := by
    have hPow : (1 : ℝ) ≤ 16^d := one_le_pow₀ (by norm_num)
    linarith
  calc
    _ ≤ 2*graph + 4*16^d*nativeFactorizableError 0 M distance h*Real.sqrt (left*right) :=
      hTriangle.trans (add_le_add hHigh hLow)
    _ ≤ (4*16^d)*graph + 4*16^d*nativeFactorizableError 0 M distance h*Real.sqrt (left*right) :=
      add_le_add (mul_le_mul_of_nonneg_right hFactor hGraph) le_rfl
    _ = _ := by unfold graph nativeFactorizableError; ring

end

end QSampVerif.HNTest.NativeMeasurement
