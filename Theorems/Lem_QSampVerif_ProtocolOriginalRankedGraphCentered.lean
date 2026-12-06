import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphFullUnion
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestCentered

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8200

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout
open scoped Classical

noncomputable section

private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := Fin (protocolPreparationJobs lam C).length
private abbrev Depth (lam : ℕ) (C : TargetCircuit) :=
  Nat.clog 2 ((protocolScale lam C.encode.length)^3+2*(8*protocolScale lam C.encode.length)+1)
private abbrev Copies (lam : ℕ) (C : TargetCircuit) (j : Jobs lam C) :=
  (protocolPreparationJobs lam C)[j].copies (Depth lam C)
private abbrev Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)
private abbrev Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length

/-- Average the weighted physical graph continuations over the exact original ranked tape and all raw records. -/
def originalRankedGraphPositiveMean {R : Type*} [Fintype R] (lam : ℕ) (C : TargetCircuit)
    (row : Roster lam C → R → Output lam C → ℂ) (weight : R → ℝ)
    (keep : Roster lam C → R → Bool) : Output lam C → ℂ :=
  (Fintype.card (Roster lam C) : ℂ)⁻¹ • ∑ x : Roster lam C, ∑ r : R,
    if keep x r then (weight r : ℂ) • row x r else 0

/-- A raw ranked record lies in the preparation exception exactly when one original job has high graph weight. -/
def originalRankedGraphPositiveHigh {R : Type*} {lam : ℕ} {C : TargetCircuit}
    (high : Jobs lam C → Roster lam C → R → Bool) (x : Roster lam C) (r : R) : Bool :=
  decide (∃ j, high j x r = true)

/-- Combine the actual ranked graph exception and the original low accepted continuation against the same compiled output law. -/
theorem originalRankedGraphPositive_centered {R : Type*} [Fintype R] (lam : ℕ) (C : TargetCircuit)
    (row : Roster lam C → R → Output lam C → ℂ) (weight : R → ℝ)
    (high : Jobs lam C → Roster lam C → R → Bool)
    (J M distance : ℕ) (h mass : ℝ) :
    let ideal (z : Output lam C) := ((compiledTargetCircuit lam C).outputDist z : ℂ)
    let graphHigh := originalRankedGraphPositiveMean lam C row weight (originalRankedGraphPositiveHigh high)
    let graphLow := originalRankedGraphPositiveMean lam C row weight (fun x r => !(originalRankedGraphPositiveHigh high x r))
    let Y := originalRankedGraphPositiveMean lam C row weight (fun _ _ => true)
    acceptedL1 graphHigh ≤ (2*J*Real.exp (-h/16))*mass →
    acceptedL1 (centerAccepted ideal graphLow) ≤ 2*nativeFactorizableError 0 M distance h*mass →
    acceptedL1 (centerAccepted ideal Y) ≤ 2*nativeFactorizableError J M distance h*mass := by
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
  let c := compiledTargetCircuit lam C
  have hExceptional := originalAcceptedGraphHigh_center_le c.outputDist c.outputDist_nonneg c.sum_outputDist graphHigh
  rw [hY,map_add]
  have hTriangle : acceptedL1 (centerAccepted ideal graphHigh + centerAccepted ideal graphLow) ≤
      acceptedL1 (centerAccepted ideal graphHigh) + acceptedL1 (centerAccepted ideal graphLow) := by
    unfold acceptedL1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => norm_add_le _ _
  calc
    _ ≤ 2*((2*J*Real.exp (-h/16))*mass) + 2*nativeFactorizableError 0 M distance h*mass :=
      hTriangle.trans (add_le_add (hExceptional.trans (mul_le_mul_of_nonneg_left hHigh (by norm_num))) hLow)
    _ = _ := by unfold nativeFactorizableError; ring

/-- Charge the preparation exception through the real independent rank and color fields of each original job. -/
theorem originalRankedGraphPositive_centered_of_jobFibers {R : Type*} [Fintype R] (lam : ℕ) (C : TargetCircuit)
    (row : Roster lam C → R → Output lam C → ℂ) (weight : R → ℝ) (hWeight : ∀ r, 0 ≤ weight r)
    (hRow : ∀ x r z, row x r z = ((row x r z).re : ℂ) ∧ 0 ≤ (row x r z).re)
    (high : Jobs lam C → Roster lam C → R → Bool)
    (J M distance : ℕ) (h mass : ℝ)
    (bound : (j : Jobs lam C) → OriginalRankedJobBackground lam C j → ℝ)
    (hTotal : (∑ j : Jobs lam C,
      (Fintype.card (OriginalRankedJobBackground lam C j) : ℝ)⁻¹ * ∑ bg, bound j bg) ≤
      (2*J*Real.exp (-h/16))*mass) :
    let one (j : Jobs lam C) (bg : OriginalRankedJobBackground lam C j) :=
      ∑ r : R, ((Copies lam C j).factorial : ℂ)⁻¹ •
        ∑ k : Equiv.Perm (Fin (Copies lam C j)), ((2 : ℂ)^(Copies lam C j))⁻¹ •
          ∑ c : Qubits (Copies lam C j),
            let x := (originalRankedJobFiber lam C j).symm (bg,k,c)
            if high j x r then (weight r : ℂ) • row x r else 0
    let ideal (z : Output lam C) := ((compiledTargetCircuit lam C).outputDist z : ℂ)
    let graphLow := originalRankedGraphPositiveMean lam C row weight (fun x r => !(originalRankedGraphPositiveHigh high x r))
    let Y := originalRankedGraphPositiveMean lam C row weight (fun _ _ => true)
    (∀ j bg, acceptedL1 (one j bg) ≤ bound j bg) →
    acceptedL1 (centerAccepted ideal graphLow) ≤ 2*nativeFactorizableError 0 M distance h*mass →
    acceptedL1 (centerAccepted ideal Y) ≤ 2*nativeFactorizableError J M distance h*mass := by
  intro one ideal graphLow Y hOne hLow
  have hUnion := originalAcceptedGraphHigh_fullRoster_le lam C row weight hWeight hRow high bound hOne
  apply originalRankedGraphPositive_centered lam C row weight high J M distance h mass _ hLow
  have hHigh := hUnion.trans hTotal
  simpa only [originalRankedGraphPositiveMean,originalRankedGraphPositiveHigh,decide_eq_true_eq] using hHigh

end

end QSampVerif.HNTest.NativeMeasurement
