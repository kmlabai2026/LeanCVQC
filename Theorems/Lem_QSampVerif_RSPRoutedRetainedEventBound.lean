import Theorems.Lem_QSampVerif_RSPPhysicalFairCompleteness

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval IndependentEnsembleHybrid
open scoped Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- Apply the retained-source concentration and QFHE hybrid to any bounded
output event on the original public routed schedule. -/
theorem honestRoutedRetainedEvent_le {S : QFHEScheme} {f g : Str → Str}
    (B : TM2ComputableInPolyTime (id : Str → Str) id g) [∀ k, Fintype (B.tm.Γ k)]
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (params : PublicSource) (hParams : params.circuit = sourceCircuit) (hK : 11 ≤ params.circuit.k)
    (p : RSPPublicSetup) [NeZero p.side] (hValid : p.Valid)
    (hPackets : SourcePacketsFit S p.security p.depth params.packetSize params.data params.gates params.reports)
    (hCompiler : SourceCompilerCorrect S g)
    (σ ε : ℝ) (hε : 0 ≤ ε) (hCorrect : S.CorrectWithin p.security p.depth σ ε)
    (hDepth : QAlgorithms.Complexity.depth sourceCircuit.circ ≤ p.depth) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (effect : RSPAttemptLog → Matrix (Qubits (p.side*p.side*9)) (Qubits (p.side*p.side*9)) ℂ)
    (hEffect : ∀ log, IndependentEnsembleHybrid.IsEffect (effect log)) (hLabel : RSPRetainedEffectDependsOnLabels effect)
    (ideal : ℝ) (hProbability : ideal ≤ 1)
    (hIdeal : ∀ axes : Fin (p.side*p.side) → Fin 9 → Axis,
      (∀ i : Fin (p.side*p.side), ∃ c : Fin 4, axes i 0 = (p.modes.getD i.val .computational).axis c) →
      ideal ≤ (Ensemble.sequence (p.side*p.side) (fun i => idealPreparationEnsemble (axes i))).evaluate
        (rspRetainedTest effect axes)) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let d := rspPublicRoutedSchedule B M params p.side N hK
    ideal - (Real.exp (-(p.defect : ℝ)/8) + Real.exp (-(9*(p.modes.length : ℝ)/8)) +
      N*(ε+2*((2 : ℝ)^p.bits)⁻¹) + (p.side*p.side : ℕ)*ε) ≤
      rspFairAverage (fun tape : Qubits (N*rspAttemptCoinWidth S p.security p.depth p.bits) =>
        d.retainedTapeMass (S := S) (κ := p.security) (L := p.depth) (bits := p.bits)
          p.calibration p.defect p.modes hValid.2.2.2.2.ge effect (List.ofFn tape)) := by
  cases params with
  | mk circuit packetSize data gates reports hFit =>
    change circuit = sourceCircuit at hParams
    subst circuit
    intro N d
    exact honestRetainedEventCompleteness_of_ideal B M p.security p.depth p.bits p.calibration p.defect p.modes
      packetSize data gates reports hFit d.tag le_rfl rfl (Nat.le_add_right ..)
      hValid.1 hValid.2.1 hValid.2.2.1 hValid.2.2.2.2.ge hPackets hCompiler σ ε hε hCorrect hDepth hSize
      effect hEffect hLabel ideal hProbability hIdeal

end

end QSampVerif.HNTest.NativeMeasurement
