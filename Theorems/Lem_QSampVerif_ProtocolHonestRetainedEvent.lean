import Theorems.Lem_QSampVerif_ProtocolHonestTapeEvent
import Theorems.Lem_QSampVerif_RSPRoutedRetainedEventBound
import Theorems.Lem_QSampVerif_ProtocolPreparationFrontComplete
import Theorems.Lem_QSampVerif_RSPRetainedPostEffect
import Theorems.Lem_QSampVerif_RSPCanonicalIdealPaths

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript
open IndependentEnsembleHybrid RSPMBQCSharedReplay RealCompilerLayout
open scoped Classical Matrix

attribute [local irreducible] protocolScale

noncomputable section

/-- The earlier QFHE coins and later exact preparation tape have their
original public lengths on every fixed private reference tape. -/
theorem protocolPreparation_coinSplit {S : QFHEScheme} {b : ℕ} {front : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let μ := protocolScale lam C.encode.length
    let m := mbqcVertexCount (protocolPreparationGeometry lam C)
    let w := protocolPreparationPublicAttempts lam C*rspAttemptCoinWidth S (μ^b) protocolSourceDepth (protocolCoinPrecision μ)
    let later := (4*m+m)+(protocolPreparationCoinWidths lam C).sum
    rspAttemptCount p.calibration p.modes.length p.defect*rspAttemptCoinWidth S p.security p.depth p.bits = w ∧
    front.coinLen x = w+later := by
  intro x plans p μ m w later
  have hGeo : dimensions plans = protocolPreparationGeometry lam C :=
    protocolRosterPlansFromTape_geometry lam C (offset x).length tape
  have hM : mbqcPlanVertices plans = m := congrArg mbqcVertexCount hGeo
  have hCount := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).2.symm
  have hW : rspAttemptCount p.calibration p.modes.length p.defect*rspAttemptCoinWidth S p.security p.depth p.bits = w := by
    rw [hCount]
    rfl
  refine ⟨hW,?_⟩
  have hCoins := (hFront lam C tape).2.2.2.2.2.2.2.1
  change front.coinLen x = rspFrontPreparationOffset S p plans + (protocolPreparationCoinWidths lam C).sum at hCoins
  rw [hCoins,rspFrontPreparationOffset,hW,hM]
  unfold later
  omega

/-- The original source-error estimate applies to a bounded retained
finish effect for any accepted output event, conditional on the later
coins specifying that effect. -/
theorem protocolHonestRetainedEvent_tape_lower
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    {sourceFn tagFn : Str → Str}
    (B : TM2ComputableInPolyTime (id : Str → Str) id sourceFn) [∀ k, Fintype (B.tm.Γ k)]
    (M : TM2ComputableInPolyTime (id : Str → Str) id tagFn) [∀ k, Fintype (M.tm.Γ k)]
    (hCompiler : SourceCompilerCorrect S sourceFn)
    (lam : ℕ) (C : TargetCircuit) (referenceTape : Str) (honest : Prover) (event : Finset Str)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hCorrect : S.CorrectWithin ((protocolScale lam C.encode.length)^b) protocolSourceDepth sourceCircuit.size ε) :
    let x := commonInput lam C
    let src := family lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length referenceTape
    let copies := dimensions plans
    let m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let p := protocolPreparationFrontSetup src b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let w := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let later := referenceTape.drop w
    let key := mbqcKeyTape referenceTape w m
    let mask := mbqcMaskTape referenceTape w m
    let hK : 11 ≤ src.circuit.k := (congrArg COCircuit.k (hFront lam C referenceTape).1).ge
    let d := rspPublicRoutedSchedule B M src p.side N hK
    let hp := protocolPreparationFrontSetup_valid src b lam C (suffix x).length plans
    letI : NeZero p.side := ⟨hp.2.2.2.1.ne'⟩
    ∀ (hM : m ≤ p.side*p.side)
      (finish : (Fin (p.side*p.side) → Fin 9 → Axis) → (Fin (p.side*p.side) → Qubits 9) →
        Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ),
      let T := mbqcRetainedContinuation plans hM front x key mask
      let effect := T.effectWithFinal (CanonicalMBQC.compactPlacement copies hM) finish
      let ideal := ∑ s ∈ event, compiledTargetLaw lam C (some s)
      (∀ axes labels rel, IndependentEnsembleHybrid.IsEffect (finish axes labels rel)) →
      (∀ axes : Fin (p.side*p.side) → Fin 9 → Axis,
        (∀ i : Fin (p.side*p.side), ∃ c : Fin 4, axes i 0 = (p.modes.getD i.val .computational).axis c) →
        ideal ≤ (Ensemble.sequence (p.side*p.side) (fun i => idealPreparationEnsemble (axes i))).evaluate
          (rspRetainedTest effect axes)) →
      (∀ tape : Str, tape.drop w = later → protocolTapeEvent V honest x tape event =
        d.retainedTapeMass (S := S) (κ := p.security) (L := p.depth) (bits := p.bits)
          p.calibration p.defect p.modes hp.2.2.2.2.ge effect tape) →
      ideal-protocolPreparationError lam C ε ≤
        rspFairAverage (fun seed : Qubits w => protocolTapeEvent V honest x (List.ofFn seed++later) event) := by
  intro x src plans copies m P p N w later key mask hK d hp hM finish T effect ideal hFinish hIdeal hMass
  let _ : NeZero p.side := ⟨hp.2.2.2.1.ne'⟩
  let err := Real.exp (-(p.defect : ℝ)/8) + Real.exp (-(9*(p.modes.length : ℝ)/8)) +
    N*(ε+2*((2 : ℝ)^p.bits)⁻¹) + (p.side*p.side : ℕ)*ε
  have hCircuit : src.circuit = sourceCircuit := (hFront lam C referenceTape).1
  have hPacket : SourcePacketsFit S p.security p.depth src.packetSize src.data src.gates src.reports :=
    (hFront lam C referenceTape).2.1
  have hUpper : ideal ≤ 1 := by
    have h := compiledTargetLaw_hasSum_some lam C
    exact (h.summable.sum_le_tsum event (fun s _ => compiledTargetLaw_nonneg lam C (some s))).trans_eq h.tsum_eq
  have hError : err = protocolPreparationError lam C ε := by
    have hGeo : copies = protocolPreparationGeometry lam C :=
      protocolRosterPlansFromTape_geometry lam C (offset x).length referenceTape
    have ⟨hSide,hCount⟩ := protocolPreparationPublicSetup_sameSizes src b lam C (suffix x).length plans hGeo
    have hModes : p.modes.length = (protocolPreparationPublicSetup lam C).modes.length := by
      rw [hp.2.2.2.2, (protocolPreparationPublicSetup_valid lam C).2.2.2.2, hSide]
    dsimp only [err,N]
    rw [hCount.symm,hModes,← hSide]
    rfl
  have hBound := honestRoutedRetainedEvent_le B M src hCircuit hK p hp hPacket hCompiler _ ε hε hCorrect
    le_rfl le_rfl effect (T.effectWithFinal_bounded _ finish hFinish) (T.effectWithFinal_dependsOnLabels _ finish)
    ideal hUpper hIdeal
  change ideal-err ≤ rspFairAverage (fun tape : Qubits w => d.retainedTapeMass (S := S) (κ := p.security)
    (L := p.depth) (bits := p.bits) p.calibration p.defect p.modes hp.2.2.2.2.ge effect (List.ofFn tape)) at hBound
  rw [hError] at hBound
  refine hBound.trans_eq (congrArg rspFairAverage (funext fun seed => ?_))
  let tape := List.ofFn seed
  have hTape : tape.length = w := List.length_ofFn
  have hDrop : (tape++later).drop w = later := by rw [← hTape,List.drop_append_length]
  exact (d.retainedTapeMass_append (S := S) (κ := p.security) (L := p.depth) (bits := p.bits)
    p.calibration p.defect p.modes hp.2.2.2.2.ge effect tape later hTape).symm.trans (hMass _ hDrop).symm

end

end QSampVerif.HNTest.NativeMeasurement
