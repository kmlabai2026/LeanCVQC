import Theorems.Lem_QSampVerif_RSPRetainedIdealMass
import Theorems.Lem_QSampVerif_RSPRetainedTapePrefix
import Theorems.Lem_QSampVerif_RSPHonestSourceCompleteness

set_option autoImplicit false
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript IndependentEnsembleHybrid
open RSPMBQCSharedReplay BoundedStackExecution Turing
open scoped MatrixOrder ComplexOrder Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {r : ℕ} [NeZero r] {S : QFHEScheme}
variable {f tagFn : Str → Str}
variable (B : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (B.tm.Γ k)]
variable (M : TM2ComputableInPolyTime (id : Str → Str) id tagFn) [∀ k, Fintype (M.tm.Γ k)]

private theorem retainedTapeMass_nonneg {κ L bits : ℕ} (d : HonestRSPSchedule r) (cal depth : ℕ)
    (modes : List RSPComputationMode) (hGrid : r*r ≤ modes.length)
    (effect : RSPAttemptLog → Matrix (Qubits (r*r*9)) (Qubits (r*r*9)) ℂ)
    (hEffect : ∀ log, IndependentEnsembleHybrid.IsEffect (effect log)) (tape : Str) :
    0 ≤ d.retainedTapeMass (S := S) (κ := κ) (L := L) (bits := bits) cal depth modes hGrid effect tape := by
  unfold HonestRSPSchedule.retainedTapeMass
  apply Finset.sum_nonneg
  intro a _
  dsimp only
  split
  · exact mul_nonneg (Finset.prod_nonneg fun _ _ => by unfold bornWeight; positivity) (Finset.sum_nonneg fun _ _ =>
      (Complex.nonneg_iff.mp ((hEffect _).1.dotProduct_mulVec_nonneg _)).1)
  · exact le_rfl

include M in
/-- Counter concentration and the retained-source QFHE hybrid preserve a
lower bound for any bounded retained output event. -/
theorem honestRetainedEventCompleteness_of_ideal (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode)
    (packetSize data gates reports : ℕ) (hFit : 11 ≤ data) (tag : TagRoundBounds r)
    (hStride : scheduleWidth B.toTM2ComputableAux ((sourcePublic packetSize data gates reports hFit).bounds B)
      questionCap ≤ tag.stride)
    (hBase : tag.base = ((sourcePublic packetSize data gates reports hFit).bounds B).pipeline.width B.toTM2ComputableAux)
    (hData : rspAttemptCount C₀ modes.length depth * tag.stride ≤ tag.pipeline.data)
    (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length) (hGrid : r*r ≤ modes.length)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports) (hCompiler : SourceCompilerCorrect S f)
    (σ ε : ℝ) (hε : 0 ≤ ε) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : QAlgorithms.Complexity.depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (effect : RSPAttemptLog → Matrix (Qubits (r*r*9)) (Qubits (r*r*9)) ℂ)
    (hEffect : ∀ log, IndependentEnsembleHybrid.IsEffect (effect log)) (hLabel : RSPRetainedEffectDependsOnLabels effect)
    (ideal : ℝ) (hProbability : ideal ≤ 1)
    (hIdeal : ∀ axes : Fin (r*r) → Fin 9 → Axis,
      (∀ i : Fin (r*r), ∃ c : Fin 4, axes i 0 = (modes.getD i.val .computational).axis c) →
      ideal ≤ (Ensemble.sequence (r*r) (fun i => idealPreparationEnsemble (axes i))).evaluate (rspRetainedTest effect axes)) :
    let N := rspAttemptCount C₀ modes.length depth
    let B₀ := B.toTM2ComputableAux
    let src := (sourcePublic packetSize data gates reports hFit).bounds B
    let d := HonestRSPSchedule.fromSource B₀ tag N src questionCap (by exact le_rfl) hStride hBase hData
    ideal - (Real.exp (-(depth : ℝ)/8) + Real.exp (-(9*(modes.length : ℝ)/8)) +
      N*(ε+2*((2 : ℝ)^bits)⁻¹) + (r*r : ℕ)*ε) ≤
      rspFairAverage (fun tape : Qubits (N*rspAttemptCoinWidth S κ L bits) =>
        d.retainedTapeMass (S := S) (κ := κ) (L := L) (bits := bits) C₀ depth modes hGrid effect (List.ofFn tape)) := by
  intro N B₀ src d
  let A := M.toTM2ComputableAux
  let ref : Fin 11 ↪ Fin d.attempt.n := attachedReference B₀ src questionCap
  let γ := ideal - (r*r : ℕ)*ε
  let post (tape : Str) := d.retainedTapeMass (S := S) (κ := κ) (L := L) (bits := bits) C₀ depth modes hGrid effect tape
  have hCal := rspCalibrationNumerator_pos C₀ modes.length depth hC₀ hd hdK
  have hRef : d.reference = nineReference ref := by
    apply Function.Embedding.ext
    intro i
    rfl
  have hPrep := sourceAttemptPreparation_draw (S := S) (κ := κ) (L := L) (bits := bits) B₀ tag N src questionCap
    (by exact le_rfl) hStride hBase hData C₀ depth modes
  have hPass (setup : Fin N → RSPAttemptSetupCoins bits)
      (hKeep : r*r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length N).length)
      (o : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L) :
      γ * (((2 : ℝ)^S.genCoins κ L)*((2 : ℝ)^S.encCoins κ (Question.frameWidth 9)))^(r*r) ≤
        d.selectedContinuationSum C₀ depth modes setup hKeep o effect := by
    apply d.retained_continuation_unscale C₀ depth modes setup hKeep o ref hRef effect hLabel (hPrep setup hKeep) γ
    let axes := fun i => d.setupKeptAxes C₀ depth modes setup hKeep ((rspTagVertexOrder r).symm i)
    have hMode (i : Fin (r*r)) : ∃ c : Fin 4, axes i 0 = (modes.getD i.val .computational).axis c := by
      refine ⟨bitsEquivFin 2 (setup (d.setupKept C₀ depth modes.length setup hKeep ((rspTagVertexOrder r).symm i))).2,?_⟩
      unfold axes HonestRSPSchedule.setupKeptAxes
      rw [Equiv.apply_symm_apply]
      rfl
    have hBound := rspRetainedPreparationExperimentWith_lower B κ L packetSize data gates reports hFit hPackets hCompiler
      σ ε hCorrect hDepth hSize axes effect hEffect
    dsimp only at hBound
    exact (sub_le_sub_right (hIdeal axes hMode) _).trans hBound
  have hLower := d.fairTape_continuation_lower M C₀ depth modes post
    (retainedTapeMass_nonneg d C₀ depth modes hGrid effect hEffect) effect
    (d.retainedTapeMass_cipher_sum C₀ depth modes hGrid effect) rfl hGrid hCal γ hPrep hPass
  have hScores := honestSampledCliffordScore_ge B κ L bits packetSize data gates reports hFit hPackets hCompiler σ ε
    hCorrect hDepth hSize
  dsimp only at hScores
  apply honestSourceEventCompleteness_of_lower A d S κ L bits C₀ depth modes rfl hC₀ hd hdK ε hε _ _ ideal hProbability hLower
  have hScore : (22+Real.sqrt 2)/24 - ε - ((2 : ℝ)^bits)⁻¹ ≤
      sampledCliffordScore S κ L (bits+120) (d.localStep 0) (d.localStep 1) (zeroState d.attempt.n)
        (sourceFirstDecoder sourceCircuit.code) := hScores
  linarith only [hScore]

include M in
/-- The full accepted event specializes the retained-source bound to an
ideal probability of one. -/
theorem honestRetainedCompleteness_of_ideal (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode)
    (packetSize data gates reports : ℕ) (hFit : 11 ≤ data) (tag : TagRoundBounds r)
    (hStride : scheduleWidth B.toTM2ComputableAux ((sourcePublic packetSize data gates reports hFit).bounds B)
      questionCap ≤ tag.stride)
    (hBase : tag.base = ((sourcePublic packetSize data gates reports hFit).bounds B).pipeline.width B.toTM2ComputableAux)
    (hData : rspAttemptCount C₀ modes.length depth * tag.stride ≤ tag.pipeline.data)
    (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length) (hGrid : r*r ≤ modes.length)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports) (hCompiler : SourceCompilerCorrect S f)
    (σ ε : ℝ) (hε : 0 ≤ ε) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : QAlgorithms.Complexity.depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (effect : RSPAttemptLog → Matrix (Qubits (r*r*9)) (Qubits (r*r*9)) ℂ)
    (hEffect : ∀ log, IndependentEnsembleHybrid.IsEffect (effect log)) (hLabel : RSPRetainedEffectDependsOnLabels effect)
    (hIdeal : ∀ axes : Fin (r*r) → Fin 9 → Axis,
      (∀ i : Fin (r*r), ∃ c : Fin 4, axes i 0 = (modes.getD i.val .computational).axis c) →
      (Ensemble.sequence (r*r) (fun i => idealPreparationEnsemble (axes i))).evaluate (rspRetainedTest effect axes) = 1) :
    let N := rspAttemptCount C₀ modes.length depth
    let B₀ := B.toTM2ComputableAux
    let src := (sourcePublic packetSize data gates reports hFit).bounds B
    let d := HonestRSPSchedule.fromSource B₀ tag N src questionCap (by exact le_rfl) hStride hBase hData
    1 - (Real.exp (-(depth : ℝ)/8) + Real.exp (-(9*(modes.length : ℝ)/8)) +
      N*(ε+2*((2 : ℝ)^bits)⁻¹) + (r*r : ℕ)*ε) ≤
      rspFairAverage (fun tape : Qubits (N*rspAttemptCoinWidth S κ L bits) =>
        d.retainedTapeMass (S := S) (κ := κ) (L := L) (bits := bits) C₀ depth modes hGrid effect (List.ofFn tape)) :=
  honestRetainedEventCompleteness_of_ideal B M κ L bits C₀ depth modes packetSize data gates reports hFit tag
    hStride hBase hData hC₀ hd hdK hGrid hPackets hCompiler σ ε hε hCorrect hDepth hSize effect hEffect hLabel
    1 le_rfl (fun axes hAxes => (hIdeal axes hAxes).ge)

include M in
/-- Specialize the retained QFHE hybrid to the actual graph-copy replay.
The source modes match the prescribed real and trap copy modes in the
original order, followed by the public square padding. -/
theorem honestRetainedMBQCCompleteness (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode)
    (packetSize data gates reports : ℕ) (hFit : 11 ≤ data) (tag : TagRoundBounds r)
    (hStride : scheduleWidth B.toTM2ComputableAux ((sourcePublic packetSize data gates reports hFit).bounds B)
      questionCap ≤ tag.stride)
    (hBase : tag.base = ((sourcePublic packetSize data gates reports hFit).bounds B).pipeline.width B.toTM2ComputableAux)
    (hData : rspAttemptCount C₀ modes.length depth * tag.stride ≤ tag.pipeline.data)
    (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length) (hGrid : r*r ≤ modes.length)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports) (hCompiler : SourceCompilerCorrect S f)
    (σ ε : ℝ) (hε : 0 ≤ ε) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : QAlgorithms.Complexity.depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (plans : List MBQCCopyPlan) (hM : mbqcPlanVertices plans ≤ r*r)
    (V : ClassicalVerifier) (x keyTape maskTape : Str) (hCap : 1 ≤ V.msgBound x)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < ((dimensions plans).get i).2)
    (hModes : modes = rspPaddedModes depth (rspCopyModes (plans.map MBQCCopyPlan.shape))) :
    let N := rspAttemptCount C₀ modes.length depth
    let B₀ := B.toTM2ComputableAux
    let src := (sourcePublic packetSize data gates reports hFit).bounds B
    let d := HonestRSPSchedule.fromSource B₀ tag N src questionCap (by exact le_rfl) hStride hBase hData
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    1 - (Real.exp (-(depth : ℝ)/8) + Real.exp (-(9*(modes.length : ℝ)/8)) +
      N*(ε+2*((2 : ℝ)^bits)⁻¹) + (r*r : ℕ)*ε) ≤
      rspFairAverage (fun tape : Qubits (N*rspAttemptCoinWidth S κ L bits) =>
        d.retainedTapeMass (S := S) (κ := κ) (L := L) (bits := bits) C₀ depth modes hGrid T.effect (List.ofFn tape)) := by
  intro N B₀ src d T
  refine honestRetainedCompleteness_of_ideal B M κ L bits C₀ depth modes packetSize data gates reports hFit tag hStride hBase hData
    hC₀ hd hdK hGrid hPackets hCompiler σ ε hε hCorrect hDepth hSize T.effect T.effect_bounded T.effect_dependsOnLabels ?_
  intro axes hAxes
  apply retainedController_ideal plans hM V x keyTape maskTape hCap hCols axes
  intro i
  obtain ⟨c,hc⟩ := hAxes (Fin.castLE hM i)
  refine ⟨c,hc.trans ?_⟩
  have hArea : (rspCopyModes (plans.map MBQCCopyPlan.shape)).length = mbqcPlanVertices plans := by
    rw [mbqcSourceModes_width]
    simp only [mbqcPlanVertices,List.map_map,Function.comp_def,MBQCCopyPlan.dimensions]
  have hGet : modes.getD (Fin.castLE hM i).val .computational =
      (rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational := by
    rw [Fin.val_castLE,hModes,rspPaddedModes,List.getD_append _ _ _ _ (hArea.symm ▸ i.isLt)]
  rw [hGet]

end

end QSampVerif.HNTest.NativeMeasurement
