import Theorems.Lem_QSampVerif_RSPHonestTagAveraged

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open BoundedStackExecution Turing
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {r : ℕ} [NeZero r] {S : QFHEScheme}
variable {f tagFn : Str → Str}
variable (B : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (B.tm.Γ k)]
variable (M : TM2ComputableInPolyTime (id : Str → Str) id tagFn) [∀ k, Fintype (M.tm.Γ k)]

omit [NeZero r] in
/-- Counter concentration loses the same additive error for each retained
output event, with its own ideal probability. -/
theorem honestSourceEventCompleteness_of_lower (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
    (d : HonestRSPSchedule r) (S : QFHEScheme) (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode)
    (hN : d.attempts = rspAttemptCount C₀ modes.length depth) (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hWin : (22 + Real.sqrt 2) / 24 - sampledCliffordScore S κ L (bits+120) (d.localStep 0) (d.localStep 1)
      (zeroState d.attempt.n) (sourceFirstDecoder sourceCircuit.code) ≤ ε + ((2 : ℝ)^bits)⁻¹)
    (T : Qubits (d.attempts*rspAttemptCoinWidth S κ L bits) → ℝ)
    (ideal : ℝ) (hIdeal : ideal ≤ 1)
    (hLower : (ideal - (r*r : ℕ)*ε) * rspFairAverage (fun tape : Qubits (d.attempts*rspAttemptCoinWidth S κ L bits) =>
      runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes (sourceFirstDecoder sourceCircuit.code) (List.ofFn tape)
        (rspAttemptChecks C₀ depth modes.length)) (d.prover A) (2*d.attempts) (some [true])) ≤ rspFairAverage T) :
    ideal - (Real.exp (-(depth : ℝ)/8) + Real.exp (-(9*(modes.length : ℝ)/8)) +
      d.attempts*(ε+2*((2 : ℝ)^bits)⁻¹) + (r*r : ℕ)*ε) ≤ rspFairAverage T := by
  let N := d.attempts
  let W := rspAttemptCoinWidth S κ L bits
  let P := d.prover A
  let check := rspAttemptChecks C₀ depth modes.length
  let decode := sourceFirstDecoder sourceCircuit.code
  let F (tape : Qubits (N*W)) := runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape) check)
    P (2*N) (some [true])
  let G (tape : Qubits (N*W)) := runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape) (fun log => !(check log)))
    P (2*N) (some [true])
  let γ := ideal - (r*r : ℕ)*ε
  let error := ε + ((2 : ℝ)^bits)⁻¹
  have hError : 0 ≤ error := add_nonneg hε (by positivity)
  have hTagLower : γ * rspFairAverage F ≤ rspFairAverage T := hLower
  have hFail := d.fairTape_counter_rejection_le A S κ L bits C₀ depth modes decode hN hC₀ hd hdK error hError hWin
  have hComplement (tape : Qubits (N * W)) : F tape + G tape = 1 :=
    rspPrefixTapeParty_complement S κ L bits C₀ depth r modes decode (List.ofFn tape) P (2 * N) (by rw [show N = _ from hN]) check
  have hTotal := congrArg rspFairAverage (funext hComplement)
  rw [rspFairAverage_add F G, rspFairAverage_const] at hTotal
  have hGF : 0 ≤ rspFairAverage G := by
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => runFrom_nonneg _ _ _ _ _ _ _)
  have hCross : 0 ≤ (1 - ideal + (r * r : ℕ) * ε) * rspFairAverage G :=
    mul_nonneg (add_nonneg (sub_nonneg.mpr hIdeal) (mul_nonneg (by positivity) hε)) hGF
  have hDirect : ideal - rspFairAverage G - (r * r : ℕ) * ε ≤ rspFairAverage T := by
    have hF : rspFairAverage F = 1 - rspFairAverage G := by linarith only [hTotal]
    have hScaled : γ * rspFairAverage F =
        ideal - rspFairAverage G - (r * r : ℕ) * ε +
          (1 - ideal + (r * r : ℕ) * ε) * rspFairAverage G := by
      rw [hF]
      unfold γ
      ring
    rw [hScaled] at hTagLower
    linarith only [hTagLower, hCross]
  change _ ≤ rspFairAverage T
  have hTail : rspFairAverage G ≤
      Real.exp (-(depth : ℝ) / 8) + Real.exp (-(9 * (modes.length : ℝ) / 8)) +
        N * (((2 : ℝ) ^ bits)⁻¹ + error) := hFail
  have hErrors : ((2 : ℝ) ^ bits)⁻¹ + error = ε + 2 * ((2 : ℝ) ^ bits)⁻¹ := by
    unfold error
    ring
  rw [hErrors] at hTail
  linarith only [hTail, hDirect]

omit [NeZero r] in
/-- The full acceptance event has ideal probability one. -/
theorem honestSourceCompleteness_of_lower (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
    (d : HonestRSPSchedule r) (S : QFHEScheme) (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode)
    (hN : d.attempts = rspAttemptCount C₀ modes.length depth) (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hWin : (22 + Real.sqrt 2) / 24 - sampledCliffordScore S κ L (bits+120) (d.localStep 0) (d.localStep 1)
      (zeroState d.attempt.n) (sourceFirstDecoder sourceCircuit.code) ≤ ε + ((2 : ℝ)^bits)⁻¹)
    (T : Qubits (d.attempts*rspAttemptCoinWidth S κ L bits) → ℝ)
    (hLower : (1 - (r*r : ℕ)*ε) * rspFairAverage (fun tape : Qubits (d.attempts*rspAttemptCoinWidth S κ L bits) =>
      runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes (sourceFirstDecoder sourceCircuit.code) (List.ofFn tape)
        (rspAttemptChecks C₀ depth modes.length)) (d.prover A) (2*d.attempts) (some [true])) ≤ rspFairAverage T) :
    1 - (Real.exp (-(depth : ℝ)/8) + Real.exp (-(9*(modes.length : ℝ)/8)) +
      d.attempts*(ε+2*((2 : ℝ)^bits)⁻¹) + (r*r : ℕ)*ε) ≤ rspFairAverage T :=
  honestSourceEventCompleteness_of_lower A d S κ L bits C₀ depth modes hN hC₀ hd hdK ε hε hWin T 1 le_rfl hLower

theorem honestSourceTagCompleteness_of_effect (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode)
    (packetSize data gates reports : ℕ) (hFit : 11 ≤ data) (tag : TagRoundBounds r)
    (hStride : scheduleWidth B.toTM2ComputableAux ((sourcePublic packetSize data gates reports hFit).bounds B)
      questionCap ≤ tag.stride)
    (hBase : tag.base = ((sourcePublic packetSize data gates reports hFit).bounds B).pipeline.width B.toTM2ComputableAux)
    (hData : rspAttemptCount C₀ modes.length depth * tag.stride ≤ tag.pipeline.data)
    (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length) (hGrid : r * r ≤ modes.length)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (hTag : tag.BellEffectCorrect M.toTM2ComputableAux (rspAttemptCount C₀ modes.length depth))
    (σ ε : ℝ) (hε : 0 ≤ ε) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : QAlgorithms.Complexity.depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ) :
    let N := rspAttemptCount C₀ modes.length depth
    let B₀ := B.toTM2ComputableAux
    let src := (sourcePublic packetSize data gates reports hFit).bounds B
    let d := HonestRSPSchedule.fromSource B₀ tag N src questionCap (by exact le_rfl) hStride hBase hData
    let P := d.prover M.toTM2ComputableAux
    let W := rspAttemptCoinWidth S κ L bits
    1 - (Real.exp (-(depth : ℝ) / 8) + Real.exp (-(9 * (modes.length : ℝ) / 8)) +
      N * (ε + 2 * ((2 : ℝ) ^ bits)⁻¹) + (r * r : ℕ) * ε) ≤
      rspFairAverage (fun tape : Qubits (N * W) =>
        runParty (rspTagTapeParty S κ L bits C₀ depth r modes (sourceFirstDecoder sourceCircuit.code)
          (List.ofFn tape)) P (2 * N + 1) (some [true])) := by
  let N := rspAttemptCount C₀ modes.length depth
  let B₀ := B.toTM2ComputableAux
  let src := (sourcePublic packetSize data gates reports hFit).bounds B
  let A := M.toTM2ComputableAux
  let hK : 11 ≤ src.source.k := by exact le_rfl
  let d := HonestRSPSchedule.fromSource B₀ tag N src questionCap hK hStride hBase hData
  let P := d.prover A
  let ref : Fin 11 ↪ Fin d.attempt.n := attachedReference B₀ src questionCap
  let W := rspAttemptCoinWidth S κ L bits
  let check := rspAttemptChecks C₀ depth modes.length
  let decode := sourceFirstDecoder sourceCircuit.code
  let F (tape : Qubits (N * W)) := runParty
    (rspPrefixTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape) check) P (2 * N) (some [true])
  let T (tape : Qubits (N * W)) := runParty
    (rspTagTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape)) P (2 * N + 1) (some [true])
  let γ := 1 - (r * r : ℕ) * ε
  have hCal := rspCalibrationNumerator_pos C₀ modes.length depth hC₀ hd hdK
  have hRef : d.reference = nineReference ref := by
    apply Function.Embedding.ext
    intro j
    rfl
  have hPrep := sourceAttemptPreparation_draw (S := S) (κ := κ) (L := L) (bits := bits) B₀
    tag N src questionCap hK hStride hBase hData C₀ depth modes
  have hPass (setup : Fin N → RSPAttemptSetupCoins bits)
      (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length N).length)
      (o : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L) :
      γ * (((2 : ℝ) ^ S.genCoins κ L) * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))) ^ (r * r) ≤
        d.selectedTagSum C₀ depth modes setup hKeep o := by
    apply d.retained_tag_unscale C₀ depth modes setup hKeep o ref hRef (hPrep setup hKeep) γ
    exact rspRetainedPreparationExperiment_lower B κ L packetSize data gates reports hFit hPackets hCompiler σ ε hCorrect
      hDepth hSize _
  have hTagLower : γ * rspFairAverage F ≤ rspFairAverage T :=
    d.fairTape_tag_acceptance_lower_of_effect M C₀ depth modes hTag rfl hGrid hCal γ hPrep hPass
  have hScores := honestSampledCliffordScore_ge B κ L bits packetSize data gates reports hFit hPackets hCompiler σ ε
    hCorrect hDepth hSize
  let error := ε + ((2 : ℝ) ^ bits)⁻¹
  have hWin : (22 + Real.sqrt 2) / 24 -
      sampledCliffordScore S κ L (bits + 120) (d.localStep 0) (d.localStep 1) (zeroState d.attempt.n) decode ≤ error := by
    have h := hScores
    dsimp only at h
    have hNew : (22 + Real.sqrt 2) / 24 - ε - ((2 : ℝ) ^ bits)⁻¹ ≤
        sampledCliffordScore S κ L (bits + 120) (d.localStep 0) (d.localStep 1) (zeroState d.attempt.n) decode := h
    unfold error
    linarith only [hNew]
  exact honestSourceCompleteness_of_lower A d S κ L bits C₀ depth modes rfl hC₀ hd hdK ε hε hWin T hTagLower

/-- The checked honest source pair and original adaptive tag step pass the
literal finite-coin verifier, up to the source concentration, QFHE and
dyadic sampling errors. -/
theorem honestSourceTagCompleteness (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode)
    (packetSize data gates reports stride : ℕ) (hFit : 11 ≤ data)
    (hStride : scheduleWidth B.toTM2ComputableAux ((sourcePublic packetSize data gates reports hFit).bounds B)
      questionCap ≤ stride)
    (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length) (hGrid : r * r ≤ modes.length)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (hTag : SourceTagCompilerCorrect tagFn)
    (σ ε : ℝ) (hε : 0 ≤ ε) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : QAlgorithms.Complexity.depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ) :
    let N := rspAttemptCount C₀ modes.length depth
    let B₀ := B.toTM2ComputableAux
    let src := (sourcePublic packetSize data gates reports hFit).bounds B
    let tag := rspTagBounds M r N stride (src.pipeline.width B₀)
    let d := HonestRSPSchedule.fromSource B₀ tag N src questionCap (by exact le_rfl) hStride rfl (by exact le_rfl)
    let P := d.prover M.toTM2ComputableAux
    let W := rspAttemptCoinWidth S κ L bits
    1 - (Real.exp (-(depth : ℝ) / 8) + Real.exp (-(9 * (modes.length : ℝ) / 8)) +
      N * (ε + 2 * ((2 : ℝ) ^ bits)⁻¹) + (r * r : ℕ) * ε) ≤
      rspFairAverage (fun tape : Qubits (N * W) =>
        runParty (rspTagTapeParty S κ L bits C₀ depth r modes (sourceFirstDecoder sourceCircuit.code)
          (List.ofFn tape)) P (2 * N + 1) (some [true])) := by
  let N := rspAttemptCount C₀ modes.length depth
  let tag := rspTagBounds M r N stride
    (((sourcePublic packetSize data gates reports hFit).bounds B).pipeline.width B.toTM2ComputableAux)
  exact honestSourceTagCompleteness_of_effect B M κ L bits C₀ depth modes packetSize data gates reports hFit tag
    hStride rfl (Nat.le_refl _) hC₀ hd hdK hGrid hPackets hCompiler (tag.bellEffectCorrect M N hTag rfl)
    σ ε hε hCorrect hDepth hSize

end

end QSampVerif.HNTest.NativeMeasurement
