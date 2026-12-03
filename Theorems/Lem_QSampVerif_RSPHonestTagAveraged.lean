import Theorems.Lem_QSampVerif_RSPHonestTagConditionalBound
import Theorems.Lem_QSampVerif_RSPHonestCounterAverage

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid HonestSourceEval NativeFixedTranscript
open BoundedStackExecution Turing
open scoped Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private def drawArrays (N : ℕ) (A B : Type) : ((Fin N → A) × (Fin N → B)) ≃ (Fin N → A × B) where
  toFun p i := (p.1 i, p.2 i)
  invFun p := (fun i => (p i).1, fun i => (p i).2)
  left_inv p := by cases p; rfl
  right_inv p := by funext i; rfl

private theorem sum_drawArrays {N : ℕ} {A B : Type} [Fintype A] [Fintype B]
    (f : (Fin N → A × B) → ℝ) :
    (∑ a : Fin N → A, ∑ b : Fin N → B, f (fun i => (a i, b i))) = ∑ x, f x := by
  exact (Fintype.sum_prod_type (fun ab : (Fin N → A) × (Fin N → B) => f (fun i => (ab.1 i, ab.2 i)))).symm.trans
    ((drawArrays N A B).sum_comp f)

variable {r : ℕ} [NeZero r] (d : HonestRSPSchedule r)
variable {S : QFHEScheme} {κ L bits : ℕ}

private def sectionTape (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (cipher : Fin d.attempts → RSPAttemptCipherCoins S κ L) : Str :=
  List.ofFn ((rspCoinTapeSections S κ L bits d.attempts).symm (setup, cipher))

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

omit [NeZero r] in
/-- With setup held fixed, averaging the actual source-only pass event is
the sum of the original counter predicate on the independent physical draws. -/
theorem HonestRSPSchedule.setup_counter_mass_eq (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (hN : d.attempts = rspAttemptCount C₀ modes.length depth) (setup : Fin d.attempts → RSPAttemptSetupCoins bits) :
    (∑ cipher : Fin d.attempts → RSPAttemptCipherCoins S κ L,
      runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes (sourceFirstDecoder sourceCircuit.code)
        (sectionTape d setup cipher) (rspAttemptChecks C₀ depth modes.length))
          (d.prover A) (2 * d.attempts) (some [true])) =
      ∑ a : Fin d.attempts → d.AttemptDraw S κ L, d.counterDrawMass C₀ depth modes setup a := by
  let decode := sourceFirstDecoder sourceCircuit.code
  let N := d.attempts
  let P := d.prover A
  let check := rspAttemptChecks C₀ depth modes.length
  rw [← sum_drawArrays (d.counterDrawMass C₀ depth modes setup)]
  apply Finset.sum_congr rfl
  intro cipher _
  let tape := sectionTape d setup cipher
  let msg := rspIndexedMessage S κ L bits C₀ depth modes tape
  have hRounds : 2 * N ≤ 2 * rspAttemptCount C₀ modes.length depth := by rw [show N = _ from hN]
  rw [rspPrefixTapeParty_eq_paths S κ L bits C₀ depth r modes decode tape check P (2 * N) hRounds]
  let value (a : Path P 0 (2 * N)) :=
    let raw := (pathTranscript P msg 0 (2 * N) a).map Prod.snd
    let log := rspVerifierPrefixLog S κ L bits C₀ depth modes decode tape raw
    if check log then bornWeight (pathState P msg 0 (2 * N) a (zeroState P.n)) else 0
  change (∑ a, value a) = _
  rw [← (d.sourcePaths A).sum_comp value]
  apply Finset.sum_congr rfl
  intro a _
  let draws (i : Fin N) : d.AttemptDraw S κ L := (cipher i, a i)
  let actual := rspVerifierPrefixLog S κ L bits C₀ depth modes decode tape
    ((pathTranscript P msg 0 (2 * N) (d.sourcePaths A a)).map Prod.snd)
  let mass := bornWeight (pathState P msg 0 (2 * N) (d.sourcePaths A a) (zeroState P.n))
  let log := d.attemptDrawLog C₀ depth modes decode setup draws
  have hLog : actual = log := d.sourcePaths_log A S κ L bits C₀ depth modes decode tape msg a
  have hMass : mass = ∏ i, bornWeight (d.attemptDrawState C₀ depth modes setup draws i) :=
    d.sourcePaths_bornWeight A msg a
  change (if check actual then mass else 0) =
    if check log then ∏ i, bornWeight (d.attemptDrawState C₀ depth modes setup draws i) else 0
  rw [hLog, hMass]

variable {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- With setup fixed, the literal adaptive source and tag interaction has
exactly the prepared draw masses used by the conditional hybrid. -/
theorem HonestRSPSchedule.setup_tag_mass_eq_of_effect (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (hTag : d.tag.BellEffectCorrect M.toTM2ComputableAux d.attempts)
    (hN : d.attempts = rspAttemptCount C₀ modes.length depth) (hGrid : r * r ≤ modes.length)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length) :
    (∑ cipher : Fin d.attempts → RSPAttemptCipherCoins S κ L,
      runParty (rspTagTapeParty S κ L bits C₀ depth r modes (sourceFirstDecoder sourceCircuit.code)
        (sectionTape d setup cipher)) (d.prover M.toTM2ComputableAux) (2 * d.attempts + 1) (some [true])) =
      ∑ a : Fin d.attempts → d.AttemptDraw S κ L, d.tagDrawMass C₀ depth modes setup hKeep a := by
  let decode := sourceFirstDecoder sourceCircuit.code
  let N := d.attempts
  let A := M.toTM2ComputableAux
  let keep := d.setupKept C₀ depth modes.length setup hKeep
  rw [← sum_drawArrays (d.tagDrawMass C₀ depth modes setup hKeep)]
  apply Finset.sum_congr rfl
  intro cipher _
  let tape := sectionTape d setup cipher
  have h := d.fixedTape_retained_acceptance_of_effect M hTag S κ L bits C₀ depth modes decode tape hN hGrid
  dsimp only at h
  change _ = _ at h
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro a _
  let draws (i : Fin N) : d.AttemptDraw S κ L := (cipher i, a i)
  let log := d.attemptDrawLog C₀ depth modes decode setup draws
  let states := d.attemptDrawState C₀ depth modes setup draws
  let coins := d.attemptDrawCoins setup draws
  let replies := d.attemptDrawReplies draws
  let hb := rspIndexedLog_retained_banks C₀ depth modes decode coins replies N
  have hCount : r * r ≤ log.retained.length :=
    (d.attemptDrawLog_retained_length C₀ depth modes decode setup draws).symm ▸ hKeep
  let mass (k : RSPTagVertex r ↪ Fin N) :=
    (∏ i : Outside k, bornWeight (states i.val)) * ∑ s : RSPTagVertex r → d.AttemptSpectator,
      (quad (rspRetainedTagEffect r log) (d.retainedProduct k states s)).re
  have hKept : rspTagChosenAttempts r log hCount hb.1 hb.2 = keep :=
    d.attemptDrawTagChosen_eq_setup C₀ depth modes decode setup draws hKeep
  change (if _h : rspAttemptChecks C₀ depth modes.length log = true then
    mass (rspTagChosenAttempts r log hCount hb.1 hb.2) else 0) =
      if rspAttemptChecks C₀ depth modes.length log then mass keep else 0
  rw [hKept]
  rfl

/-- Average a physical continuation once its conditional mass has been
identified with the bounded effect on the retained bank. The preparation
error is paid only for the kept attempts, after conditioning on the counter. -/
theorem HonestRSPSchedule.fairTape_continuation_lower (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (post : Str → ℝ) (hPostNonneg : ∀ tape, 0 ≤ post tape)
    (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ)
    (hPostMass : ∀ (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
      (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length),
      (∑ cipher : Fin d.attempts → RSPAttemptCipherCoins S κ L,
        post (List.ofFn ((rspCoinTapeSections S κ L bits d.attempts).symm (setup,cipher)))) =
        ∑ a : Fin d.attempts → d.AttemptDraw S κ L, d.continuationDrawMass C₀ depth modes setup hKeep effect a)
    (hN : d.attempts = rspAttemptCount C₀ modes.length depth) (hGrid : r * r ≤ modes.length)
    (hCal : 0 < rspCalibrationNumerator C₀ modes.length depth) (γ : ℝ)
    (hPrep : ∀ (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
      (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
      (a : Fin d.attempts → d.AttemptDraw S κ L) (v : RSPTagVertex r),
      let i := d.setupKept C₀ depth modes.length setup hKeep v
      d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) (a i))
    (hPass : ∀ (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
      (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
      (o : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L),
      γ * (((2 : ℝ) ^ S.genCoins κ L) * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))) ^ (r * r) ≤
        d.selectedContinuationSum C₀ depth modes setup hKeep o effect) :
    let P := d.prover M.toTM2ComputableAux
    let N := d.attempts
    let decode := sourceFirstDecoder sourceCircuit.code
    γ * rspFairAverage (fun tape : Qubits (N * rspAttemptCoinWidth S κ L bits) =>
      runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape)
        (rspAttemptChecks C₀ depth modes.length)) P (2 * N) (some [true])) ≤
      rspFairAverage (fun tape : Qubits (N * rspAttemptCoinWidth S κ L bits) => post (List.ofFn tape)) := by
  let A := M.toTM2ComputableAux
  let P := d.prover A
  let N := d.attempts
  let decode := sourceFirstDecoder sourceCircuit.code
  let check := rspAttemptChecks C₀ depth modes.length
  let prefixPass (tape : Str) := runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode tape check) P
    (2 * N) (some [true])
  let C (setup : Fin N → RSPAttemptSetupCoins bits) (cipher : Fin N → RSPAttemptCipherCoins S κ L) :=
    prefixPass (sectionTape d setup cipher)
  let T (setup : Fin N → RSPAttemptSetupCoins bits) (cipher : Fin N → RSPAttemptCipherCoins S κ L) :=
    post (sectionTape d setup cipher)
  have hConditional (setup : Fin N → RSPAttemptSetupCoins bits) :
      γ * (∑ a, C setup a) ≤ ∑ a, T setup a := by
    unfold C
    have hC : (∑ cipher, prefixPass (sectionTape d setup cipher)) =
        ∑ a : Fin N → d.AttemptDraw S κ L, d.counterDrawMass C₀ depth modes setup a :=
      d.setup_counter_mass_eq A C₀ depth modes hN setup
    rw [hC]
    by_cases hKeep :
        r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length N).length
    · have hT : (∑ cipher, T setup cipher) =
          ∑ a : Fin N → d.AttemptDraw S κ L, d.continuationDrawMass C₀ depth modes setup hKeep effect a :=
        hPostMass setup hKeep
      rw [hT]
      exact d.continuationDrawMass_sum_lower C₀ depth modes setup hKeep hCal (hPrep setup hKeep) effect γ (hPass setup hKeep)
    · have hZero (a : Fin N → d.AttemptDraw S κ L) : d.counterDrawMass C₀ depth modes setup a = 0 := by
        let log := d.attemptDrawLog C₀ depth modes decode setup a
        have hNeg : ¬check log = true := by
          intro hPass
          have hEnough := ((rspAttemptChecks_iff C₀ depth modes.length log hCal).mp hPass).1
          apply hKeep
          rw [← d.attemptDrawLog_retained_length C₀ depth modes decode setup a]
          exact hGrid.trans hEnough
        change (if check log then _ else _) = _
        rw [if_neg hNeg]
      simp only [hZero, Finset.sum_const_zero, mul_zero]
      exact Finset.sum_nonneg fun a _ => hPostNonneg _
  let e := rspCoinTapeSections S κ L bits N
  have hTapes (tape : Qubits (N * rspAttemptCoinWidth S κ L bits)) :
      sectionTape d (e tape).1 (e tape).2 = List.ofFn tape := by
    change List.ofFn (e.symm (e tape)) = _
    rw [Equiv.symm_apply_apply]
  have h := rspFairAverage_tape_lower S κ L bits N γ C T hConditional
  change γ * rspFairAverage (fun tape => prefixPass (List.ofFn tape)) ≤ rspFairAverage (fun tape => post (List.ofFn tape))
  have hC : (fun tape => C (e tape).1 (e tape).2) = fun tape => prefixPass (List.ofFn tape) :=
    funext fun tape => congrArg prefixPass (hTapes tape)
  have hT : (fun tape => T (e tape).1 (e tape).2) = fun tape => post (List.ofFn tape) :=
    funext fun tape => congrArg post (hTapes tape)
  change γ * rspFairAverage (fun tape => C (e tape).1 (e tape).2) ≤
    rspFairAverage (fun tape => T (e tape).1 (e tape).2) at h
  rw [hC, hT] at h
  exact h

/-- Take the uniform private-tape average of the literal source and tag
rounds. Setups with too few retained attempts contribute no counter-pass mass. -/
theorem HonestRSPSchedule.fairTape_tag_acceptance_lower_of_effect (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (hTag : d.tag.BellEffectCorrect M.toTM2ComputableAux d.attempts)
    (hN : d.attempts = rspAttemptCount C₀ modes.length depth) (hGrid : r * r ≤ modes.length)
    (hCal : 0 < rspCalibrationNumerator C₀ modes.length depth) (γ : ℝ)
    (hPrep : ∀ (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
      (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
      (a : Fin d.attempts → d.AttemptDraw S κ L) (v : RSPTagVertex r),
      let i := d.setupKept C₀ depth modes.length setup hKeep v
      d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) (a i))
    (hPass : ∀ (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
      (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
      (o : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L),
      γ * (((2 : ℝ) ^ S.genCoins κ L) * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))) ^ (r * r) ≤
        d.selectedTagSum C₀ depth modes setup hKeep o) :
    let P := d.prover M.toTM2ComputableAux
    let N := d.attempts
    let decode := sourceFirstDecoder sourceCircuit.code
    γ * rspFairAverage (fun tape : Qubits (N * rspAttemptCoinWidth S κ L bits) =>
      runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape)
        (rspAttemptChecks C₀ depth modes.length)) P (2 * N) (some [true])) ≤
      rspFairAverage (fun tape : Qubits (N * rspAttemptCoinWidth S κ L bits) =>
        runParty (rspTagTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape)) P (2 * N + 1) (some [true])) :=
  d.fairTape_continuation_lower M C₀ depth modes
    (fun tape => runParty (rspTagTapeParty S κ L bits C₀ depth r modes (sourceFirstDecoder sourceCircuit.code) tape)
      (d.prover M.toTM2ComputableAux) (2 * d.attempts + 1) (some [true]))
    (fun _ => runFrom_nonneg _ _ _ _ _ _ _) (rspRetainedTagEffect r)
    (d.setup_tag_mass_eq_of_effect M C₀ depth modes hTag hN hGrid) hN hGrid hCal γ hPrep hPass

theorem HonestRSPSchedule.retained_continuation_unscale (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (o : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L)
    (ref : Fin 11 ↪ Fin d.attempt.n) (hRef : d.reference = nineReference ref)
    (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ)
    (hEffect : RSPRetainedEffectDependsOnLabels effect)
    (hPrep : ∀ (a : Fin d.attempts → d.AttemptDraw S κ L) (v : RSPTagVertex r),
      let i := d.setupKept C₀ depth modes.length setup hKeep v
      d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) (a i))
    (γ : ℝ)
    (hBound : γ ≤ rspRetainedPreparationExperimentWith S κ L (d.localStep 0) ref
      (fun i => d.setupKeptAxes C₀ depth modes setup hKeep ((rspTagVertexOrder r).symm i)) effect) :
    γ * (((2 : ℝ) ^ S.genCoins κ L) * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))) ^ (r * r) ≤
      d.selectedContinuationSum C₀ depth modes setup hKeep o effect := by
  let x := ((2 : ℝ) ^ S.genCoins κ L) * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))
  let p := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))⁻¹
  have hSum := d.selectedContinuationSum_eq C₀ depth modes setup hKeep o ref hRef effect hEffect hPrep
  change p ^ (r * r) * d.selectedContinuationSum C₀ depth modes setup hKeep o effect = _ at hSum
  rw [← hSum] at hBound
  have h := mul_le_mul_of_nonneg_right hBound (show 0 ≤ x ^ (r * r) by unfold x; positivity)
  have hCancel : p * x = 1 := by
    unfold p x
    field_simp
  rw [mul_right_comm, ← mul_pow, hCancel, one_pow, one_mul] at h
  exact h

theorem HonestRSPSchedule.retained_tag_unscale (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (o : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L)
    (ref : Fin 11 ↪ Fin d.attempt.n) (hRef : d.reference = nineReference ref)
    (hPrep : ∀ (a : Fin d.attempts → d.AttemptDraw S κ L) (v : RSPTagVertex r),
      let i := d.setupKept C₀ depth modes.length setup hKeep v
      d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) (a i))
    (γ : ℝ)
    (hBound : γ ≤ rspRetainedPreparationExperiment S κ L (d.localStep 0) ref
      (fun i => d.setupKeptAxes C₀ depth modes setup hKeep ((rspTagVertexOrder r).symm i))) :
    γ * (((2 : ℝ) ^ S.genCoins κ L) * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))) ^ (r * r) ≤
      d.selectedTagSum C₀ depth modes setup hKeep o :=
  d.retained_continuation_unscale C₀ depth modes setup hKeep o ref hRef (rspRetainedTagEffect r)
    rspRetainedTagEffect_eq_labelLog hPrep γ hBound

theorem HonestRSPSchedule.setup_tag_mass_eq (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (hTag : SourceTagCompilerCorrect f) (hBounds : d.tag = rspTagBounds M r d.attempts d.tag.stride d.tag.base)
    (hN : d.attempts = rspAttemptCount C₀ modes.length depth) (hGrid : r * r ≤ modes.length)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length) :
    (∑ cipher : Fin d.attempts → RSPAttemptCipherCoins S κ L,
      runParty (rspTagTapeParty S κ L bits C₀ depth r modes (sourceFirstDecoder sourceCircuit.code)
        (sectionTape d setup cipher)) (d.prover M.toTM2ComputableAux) (2 * d.attempts + 1) (some [true])) =
      ∑ a : Fin d.attempts → d.AttemptDraw S κ L, d.tagDrawMass C₀ depth modes setup hKeep a :=
  d.setup_tag_mass_eq_of_effect M C₀ depth modes
    (d.tag.bellEffectCorrect M d.attempts hTag hBounds) hN hGrid setup hKeep

theorem HonestRSPSchedule.fairTape_tag_acceptance_lower (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (hTag : SourceTagCompilerCorrect f) (hBounds : d.tag = rspTagBounds M r d.attempts d.tag.stride d.tag.base)
    (hN : d.attempts = rspAttemptCount C₀ modes.length depth) (hGrid : r * r ≤ modes.length)
    (hCal : 0 < rspCalibrationNumerator C₀ modes.length depth) (γ : ℝ)
    (hPrep : ∀ (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
      (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
      (a : Fin d.attempts → d.AttemptDraw S κ L) (v : RSPTagVertex r),
      let i := d.setupKept C₀ depth modes.length setup hKeep v
      d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) (a i))
    (hPass : ∀ (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
      (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
      (o : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L),
      γ * (((2 : ℝ) ^ S.genCoins κ L) * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))) ^ (r * r) ≤
        d.selectedTagSum C₀ depth modes setup hKeep o) :
    let P := d.prover M.toTM2ComputableAux
    let N := d.attempts
    let decode := sourceFirstDecoder sourceCircuit.code
    γ * rspFairAverage (fun tape : Qubits (N * rspAttemptCoinWidth S κ L bits) =>
      runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape)
        (rspAttemptChecks C₀ depth modes.length)) P (2 * N) (some [true])) ≤
      rspFairAverage (fun tape : Qubits (N * rspAttemptCoinWidth S κ L bits) =>
        runParty (rspTagTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape)) P (2 * N + 1) (some [true])) :=
  d.fairTape_tag_acceptance_lower_of_effect M C₀ depth modes
    (d.tag.bellEffectCorrect M d.attempts hTag hBounds) hN hGrid hCal γ hPrep hPass

end

end QSampVerif.HNTest.NativeMeasurement
