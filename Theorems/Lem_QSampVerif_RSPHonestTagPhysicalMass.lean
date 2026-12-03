import Theorems.Lem_QSampVerif_RSPHonestTagSlices
import Theorems.Lem_QSampVerif_RSPHonestTagPaths
import Theorems.Lem_QSampVerif_RSPTagResources
import Theorems.Lem_QSampVerif_RSPHonestTagSelection

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeEvalProgram NativeProgramEncoding
open IndependentEnsembleHybrid
open BoundedStackExecution Turing E261Clock
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {r : ℕ} [NeZero r] {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- The exact accepted raw-program interfaces of the published tag compiler. -/
def SourceTagCompilerCorrect (f : Str → Str) : Prop :=
  ∀ (r stride base width gates reports : ℕ) [NeZero r] (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin width),
    (∀ i j, (bank (i, j)).val = stride * i.val + base + j.val) →
    let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
    (rspTagEval r width ports).circ.flatten.length ≤ gates →
    (rspTagEval r width ports).outW.length ≤ reports →
    f (tagProgramHeader r stride base width gates reports ++ rspVerifierTagMessage r log) =
      rawEvalProgram width gates reports (rspTagEval r width ports) (by exact le_rfl)

theorem sourceTagCompiler_exists : ∃ f : Str → Str, PolyTimeComputable f ∧ SourceTagCompilerCorrect f :=
  rspTagRawProgram_polytime

/-- The final physical round has the literal Bell readout effect on the
selected attempt banks, even with additional data operations. -/
def TagRoundBounds.BellEffectCorrect (d : TagRoundBounds r) (A : TM2ComputableAux Bool Bool)
    [∀ k, Fintype (A.tm.Γ k)] (N : ℕ) : Prop :=
  ∀ (log : RSPAttemptLog), log.attempts = N →
    ∀ (hStride : d.base + 9 ≤ d.stride) (hFit : log.attempts * d.stride ≤ d.pipeline.data)
      (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
      (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup),
      let ports := rspTagIncidenceWire r (d.attemptBank log.attempts hStride hFit) (rspTagChosenAttempts r log hKeep hb hn)
      let E := rspTagEval r d.pipeline.data ports
      let e := dataWire (d.pipeline.layout A)
      let direct : RoundStep (d.width A) := ⟨[], Steane.embedCircuit e E.circ, E.outW.map e⟩
      let packet := rspVerifierTagMessage r log
      let pass := rspTagReplyAccepted r log
      ∀ (ψ : QState (d.width A)),
        TagInterpreterReady (d.pipeline.compilerWires A) (fun _ => false) ψ →
        (quad (nativeRoundEffect (d.step A) packet pass) ψ).re =
          (quad (nativeRoundEffect direct [] pass) ψ).re

theorem TagRoundBounds.bellEffectCorrect (d : TagRoundBounds r) (N : ℕ)
    (hCompiler : SourceTagCompilerCorrect f)
    (hBounds : d = rspTagBounds M r N d.stride d.base) :
    d.BellEffectCorrect M.toTM2ComputableAux N := by
  intro log hAttempts hStride hFit hKeep hb hn
  let bank := d.attemptBank log.attempts hStride hFit
  let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
  let E := rspTagEval r d.pipeline.data ports
  let packet := rspVerifierTagMessage r log
  dsimp only
  intro ψ hReady
  have hPacket' : packet.length ≤ rspTagPacketBound r N := by
    rw [← hAttempts]
    exact rspVerifierTagMessage_length_le r log hb hn
  have hPacket : packet.length ≤ d.packetLength := by
    rw [show d.packetLength = rspTagPacketBound r N from congrArg TagRoundBounds.packetLength hBounds]
    exact hPacket'
  have hTime : M.time.eval (d.header ++ packet).length ≤ d.pipeline.time := by
    rw [hBounds]
    exact (rspTagBounds_compiler_fits M r N d.stride d.base packet hPacket').1
  have hCap : (d.header ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap := by
    rw [hBounds]
    exact (rspTagBounds_compiler_fits M r N d.stride d.base packet hPacket').2
  have hG : E.circ.flatten.length ≤ d.pipeline.gates := by
    rw [rspTagEval_gateLength]
    exact (congrArg (fun t : TagRoundBounds r => t.pipeline.gates) hBounds).ge
  have hR : E.outW.length ≤ d.pipeline.reports :=
    (rspTagNativeStep_report_length r ports).le.trans d.reportLength.ge
  have hRaw := hCompiler r d.stride d.base d.pipeline.data d.pipeline.gates d.pipeline.reports
    log hKeep hb hn bank (fun _ _ => rfl) hG hR
  exact d.effect_eq_direct M log hKeep hb hn bank hPacket hTime hCap ψ hReady hG hRaw

/-- The physical adaptive tag round has exactly the chronological retained
product effect for any fixed-tape and raw-report branch meeting the counters. -/
theorem HonestRSPSchedule.tagEffect_eq_retainedProduct_of_effect (d : HonestRSPSchedule r)
    (hTag : d.tag.BellEffectCorrect M.toTM2ComputableAux d.attempts)
    (message : ℕ → Str) (reports : Fin d.attempts → d.AttemptOutcome)
    (log : RSPAttemptLog) (hAttempts : log.attempts = d.attempts)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) :
    let A := M.toTM2ComputableAux
    let keep := (rspTagChosenAttempts r log hKeep hb hn).trans (Fin.castLEEmb hAttempts.le)
    let ψ := pathState (d.prover A) message 0 (2 * d.attempts) (d.sourcePaths A reports) (zeroState (d.prover A).n)
    let states := fun i => d.attemptState message reports i (zeroState d.attempt.n)
    (quad (nativeRoundEffect (d.tag.step A) (rspVerifierTagMessage r log) (rspTagReplyAccepted r log)) ψ).re =
      (∏ i : Outside keep, bornWeight (states i.val)) *
        ∑ s : RSPTagVertex r → d.AttemptSpectator,
          (quad (rspRetainedTagEffect r log) (d.retainedProduct keep states s)).re := by
  let A := M.toTM2ComputableAux
  let keep₀ := rspTagChosenAttempts r log hKeep hb hn
  let keep := keep₀.trans (Fin.castLEEmb hAttempts.le)
  let path := d.sourcePaths A reports
  let ψ := pathState (d.prover A) message 0 (2 * d.attempts) path (zeroState (d.prover A).n)
  let states := fun i => d.attemptState message reports i (zeroState d.attempt.n)
  let packet := rspVerifierTagMessage r log
  have hFitsData : log.attempts * d.tag.stride ≤ d.tag.pipeline.data := by
    rw [hAttempts]
    exact d.dataFits
  let bank := d.tag.attemptBank log.attempts d.bankFits hFitsData
  let e := dataWire (d.tag.pipeline.layout A)
  let ports := rspTagIncidenceWire r bank keep₀
  let E := rspTagEval r d.tag.pipeline.data ports
  have hPlace : ports.trans e = rspTagIncidenceWire r (d.attemptReferences A) keep := by
    apply Function.Embedding.ext
    intro p
    let v := (rspTagPort r p).1
    let j := (rspTagPort r p).2.succ
    change e (bank (keep₀ v, j)) = d.attemptWire A (keep v) (d.reference j)
    rw [HonestRSPSchedule.attemptWire_reference A d (keep v) j]
    apply congrArg e
    apply Fin.ext
    rfl
  have hReady := d.path_tag_ready A message path
  have hDirect := hTag log hAttempts d.bankFits hFitsData hKeep hb hn ψ hReady
  have hEmbed := rspTagNativeStep_embed e ports
  change rspTagNativeStep r (ports.trans e) = ⟨[], Steane.embedCircuit e E.circ, E.outW.map e⟩ at hEmbed
  change (quad (nativeRoundEffect (d.tag.step A) packet (rspTagReplyAccepted r log)) ψ).re = _
  refine hDirect.trans ?_
  rw [← hEmbed, hPlace]
  have hState : ψ = d.bankState A states := by
    have hStart : zeroState (d.prover A).n = d.bankState A (fun _ => zeroState d.attempt.n) := (d.bankState_zero A).symm
    unfold ψ
    rw [hStart]
    change pathState (d.prover A) message (2 * 0) (2 * d.attempts)
      (d.sourcePath A reports 0 d.attempts (by omega)) (d.bankState A (fun _ => zeroState d.attempt.n)) = _
    have hh := d.sourcePath_state A message reports 0 d.attempts (by omega) (fun _ => zeroState d.attempt.n)
    simpa only [Nat.zero_le, Nat.zero_add, Fin.isLt, and_self, if_true] using hh
  rw [hState]
  exact d.bankState_tagEffect A keep log states

theorem HonestRSPSchedule.tagEffect_eq_retainedProduct (d : HonestRSPSchedule r)
    (hCompiler : SourceTagCompilerCorrect f)
    (hBounds : d.tag = rspTagBounds M r d.attempts d.tag.stride d.tag.base)
    (message : ℕ → Str) (reports : Fin d.attempts → d.AttemptOutcome)
    (log : RSPAttemptLog) (hAttempts : log.attempts = d.attempts)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) :
    let A := M.toTM2ComputableAux
    let keep := (rspTagChosenAttempts r log hKeep hb hn).trans (Fin.castLEEmb hAttempts.le)
    let ψ := pathState (d.prover A) message 0 (2 * d.attempts) (d.sourcePaths A reports) (zeroState (d.prover A).n)
    let states := fun i => d.attemptState message reports i (zeroState d.attempt.n)
    (quad (nativeRoundEffect (d.tag.step A) (rspVerifierTagMessage r log) (rspTagReplyAccepted r log)) ψ).re =
      (∏ i : Outside keep, bornWeight (states i.val)) *
        ∑ s : RSPTagVertex r → d.AttemptSpectator,
          (quad (rspRetainedTagEffect r log) (d.retainedProduct keep states s)).re  :=
  d.tagEffect_eq_retainedProduct_of_effect M (d.tag.bellEffectCorrect M d.attempts hCompiler hBounds)
    message reports log hAttempts hKeep hb hn

theorem rspAttemptChecks_kept_size {C₀ depth K : ℕ} {log : RSPAttemptLog}
    (h : rspAttemptChecks C₀ depth K log = true) : K ≤ log.retained.length := by
  simp only [rspAttemptChecks, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- The fixed-tape honest acceptance is the retained product effect weighted
by the source counter predicate and the independent unretained Born masses. -/
theorem HonestRSPSchedule.fixedTape_retained_acceptance_of_effect (d : HonestRSPSchedule r)
    (hTag : d.tag.BellEffectCorrect M.toTM2ComputableAux d.attempts)
    (S : QFHEScheme) (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode)
    (decode : RSPFirstDecoder) (tape : Str)
    (hAttempts : d.attempts = rspAttemptCount C₀ modes.length depth) (hGrid : r * r ≤ modes.length) :
    let A := M.toTM2ComputableAux
    let message := rspIndexedMessage S κ L bits C₀ depth modes tape
    let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
    runParty (rspTagTapeParty S κ L bits C₀ depth r modes decode tape) (d.prover A) (2 * d.attempts + 1) (some [true]) =
      ∑ a : Fin d.attempts → d.AttemptOutcome,
        let replies := fun i => (rawAttemptReplies d a).getD i ([], [])
        let log := rspIndexedLog decode C₀ depth modes coins replies d.attempts
        if h : rspAttemptChecks C₀ depth modes.length log = true then
          have hKeep : r * r ≤ log.retained.length := hGrid.trans (rspAttemptChecks_kept_size h)
          let hb := rspIndexedLog_retained_banks C₀ depth modes decode coins replies d.attempts
          let keep := rspTagChosenAttempts r log hKeep hb.1 hb.2
          let states := fun i => d.attemptState message a i (zeroState d.attempt.n)
          (∏ i : Outside keep, bornWeight (states i.val)) *
            ∑ s : RSPTagVertex r → d.AttemptSpectator,
              (quad (rspRetainedTagEffect r log) (d.retainedProduct keep states s)).re
        else 0 := by
  let A := M.toTM2ComputableAux
  let P := d.prover A
  let N := d.attempts
  let message := rspIndexedMessage S κ L bits C₀ depth modes tape
  let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
  let expr (a : Path P 0 (2 * N)) :=
    let raw := (pathTranscript P message 0 (2 * N) a).map Prod.snd
    let log := rspVerifierPrefixLog S κ L bits C₀ depth modes decode tape raw
    if rspAttemptChecks C₀ depth modes.length log then
      (quad (nativeRoundEffect (d.tag.step A) (rspVerifierTagMessage r log) (rspTagReplyAccepted r log))
        (pathState P message 0 (2 * N) a (zeroState P.n))).re else 0
  dsimp only
  rw [d.fixedTape_tag_acceptance A S κ L bits C₀ depth modes decode tape hAttempts]
  change (∑ a, expr a) = _
  rw [← (d.sourcePaths A).sum_comp expr]
  apply Finset.sum_congr rfl
  intro a _
  let replies := fun i => (rawAttemptReplies d a).getD i ([], [])
  let log := rspIndexedLog decode C₀ depth modes coins replies N
  let states := fun i => d.attemptState message a i (zeroState d.attempt.n)
  let actual := rspVerifierPrefixLog S κ L bits C₀ depth modes decode tape
    ((pathTranscript P message 0 (2 * N) (d.sourcePaths A a)).map Prod.snd)
  let ψ : QState (d.tag.width A) := pathState P message 0 (2 * N) (d.sourcePaths A a) (zeroState P.n)
  let eval (h : RSPAttemptLog) :=
    (quad (nativeRoundEffect (d.tag.step A) (rspVerifierTagMessage r h) (rspTagReplyAccepted r h)) ψ).re
  have hActual : actual = log := d.sourcePaths_log A S κ L bits C₀ depth modes decode tape message a
  let mass (h : rspAttemptChecks C₀ depth modes.length log = true) :=
    let hb := rspIndexedLog_retained_banks C₀ depth modes decode coins replies N
    let keep := rspTagChosenAttempts r log (hGrid.trans (rspAttemptChecks_kept_size h)) hb.1 hb.2
    (∏ i : Outside keep, bornWeight (states i.val)) *
      ∑ s : RSPTagVertex r → d.AttemptSpectator,
        (quad (rspRetainedTagEffect r log) (d.retainedProduct keep states s)).re
  change (if rspAttemptChecks C₀ depth modes.length actual then eval actual else 0) =
    if h : rspAttemptChecks C₀ depth modes.length log = true then mass h else 0
  rw [hActual]
  by_cases h : rspAttemptChecks C₀ depth modes.length log = true
  · rw [if_pos h, dif_pos h]
    have hKeep : r * r ≤ log.retained.length := hGrid.trans (rspAttemptChecks_kept_size h)
    have hb := rspIndexedLog_retained_banks C₀ depth modes decode coins replies N
    exact d.tagEffect_eq_retainedProduct_of_effect M hTag message a log rfl hKeep hb.1 hb.2
  · rw [if_neg h, dif_neg h]

theorem HonestRSPSchedule.fixedTape_retained_acceptance (d : HonestRSPSchedule r)
    (hCompiler : SourceTagCompilerCorrect f)
    (hBounds : d.tag = rspTagBounds M r d.attempts d.tag.stride d.tag.base)
    (S : QFHEScheme) (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode)
    (decode : RSPFirstDecoder) (tape : Str)
    (hAttempts : d.attempts = rspAttemptCount C₀ modes.length depth) (hGrid : r * r ≤ modes.length) :
    let A := M.toTM2ComputableAux
    let message := rspIndexedMessage S κ L bits C₀ depth modes tape
    let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
    runParty (rspTagTapeParty S κ L bits C₀ depth r modes decode tape) (d.prover A) (2 * d.attempts + 1) (some [true]) =
      ∑ a : Fin d.attempts → d.AttemptOutcome,
        let replies := fun i => (rawAttemptReplies d a).getD i ([], [])
        let log := rspIndexedLog decode C₀ depth modes coins replies d.attempts
        if h : rspAttemptChecks C₀ depth modes.length log = true then
          have hKeep : r * r ≤ log.retained.length := hGrid.trans (rspAttemptChecks_kept_size h)
          let hb := rspIndexedLog_retained_banks C₀ depth modes decode coins replies d.attempts
          let keep := rspTagChosenAttempts r log hKeep hb.1 hb.2
          let states := fun i => d.attemptState message a i (zeroState d.attempt.n)
          (∏ i : Outside keep, bornWeight (states i.val)) *
            ∑ s : RSPTagVertex r → d.AttemptSpectator,
              (quad (rspRetainedTagEffect r log) (d.retainedProduct keep states s)).re
        else 0  :=
  d.fixedTape_retained_acceptance_of_effect M (d.tag.bellEffectCorrect M d.attempts hCompiler hBounds)
    S κ L bits C₀ depth modes decode tape hAttempts hGrid

end

end QSampVerif.HNTest.NativeMeasurement
