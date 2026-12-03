import Theorems.Lem_QSampVerif_RSPPhysicalFrontContinuation

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

/-- All raw words on a native path survive a cap covering the scheduled
report widths. This applies to every branch, including zero-mass ones. -/
theorem pathTranscript_take_reports (P : Prover) (message : ℕ → Str) (cap : ℕ)
    (hReport : ∀ s ∈ P.steps, s.outW.length ≤ cap) (i k : ℕ) (a : Path P i k) :
    (pathTranscript P message i k a).map (fun row => row.2.take cap) =
      (pathTranscript P message i k a).map Prod.snd := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    obtain ⟨head,tail⟩ := a
    have hLen (s : Option (RoundStep P.n)) (he : P.steps[i]? = s) (a : Outcome s) : (reply s a).length ≤ cap := by
      cases s with
      | none => exact Nat.zero_le _
      | some s =>
        change Qubits s.outW.length at a
        change (List.ofFn a).length ≤ cap
        rw [List.length_ofFn]
        exact hReport s (List.mem_of_getElem? he)
    change (reply P.steps[i]? head).take cap :: _ = reply P.steps[i]? head :: _
    rw [List.take_of_length_le (hLen _ rfl head),ih]

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeRoundSerializer RSPMBQCSharedReplay
open NativeEvalProgram HonestSourceEval BoundedStackExecution Turing IndependentEnsembleHybrid
open scoped Matrix Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {f g : Str → Str}
variable (B : TM2ComputableInPolyTime (id : Str → Str) id g) [∀ k, Fintype (B.tm.Γ k)]
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

private theorem bankState_tagReady {r : ℕ} (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
    (d : HonestRSPSchedule r) (states : Fin d.attempts → QState d.attempt.n) :
    TagInterpreterReady (d.tag.pipeline.compilerWires A) (fun _ => false) (d.bankState A states) := by
  apply d.tagInterpreterReady A
  intro y hy j hj
  have h : ∀ w, (¬∃ i k, d.attemptWire A i k = w) → y w = false := by
    by_contra hh
    apply hy
    unfold HonestRSPSchedule.bankState
    rw [if_neg hh,mul_zero]
  apply h j
  rintro ⟨i,k,rfl⟩
  exact hj (d.attemptWire_in_data A i k)

private theorem routedSourceMBQC_tag_lookup {r : ℕ} (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
    (d : HonestRSPSchedule r) (copies : List MBQCDimensions)
    (hData : d.attempts*d.tag.stride+mbqcVertexCount copies ≤ d.tag.pipeline.data) :
    let scratch := mbqcVertexCount copies*7
    let lift := Fin.castLEEmb (Nat.le_add_right (d.tag.width A) scratch)
    (routedSourceMBQCProver A d copies hData).steps[2*d.attempts]? = some (remapStep lift (d.tag.step A)) := by
  intro scratch lift
  let core := d.sourceSteps A ++ [d.tag.step A]
  have hLen : core.length = 2*d.attempts+1 := by
    unfold core
    rw [List.length_append,d.sourceSteps_length A,List.length_singleton]
  let placed := placedMBQCSteps (n := d.tag.width A+scratch) (routedComputationBase A d) (d.tag.width A) copies
    (routedComputationBase_fits A d copies hData) (Nat.le_refl _)
  change ((core.map (remapStep lift)) ++ (placed.1 ++ placed.2))[2*d.attempts]? = _
  rw [List.getElem?_append_left (by rw [List.length_map,hLen]; omega),List.getElem?_map]
  have hAt : core[2*d.attempts]? = some (d.tag.step A) := by
    unfold core
    rw [← d.sourceSteps_length A,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  rw [hAt]
  rfl

private theorem runFrom_terminal_false (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (i k : ℕ) (tr : Transcript) (ψ : QState P.n) (h : ∀ tail : Transcript, tail.length = k → accept (tr ++ tail) = false) :
    runFrom (party next accept) P (some [true]) i k tr ψ = 0 := by
  rw [runFrom_eq_adaptiveEffect,adaptiveEffect_zero_of_terminal_rejection P next accept i k tr h]
  simp [quad]

/-- The complete fixed-tape honest preparation experiment is exactly the
accepted retained-bank mass summed over the actual source outcomes. Terms
for failed counters vanish. The remaining terms use the canonical bounded
retained effect on the physical attempt products. -/
theorem rspPublicRoutedSchedule_fixedTape (params : PublicSource) (hK : 11 ≤ params.circuit.k)
    (hCompiler : RoutedTagCompilerCorrect f) (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan)
    (hValid : p.Valid) (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hFit : SourcePacketsFit S p.security p.depth params.packetSize params.data params.gates params.reports)
    (hCap : rspHonestMessageCap p.side (rspAttemptCount p.calibration p.modes.length p.defect) params.packetSize params.reports ≤ V.msgBound x)
    (hM : mbqcPlanVertices plans ≤ p.side*p.side)
    (hSetup : ∀ q : Transcript, setup (V.view x tape q) = p.encode)
    (hNext : ∀ q : Transcript, RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape q
      (2*rspAttemptCount p.calibration p.modes.length p.defect+1) p plans (V.next (V.view x tape q)))
    (hOut : ∀ q : Transcript, 2*rspAttemptCount p.calibration p.modes.length p.defect+1+mbqcPlanEdgeRounds plans ≤ q.length →
      let start := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
      let raw := (q.take start).map fun row => row.2.take (V.msgBound x)
      let decode := sourceFirstDecoder p.evalCode
      let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape raw
      let src := rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes decode tape raw
      let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
      V.output (V.view x tape q) = if src && validateCopies plans start keys maskTape V x q then some [] else none) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let A := M.toTM2ComputableAux
    let d := rspPublicRoutedSchedule B M params p.side N hK
    let copies := dimensions plans
    let hData := rspPublicRoutedSchedule_data_fit B M params p.side N hK copies hM
    let Q := routedSourceMBQCProver A d copies hData
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let k := mbqcPlanEdgeRounds plans + (copies.map Prod.fst).sum
    let message := rspIndexedMessage S p.security p.depth p.bits p.calibration p.defect p.modes tape
    let decode := sourceFirstDecoder p.evalCode
    let coins := fun i => rspAttemptCoinsAt S p.security p.depth p.bits i tape
    runParty (V.party x tape) Q (2*N+(k+1)) (some []) =
      ∑ a : Fin d.attempts → d.AttemptOutcome,
        let replies := fun j => (rawAttemptReplies d a).getD j ([],[])
        let log := rspIndexedLog decode p.calibration p.defect p.modes coins replies N
        if h : rspAttemptChecks p.calibration p.defect p.modes.length log = true then
          let hKeep : p.side*p.side ≤ log.retained.length := hValid.2.2.2.2 ▸ rspAttemptChecks_kept_size h
          let hb := rspIndexedLog_retained_banks p.calibration p.defect p.modes decode coins replies N
          let keep := rspTagChosenAttempts p.side log hKeep hb.1 hb.2
          let states := fun i => d.attemptState message a i (zeroState d.attempt.n)
          (∏ i : Outside keep, bornWeight (states i.val)) * ∑ s : RSPTagVertex p.side → d.AttemptSpectator,
            (quad (T.effect log) (d.retainedProduct keep states s)).re
        else 0 := by
  intro N A d copies hData Q T k message decode coins
  let P := d.prover A
  let scratch := mbqcVertexCount copies*7
  let next := fun q => (V.next (V.view x tape q)).take (V.msgBound x)
  let accept := fun q => decide (V.output (V.view x tape q) = some [])
  have hFirst (tr : Transcript) (hLen : tr.length < 2*N) : next tr = message tr.length :=
    rspFront_indexedMessage_eq S setup V x tape keyTape maskTape p plans tr params.packetSize params.data params.gates
      params.reports hFit hCap hValid (hSetup tr) hLen (hNext tr)
  have hRun := HonestRSPSchedule.routedMBQC_prefix_outcomes A d copies hData next accept message hFirst (k+1)
  change runFrom (V.party x tape) Q (some []) 0 (2*N+(k+1)) [] (zeroState Q.n) = _
  rw [runFrom_front_accept V Q x tape,show runFrom (party next accept) Q (some [true]) 0 (2*N+(k+1)) [] (zeroState Q.n) = _ from hRun]
  have hFits (s : RoundStep P.n) (hs : s ∈ P.steps) : s.outW.length ≤ V.msgBound x := by
    let source := params.bounds B
    have hSource := sourceSchedule_report_fits A B.toTM2ComputableAux d.tag N source questionCap hK
      le_rfl rfl (Nat.le_add_right _ _) params.packetSize
    exact (hSource s hs).trans hCap
  have hCap3 : 3 ≤ V.msgBound x := by
    unfold rspHonestMessageCap at hCap
    omega
  have hReport : 8*p.side^2 ≤ V.msgBound x := by
    unfold rspHonestMessageCap at hCap
    omega
  apply Finset.sum_congr rfl
  intro a _
  let path := d.sourcePaths A a
  let tr := pathTranscript P message 0 (2*N) path
  let srcRaw := tr.map fun row => row.2.take (V.msgBound x)
  let replies := fun j => (rawAttemptReplies d a).getD j ([],[])
  let indexed := rspIndexedLog decode p.calibration p.defect p.modes coins replies N
  let states := fun i => d.attemptState message a i (zeroState d.attempt.n)
  let ψ := d.bankState A states
  let φ := appendZeroState ψ scratch
  have hLen : tr.length = 2*N := pathTranscript_length P message 0 (2*N) path
  have hClipped : srcRaw = tr.map Prod.snd := pathTranscript_take_reports P message (V.msgBound x) hFits 0 (2*N) path
  have hLog : rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape srcRaw = indexed := by
    rw [hClipped]
    exact d.sourcePaths_log A S p.security p.depth p.bits p.calibration p.defect p.modes decode tape message a
  have hOut' (raw : Str) (hRaw : raw.length ≤ V.msgBound x) (tail : Transcript) (hTail : tail.length = k) :
      let prior := tr ++ [(next tr,raw)]
      accept (prior ++ tail) = (rspAttemptChecks p.calibration p.defect p.modes.length indexed && rspTagReplyAccepted p.side indexed raw &&
        validateCopies plans prior.length (rspMBQCKeyList indexed (mbqcPlanVertices plans) keyTape) maskTape V x (prior ++ tail)) := by
    let prior := tr ++ [(next tr,raw)]
    have hPrior : prior.length = 2*N+1 := by simp only [prior,List.length_append,List.length_singleton,hLen]
    have hi : 2*N+1+mbqcPlanEdgeRounds plans ≤ (prior ++ tail).length := by
      rw [List.length_append,hPrior,hTail]
      dsimp only [k]
      omega
    have ho := hOut (prior ++ tail) hi
    dsimp only at ho
    have hm := frontAccept_appendBell S V x tape keyTape maskTape p plans tr (next tr) raw tail hLen hRaw
    dsimp only at hm
    rw [← hPrior] at ho
    have h := hm ho
    change accept (prior ++ tail) = (rspAttemptChecks p.calibration p.defect p.modes.length _ && _ && _) at h
    change _ = _
    rw [← hLog]
    exact h
  by_cases hPass : rspAttemptChecks p.calibration p.defect p.modes.length indexed = true
  · rw [dif_pos hPass]
    have hKept : p.modes.length ≤ indexed.retained.length := rspAttemptChecks_kept_size hPass
    have hKeep : p.side*p.side ≤ indexed.retained.length := hValid.2.2.2.2 ▸ hKept
    have hCounts := rspIndexedLog_retained_banks p.calibration p.defect p.modes decode coins replies N
    let keep := rspTagChosenAttempts p.side indexed hKeep hCounts.1 hCounts.2
    have hPacket : next tr = rspVerifierTagMessage p.side indexed := by
      have hSpec := rspFront_sourceMessage_eq S setup V x tape keyTape maskTape p plans tr params.packetSize params.data params.gates
        params.reports hFit hCap hValid (hSetup tr) (by omega) (hNext tr)
      change next tr = _ at hSpec
      have hMsg := rspVerifierNext_tag S p.security p.depth p.bits p.calibration p.defect p.side p.modes decode tape srcRaw
        (by simpa only [srcRaw,List.length_map] using hLen)
      change next tr = _
      exact hSpec.trans (hMsg.trans (by rw [hLog,hPass]; rfl))
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape srcRaw
    let mass (log : RSPAttemptLog) (hCount : log.attempts = N) (hKeep : p.side*p.side ≤ log.retained.length)
        (hb : ∀ q ∈ log.retained, q.attempt < log.attempts) (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) :=
      let picked := (rspTagChosenAttempts p.side log hKeep hb hn).trans (Fin.castLEEmb hCount.le)
      (∏ i : Outside picked, bornWeight (states i.val)) * ∑ s : RSPTagVertex p.side → d.AttemptSpectator,
        (quad (T.effect log) (d.retainedProduct picked states s)).re
    have hPost (log : RSPAttemptLog) (hEq : log = rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape srcRaw)
        (hCount : log.attempts = N) (hKept : p.modes.length ≤ log.retained.length) (hKeep : p.side*p.side ≤ log.retained.length)
        (hb : ∀ q ∈ log.retained, q.attempt < log.attempts) (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
        (hp : next tr = rspVerifierTagMessage p.side log)
        (hAccept : ∀ raw : Str, raw.length ≤ V.msgBound x → ∀ tail : Transcript, tail.length = k →
          let prior := tr ++ [(next tr,raw)]
          accept (prior ++ tail) = (rspTagReplyAccepted p.side log raw && validateCopies plans prior.length
            (rspMBQCKeyList log (mbqcPlanVertices plans) keyTape) maskTape V x (prior ++ tail))) :
        runFrom (party next accept) Q (some [true]) (2*N) (k+1) tr φ = mass log hCount hKeep hb hn := by
      subst log
      have h := rspPublicRoutedSchedule_tagAndCopies B M params hK hCompiler S setup V x tape keyTape maskTape p plans tr hLen
        hValid hPlans hModes hCols hCap3 hReport hM hSetup hNext hCount hKept hKeep hb hn hp hAccept ψ (bankState_tagReady A d states)
      let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape srcRaw
      let picked := (rspTagChosenAttempts p.side log hKeep hb hn).trans (Fin.castLEEmb hCount.le)
      have hLenT : T.steps.length = k+1 := by
        let step := CanonicalMBQC.tail copies hM
        change (CanonicalMBQC.tag p.side copies :: (step.1 ++ step.2)).length = _
        have hmFits : mbqcVertexCount copies ≤ p.side*p.side := hM
        have hl := placedMBQCSteps_length (n := CanonicalMBQC.width p.side copies)
          (p.side*p.side*9) (p.side*p.side*9+p.side*p.side) copies
          (by omega) (by unfold CanonicalMBQC.width CanonicalMBQC.work; omega)
        change step.1.length = _ ∧ step.2.length = _ at hl
        rw [List.length_cons,List.length_append,hl.1,hl.2]
        have ht : (copies.map MBQCDimensions.terminalRounds).sum = (copies.map Prod.fst).sum := by
          congr 1
          apply List.ext_getElem
          · simp only [List.length_map]
          · intro j hj hj'
            have hIndex : j < copies.length := by simpa only [List.length_map] using hj
            have hPositive : 0 < (copies[j]'hIndex).2 := hCols ⟨j,hIndex⟩
            simp only [List.getElem_map,MBQCDimensions.terminalRounds,if_pos hPositive]
        rw [ht]
        rfl
      have hm := CanonicalMBQC.honestPlacement_mass A d copies (show d.attempts*d.tag.stride+p.side*p.side ≤ d.tag.pipeline.data from le_rfl)
        T log hKeep picked states
      dsimp only at h hm
      rw [hLenT] at hm
      exact h.trans hm
    have hh := hPost indexed hLog.symm rfl hKept hKeep hCounts.1 hCounts.2 hPacket (fun raw hr tail ht => by
      have hh := hOut' raw hr tail ht
      simpa only [hPass,Bool.true_and] using hh)
    exact hh
  · rw [dif_neg hPass]
    change runFrom (party next accept) Q (some [true]) (2*N) (k+1) tr φ = 0
    let lift := Fin.castLEEmb (Nat.le_add_right (d.tag.width A) scratch)
    let first := remapStep lift (d.tag.step A)
    have hAt : Q.steps[2*N]? = some first := routedSourceMBQC_tag_lookup A d copies hData
    rw [runFrom_some_rawReports Q next accept (2*N) k tr φ first hAt]
    apply Finset.sum_eq_zero
    intro y _
    let raw := List.ofFn y
    have hRaw : raw.length ≤ V.msgBound x := by
      change (List.ofFn y).length ≤ V.msgBound x
      rw [List.length_ofFn]
      have hWidth : first.outW.length = (d.tag.step A).outW.length := List.length_map ..
      exact hWidth.le.trans ((d.tag.step_reportLength A).le.trans hReport)
    apply runFrom_terminal_false
    intro tail ht
    have h := hOut' raw hRaw tail ht
    exact h.trans (by rw [Bool.eq_false_iff.mpr hPass]; rfl)

end

end QSampVerif.HNTest.NativeMeasurement
