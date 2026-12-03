import Theorems.Lem_QSampVerif_RSPPhysicalFrontTape
import Theorems.Lem_QSampVerif_RSPCanonicalCompactTerminalLaw
import Theorems.Lem_QSampVerif_RSPPlacedTerminalEffect

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeRoundSerializer RSPMBQCSharedReplay
open NativeEvalProgram HonestSourceEval BoundedStackExecution Turing IndependentEnsembleHybrid
open scoped Matrix Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {f g : Str → Str}
variable (B : TM2ComputableInPolyTime (id : Str → Str) id g) [∀ k, Fintype (B.tm.Γ k)]
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- On a passing source branch, the original compiled Bell round and
copy schedule carry an arbitrary terminal effect to the same compact
paths as the canonical placed continuation. The original raw replies,
clipping, Bell check, and copy checks are all retained. -/
theorem rspPublicRoutedSchedule_tagCopy_terminalEffect (params : PublicSource) (hK : 11 ≤ params.circuit.k)
    (hCompiler : RoutedTagCompilerCorrect f) (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan)
    (tr : Transcript) (hLen : tr.length = 2*rspAttemptCount p.calibration p.modes.length p.defect)
    (hValid : p.Valid) (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hCap : 3 ≤ V.msgBound x) (hReport : 8*p.side^2 ≤ V.msgBound x)
    (hM : mbqcPlanVertices plans ≤ p.side*p.side)
    (hSetup : ∀ q : Transcript, setup (V.view x tape q) = p.encode)
    (hNext : ∀ q : Transcript, RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape q
      (2*rspAttemptCount p.calibration p.modes.length p.defect+1) p plans (V.next (V.view x tape q))) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let A := M.toTM2ComputableAux
    let d := rspPublicRoutedSchedule B M params p.side N hK
    let copies := dimensions plans
    let hData := rspPublicRoutedSchedule_data_fit B M params p.side N hK copies hM
    let srcRaw := tr.map fun row => row.2.take (V.msgBound x)
    let decode := sourceFirstDecoder p.evalCode
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape srcRaw
    let next := fun q => (V.next (V.view x tape q)).take (V.msgBound x)
    let Q := routedSourceMBQCProver A d copies hData
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let P := compactMBQCProver copies
    let k := P.steps.length
    ∀ (hCount : log.attempts = N) (_hKept : p.modes.length ≤ log.retained.length) (hKeep : p.side*p.side ≤ log.retained.length)
      (hb : ∀ q ∈ log.retained, q.attempt < log.attempts) (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup),
    let keep : RSPTagVertex p.side ↪ Fin d.attempts := (rspTagChosenAttempts p.side log hKeep hb hn).trans (Fin.castLEEmb hCount.le)
    let fit : d.attempts*d.tag.stride+p.side*p.side ≤ d.tag.pipeline.data := le_rfl
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let E := CanonicalMBQC.honestPlacement A d copies fit keep
    let C := remapProver ⟨CanonicalMBQC.width p.side copies,T.steps⟩ E
    let active := CanonicalMBQC.compactPlacement copies hM
    let placed := mbqcSplitPlacement (mbqcVertexCount copies) (routedComputationBase A d) (d.tag.width A)
      (routedComputationBase_fits A d copies hData) le_rfl
    next tr = rspVerifierTagMessage p.side log →
    ∀ (finish : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ)
      (ψ : QState (d.tag.width A)),
    TagInterpreterReady (d.tag.pipeline.compilerWires A) (fun _ => false) ψ →
    let φ := appendZeroState ψ (mbqcVertexCount copies*7)
    let actual (q : Transcript) :=
      let rel := q.drop tr.length
      let raw := (rel.headD ([],[])).2.take (V.msgBound x)
      if rspTagReplyAccepted p.side log raw &&
        validateCopies plans (tr.length+1) (rspMBQCKeyList log (mbqcPlanVertices plans) keyTape) maskTape V x q
      then finish (([],raw)::rel.drop 1) else 0
    let canonical (q : Transcript) := if T.accept axes labels q then finish q else 0
    (quad (adaptiveTerminalEffect Q next (fun q => liftReferenceEffect placed (actual q))
      (2*N) (k+1) tr) φ).re =
      (quad (adaptiveTerminalEffect C (T.next axes labels)
        (fun q => liftReferenceEffect (active.trans E) (canonical q)) 0 (k+1) []) φ).re := by
  intro N A d copies hData srcRaw decode log next Q T P k hCount hKept hKeep hb hn
    keep fit axes labels E C active placed hPacket finish ψ hReady φ actual canonical
  let n := d.tag.width A
  let scratch := mbqcVertexCount copies*7
  let lift := Fin.castLEEmb (Nat.le_add_right n scratch)
  let literal := CanonicalMBQC.honestLiteralTag A d fit keep
  let first := remapStep lift literal
  let real := remapStep lift (d.tag.step A)
  let data := routedComputationBase A d
  let hFit := routedComputationBase_fits A d copies hData
  let front := ((d.sourceSteps A) ++ [d.tag.step A]).map (remapStep lift)
  let send := T.next axes labels
  have hFront : front.length = 2*N+1 := by
    unfold front
    rw [List.length_map,List.length_append,d.sourceSteps_length A,List.length_singleton]
    rfl
  have hPlaced : active.trans E = placed := CanonicalMBQC.honestPlacement_compact A d copies hM fit keep
  have hMapped : (remapProver P placed).steps =
      let steps := placedMBQCSteps (n := n+scratch) data n copies hFit le_rfl
      steps.1 ++ steps.2 :=
    (placedMBQCSteps_full_remap data n copies hFit le_rfl).symm
  have hQ : Q.steps = front ++ (remapProver P placed).steps := by
    change (front ++ _) = front ++ (remapProver P placed).steps
    rw [hMapped]
    rfl
  have hC : C.steps = first :: (remapProver P placed).steps :=
    (CanonicalMBQC.honestPlacement_steps A d copies hM fit keep).trans (congrArg (first :: ·) hMapped.symm)
  have hReal : Q.steps[2*N]? = some real := routedSourceMBQC_tag_lookup A d copies hData
  have hFirst : C.steps[0]? = some first := by rw [hC]; rfl
  have hSend : send [] = [] := rfl
  have hWidth : real.outW.length = first.outW.length := by
    change ((d.tag.step A).outW.map lift).length = (literal.outW.map lift).length
    rw [List.length_map,List.length_map,d.tag.step_reportLength A]
    exact (rspTagNativeStep_report_length p.side _).symm
  let W : Qubits real.outW.length ≃ Qubits first.outW.length :=
    Equiv.arrowCongr (finCongr hWidth) (Equiv.refl Bool)
  have hWord (a : Qubits real.outW.length) : List.ofFn (W a) = List.ofFn a := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hWidth.symm
    · intro i hi hj
      simp only [List.getElem_ofFn]
      rfl
  rw [hPlaced,adaptiveTerminalEffect_first Q next _ _ k tr φ real hReal,
    adaptiveTerminalEffect_first C send _ 0 k [] φ first hFirst,hSend]
  let g (a : Qubits first.outW.length) :=
    (quad (adaptiveTerminalEffect C send (fun q => liftReferenceEffect placed (canonical q)) 1 k [([],List.ofFn a)])
      (rawResponse (some first) [] (List.ofFn a) φ)).re
  change _ = ∑ a, g a
  rw [← W.sum_comp g]
  apply Finset.sum_congr rfl
  intro a _
  let raw := List.ofFn a
  let prior := tr ++ [(next tr,raw)]
  let realState := rawResponse (some (d.tag.step A)) (rspVerifierTagMessage p.side log) raw ψ
  let directState := rawResponse (some literal) [] raw ψ
  let realPost := appendZeroState realState scratch
  let directPost := appendZeroState directState scratch
  have hPrior : prior.length = 2*N+1 := by
    unfold prior
    rw [List.length_append,List.length_singleton,hLen]
  have hRawLen : raw.length ≤ V.msgBound x := by
    have hLenReal : real.outW.length = (d.tag.step A).outW.length := List.length_map ..
    exact List.length_ofFn.le.trans (hLenReal.le.trans ((d.tag.step_reportLength A).le.trans hReport))
  have hSource : log = rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape
      (prior.map fun row => row.2.take (V.msgBound x)) := by
    change _ = rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape
      ((tr ++ [(next tr,raw)]).map fun row => row.2.take (V.msgBound x))
    simp only [List.map_append,List.map_cons,List.map_nil]
    rw [List.take_of_length_le hRawLen]
    exact (frontLog_appendBell S p tape srcRaw raw (by simpa only [srcRaw,List.length_map] using hLen)).1.symm
  have hMessage (tail : Transcript) : RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape (prior ++ tail)
      prior.length p plans (V.next (V.view x tape (prior ++ tail))) := by rw [hPrior]; exact hNext _
  have hClock : k = mbqcPlanEdgeRounds plans + (copies.map Prod.fst).sum :=
    retainedNext_compact_clock plans V x hCols
  have hEffect := frontTerminalEffect_afterBell_clipped S setup V x tape keyTape maskTape p plans prior raw log
    hCols hCap (hSetup prior) hValid hPlans hModes hSource hKept hKeep hM k hClock.le hMessage finish
  have hActual : adaptiveTerminalEffect P next actual 0 k prior =
      adaptiveTerminalEffect P send canonical 0 k [([],raw)] := by
    refine (adaptiveTerminalEffect_congr_prefix P next next actual _ 0 k prior prior (fun _ _ => rfl) ?_).trans hEffect
    intro tail _
    have hDrop : (prior++tail).drop tr.length = (next tr,raw)::tail := by
      unfold prior
      rw [List.append_assoc,List.drop_append_length]
      rfl
    have hPriorLen : prior.length = tr.length+1 := by simp only [prior,List.length_append,List.length_singleton]
    simp only [actual,hDrop,hPriorLen,List.headD_cons,List.drop_succ_cons,List.drop_zero,List.take_of_length_le hRawLen]
    have hTail : (prior++tail).drop (tr.length+1) = tail := by rw [← hPriorLen,List.drop_append_length]
    rw [hTail]
  have hTag := rspPublicRoutedSchedule_tag_marginal M B params hK hCompiler N log hCount hKeep hb hn ψ hReady raw
  have hMarginal : referenceMarginal placed (Matrix.vecMulVec realPost (star realPost)) =
      referenceMarginal placed (Matrix.vecMulVec directPost (star directPost)) := by
    let e := dataWire (d.tag.pipeline.layout A)
    let selected := wireOffset (d.attempts*d.tag.stride) hData
    have h := referenceMarginal_appendScratch_congr e selected scratch realState directState hTag
    rw [routedComputation_dataWire A d copies hData,mbqcSplitPlacement_appendScratch] at h
    exact h
  have hRealPost : rawResponse (some real) (next tr) raw φ = realPost := by
    rw [hPacket]
    exact rawResponse_appendZero scratch (d.tag.step A) _ raw ψ
  have hDirectPost : rawResponse (some first) [] raw φ = directPost :=
    rawResponse_appendZero scratch literal [] raw ψ
  change
    (quad (adaptiveTerminalEffect ⟨n+scratch,Q.steps⟩ next (fun q => liftReferenceEffect placed (actual q)) (2*N+1) k prior)
      (rawResponse (some real) (next tr) raw φ)).re =
    (quad (adaptiveTerminalEffect ⟨n+scratch,C.steps⟩ send (fun q => liftReferenceEffect placed (canonical q)) 1 k [([],List.ofFn (W a))])
      (rawResponse (some first) [] (List.ofFn (W a)) φ)).re
  rw [show List.ofFn (W a) = raw from hWord a,hRealPost,hDirectPost,hQ,hC,← hFront]
  have hA := adaptiveTerminalEffect_placedTail_marginal P placed front next actual 0 k prior realPost
  have hB := adaptiveTerminalEffect_placedTail_marginal P placed [first] send canonical 0 k [([],raw)] directPost
  rw [Nat.add_zero] at hA hB
  exact hA.trans (by rw [hActual,hMarginal]; exact hB.symm)

end

end QSampVerif.HNTest.NativeMeasurement
