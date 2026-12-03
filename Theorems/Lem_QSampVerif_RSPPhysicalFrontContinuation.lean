import Theorems.Lem_QSampVerif_RSPCompiledBellController

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

/-- Expand a native round using its literal raw reports, retaining the same
adaptive verifier and prover on all subsequent rounds. -/
theorem runFrom_some_rawReports (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (i k : ℕ) (tr : Transcript) (ψ : QState P.n) (s : RoundStep P.n) (hStep : P.steps[i]? = some s) :
    runFrom (party next accept) P (some [true]) i (k+1) tr ψ =
      ∑ a : Qubits s.outW.length, runFrom (party next accept) P (some [true]) (i+1) k
        (tr ++ [(next tr,List.ofFn a)]) (rawResponse (some s) (next tr) (List.ofFn a) ψ) := by
  have hCoin (z : ℝ) : (∑ _ : Qubits 0, z) = z := by simp
  let continuation (raw : Str) (φ : QState P.n) := runFrom (party next accept) P (some [true])
    (i+1) k (tr ++ [(next tr,raw)]) φ
  change ((2 : ℝ)^0)⁻¹ * (∑ _ : Qubits 0, match P.steps[i]? with
    | none => continuation [] ψ
    | some step => ∑ a : Qubits step.outW.length, continuation (List.ofFn a)
        (project step.outW a (runLayered step.circ (loadX step.inW (padEnc (next tr)) ψ)))) = _
  simp only [pow_zero,inv_one,one_mul,hStep,hCoin]
  apply Finset.sum_congr rfl
  intro a _
  rw [show rawResponse (some s) (next tr) (List.ofFn a) ψ = response (some s) (next tr) ψ a from
    rawResponse_reply (some s) (next tr) a ψ]
  rfl

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeRoundSerializer RSPMBQCSharedReplay
open NativeEvalProgram HonestSourceEval BoundedStackExecution Turing
open scoped Matrix Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {f g : Str → Str}
variable (B : TM2ComputableInPolyTime (id : Str → Str) id g) [∀ k, Fintype (B.tm.Γ k)]
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- The actual compiled verifier after passing the source counter has the
canonical retained acceptance mass on the same physical input and wires.
This includes the routed interpreter, all Bell outcomes, and the full
adaptive copy replay on each outcome. -/
theorem rspPublicRoutedSchedule_tagAndCopies (params : PublicSource) (hK : 11 ≤ params.circuit.k)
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
    let accept := fun q => decide (V.output (V.view x tape q) = some [])
    let Q := routedSourceMBQCProver A d copies hData
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let k := mbqcPlanEdgeRounds plans + (copies.map Prod.fst).sum
    ∀ (hCount : log.attempts = N) (_hKept : p.modes.length ≤ log.retained.length) (hKeep : p.side*p.side ≤ log.retained.length)
      (hb : ∀ q ∈ log.retained, q.attempt < log.attempts) (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup),
    let keep : RSPTagVertex p.side ↪ Fin d.attempts := (rspTagChosenAttempts p.side log hKeep hb hn).trans (Fin.castLEEmb hCount.le)
    let fit : d.attempts*d.tag.stride+p.side*p.side ≤ d.tag.pipeline.data := le_rfl
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let E := CanonicalMBQC.honestPlacement A d copies fit keep
    let C := remapProver ⟨CanonicalMBQC.width p.side copies,T.steps⟩ E
    next tr = rspVerifierTagMessage p.side log →
    (∀ raw : Str, raw.length ≤ V.msgBound x → ∀ tail : Transcript, tail.length = k →
      let prior := tr ++ [(next tr,raw)]
      accept (prior ++ tail) = (rspTagReplyAccepted p.side log raw && validateCopies plans prior.length
        (rspMBQCKeyList log (mbqcPlanVertices plans) keyTape) maskTape V x (prior ++ tail))) →
    ∀ ψ : QState (d.tag.width A), TagInterpreterReady (d.tag.pipeline.compilerWires A) (fun _ => false) ψ →
    let φ := appendZeroState ψ (mbqcVertexCount copies*7)
    runFrom (party next accept) Q (some [true]) (2*N) (k+1) tr φ =
      runFrom (party (T.next axes labels) (T.accept axes labels)) C (some [true]) 0 (k+1) [] φ := by
  intro N A d copies hData srcRaw decode log next accept Q T k hCount hKept hKeep hb hn keep fit axes labels E C hPacket hAccept ψ hReady φ
  let n := d.tag.width A
  let scratch := mbqcVertexCount copies*7
  let lift := Fin.castLEEmb (Nat.le_add_right n scratch)
  let literal := CanonicalMBQC.honestLiteralTag A d fit keep
  let first := remapStep lift literal
  let data := routedComputationBase A d
  let hFit := routedComputationBase_fits A d copies hData
  let steps := placedMBQCSteps (n := n+scratch) data n copies hFit (Nat.le_refl _)
  let front := ((d.sourceSteps A) ++ [d.tag.step A]).map (remapStep lift)
  let send := T.next axes labels
  let flag := T.accept axes labels
  have hC : C.steps = first :: (steps.1 ++ steps.2) := CanonicalMBQC.honestPlacement_steps A d copies hM fit keep
  have hFront : front.length = 2*N+1 := by
    unfold front
    rw [List.length_map,List.length_append,d.sourceSteps_length A,List.length_singleton]
    rfl
  have hSend : send [] = [] := rfl
  have hWidth : (d.tag.step A).outW.length = first.outW.length := by
    unfold first remapStep
    rw [List.length_map,d.tag.step_reportLength A]
    symm
    exact rspTagNativeStep_report_length p.side _
  let liftReport : Qubits (d.tag.step A).outW.length ≃ Qubits first.outW.length :=
    Equiv.arrowCongr (finCongr hWidth) (Equiv.refl Bool)
  have hRawWord (a : Qubits (d.tag.step A).outW.length) : List.ofFn (liftReport a) = List.ofFn a := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hWidth.symm
    · intro j hj hj'
      simp only [List.getElem_ofFn]
      rfl
  have hRawLen (a : Qubits (d.tag.step A).outW.length) : (List.ofFn a).length ≤ V.msgBound x := by
    rw [List.length_ofFn,d.tag.step_reportLength A]
    exact hReport
  rw [rspPublicRoutedSchedule_tagContinuation M B params hK hCompiler N log hCount hKeep hb hn copies hM next accept tr hPacket k ψ hReady]
  rw [runFrom_some_rawReports C send flag 0 k [] φ (show RoundStep C.n from first) (by rw [hC]; rfl)]
  let term (b : Qubits first.outW.length) := runFrom (party send flag) C (some [true]) 1 k [([],List.ofFn b)]
    (rawResponse (some first) [] (List.ofFn b) φ)
  have hReindex : (∑ b, term b) = ∑ a, term (liftReport a) := (liftReport.sum_comp term).symm
  rw [hSend]
  change _ = ∑ b, term b
  rw [hReindex]
  apply Finset.sum_congr rfl
  intro a _
  let raw := List.ofFn a
  let prior := tr ++ [(next tr,raw)]
  let post := appendZeroState (rawResponse (some literal) [] raw ψ) scratch
  have hPrior : prior.length = 2*N+1 := by
    unfold prior
    rw [List.length_append,List.length_singleton,hLen]
  have hSource : log = rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape
      (prior.map fun row => row.2.take (V.msgBound x)) := by
    change _ = rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape
      ((tr ++ [(next tr,raw)]).map fun row => row.2.take (V.msgBound x))
    simp only [List.map_append,List.map_cons,List.map_nil]
    rw [List.take_of_length_le (show raw.length ≤ V.msgBound x from hRawLen a)]
    exact (frontLog_appendBell S p tape srcRaw raw (by simpa only [srcRaw,List.length_map] using hLen)).1.symm
  have hMessage (tail : Transcript) : RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape (prior ++ tail)
      prior.length p plans (V.next (V.view x tape (prior ++ tail))) := by rw [hPrior]; exact hNext _
  have hEffect := frontEffect_afterBell_clipped S setup V x tape keyTape maskTape p plans prior raw log
    hCols hCap (hSetup prior) hValid hPlans hModes hSource hKept hKeep hM k le_rfl hMessage (hAccept raw (hRawLen a))
  have hProjection : rawResponse (some first) [] raw φ = post := rawResponse_appendZero scratch literal [] raw ψ
  change runFrom (party next accept) Q (some [true]) (2*N+1) k prior post =
    runFrom (party send flag) C (some [true]) 1 k [([],List.ofFn (liftReport a))]
      (rawResponse (some first) [] (List.ofFn (liftReport a)) φ)
  rw [hRawWord,hProjection]
  change runFrom (party next accept) ⟨n+scratch,front ++ (steps.1 ++ steps.2)⟩ (some [true]) (2*N+1) k prior post =
    runFrom (party send flag) ⟨n+scratch,C.steps⟩ (some [true]) 1 k [([],raw)] post
  rw [hC,← hFront]
  have hA := runFrom_placedMBQC_marginal_after_prefix data n copies hFit le_rfl front next accept k prior post
  have hB := runFrom_placedMBQC_marginal_after_prefix data n copies hFit le_rfl [first] send flag k [([],raw)] post
  exact hA.trans ((congrArg (fun effect => (effect * referenceMarginal (mbqcSplitPlacement (mbqcVertexCount copies) data n
    hFit le_rfl) (Matrix.vecMulVec post (star post))).trace.re) hEffect).trans hB.symm)

end

end QSampVerif.HNTest.NativeMeasurement
