import Theorems.Lem_QSampVerif_ProtocolHonestOutput
import Theorems.Lem_QSampVerif_ProtocolNativeSourceOutput
import Theorems.Lem_QSampVerif_NativeSharedHonestSourcePaths
import Theorems.Lem_QSampVerif_ProtocolFourDistillationSizes

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeEvalProgram
open scoped Classical

noncomputable section

/-- On each original private tape, an accepted output event is measured
on the actual honest source bank after its literal grouped attempt outcomes.
The terminal effect includes the Bell tag, graph copies, disclosure, and
all original native distillation and target messages. -/
theorem protocolHonestSourceEvent_eq {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCap : V.msgBound = front.msgBound)
    {sourceFn tagFn decode : Str → Str}
    (B : TM2ComputableInPolyTime (id : Str → Str) id sourceFn) [∀ k, Fintype (B.tm.Γ k)]
    (T : TM2ComputableInPolyTime (id : Str → Str) id tagFn) [∀ k, Fintype (T.tm.Γ k)]
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit)
    (lam : ℕ) (C : TargetCircuit) (rounds : ℕ) (tape : Str) (event : Finset Str)
    (hRounds : front.rounds (commonInput lam C) ≤ V.rounds (commonInput lam C))
    (hNext : ∀ tr : Transcript, tr.length < front.rounds (commonInput lam C) →
      V.next (V.view (commonInput lam C) tape tr) = front.next (front.view (commonInput lam C) tape tr)) :
    let x := commonInput lam C
    let prep := protocolPreparationFrontProver B T family hCircuit lam C
    let E := sharedEvalBounds M prep.n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
    let Q := appendSharedPipeline M.toTM2ComputableAux prep.appendDisclosure E rfl rounds
    let d := protocolPreparationFrontSchedule B T family hCircuit lam C
    let N := protocolPreparationPublicAttempts lam C
    let scratch := mbqcVertexCount (protocolPreparationGeometry lam C)*7+rounds*(E.width M.toTM2ComputableAux-E.data)
    let width : Q.n = (d.prover T.toTM2ComputableAux).n+scratch := Nat.add_assoc ..
    let remaining := V.rounds x-2*N
    let msg := protocolNativeSourceMessage S b suffix offset family lam C tape
    let next := fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)
    let eventAt := fun tr => ((V.output (V.view x tape tr)).map (fun s => decide (s ∈ event))).getD false
    (∑ s ∈ event, runParty (V.party x tape) Q (V.rounds x) (some s)) =
      ∑ a : Fin N → d.AttemptOutcome,
        let history := pathTranscript (d.prover T.toTM2ComputableAux) msg 0 (2*N) (d.sourcePaths T.toTM2ComputableAux a)
        let states := fun i => d.attemptState msg a i (zeroState d.attempt.n)
        let ψ := fun u => appendZeroState (d.bankState T.toTM2ComputableAux states) scratch (u ∘ Fin.cast width.symm)
        (IndependentEnsembleHybrid.quad (adaptiveEffect Q next eventAt (2*N) remaining history) ψ).re := by
  intro x prep E Q d N scratch width remaining msg next eventAt
  let copies := protocolPreparationGeometry lam C
  let planes := protocolPreparationPublicSetup lam C
  have hData : d.attempts*d.tag.stride+mbqcVertexCount copies ≤ d.tag.pipeline.data :=
    rspPublicRoutedSchedule_data_fit B T (family lam C) planes.side N _ copies (protocolPreparationPublic_fits lam C)
  have hEarly : 2*N ≤ V.rounds x := (protocolNativeSourceRounds_le hFront lam C).trans hRounds
  have hFixed (tr : Transcript) (h : tr.length < 2*d.attempts) : next tr = msg tr.length :=
    protocolNativeSourceMessage_at hFront hCap lam C tape tr (hNext tr) h
  let output := fun tr => V.output (V.view x tape tr)
  have hSplice := d.sharedEval_sourcePaths M T.toTM2ComputableAux copies hData (protocolFourGateSlots lam C)
    (protocolFourReportSlots lam C) rounds next eventAt msg hFixed remaining
  have hTime : 2*N+remaining = V.rounds x := Nat.add_sub_of_le hEarly
  calc
    _ = runParty (party next eventAt) Q (V.rounds x) (some [true]) :=
      (runFrom_event_eq_sum Q next output 0 (V.rounds x) [] (zeroState Q.n) event).symm
    _ = runParty (party next eventAt) Q (2*N+remaining) (some [true]) := by rw [hTime]
    _ = _ := by
      refine hSplice.trans ?_
      apply Finset.sum_congr rfl
      intro a _
      exact runFrom_eq_adaptiveEffect Q next eventAt (2*N) remaining _ _

end

end QSampVerif.HNTest.NativeMeasurement
