import Theorems.Lem_QSampVerif_ProtocolCCZActualStrictPath
import Theorems.Lem_QSampVerif_ProtocolCCZEmbeddedReportContinuation

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open QSampVerif.NativeEvalProgram TriorthogonalCCZ

private theorem ofFn_precompose_finCongr {a b : ℕ} (h : a = b) {α : Type*} (f : Fin a → α) :
    List.ofFn (f ∘ (finCongr h).symm) = List.ofFn f := by
  subst b
  rfl

/-- Read a checked strict branch at the original protocol's CCZ
clock. The terminal callback receives that branch's actual final state
and its exact physical projector output. -/
theorem originalCCZLiteralReport_branch {v depth : ℕ}
    {V beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {offset bank retained seed : Str → Str} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFit : ProtocolSharedEvalFits V Pprep) (lam : ℕ) (C : TargetCircuit) (tape : Str) (past : Transcript)
    (R : NativeCCZRun v depth (Pprep lam C).n) (hHorizon : R.horizon = protocolCCZDistillationRounds lam C) :
    let x := commonInput lam C
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let count := protocolCCZDistillationRounds lam C
    let e := finCongr hHorizon
    let read (tr : Transcript) := R.stateAt split tracks past.length (V.msgBound x) tr
    (∀ q, past <+: q → prior.output (prior.view x tape q) = (read q).map (fun _ => []) ∧
      ∀ h : q.length-past.length < R.horizon,
        V.next (V.view x tape q) = ((read q).map (R.command split tracks (q.length-past.length) gates reports h)).getD []) →
    ∀ (raw : Fin R.horizon → Qubits reports) (trace : ℕ → NativeCCZKeyState v)
      (record : Fin R.horizon → SharedEvalRecord ambient gates reports) (ψ : QState ambient) (weight : ℝ),
    let result := (List.ofFn record).foldl sharedEvalCoreStep ψ
    let words (q : Transcript) := ∀ j : Fin count,
      (q[past.length+j.val]?).map Prod.snd = some (List.ofFn (raw (e.symm j)))
    trace 0 = NativeCCZKeyState.initial ambient R.nodes →
    (∀ j : Fin R.horizon, R.advance split tracks j.val (List.ofFn (raw j)) (trace j.val) = some (trace (j.val+1))) →
    (∀ j : Fin R.horizon, (record j).reply = raw j ∧ R.command split tracks j.val gates reports j.isLt (trace j.val) =
      evalProgram ambient gates reports (record j).circuit (record j).dataFits) →
    (∀ q, past <+: q → q.length = past.length+count →
      prior.output (prior.view x tape q) = some [] → read q = some (trace R.horizon) →
      OriginalTargetCoreInput V beforeCCZ prior offset bank retained seed split tracks lam C tape q result ∧ bornWeight result = weight) →
    let row (j : Fin count) := record (e.symm j)
    (∀ j, (row j).reply = raw (e.symm j)) ∧
    (∀ q, past <+: q → q.length = past.length+count → words q →
      (∀ j : Fin count, (V.next (V.view x tape (q.take (past.length+j.val)))).take (V.msgBound x) =
        evalProgram ambient gates reports (row j).circuit (row j).dataFits) ∧
      OriginalTargetCoreInput V beforeCCZ prior offset bank retained seed split tracks lam C tape q
        ((List.ofFn row).foldl sharedEvalCoreStep ψ)) ∧ bornWeight ((List.ofFn row).foldl sharedEvalCoreStep ψ) = weight := by
  intro x ambient gates reports count e read hController raw trace record ψ weight result words
    hInit hAdvance hCommands hTarget row
  have hFold : (List.ofFn row).foldl sharedEvalCoreStep ψ = result :=
    congrArg (fun rows => rows.foldl sharedEvalCoreStep ψ) (ofFn_precompose_finCongr hHorizon record)
  have hAt (q : Transcript) (hq : past <+: q) (hLength : q.length = past.length+count) (hWords : words q) :
      prior.output (prior.view x tape q) = some [] ∧ read q = some (trace R.horizon) ∧
      ∀ j : Fin R.horizon, (record j).reply = raw j ∧
        (V.next (V.view x tape (q.take (past.length+j.val)))).take (V.msgBound x) =
          evalProgram ambient gates reports (record j).circuit (record j).dataFits := by
    have hWords' (j : Fin R.horizon) : (q[past.length+j.val]?).map Prod.snd = some (List.ofFn (raw j)) := by
      have h := hWords (e j)
      change (q[past.length+j.val]?).map Prod.snd = some (List.ofFn (raw (e.symm (e j)))) at h
      simpa only [Equiv.symm_apply_apply] using h
    exact protocolOriginalCCZController_literalReports split tracks hFit lam C tape past q R hq
      (hLength.trans (congrArg (past.length+·) hHorizon.symm)) hController raw trace record hInit hWords' hAdvance hCommands
  refine ⟨fun j => (hCommands (e.symm j)).1,?_,?_⟩
  · intro q hPrefix hLength hWords
    have h := hAt q hPrefix hLength hWords
    refine ⟨fun j => (h.2.2 (e.symm j)).2,?_⟩
    rw [hFold]
    exact (hTarget q hPrefix hLength h.1 h.2.1).1
  · let suffix : Transcript := List.ofFn (fun j : Fin count => ([],List.ofFn (raw (e.symm j))))
    let q := past++suffix
    have hPrefix : past <+: q := ⟨suffix,rfl⟩
    have hLength : q.length = past.length+count := by simp only [q,suffix,List.length_append,List.length_ofFn]
    have hWords : words q := by
      intro j
      change ((past++suffix)[past.length+j.val]?).map Prod.snd = _
      rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
      simp only [suffix,List.getElem?_ofFn,dif_pos j.isLt,Option.map_some]
    have h := hAt q hPrefix hLength hWords
    exact (congrArg bornWeight hFold).trans (hTarget q hPrefix hLength h.1 h.2.1).2

end QSampVerif.HNTest.NativeMeasurement
