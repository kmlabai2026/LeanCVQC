import Theorems.Lem_QSampVerif_ProtocolCCZLiteralPrefix
import Theorems.Lem_QSampVerif_ProtocolCCZDisclosureController

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeEvalProgram NativeProgramEncoding TriorthogonalCCZ

attribute [local irreducible] protocolScale

/-- A strict array of original CCZ replies determines the actual
verifier command at each round and accepts at the same final state. -/
theorem protocolOriginalCCZController_literalReports {v depth : ℕ}
    {prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hFit : ProtocolSharedEvalFits V Pprep) (lam : ℕ) (C : TargetCircuit) (tape : Str) (past full : Transcript)
    (R : NativeCCZRun v depth (Pprep lam C).n) (hPrefix : past <+: full) (hTime : full.length = past.length+R.horizon) :
    let x := commonInput lam C
    let core := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let cap := V.msgBound x
    let read (q : Transcript) := R.stateAt split tracks past.length cap q
    (∀ q, past <+: q → prior.output (prior.view x tape q) = (read q).map (fun _ => []) ∧
      ∀ h : q.length-past.length < R.horizon,
        V.next (V.view x tape q) = ((read q).map (R.command split tracks (q.length-past.length) gates reports h)).getD []) →
    ∀ (raw : Fin R.horizon → Qubits reports) (trace : ℕ → NativeCCZKeyState v)
      (record : Fin R.horizon → SharedEvalRecord core gates reports),
    trace 0 = NativeCCZKeyState.initial core R.nodes →
    (∀ j : Fin R.horizon, (full[past.length+j.val]?).map Prod.snd = some (List.ofFn (raw j))) →
    (∀ j : Fin R.horizon, R.advance split tracks j.val (List.ofFn (raw j)) (trace j.val) = some (trace (j.val+1))) →
    (∀ j : Fin R.horizon, (record j).reply = raw j ∧ R.command split tracks j.val gates reports j.isLt (trace j.val) =
      evalProgram core gates reports (record j).circuit (record j).dataFits) →
    prior.output (prior.view x tape full) = some [] ∧ read full = some (trace R.horizon) ∧
    ∀ j : Fin R.horizon, (record j).reply = raw j ∧
      (V.next (V.view x tape (full.take (past.length+j.val)))).take cap =
        evalProgram core gates reports (record j).circuit (record j).dataFits := by
  intro x core gates reports cap read hController raw trace record hInit hWords hStep hCommand
  have hPath := R.stateAt_literal_path split tracks past.length cap reports R.horizon full raw trace
    hTime.ge le_rfl (hFit lam C).2.2 hInit hWords hStep
  have hState : read full = some (trace R.horizon) := by
    have h := hPath R.horizon le_rfl
    rw [← hTime,List.take_length] at h
    exact h
  have hOut := (hController full hPrefix).1
  rw [hState] at hOut
  refine ⟨hOut,hState,?_⟩
  intro j
  let k := past.length+j.val
  let prefix' := full.take k
  have hLength : prefix'.length = k := by
    change (full.take k).length = k
    rw [List.length_take,Nat.min_eq_left]
    rw [hTime]
    exact Nat.add_le_add_left j.isLt.le _
  have hPrior : past <+: prefix' := by
    apply List.prefix_iff_eq_take.mpr
    change past = (full.take k).take past.length
    rw [List.take_take,Nat.min_eq_left (Nat.le_add_right ..)]
    exact List.prefix_iff_eq_take.mp hPrefix
  have hRelative : prefix'.length-past.length = j.val := by rw [hLength]; exact Nat.add_sub_cancel_left ..
  have hRound : prefix'.length-past.length < R.horizon := hRelative.symm ▸ j.isLt
  have hNext := (hController prefix' hPrior).2 hRound
  have hPrefixState : read prefix' = some (trace j.val) := hPath j.val j.isLt.le
  rw [hPrefixState,Option.map_some,Option.getD_some] at hNext
  have hAt (m : ℕ) (hm : m < R.horizon) (h : m = j.val) :
      R.command split tracks m gates reports hm (trace j.val) = R.command split tracks j.val gates reports j.isLt (trace j.val) := by
    subst m
    rfl
  have hMsg := hNext.trans ((hAt _ hRound hRelative).trans (hCommand j).2)
  refine ⟨(hCommand j).1,?_⟩
  rw [hMsg]
  exact hFit.takeProgram lam C (record j).circuit (record j).dataFits

end QSampVerif.HNTest.NativeMeasurement
