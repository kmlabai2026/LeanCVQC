import Theorems.Lem_QSampVerif_ProtocolCCZNativePair

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms.Complexity HonestSourceEval NativeEvalProgram TriorthogonalCCZ

attribute [local irreducible] protocolScale

/-- The actual Section 10 verifier sends a certified untruncated Eval
command at each earlier CCZ round of an accepted physical trajectory. -/
theorem ProtocolCCZContinuationSpec.command_onAcceptedPrefix
    {front beforeCCZ V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover} {bank state : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ V Pprep bank state split tracks)
    (hCap : ProtocolSharedEvalFits V Pprep) (lam : ℕ) (C : TargetCircuit) (tape : Str)
    (tr : List (Str × Str)) (k : ℕ) :
    let x := commonInput lam C
    let start := beforeCCZ.rounds x
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let core := (Pprep lam C).n
    front.rounds x ≤ start → start ≤ k → k ≤ tr.length → k-start < protocolCCZDistillationRounds lam C →
    (V.output (V.view x tape tr)).isSome = true →
    ∃ cmd : SharedEvalCommand core gates, cmd.circuit.outW.length ≤ reports ∧
      (V.next (V.view x tape (tr.take k))).take (V.msgBound x) =
        NativeProgramEncoding.evalProgram core gates reports cmd.circuit cmd.dataFits := by
  intro x start gates reports core hClock hStart hEnd hRound hAccepted
  let cut := front.rounds x
  let past := tr.take cut
  have hCut : cut ≤ k := hClock.trans hStart
  have hLen : past.length = cut := by
    change (tr.take cut).length = cut
    rw [List.length_take,Nat.min_eq_left (hCut.trans hEnd)]
  have hFront : (front.output (front.view x tape past)).isSome = true := by
    cases h : front.output (front.view x tape past) with
    | none => rw [hRun.1 lam C tape tr h] at hAccepted; cases hAccepted
    | some s => rfl
  obtain ⟨R,_,hHorizon,hAt⟩ := hRun.2 lam C tape past hLen hFront
  obtain ⟨_,_,hOut,_⟩ := hAt tr rfl
  let pastFour := tr.take start
  let accepted := (beforeCCZ.output (beforeCCZ.view x tape pastFour)).isSome
  let current := R.stateAt split tracks start (V.msgBound x) tr
  change V.output (V.view x tape tr) = (if accepted then current.map (fun _ => []) else none) at hOut
  have hData : accepted = true ∧ current.isSome = true := by
    rw [hOut] at hAccepted
    cases ha : accepted <;> simp [ha] at hAccepted ⊢
    exact hAccepted
  have hTake : (tr.take k).take cut = past := by rw [List.take_take,Nat.min_eq_left hCut]
  have hKeep : (tr.take k).take start = pastFour := by rw [List.take_take,Nat.min_eq_left hStart]
  have hk : (tr.take k).length = k := by rw [List.length_take,Nat.min_eq_left hEnd]
  have hIndex : (tr.take k).length-start < R.horizon := by rw [hk,hHorizon]; exact hRound
  have ⟨hGates,hReports⟩ := protocolCCZStaticSlots_fit lam C
  obtain ⟨cmd,hRead,hCommand⟩ := R.acceptedPrefix_hasNativeCircuit split tracks start (V.msgBound x) k gates reports tr
    hData.2 hIndex hGates hReports
  obtain ⟨_,_,_,hNext⟩ := hAt (tr.take k) hTake
  have hSend := hNext (by rw [hk]; exact hStart) hIndex
  change V.next (V.view x tape (tr.take k)) =
    (if (beforeCCZ.output (beforeCCZ.view x tape ((tr.take k).take start))).isSome then _ else []) at hSend
  rw [hKeep,if_pos hData.1,hCommand] at hSend
  exact ⟨cmd,hRead,by rw [hSend]; exact hCap.takeProgram lam C cmd.circuit cmd.dataFits⟩

end QSampVerif.HNTest.NativeMeasurement
