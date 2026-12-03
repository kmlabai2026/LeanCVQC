import Theorems.Lem_QSampVerif_ProtocolTargetAcceptedCommands
import Theorems.Lem_QSampVerif_ProtocolGadgetTerminalPair

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeEvalProgram NativeProgramEncoding NativeRoundSerializer

/-- The literal accepted target commands stay on the exact public active
interval of the original preparation, with their full ordered replies. -/
def ProtocolTargetCompactCommandSpec (V prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (offset physicalBase : Str → Str) : Prop :=
  ∀ (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) (cut : ℕ),
    let x := commonInput lam C
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    tr.length = V.rounds x → prior.rounds x ≤ cut → cut < tr.length →
      (V.output (V.view x tape tr)).isSome = true →
      ∃ cmd : SharedEvalCommand ambient gates, cmd.circuit.outW.length ≤ reports ∧
        (V.next (V.view x tape (tr.take cut))).take (V.msgBound x) = evalProgram ambient gates reports cmd.circuit cmd.dataFits ∧
        ProtocolPreparationPlaced offset physicalBase lam C tape cmd

/-- The original Section 9 and 10 commands use the same compact preparation
interval whenever the completed Section 10 transcript passes. -/
theorem ProtocolCCZContinuationSpec.activePath
    {front beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank state offset physicalBase : Str → Str} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank state split tracks)
    (hFour : ProtocolFourGadgetActivePathSpec front beforeCCZ Pprep offset physicalBase)
    (hCCZ : ProtocolCCZActivePathSpec front beforeCCZ prior Pprep offset physicalBase)
    (lam : ℕ) (C : TargetCircuit) :
    let x := commonInput lam C
    beforeCCZ.rounds x ≤ prior.rounds x →
    ProtocolEvalCommandSpecWith prior lam C (front.rounds x+1) (Pprep lam C).n
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
      (fun tape _ _ cmd => ProtocolPreparationPlaced offset physicalBase lam C tape cmd) := by
  intro x hBefore tape tr cut common hLen hFirst hCut hPass
  change tr.length = prior.rounds x at hLen
  change front.rounds x+1 ≤ cut at hFirst
  by_cases h : cut < beforeCCZ.rounds x
  · have hFrontBefore : front.rounds x ≤ beforeCCZ.rounds x := by
      have hClock : beforeCCZ.rounds x = front.rounds x+1+protocolFourAndGadgetRounds lam C := hRun.2.2.2.1 lam C
      rw [hClock]
      omega
    let past := tr.take (front.rounds x)
    have hPast : past.length = front.rounds x := by
      change (tr.take (front.rounds x)).length = front.rounds x
      rw [List.length_take,Nat.min_eq_left ((hFrontBefore.trans hBefore).trans_eq hLen.symm)]
    have hPrepPass : (front.output (front.view x tape past)).isSome = true := by
      cases hPrep : front.output (front.view x tape past) with
      | some reply => rfl
      | none =>
        have hReject := hRun.1 lam C tape tr hPrep
        rw [hReject] at hPass
        contradiction
    obtain ⟨R,_,_,_,hAt⟩ := hRun.2.1 lam C tape past hPast hPrepPass
    have hAt := (hAt tr rfl).2.2.1
    let earlier := tr.take (beforeCCZ.rounds x)
    have hEarlyPass : (beforeCCZ.output (beforeCCZ.view x tape earlier)).isSome = true := by
      rw [hAt] at hPass
      split at hPass
      · assumption
      · contradiction
    have hEarlierLen : earlier.length = beforeCCZ.rounds x := by
      change (tr.take (beforeCCZ.rounds x)).length = _
      rw [List.length_take,Nat.min_eq_left (hBefore.trans_eq hLen.symm)]
    obtain ⟨cmd,hRead,hSend,hPlace⟩ := hFour lam C tape earlier cut hFirst h (h.le.trans_eq hEarlierLen.symm) hEarlyPass
    have hTake : earlier.take cut = tr.take cut := by
      dsimp only [earlier]
      rw [List.take_take,Nat.min_eq_left h.le]
    rw [hTake] at hSend
    have hCutBefore : (tr.take cut).length < beforeCCZ.rounds x := by
      rw [List.length_take,Nat.min_eq_left hCut.le]
      exact h
    have hNext := hRun.2.2.2.2.1 x tape (tr.take cut) hCutBefore
    exact ⟨cmd,hRead,by rw [hNext,hRun.2.2.2.2.2]; exact hSend,hPlace⟩
  · exact hCCZ lam C tape tr cut hFirst (Nat.le_of_not_gt h) (hCut.trans_eq hLen) hCut.le hPass

/-- Append the actual target commands to an accepted, placed earlier
clock, retaining the same original interval on the entire path. -/
theorem ProtocolTargetCompactCommandSpec.appendTarget {V prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {offset physicalBase : Str → Str} (hTarget : ProtocolTargetCompactCommandSpec V prior Pprep offset physicalBase)
    (lam : ℕ) (C : TargetCircuit) (first : ℕ) :
    let x := commonInput lam C
    let core := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    ProtocolEvalCommandSpecWith prior lam C first core gates reports
      (fun tape _ _ cmd => ProtocolPreparationPlaced offset physicalBase lam C tape cmd) →
    prior.rounds x ≤ V.rounds x → V.msgBound = prior.msgBound →
    (∀ tape (tr : List (Str × Str)), tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr)) →
    (∀ tape (tr : List (Str × Str)), (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    ProtocolEvalCommandSpecWith V lam C first core gates reports
      (fun tape _ _ cmd => ProtocolPreparationPlaced offset physicalBase lam C tape cmd) := by
  intro x core gates reports hPrior hHorizon hMsg hNext hPass tape tr cut common hLen hFirst hCut hAccept
  by_cases h : cut < prior.rounds x
  · have hTr : (tr.take (prior.rounds x)).length = prior.rounds x := by
      rw [List.length_take,Nat.min_eq_left (hHorizon.trans_eq hLen.symm)]
    obtain ⟨cmd,hRead,hLiteral,hPlace⟩ := hPrior tape (tr.take (prior.rounds x)) cut hTr hFirst (h.trans_eq hTr.symm) (hPass tape tr hAccept)
    have hClip : (tr.take (prior.rounds x)).take cut = tr.take cut := by rw [List.take_take,Nat.min_eq_left h.le]
    rw [hClip] at hLiteral
    have hLenCut : (tr.take cut).length < prior.rounds x := by rw [List.length_take,Nat.min_eq_left hCut.le]; exact h
    exact ⟨cmd,hRead,by rw [hNext tape (tr.take cut) hLenCut,hMsg]; exact hLiteral,hPlace⟩
  · exact hTarget lam C tape tr cut hLen (Nat.le_of_not_gt h) hCut hAccept

end QSampVerif.HNTest.NativeMeasurement

namespace QSampVerif

open QAlgorithms NativeEvalProgram NativeRoundSerializer

theorem SharedEvalCommand.PlacedOn.wireOffset_congr {base base' width width' ambient gates : ℕ}
    (hBase : base = base') (hWidth : width = width') (large : SharedEvalCommand ambient gates)
    (fit : base+width ≤ ambient) (fit' : base'+width' ≤ ambient)
    (h : SharedEvalCommand.PlacedOn (wireOffset base fit) large) : SharedEvalCommand.PlacedOn (wireOffset base' fit') large := by
  subst base'
  subst width'
  exact h

end QSampVerif
