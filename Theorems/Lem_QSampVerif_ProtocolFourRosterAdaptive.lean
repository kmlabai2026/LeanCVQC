import Theorems.Lem_QSampVerif_ProtocolFourRosterCommands

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 4600000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeProgramEncoding QSampVerif.NativeEvalProgram
open NativeFixedTranscript Distillation
open scoped Classical

namespace FourRosterReplay

/-- The original shared evaluator follows the exact native Four schedule
from the real post-disclosure history. Completed strict reply words
certify both the original physical projections and controller verdict. -/
theorem original_adaptivePath {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    {front V : ClassicalVerifier} {context bounds reveal send check fourSend fourCheck : Str → Str}
    {Pprep : ℕ → TargetCircuit → Prover} (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front V reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec V send fourSend check fourCheck) (hFit : ProtocolSharedEvalFits V Pprep)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past : Transcript) (ψ : QState (Pprep lam C).n)
    {v depth bits base sourceRounds : ℕ} {π : Equiv.Perm (Fin (3*7^v))}
    {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base (Pprep lam C).n sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes keys)
    (hRound : rounds jobs depth = protocolFourDistillationRounds lam C)
    (hBounds : bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)])
    (raw : ∀ i : Fin (rounds jobs depth), Fin 3 → Fin (jobs[job i].resourceRows v) → ZMod 2)
    (hGood : ∀ i, R.ValidReport i (raw i))
    (hDecode : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n),
      decode (evalProgram n g r E h) = rawEvalProgram n g r E h) :
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let N := rounds jobs depth
    let total := protocolFourAndGadgetRounds lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let P := (Pprep lam C).appendDisclosure
    let full := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl total
    let words := sharedEvalReplyWords M P gates reports total 0 N
      (by rw [Nat.zero_add]; exact hRound.trans_le (Nat.le_add_right ..))
    let work := total*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
    let record (i : Fin N) := R.physical i (raw i) (hGood i)
    let replies : Fin N → Qubits reports := fun i => (record i).shared.reply
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let final := past ++ (adaptiveRecords full next (P.steps.length+0) N (words.symm replies) past).map Prod.snd
    let leaf := adaptivePath full next (P.steps.length+0) N (words.symm replies) past (appendZeroState ψ work)
    P.steps.length = start → past.length = P.steps.length →
    (front.output (front.view x tape (past.take cut))).isSome = true →
    (∀ q : Transcript, cut ≤ q.length → q.take cut = past.take cut →
      context (V.view x tape q) = contextWord v depth bits base sourceRounds π jobs tapes keys) →
    leaf.1 = final ∧ V.output (V.view x tape final) = some [] ∧
    (∃ mask : Qubits full.n, (∀ j, j.val < P.n → mask j = false) ∧
      leaf.2 = appendZeroState ((List.ofFn record).foldl FourPhysicalRecord.project ψ) work ∘ xorBits mask) ∧
    (∀ t ≤ total, N ≤ t → ∀ q : Transcript, q.length = start+t → q.take (start+N) = final →
      V.output (V.view x tape q) = some [] ∧
        V.next (V.view x tape q) = (if t < total then send (tup [V.view x tape q,unary t]) else [])) := by
  intro x cut start N total gates reports P full words work record replies next final leaf hClock hPastClock hFront hCtx
  have hPast : past.length = start := hPastClock.trans hClock
  have hN : N ≤ total := hRound.trans_le (Nat.le_add_right ..)
  have hZero : 0+N ≤ total := by simpa only [Nat.zero_add] using hN
  have hPath := sharedEvalReplyWords_terminal M P gates reports total next 0 N hZero past replies
  change final.length = past.length+N ∧
    ∀ i : Fin N, (final[past.length+i.val]?).map Prod.snd = some (List.ofFn (replies i)) at hPath
  have hLen : final.length = start+N := hPath.1.trans (congrArg (·+N) hPast)
  have hTake : final.take start = past := by rw [← hPast]; exact List.take_append_length
  have hRaw (i : Fin N) : (final[start+i.val]'(by omega)).2 = List.ofFn (replies i) := by
    have hi := hPath.2 i
    rw [hPast,List.getElem?_eq_getElem (by omega),Option.map_some] at hi
    exact Option.some.inj hi
  obtain ⟨hCommands,hTerminal⟩ := R.original_commands hCB hState hRoute hFit lam C tape past final hRound hBounds raw hGood
    hPast hLen hTake hFront hCtx hRaw
  have hNext (i : Fin N) : next (final.take (past.length+i.val)) =
      evalProgram P.n gates reports (record i).shared.circuit (record i).shared.dataFits := by
    rw [hPast]
    exact hCommands i
  let carried : Qubits full.n := fun _ => false
  let initial : QState full.n := appendZeroState ψ work
  let masked : QState full.n := initial ∘ xorBits carried
  have hCarried : xorBits carried = id := by
    funext a j
    exact Bool.xor_false (a j)
  have hInitial : masked = initial := congrArg (initial ∘ ·) hCarried
  have hReady (i : Fin N) : (sharedEvalPlacement M P gates reports total ⟨0+i.val,by omega⟩).WorkspaceZero
      M.toTM2ComputableAux masked := by
    have h : (sharedEvalPlacement M P gates reports total ⟨0+i.val,by omega⟩).WorkspaceZero
        M.toTM2ComputableAux initial := sharedEval_initialWorkspace M P gates reports total ψ _
    exact hInitial.symm ▸ h
  have hNative := NativeEvalProgram.sharedEvalAdaptivePath_fourPhysical M P gates reports total 0 N hZero next past ψ
    record carried (fun _ _ => rfl) hDecode hNext hReady
  let follow := adaptivePath full next (P.steps.length+0) N (words.symm replies) past
  change (follow masked).1 = final ∧ _ at hNative
  change _ ∧ (∃ mask : Qubits full.n, (∀ j, j.val < P.n → mask j = false) ∧
    (follow masked).2 =
      appendZeroState ((List.ofFn record).foldl FourPhysicalRecord.project ψ) work ∘ xorBits mask) at hNative
  have hLeaf : follow masked = leaf := congrArg follow hInitial
  obtain ⟨hHistory,mask,hm,hPhysical⟩ := hNative
  exact ⟨(congrArg Prod.fst hLeaf).symm.trans hHistory,
    (hTerminal N hN le_rfl final hLen (List.take_of_length_le hLen.le)).1,
    ⟨mask,hm,(congrArg Prod.snd hLeaf).symm.trans hPhysical⟩,hTerminal⟩

end FourRosterReplay

end QSampVerif.HNTest.NativeMeasurement
