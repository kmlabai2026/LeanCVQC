import Theorems.Lem_QSampVerif_ProtocolFourTerminalPath
import Theorems.Lem_QSampVerif_ProtocolFourRosterAdaptive

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeRoundSerializer NativeProgramEncoding
open Distillation NativeFixedTranscript QSampVerif.NativeEvalProgram
open scoped Classical

def ProtocolFourTerminalRoute (V : ClassicalVerifier) (send terminalSend : Str → Str) : Prop :=
  ∀ lam C tape tr i, let x := commonInput lam C
    let view := V.view x tape tr
    let first := protocolFourDistillationRounds lam C
    send (tup [view,unary (first+i)]) = terminalSend (tup [view,unary i])

namespace FourRosterReplay

/-- The literal ordered terminal gates preserve the full accepted Four
branch mass, apply exactly the original CNOT decorations, and finish at
the actual pre-CCZ controller clock. -/
theorem original_terminalAdaptivePath {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    {front V : ClassicalVerifier} {context bounds send terminalSend terminalCommand : Str → Str}
    {Pprep : ℕ → TargetCircuit → Prover}
    (hCB : ProtocolFourTerminalCallbacks context bounds terminalSend terminalCommand)
    (hRoute : ProtocolFourTerminalRoute V send terminalSend) (hFit : ProtocolSharedEvalFits V Pprep)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past : Transcript) (ψ : QState (Pprep lam C).n)
    {v depth bits base sourceRounds : ℕ} {π : Equiv.Perm (Fin (3*7^v))}
    {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base (Pprep lam C).n sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes keys)
    (hJobs : jobs = protocolPreparationJobs lam C)
    (hRounds : rounds jobs depth = protocolFourDistillationRounds lam C)
    (hBounds : bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)])
    (hg : 2*(3*7^v) ≤ protocolFourGateSlots lam C)
    (hDecode : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n),
      decode (evalProgram n g r E h) = rawEvalProgram n g r E h) :
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let first := rounds jobs depth
    let count := (gadgetTerminalJobIndices jobs).length
    let total := protocolFourAndGadgetRounds lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let P := (Pprep lam C).appendDisclosure
    let full := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl total
    let hClock : first+count = total := congrArg₂ Nat.add hRounds (congrArg (fun js => (gadgetTerminalJobIndices js).length) hJobs)
    let words := sharedEvalReplyWords M P gates reports total first count hClock.le
    let work := total*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
    let record (i : Fin count) := R.gadgetSharedRecord i hg
    let replies : Fin count → Qubits reports := fun _ _ => false
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let final := past ++ (adaptiveRecords full next (P.steps.length+first) count (words.symm replies) past).map Prod.snd
    past.length = start+first →
    (∀ q : Transcript, cut ≤ q.length → q.take cut = past.take cut →
      context (V.view x tape q) = contextWord v depth bits base sourceRounds π jobs tapes keys) →
    (∀ t ≤ total, first ≤ t → ∀ q : Transcript, q.length = start+t → q.take (start+first) = past →
      V.output (V.view x tape q) = some [] ∧
        V.next (V.view x tape q) = (if t < total then send (tup [V.view x tape q,unary t]) else [])) →
    ∀ (carried : Qubits full.n), (∀ j, j.val < P.n → carried j = false) →
    let initial : QState full.n := appendZeroState ψ work ∘ xorBits carried
    (∀ i : Fin count, (sharedEvalPlacement M P gates reports total ⟨first+i.val,by
      have hi := i.isLt; omega⟩).WorkspaceZero M.toTM2ComputableAux initial) →
    let leaf := adaptivePath full next (P.steps.length+first) count (words.symm replies) past initial
    leaf.1 = final ∧ leaf.1.length = start+total ∧
    V.output (V.view x tape leaf.1) = some [] ∧ V.next (V.view x tape leaf.1) = [] ∧
    bornWeight leaf.2 = bornWeight ψ ∧
    ∃ mask : Qubits full.n, (∀ j, j.val < P.n → mask j = false) ∧
      leaf.2 = appendZeroState ((List.ofFn record).foldl sharedEvalCoreStep ψ) work ∘ xorBits mask := by
  intro x cut start first count total gates reports P full hClock words work record replies next final hPast hCtx hCont
    carried hMask initial hClean leaf
  let index (i : Fin count) : Fin total := ⟨first+i.val,by have hi := i.isLt; omega⟩
  have hTrace : final.length = past.length+count ∧
      ∀ i : Fin count, (final[past.length+i.val]?).map Prod.snd = some (List.ofFn (replies i)) :=
    sharedEvalReplyWords_terminal M P gates reports total next first count hClock.le past replies
  have hLen : final.length = start+total := by rw [hTrace.1,hPast,Nat.add_assoc,hClock]
  have hTake : final.take (start+first) = past := by rw [← hPast]; exact List.take_append_length
  have hNext (i : Fin count) : next (final.take (past.length+i.val)) =
      evalProgram P.n gates reports (record i).circuit (record i).dataFits := by
    let q := final.take (past.length+i.val)
    have hLenQ : q.length = start+(first+i.val) := by
      change (final.take (past.length+i.val)).length = _
      rw [List.length_take,Nat.min_eq_left (by have := hTrace.1; have := i.isLt; omega),hPast,Nat.add_assoc]
    have hTakeQ : q.take (start+first) = past := by
      change (final.take (past.length+i.val)).take (start+first) = _
      rw [List.take_take,Nat.min_eq_left (by omega),hTake]
    have hCutStart : cut ≤ start := Nat.le_succ cut
    have hTakeCut : q.take cut = past.take cut := by
      exact (List.take_take.trans (congrArg (fun n => q.take n) (Nat.min_eq_left (show cut ≤ start+first by omega)))).symm.trans
        (congrArg (List.take cut) hTakeQ)
    have hEarly : first+i.val < total := (index i).isLt
    have hSend := (hCont (first+i.val) hEarly.le (Nat.le_add_right ..) q hLenQ hTakeQ).2
    change V.next (V.view x tape q) = _ at hSend
    rw [if_pos hEarly,show first+i.val = protocolFourDistillationRounds lam C+i.val from congrArg (·+i.val) hRounds,
      hRoute lam C tape q i.val] at hSend
    have hc := R.terminalSend_eq hCB x tape q i (hCtx q (by omega) hTakeCut) hBounds hg
    change next q = _
    change (V.next (V.view x tape q)).take (V.msgBound x) = _
    rw [hSend,hc]
    exact hFit.takeProgram lam C (record i).circuit (record i).dataFits
  let native := List.ofFn fun i => (index i,record i)
  have hRecords := sharedEvalAdaptiveRecords_of_next M P gates reports total next first count hClock.le past replies record
    (fun _ => rfl) hNext
  have hOrder : native.Pairwise (fun a b => a.1 < b.1) := List.pairwise_ofFn.mpr
    (fun _ _ h => Nat.add_lt_add_left h first)
  have hReady : ∀ r ∈ native, (sharedEvalPlacement M P gates reports total r.1).WorkspaceZero M.toTM2ComputableAux initial := by
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact hClean i
  obtain ⟨hHistory,mask,hCore,hState⟩ := sharedEvalAdaptivePath_coreState M P gates reports total next
    (P.steps.length+first) count (words.symm replies) past ψ carried hMask native hRecords hOrder hReady hDecode
  have hLeaf : leaf.1 = final := hHistory.trans (congrArg (fun ls => past++ls.map Prod.snd) hRecords.symm)
  have hMap : native.map Prod.snd = List.ofFn record := by rw [List.map_ofFn]; rfl
  have hFold : native.foldl (fun φ r => sharedEvalCoreStep φ r.2) ψ =
      (List.ofFn record).foldl sharedEvalCoreStep ψ := by
    rw [← hMap,List.foldl_map]
  have hOut : leaf.2 = appendZeroState ((List.ofFn record).foldl sharedEvalCoreStep ψ) work ∘ xorBits mask :=
    hState.trans (congrArg (fun out : QState P.n => appendZeroState out work ∘ xorBits mask) hFold)
  have hEnd := hCont total le_rfl (by omega) final hLen hTake
  have hStop : V.next (V.view x tape final) = [] := by rw [hEnd.2,if_neg (lt_irrefl _)]
  have hMass : bornWeight leaf.2 = bornWeight ψ := by
    let out := (List.ofFn record).foldl sharedEvalCoreStep ψ
    have hWeight : bornWeight (appendZeroState out work ∘ xorBits mask) = bornWeight (appendZeroState out work) :=
      Equiv.sum_comp (xorMask_involutive mask).toPerm (fun u => ‖appendZeroState out work u‖^2)
    exact (congrArg bornWeight hOut).trans (hWeight.trans ((appendZeroState_bornWeight _ _).trans (R.terminalCoreFold hg ψ).2))
  exact ⟨hLeaf,hLeaf ▸ hLen,hLeaf ▸ hEnd.1,hLeaf ▸ hStop,hMass,mask,hCore,hOut⟩

end FourRosterReplay

end QSampVerif.HNTest.NativeMeasurement
