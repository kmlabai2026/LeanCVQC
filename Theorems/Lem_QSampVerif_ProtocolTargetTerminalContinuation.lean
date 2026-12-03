import Theorems.Lem_QSampVerif_ProtocolTargetTerminalPath
import Theorems.Lem_QSampVerif_NativeSharedCoreTrajectory
import Theorems.Lem_QSampVerif_NativeSharedReplyWords

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10400

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeEvalProgram NativeProgramEncoding
open TrapCode TriorthogonalCCZ RealCompilerLayout HNTest.NativeMeasurement
open scoped BigOperators Classical

noncomputable section

/-- Ordered terminal records on the actual shared interpreter clock. -/
def targetIndexedTerminalRecords {v logical ambient gates reports rounds : ℕ}
    (place : Fin logical × Fin (3*7^v) ↪ Fin ambient) (wires : List (Fin logical))
    (raw : Fin wires.length → Qubits reports) (first : ℕ) (hFit : first+wires.length ≤ rounds) :
    List (Fin rounds × SharedEvalRecord ambient gates reports) :=
  let records := targetTerminalEvalRecords (gates := gates) place wires raw
  List.ofFn fun i : Fin wires.length => (⟨first+i.val,by have := i.isLt; omega⟩,records[i.val]'(by
    simpa only [records,targetTerminalEvalRecords,List.length_ofFn] using i.isLt))

theorem targetIndexedTerminalRecords_snd {v logical ambient gates reports rounds : ℕ}
    (place : Fin logical × Fin (3*7^v) ↪ Fin ambient) (wires : List (Fin logical))
    (raw : Fin wires.length → Qubits reports) (first : ℕ) (hFit : first+wires.length ≤ rounds) :
    (targetIndexedTerminalRecords (gates := gates) place wires raw first hFit).map Prod.snd =
      targetTerminalEvalRecords place wires raw := by
  apply List.ext_getElem
  · simp only [targetIndexedTerminalRecords,targetTerminalEvalRecords,List.length_map,List.length_ofFn]
  · intro j hj hj'
    simp only [targetIndexedTerminalRecords,List.getElem_map,List.getElem_ofFn]

theorem targetIndexedTerminalRecords_order {v logical ambient gates reports rounds : ℕ}
    (place : Fin logical × Fin (3*7^v) ↪ Fin ambient) (wires : List (Fin logical))
    (raw : Fin wires.length → Qubits reports) (first : ℕ) (hFit : first+wires.length ≤ rounds) :
    (targetIndexedTerminalRecords (gates := gates) place wires raw first hFit).Pairwise (fun a b => a.1 < b.1) := by
  apply List.pairwise_ofFn.mpr
  intro i j h
  exact Nat.add_lt_add_left h first

/-- Sending the actual terminal Z command at each prefix of a raw reply
array gives the exact indexed terminal record list. -/
theorem targetIndexedTerminalRecords_adaptive {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (P : Prover) (gates reports rounds first : ℕ) (next : Transcript → Str) (past : Transcript)
    {v logical : ℕ} (place : Fin logical × Fin (3*7^v) ↪ Fin P.n) (wires : List (Fin logical))
    (hFit : first+wires.length ≤ rounds) (raw : Fin wires.length → Qubits reports) :
    let Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds
    let words := sharedEvalReplyWords M P gates reports rounds first wires.length hFit
    let actual := adaptiveRecords Q next (P.steps.length+first) wires.length (words.symm raw) past
    let terminal := past++actual.map Prod.snd
    (∀ j : Fin wires.length, next (terminal.take (past.length+j.val)) =
      evalProgram P.n gates reports (nativePacketReadEval .z (targetTerminalPacketPlace place wires[j])) le_rfl) →
    actual = (targetIndexedTerminalRecords (gates := gates) place wires raw first hFit).map
      (sharedEvalLiteralRecord M P gates reports rounds) := by
  intro Q words actual terminal hNext
  let records := targetTerminalEvalRecords (gates := gates) place wires raw
  let recordAt (i : Fin wires.length) := records[i.val]'(by simpa only [records,targetTerminalEvalRecords,List.length_ofFn] using i.isLt)
  have hAt (i : Fin wires.length) : recordAt i = ⟨nativePacketReadEval .z (targetTerminalPacketPlace place wires[i]),
    le_rfl,Nat.zero_le gates,raw i⟩ := by simp only [recordAt,records,targetTerminalEvalRecords,List.getElem_ofFn]; rfl
  exact sharedEvalAdaptiveRecords_of_next M P gates reports rounds next first wires.length hFit past raw recordAt
    (fun i => congrArg SharedEvalRecord.reply (hAt i)) (fun i => by rw [hAt]; exact hNext i)

/-- Read the compiled Born law through the actual terminal shared Eval
suffix, starting from the same original authenticated live packets.
Already used workspaces may retain every previous classical byte. -/
theorem targetTerminalContinuation_compiledLaw {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (P : Prover) (gates reports rounds first : ℕ) (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (past : Transcript) (v : ℕ) (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (place : Fin (ambientWidth C.n (targetTicketBits lam C)) × Fin (3*7^v) ↪ Fin P.n)
    (ξ : AmbientPacketReference place → ℂ)
    (carried : Qubits (sharedEvalWidth M P gates reports rounds))
    (hCore : ∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → carried j = false)
    (hCount : 3*7^v ≤ reports)
    (hFit : first+(targetTerminalWires lam C).length ≤ rounds)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n),
      decode (evalProgram n g r E h) = rawEvalProgram n g r E h) :
    let wires := targetTerminalWires lam C
    let x := commonInput lam C
    let atRead := P.steps.length+first
    let Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds
    let words := sharedEvalReplyWords M P gates reports rounds first wires.length hFit
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let answer (tr : Transcript) := V.output (V.view x tape tr)
    let records (raw : Fin wires.length → Qubits reports) :=
      targetIndexedTerminalRecords (gates := gates) place wires raw first hFit
    let work := rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
    let logical (y : Qubits (ambientWidth C.n (targetTicketBits lam C))) := RealInstr.run (compiledTargetWord lam C) (fun _ => false) y
    let input := ambientPacketState place (encodeRegister v _ π keys (fun y r => (logical y : ℂ) * ξ r))
    let state : QState Q.n := appendZeroState input work ∘ xorBits carried
    (∀ raw r, r ∈ records raw → (sharedEvalPlacement M P gates reports rounds r.1).WorkspaceZero M.toTM2ComputableAux state) →
    (∀ raw, adaptiveRecords Q next atRead wires.length (words.symm raw) past =
      (records raw).map (sharedEvalLiteralRecord M P gates reports rounds)) →
    (∀ raw, answer (past ++ ((records raw).map (sharedEvalLiteralRecord M P gates reports rounds)).map Prod.snd) =
      targetTerminalReplyOutput π keys wires raw) →
    ∀ sample : Option Str, runFrom (adaptiveParty next answer) Q sample atRead wires.length past state =
      (∑ ref : AmbientPacketReference place, ‖ξ ref‖ ^ 2) * compiledTargetLaw lam C sample := by
  intro wires x atRead Q words next answer records work logical input state hClean hRecords hAnswer sample
  rw [runFrom_eq_adaptivePaths]
  let weight (path : Path Q atRead wires.length) :=
    let leaf := adaptivePath Q next atRead wires.length path past state
    if answer leaf.1 = sample then bornWeight leaf.2 else 0
  change ∑ path, weight path = _
  rw [← Equiv.sum_comp words.symm weight]
  refine Eq.trans ?_ (targetTerminalEvalRecords_compiledBorn (gates := gates) lam C π keys place hCount ξ sample)
  apply Finset.sum_congr rfl
  intro raw _
  let leaf := adaptivePath Q next atRead wires.length (words.symm raw) past state
  obtain ⟨hTr,mask,_,hState⟩ := sharedEvalAdaptivePath_coreState M P gates reports rounds next atRead wires.length
    (words.symm raw) past input carried hCore (records raw) (hRecords raw)
    (targetIndexedTerminalRecords_order place wires raw first hFit) (hClean raw) hDecoder
  change leaf.1 = _ at hTr
  change leaf.2 = _ at hState
  have hRecordsCore : (records raw).map Prod.snd = targetTerminalEvalRecords (gates := gates) place wires raw :=
    targetIndexedTerminalRecords_snd place wires raw first hFit
  have hMass : bornWeight leaf.2 =
      bornWeight ((targetTerminalEvalRecords (gates := gates) place wires raw).foldl sharedEvalCoreStep input) := by
    rw [hState]
    let core := (records raw).foldl (fun φ r => sharedEvalCoreStep φ r.2) input
    have hChange : bornWeight (appendZeroState core work ∘ xorBits mask) = bornWeight (appendZeroState core work) := by
      unfold bornWeight
      exact Fintype.sum_equiv (xorMask_involutive mask).toPerm _ _ (fun _ => rfl)
    change bornWeight (appendZeroState core work ∘ xorBits mask) = _
    rw [hChange,appendZeroState_bornWeight,← hRecordsCore,List.foldl_map]
  change (if answer leaf.1 = sample then bornWeight leaf.2 else 0) = _
  rw [hTr,hAnswer,hMass]

/-- The verifier's actual terminal callbacks need only certify their
native Z program and strict decoder on extensions of the final live
chart. The complete original transcript supplies every padded report. -/
theorem targetTerminalContinuation_ofView {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (P : Prover) (gates reports rounds first : ℕ) (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (past : Transcript) (v : ℕ) (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (place : Fin (ambientWidth C.n (targetTicketBits lam C)) × Fin (3*7^v) ↪ Fin P.n)
    (ξ : AmbientPacketReference place → ℂ) (carried : Qubits (sharedEvalWidth M P gates reports rounds))
    (hCore : ∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → carried j = false)
    (hCount : 3*7^v ≤ reports) (hFit : first+(targetTerminalWires lam C).length ≤ rounds)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n),
      decode (evalProgram n g r E h) = rawEvalProgram n g r E h) :
    let wires := targetTerminalWires lam C
    let x := commonInput lam C
    let Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let answer (tr : Transcript) := V.output (V.view x tape tr)
    let work := rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
    let logical (y : Qubits (ambientWidth C.n (targetTicketBits lam C))) := RealInstr.run (compiledTargetWord lam C) (fun _ => false) y
    let input := ambientPacketState place (encodeRegister v _ π keys (fun y r => (logical y : ℂ) * ξ r))
    let state : QState Q.n := appendZeroState input work ∘ xorBits carried
    reports ≤ V.msgBound x →
    (∀ j : Fin rounds, first ≤ j.val → (sharedEvalPlacement M P gates reports rounds j).WorkspaceZero M.toTM2ComputableAux state) →
    (∀ (tr : Transcript) (i : Fin wires.length), past <+: tr → tr.length = past.length+i.val →
      next tr = evalProgram P.n gates reports (nativePacketReadEval .z (targetTerminalPacketPlace place wires[i])) le_rfl) →
    (∀ (tr : Transcript) (hRound : past.length+wires.length ≤ tr.length), past <+: tr →
      tr.length = past.length+wires.length →
      answer tr = targetTerminalOutput (List.ofFn fun i : Fin wires.length =>
        let word := (tr[past.length+i.val]'(by have := i.isLt; omega)).2.take (V.msgBound x)
        if 3*7^v ≤ word.length then MeasurementBasis.z.decode v π (keys wires[i])
          (nativeRawPacket (reports := 1) (fun j => word.getD j.val false) 0) else none)) →
    ∀ sample : Option Str, runFrom (adaptiveParty next answer) Q sample (P.steps.length+first) wires.length past state =
      (∑ ref : AmbientPacketReference place, ‖ξ ref‖ ^ 2) * compiledTargetLaw lam C sample := by
  intro wires x Q next answer work logical input state hCap hClean hNext hOutput
  let records (raw : Fin wires.length → Qubits reports) := targetIndexedTerminalRecords (gates := gates) place wires raw first hFit
  let words := sharedEvalReplyWords M P gates reports rounds first wires.length hFit
  let actual (raw : Fin wires.length → Qubits reports) := adaptiveRecords Q next (P.steps.length+first) wires.length (words.symm raw) past
  let terminal (raw : Fin wires.length → Qubits reports) := past++(actual raw).map Prod.snd
  have hShape (raw : Fin wires.length → Qubits reports) :
      (terminal raw).length = past.length+wires.length ∧
      ∀ i : Fin wires.length, ((terminal raw)[past.length+i.val]?).map Prod.snd = some (List.ofFn (raw i)) :=
    sharedEvalReplyWords_terminal M P gates reports rounds next first wires.length hFit past raw
  have hRecords (raw : Fin wires.length → Qubits reports) : actual raw =
      (records raw).map (sharedEvalLiteralRecord M P gates reports rounds) := by
    apply targetIndexedTerminalRecords_adaptive M P gates reports rounds first next past place wires hFit raw
    intro j
    apply hNext _ j
    · change past <+: (past++(actual raw).map Prod.snd).take (past.length+j.val)
      rw [List.take_append,List.take_of_length_le (Nat.le_add_right ..)]
      exact List.prefix_append ..
    · change ((terminal raw).take (past.length+j.val)).length = _
      rw [List.length_take,(hShape raw).1,Nat.min_eq_left (by have := j.isLt; omega)]
  refine targetTerminalContinuation_compiledLaw M P gates reports rounds first V lam C tape past v π keys place ξ carried
    hCore hCount hFit hDecoder ?_ hRecords ?_
  · intro raw r hr
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (show r ∈ List.ofFn _ from hr)
    rw [← hj]
    exact hClean _ (Nat.le_add_right ..)
  · intro raw
    have hSame : past++((records raw).map (sharedEvalLiteralRecord M P gates reports rounds)).map Prod.snd = terminal raw := by
      rw [← hRecords raw]
    rw [hSame]
    have hLen := (hShape raw).1
    have hBound : past.length+wires.length ≤ (terminal raw).length := hLen.ge
    have hPrefix : past <+: terminal raw := List.prefix_append ..
    have hRaw (i : Fin wires.length) : ((terminal raw)[past.length+i.val]'(by have := i.isLt; omega)).2.take (V.msgBound x) =
        List.ofFn (raw i) := by
      have h := (hShape raw).2 i
      rw [List.getElem?_eq_getElem (show past.length+i.val < (terminal raw).length by have := i.isLt; omega),Option.map_some] at h
      rw [Option.some.inj h,List.take_of_length_le (by simpa only [List.length_ofFn] using hCap)]
    exact (hOutput _ hBound hPrefix hLen).trans
      (targetTerminalReplyOutput_ofTranscript π keys wires raw (terminal raw) past.length (V.msgBound x) hBound hCount hRaw)

end

end QSampVerif
