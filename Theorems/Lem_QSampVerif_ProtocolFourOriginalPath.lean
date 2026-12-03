import Theorems.Lem_QSampVerif_ProtocolFourActualCallbacks

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2350000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeProgramEncoding NativeEvalProgram
open NativeFixedTranscript Distillation TrapCode
open scoped Classical

/-- The disclosure is a distinct original controller turn immediately
after the front has accepted. No Four reply is consumed by this turn. -/
theorem ProtocolFourStageState.disclose {front V : ClassicalVerifier} {reveal send check : Str → Str}
    (h : ProtocolFourStageState front V reveal send check) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (tr : Transcript) :
    let x := commonInput lam C
    tr.length = front.rounds x →
    (front.output (front.view x tape tr)).isSome = true →
    V.next (V.view x tape tr) = reveal (tup [x,tape]) ∧ V.output (V.view x tape tr) = some [] := by
  intro x hLen hFront
  have hWords (i : ℕ) (hi : i < min (tr.length-(front.rounds x+1)) (protocolFourAndGadgetRounds lam C)) :
      check (tup [V.view x tape tr,unary i]) = [true] := by
    rw [hLen,Nat.sub_eq_zero_of_le (Nat.le_succ _),Nat.zero_min] at hi
    omega
  have hx := h lam C tape tr (fun _ => true) hWords
  change V.next (V.view x tape tr) = _ ∧ V.output (V.view x tape tr) = _ at hx
  have hTake : tr.take (front.rounds x) = tr := by rw [← hLen]; exact List.take_length
  dsimp only [x] at hTake hFront hLen ⊢
  simpa only [hTake,hFront,hLen,lt_irrefl,if_false,Nat.sub_eq_zero_of_le (Nat.le_succ _),
    Nat.zero_min,List.range_zero,List.map_nil,List.all_nil,Bool.true_and,if_true] using hx

/-- Every completed valid native prefix sends exactly its next actual
command. At the common terminal clock it accepts and stops sending. -/
theorem ProtocolFourStageState.checkedPrefix {front V : ClassicalVerifier} {reveal send check : Str → Str}
    (h : ProtocolFourStageState front V reveal send check) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (tr : Transcript) (localRound : ℕ) :
    let x := commonInput lam C
    let start := front.rounds x+1
    let total := protocolFourAndGadgetRounds lam C
    tr.length = start+localRound → localRound ≤ total →
    (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true →
    (∀ i < localRound, check (tup [V.view x tape tr,unary i]) = [true]) →
    V.next (V.view x tape tr) = (if localRound < total then send (tup [V.view x tape tr,unary localRound]) else []) ∧
      V.output (V.view x tape tr) = some [] := by
  intro x start total hLen hTotal hFront hPass
  have hLocal : tr.length-(front.rounds x+1) = localRound := by
    change tr.length-start = _
    rw [hLen,Nat.add_sub_cancel_left]
  have hWords (i : ℕ) (hi : i < min (tr.length-(front.rounds x+1)) total) :
      check (tup [V.view x tape tr,unary i]) = [true] := by
    exact hPass i (by rwa [hLocal,Nat.min_eq_left hTotal] at hi)
  have hLt : ¬ tr.length < front.rounds x := by unfold start at hLen; omega
  have hEq : ¬ tr.length = front.rounds x := by unfold start at hLen; omega
  have hGe : front.rounds x+1 ≤ tr.length := by change start ≤ _; omega
  have hAll : ((List.range localRound).map (fun _ => true)).all id = true := by
    apply List.all_eq_true.mpr
    intro a ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    rfl
  have hs := h lam C tape tr (fun _ => true) hWords
  change V.next (V.view x tape tr) = _ ∧ V.output (V.view x tape tr) = _ at hs
  dsimp only [x,total] at hLt hEq hGe hLocal hFront hTotal ⊢
  simpa only [hLt,hEq,hGe,hLocal,hFront,Nat.min_eq_left hTotal,hAll,if_false,if_true,
    true_and,and_true,Bool.true_and] using hs

/-- The post-disclosure controller sends the checked physical instruction
through the actual message cap at its original chronological position. -/
theorem ProtocolFourStageState.checkedPrefix_program {front V : ClassicalVerifier} {reveal send check : Str → Str}
    {Pprep : ℕ → TargetCircuit → Prover}
    (h : ProtocolFourStageState front V reveal send check) (hFits : ProtocolSharedEvalFits V Pprep)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript) (localRound : ℕ) (E : EvalCircuit)
    (he : E.N ≤ (Pprep lam C).n) :
    let x := commonInput lam C
    tr.length = front.rounds x+1+localRound → localRound < protocolFourAndGadgetRounds lam C →
    (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true →
    (∀ i < localRound, check (tup [V.view x tape tr,unary i]) = [true]) →
    send (tup [V.view x tape tr,unary localRound]) =
      evalProgram (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) E he →
    (V.next (V.view x tape tr)).take (V.msgBound x) =
      evalProgram (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) E he := by
  intro x hLen hRange hFront hPass hCommand
  have hn := (h.checkedPrefix lam C tape tr localRound hLen hRange.le hFront hPass).1
  rw [if_pos hRange,hCommand] at hn
  rw [hn]
  exact hFits.takeProgram lam C E he

namespace NativeEvalProgram

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- A chronological segment of the original shared prover reduces to
exactly the physical Four fold. The physical records can choose a
different original job and register width on every scheduled turn. -/
theorem sharedEvalAdaptivePath_fourPhysical (P : Prover) (gates reports rounds first count : ℕ)
    (hFit : first+count ≤ rounds) (next : Transcript → Str) (past : Transcript) (ψ : QState P.n)
    (records : Fin count → FourPhysicalRecord P.n gates reports)
    (carried : Qubits (sharedEvalWidth M P gates reports rounds))
    (hContained : ∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → carried j = false)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n),
      f (evalProgram n g r E h) = rawEvalProgram n g r E h) :
    let full := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds
    let words := sharedEvalReplyWords M P gates reports rounds first count hFit
    let raw : Fin count → Qubits reports := fun i => (records i).shared.reply
    let init := appendZeroState ψ (rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)) ∘ xorBits carried
    let act := adaptiveRecords full next (P.steps.length+first) count (words.symm raw) past
    let final := past++act.map Prod.snd
    (∀ i : Fin count, let row := (records i).shared
      next (final.take (past.length+i.val)) = evalProgram P.n gates reports row.circuit row.dataFits) →
    (∀ i : Fin count,
      (sharedEvalPlacement M P gates reports rounds ⟨first+i.val,by have := i.isLt; omega⟩).WorkspaceZero M.toTM2ComputableAux init) →
    let leaf := adaptivePath full next (P.steps.length+first) count (words.symm raw) past init
    leaf.1 = final ∧
      ∃ mask : Qubits (sharedEvalWidth M P gates reports rounds),
        (∀ j, j.val < P.n → mask j = false) ∧
        leaf.2 =
          appendZeroState ((List.ofFn records).foldl FourPhysicalRecord.project ψ)
            (rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)) ∘ xorBits mask := by
  intro full words raw init act final hNext hWorkspace leaf
  let index (i : Fin count) : Fin rounds := ⟨first+i.val,by have := i.isLt; omega⟩
  let native := List.ofFn fun i => (index i,(records i).shared)
  have hRecords : act = native.map (sharedEvalLiteralRecord M P gates reports rounds) :=
    sharedEvalAdaptiveRecords_of_next M P gates reports rounds next first count hFit past raw
      (fun i => (records i).shared) (fun _ => rfl) hNext
  have hOrder : native.Pairwise (fun a b => a.1 < b.1) := List.pairwise_ofFn.mpr
    (fun _ _ h => Nat.add_lt_add_left h first)
  have hClean : ∀ r ∈ native, (sharedEvalPlacement M P gates reports rounds r.1).WorkspaceZero M.toTM2ComputableAux init := by
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact hWorkspace i
  obtain ⟨hHistory,mask,hMask,hState⟩ := sharedEvalAdaptivePath_coreState M P gates reports rounds next
    (P.steps.length+first) count (words.symm raw) past ψ carried hContained native hRecords hOrder hClean hDecoder
  have hFold : native.foldl (fun φ r => sharedEvalCoreStep φ r.2) ψ =
      (List.ofFn records).foldl FourPhysicalRecord.project ψ := by
    have hMap : native.map Prod.snd = (List.ofFn records).map FourPhysicalRecord.shared := by
      simp only [native,List.map_ofFn]
      rfl
    calc
      _ = (native.map Prod.snd).foldl sharedEvalCoreStep ψ := (List.foldl_map ..).symm
      _ = ((List.ofFn records).map FourPhysicalRecord.shared).foldl sharedEvalCoreStep ψ := by rw [hMap]
      _ = _ := nativeFourSharedRecord_fold ψ (List.ofFn records)
  refine ⟨?_,mask,hMask,?_⟩
  · exact hHistory.trans (congrArg (fun rs => past++rs.map Prod.snd) hRecords.symm)
  · exact hState.trans (congrArg (fun out => appendZeroState out _ ∘ xorBits mask) hFold)

/-- Summing the checked original physical Four branches transfers their
mass to reachable accepted runtime histories on the same private tape. -/
theorem sharedEvalAdaptivePath_fourPhysical_good_mass (P : Prover) (gates reports rounds first count : ℕ)
    (hFit : first+count ≤ rounds) (next : Transcript → Str) (past : Transcript) (ψ : QState P.n)
    (carried : Qubits (sharedEvalWidth M P gates reports rounds))
    (hContained : ∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → carried j = false)
    (good : Transcript → QState (sharedEvalWidth M P gates reports rounds) → Prop)
    (valid : (Fin count → Qubits reports) → Prop)
    (record : (Fin count → Qubits reports) → Fin count → FourPhysicalRecord P.n gates reports)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n),
      f (evalProgram n g r E h) = rawEvalProgram n g r E h) :
    let full := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds
    let words := sharedEvalReplyWords M P gates reports rounds first count hFit
    let work := rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
    let init := appendZeroState ψ work ∘ xorBits carried
    let successor (raw : Fin count → Qubits reports) := (List.ofFn (record raw)).foldl FourPhysicalRecord.project ψ
    let terminal (raw : Fin count → Qubits reports) := past++
      (adaptiveRecords full next (P.steps.length+first) count (words.symm raw) past).map Prod.snd
    (∀ raw, valid raw → ∀ j : Fin count, let row := (record raw j).shared
      row.reply = raw j ∧
      (sharedEvalPlacement M P gates reports rounds ⟨first+j.val,by have := j.isLt; omega⟩).WorkspaceZero M.toTM2ComputableAux init ∧
      next ((terminal raw).take (past.length+j.val)) = evalProgram P.n gates reports row.circuit row.dataFits) →
    (∀ raw, valid raw → ∀ mask : Qubits (sharedEvalWidth M P gates reports rounds),
      (∀ j, j.val < P.n → mask j = false) →
      good (terminal raw) (appendZeroState (successor raw) work ∘ xorBits mask)) →
    (∑ raw : Fin count → Qubits reports, if valid raw then bornWeight (successor raw) else 0) ≤
      ∑ path : Path full (P.steps.length+first) count,
        let leaf := adaptivePath full next (P.steps.length+first) count path past init
        if good leaf.1 leaf.2 then bornWeight leaf.2 else 0 := by
  intro full words work init successor terminal hCommands hGood
  let shared (raw : Fin count → Qubits reports) (i : Fin count) := (record raw i).shared
  have hFold (raw : Fin count → Qubits reports) : (List.ofFn (shared raw)).foldl sharedEvalCoreStep ψ = successor raw := by
    have hMap : List.ofFn (shared raw) = (List.ofFn (record raw)).map FourPhysicalRecord.shared := by
      rw [List.map_ofFn]
      rfl
    exact (congrArg (List.foldl sharedEvalCoreStep ψ) hMap).trans (nativeFourSharedRecord_fold ψ (List.ofFn (record raw)))
  have he := sharedEvalAdaptivePath_good_mass M P gates reports rounds next first count hFit past ψ carried hContained
    good valid shared hDecoder hCommands (fun raw hv mask hmask => by
      change good (terminal raw)
        (appendZeroState ((List.ofFn (shared raw)).foldl sharedEvalCoreStep ψ) work ∘ xorBits mask)
      rw [hFold]
      exact hGood raw hv mask hmask)
  rw [show (∑ raw, if valid raw then bornWeight (successor raw) else 0) =
      ∑ raw, if valid raw then bornWeight ((List.ofFn (shared raw)).foldl sharedEvalCoreStep ψ) else 0 by
    simp only [hFold]]
  exact he

end NativeEvalProgram

end QSampVerif.HNTest.NativeMeasurement
