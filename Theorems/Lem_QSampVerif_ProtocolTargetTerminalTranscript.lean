import Theorems.Lem_QSampVerif_ProtocolTargetLiveZ
import Theorems.Lem_QSampVerif_ProtocolTargetOutput
import Theorems.Lem_QSampVerif_ProtocolTargetSuffixSchedule
import Theorems.Lem_QSampVerif_VerifierClippedReply

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout
open TrapCode Distillation TriorthogonalCCZ

/-- The first terminal measurement follows the complete compiled target
word, at the actual global transcript offset. -/
def protocolTargetTerminalStart (start lam : ℕ) (C : TargetCircuit) : ℕ :=
  start+targetReadGateStart lam C (compiledTargetWord lam C).length

/-- The terminal output start is computed from the same literal protocol
prefix and expanded target schedule that selected the public commands. -/
theorem protocolTargetTerminalStart_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ start lam C, f (tup [commonInput lam C,unary start]) = unary (protocolTargetTerminalStart start lam C) := by
  obtain ⟨compile,hCompile,hc⟩ := compiledTargetWord_polytime
  obtain ⟨tags,hTags,ht⟩ := PhysicalEmitter.gateTags_polytime
  obtain ⟨gateStart,hGateStart,hg⟩ := targetReadGateStart_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let len (w : Str) := unary (tags (compile w)).length
  have hLen : PolyTimeComputable len := unaryLength_polytime.comp (hTags.comp hCompile)
  let offset (w : Str) := gateStart (tup [field 0 w,len (field 0 w)])
  have hOffset : PolyTimeComputable offset := hGateStart.comp ((hField 0).tup2 (hLen.comp (hField 0)))
  refine ⟨fun w => field 1 w ++ offset w,(hField 1).append hOffset,?_⟩
  intro start lam C
  let x := commonInput lam C
  let w := tup [x,unary start]
  have hAt : len x = unary (compiledTargetWord lam C).length := by
    change unary (tags (compile x)).length = _
    rw [show compile x = PhysicalEmitter.encodeWord (compiledTargetWord lam C) from hc lam C,ht,List.length_map]
  change field 1 w ++ gateStart (tup [field 0 w,len (field 0 w)]) = _
  rw [show field 1 w = unary start from hF 1 ![x,unary start],show field 0 w = x from hF 0 ![x,unary start],hAt,
    show gateStart (tup [x,unary (compiledTargetWord lam C).length]) = _ from hg lam C _ le_rfl]
  exact (List.replicate_add _ _ true).symm

private theorem terminalOutputCount_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = unary (targetTerminalWires lam C).length := by
  obtain ⟨outputs,hOutputs,ho⟩ := targetTerminalWires_polytime
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  obtain ⟨count,hCount,hc⟩ := StackMachineComposition.TupleMap.map_polytime hOne
  refine ⟨count ∘ outputs,hCount.comp hOutputs,?_⟩
  intro lam C
  change count (outputs (commonInput lam C)) = _
  rw [ho,wireList,hc,← List.length_map (f := fun i : Fin (ambientWidth C.n (targetTicketBits lam C)) => unary i.val)]
  generalize (List.map (fun j : Fin (ambientWidth C.n (targetTicketBits lam C)) => unary j.val) (targetTerminalWires lam C)) = fields
  induction fields with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons,ih,show one w = [true] by simp [one,StringTransducers.rewriteBits]]
    rfl

/-- Complete terminal output law from the original clipped transcript.
Each answer checks the actual packet key, and the final decision depends
only on the authentication flags. -/
theorem targetTerminalTranscriptOutput_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (start : ℕ) (π : Equiv.Perm (Positions v))
      (live : List Str) (place : Fin (targetTerminalWires lam C).length → Fin (3*7^v) → Fin ambient)
      (key : Fin (targetTerminalWires lam C).length → Pad (Positions v))
      (hLive : ∀ i : Fin (targetTerminalWires lam C).length, ((targetTerminalWires lam C)[i]).val < live.length)
      (hRounds : protocolTargetTerminalStart start lam C+(targetTerminalWires lam C).length ≤ tr.length),
      (∀ i : Fin (targetTerminalWires lam C).length,
        live[((targetTerminalWires lam C)[i]).val]'(hLive i) = targetLivePacket (place i) (key i)) →
      let raw (i : Fin (targetTerminalWires lam C).length) :=
        (tr[protocolTargetTerminalStart start lam C+i.val]'(by have := i.isLt; omega)).2.take (V.msgBound (commonInput lam C))
      let answers := List.ofFn fun i => if 3*7^v ≤ (raw i).length then
        MeasurementBasis.z.decode v π (key i) (nativeRawPacket (reports := 1) (fun j => (raw i).getD j.val false) 0)
      else none
      f (tup [V.view (commonInput lam C) tape tr,unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),tup live,unary start]) =
        encOpt (targetTerminalOutput answers) := by
  obtain ⟨reply,hReply,hr⟩ := targetTerminalLiveReply_polytime
  obtain ⟨decision,hDecision,hd⟩ := targetTerminalOutput_polytime
  obtain ⟨offset,hOffset,hs⟩ := protocolTargetTerminalStart_polytime
  obtain ⟨count,hCount,hc⟩ := terminalOutputCount_polytime
  obtain ⟨raw,hRaw,hRawAt⟩ := verifierClippedReply_polytime
  obtain ⟨common,hCommon,hCommonAt⟩ := tupField_polytime (0 : Fin 3)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let cell j := field j ∘ pair 0
  have hCell (j : Fin 5) : PolyTimeComputable (cell j) := (hField j).comp (hPair 0)
  let publicInput := common ∘ cell 0
  have hPublicInput : PolyTimeComputable publicInput := hCommon.comp (hCell 0)
  let absolute (w : Str) := offset (tup [publicInput w,cell 4 w]) ++ pair 1 w
  have hAbsolute : PolyTimeComputable absolute := (hOffset.comp (hPublicInput.tup2 (hCell 4))).append (hPair 1)
  let rawReply (w : Str) := raw (tup [cell 0 w,absolute w])
  have hRawReply : PolyTimeComputable rawReply := hRaw.comp ((hCell 0).tup2 hAbsolute)
  let req (w : Str) := tup [tup [publicInput w,pair 1 w],cell 3 w]
  have hReq : PolyTimeComputable req := (hPublicInput.tup2 (hPair 1)).tup2 (hCell 3)
  let args (w : Str) := tup [req w,cell 1 w,cell 2 w,rawReply w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [req,cell 1,cell 2,rawReply]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hReq | exact hCell _ | exact hRawReply
  let row := selfDelim ∘ reply ∘ args
  have hRow : PolyTimeComputable row := StringTransducers.selfDelim_polytime.comp (hReply.comp hArgs)
  obtain ⟨loop,hLoop,hl⟩ := NativeTemplateStream.indexedRows_polytime hRow
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have he : StringTransducers.rewriteBits [] [] (fun x => [x]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact he ▸ StringTransducers.rewriteBits_polytime ..
  let number := count ∘ common ∘ field 0
  have hNumber : PolyTimeComputable number := hCount.comp (hCommon.comp (hField 0))
  refine ⟨fun w => decision (loop (tup [w,number w])),hDecision.comp (hLoop.comp (hIdentity.tup2 hNumber)),?_⟩
  intro v ambient V lam C tape tr start π live place key hLive hRounds hAt rawAt answers
  let x := commonInput lam C
  let view := V.view x tape tr
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let cells : Fin 5 → Str := ![view,unary (7^v),perm,tup live,unary start]
  let w := tup (List.ofFn cells)
  let clipped := tup (tr.flatMap fun p => [p.1.take (V.msgBound x),p.2.take (V.msgBound x)])
  have hView : common view = x := hCommonAt ![x,tape,clipped]
  let n := (targetTerminalWires lam C).length
  let answer (i : Fin n) := if 3*7^v ≤ (rawAt i).length then
    MeasurementBasis.z.decode v π (key i) (nativeRawPacket (reports := 1) (fun j => (rawAt i).getD j.val false) 0)
    else none
  have hAnswers : answers = List.ofFn answer := rfl
  have hCount' : number w = unary n := by
    change count (common (field 0 w)) = _
    rw [show field 0 w = view from hF 0 cells,hView]
    exact hc lam C
  have hRow' (i : Fin n) : row (tup [w,unary i.val]) = selfDelim (encOptBool (answer i)) := by
    let p := tup [w,unary i.val]
    have hCellAt (j : Fin 5) : cell j p = cells j := (congrArg (field j) (hP 0 ![w,unary i.val])).trans (hF j cells)
    have hOrdinal : pair 1 p = unary i.val := hP 1 ![w,unary i.val]
    have hx : publicInput p = x := (congrArg common (hCellAt 0)).trans hView
    let base := protocolTargetTerminalStart start lam C
    have hAbs : absolute p = unary (base+i.val) := by
      change offset (tup [publicInput p,cell 4 p]) ++ pair 1 p = _
      rw [hx,show cell 4 p = unary start from hCellAt 4,show offset (tup [x,unary start]) = unary base from hs start lam C,hOrdinal]
      exact (List.replicate_add _ _ true).symm
    have hRaw' : rawReply p = rawAt i := by
      change raw (tup [cell 0 p,absolute p]) = _
      rw [show cell 0 p = view from hCellAt 0,hAbs]
      exact hRawAt V x tape tr ⟨base+i.val,by have := i.isLt; omega⟩
    have hArgs' : args p = tup [tup [tup [x,unary i.val],tup live],unary (7^v),perm,rawAt i] := by
      change tup [tup [tup [publicInput p,pair 1 p],cell 3 p],cell 1 p,cell 2 p,rawReply p] = _
      rw [hx,hOrdinal,hCellAt,hCellAt,hCellAt,hRaw']
      rfl
    change selfDelim (reply (args p)) = _
    rw [hArgs',hr lam C i (place i) (key i) π live (rawAt i) (hLive i) (hAt i)]
    unfold answer
    split <;> rfl
  change decision (loop (tup [w,number w])) = _
  rw [hCount',hl,← TicketRows.finRange_values,List.flatMap_map]
  have hall : (List.finRange n).flatMap (fun i => row (tup [w,unary i.val])) = tup (answers.map encOptBool) := by
    rw [hAnswers,List.ofFn_eq_map]
    simp only [tup,List.flatMap_map]
    exact List.flatMap_congr (fun i _ => hRow' i)
  rw [hall,hd]

end QSampVerif
