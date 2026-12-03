import Theorems.Lem_QSampVerif_RSPMBQCFrontNext
import Theorems.Lem_QSampVerif_MBQCCopyReplayPrefix
import Theorems.Lem_QSampVerif_MBQCSharedRecordIndices
import Theorems.Lem_QSampVerif_NativeAdaptiveRecordIndices

set_option autoImplicit false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeRoundSerializer
open HonestSourceEval MBQCPadWord MBQCSharedRecords
open scoped Classical

noncomputable section

abbrev dimensions (plans : List MBQCCopyPlan) := plans.map MBQCCopyPlan.dimensions

abbrev copy (plans : List MBQCCopyPlan) (start : ℕ) (i : Fin (dimensions plans).length) : MBQCVerifierCopy :=
  (mbqcVerifierCopies 0 0 start plans)[i.val]'(by simpa only [mbqcVerifierCopies_length,List.length_map] using i.isLt)

theorem copy_info (plans : List MBQCCopyPlan) (start : ℕ) (i : Fin (dimensions plans).length) :
    let j : Fin plans.length := ⟨i.val,by simpa only [List.length_map] using i.isLt⟩
    let p := plans[j]
    let area := mbqcPlanVertices (plans.take i.val)
    copy plans start i = ⟨⟨p.shape.rows,p.shape.columns,area,area,start+mbqcPlanEdgeRounds (plans.take i.val)⟩,p.choice⟩ := by
  let ix : Fin (mbqcVerifierCopies 0 0 start plans).length := ⟨i.val,by simpa only [mbqcVerifierCopies_length,List.length_map] using i.isLt⟩
  exact mbqcVerifierCopies_at_zero start plans ix

theorem copy_rows (plans : List MBQCCopyPlan) (start : ℕ) (i : Fin (dimensions plans).length) :
    (copy plans start i).layout.rows = (dimensions plans)[i].1 := by
  rw [copy_info]
  change _ = ((plans.map MBQCCopyPlan.dimensions)[i.val]'i.isLt).1
  rw [List.getElem_map]
  rfl

theorem copy_cols (plans : List MBQCCopyPlan) (start : ℕ) (i : Fin (dimensions plans).length) :
    (copy plans start i).layout.columns = (dimensions plans)[i].2 := by
  rw [copy_info]
  change _ = ((plans.map MBQCCopyPlan.dimensions)[i.val]'i.isLt).2
  rw [List.getElem_map]
  rfl

theorem copy_first (plans : List MBQCCopyPlan) (start : ℕ) (i : Fin (dimensions plans).length) :
    (copy plans start i).layout.firstRound = start+mbqcPlanEdgeRounds (plans.take i.val) := by
  rw [copy_info]

theorem terminal_sizes (plans : List MBQCCopyPlan) (start : ℕ)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2) :
    (mbqcVerifierCopies 0 0 start plans).map MBQCVerifierCopy.terminalRounds = (dimensions plans).map Prod.fst := by
  apply List.ext_getElem
  · simp only [List.length_map,mbqcVerifierCopies_length,dimensions]
  · intro j _ hJ
    let i : Fin (dimensions plans).length := ⟨j,by simpa only [List.length_map] using hJ⟩
    simp only [List.getElem_map]
    have hRow := copy_rows plans start i
    change _ = ((plans.map MBQCCopyPlan.dimensions)[j]'i.isLt).1 at hRow
    rw [List.getElem_map] at hRow
    have hCol : 0 < (copy plans start i).layout.columns := (copy_cols plans start i).symm ▸ hCols i
    change (copy plans start i).terminalRounds = _
    rw [MBQCVerifierCopy.terminalRounds,if_pos hCol,hRow]

/-- Use a single final raw record to replay all copies, with the common
retained keys and mask tape at their original chronological offsets. -/
def replay (plans : List MBQCCopyPlan) (start : ℕ) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (full : Transcript) (i : Fin (dimensions plans).length) : MBQCCopyReplay :=
  let c := copy plans start i
  c.layout.replay c.choice keys mask V x full

private theorem record_eq_empty (raw : Str) (h : raw.length = 0) : raw = [] := List.length_eq_zero_iff.mp h

private theorem record_eq_single (raw : Str) (h : raw.length = 1) : ∃ b : Bool, raw = [b] := by
  cases raw with
  | nil => simp at h
  | cons b bs =>
    have h₀ : bs.length = 0 := by simpa using h
    exact ⟨b,by rw [record_eq_empty bs h₀]⟩

private theorem native_edge_width {n width rows cols : ℕ} (bank : Fin width ↪ Fin n)
    (L : MBQCQuantumGrid rows cols width) (B : MBQCCopyReplay) (e : BrickworkEdge) (h : e.inGrid rows cols) :
    ((remapRecord bank (MBQCRecordedCopy.edgeRecord L B e)).1.map fun s => s.outW.length).getD 0 =
      match e with | .vertical .. => 0 | .horizontal .. => 1 := by
  cases e <;> simp only [MBQCRecordedCopy.edgeRecord,dif_pos h] <;> rfl

private theorem absolute_edge_index (plans : List MBQCCopyPlan) (start j : ℕ) (i : Fin (dimensions plans).length)
    (offset : ℕ) (hAt : mbqcCopyAtRound ((dimensions plans).map MBQCDimensions.edgeRounds) j = (i.val,offset)) :
    (copy plans start i).layout.firstRound + offset = start+j := by
  have hi := mbqcCopyAtRound_prefix_le ((dimensions plans).map MBQCDimensions.edgeRounds) j
  have ho := mbqcCopyAtRound_offset ((dimensions plans).map MBQCDimensions.edgeRounds) j
  rw [hAt] at hi ho
  change (((dimensions plans).map MBQCDimensions.edgeRounds).take i.val).sum ≤ j at hi
  have hPrefix : ((((dimensions plans).map MBQCDimensions.edgeRounds).take i.val).sum) =
      mbqcPlanEdgeRounds (plans.take i.val) := by simp only [mbqcPlanEdgeRounds,dimensions,List.map_take]
  simp only [hPrefix] at hi ho
  rw [copy_first]
  omega

/-- Dispatch the native copy messages from the ordered plans and replayed
keys at a specified point in the transcript. -/
def CopyReplayDispatch (plans : List MBQCCopyPlan) (keys : List Key) (maskTape : Str)
    (V : ClassicalVerifier) (x : Str) (past : Transcript) (start : ℕ) (msg : Str) : Prop :=
  let verify := mbqcVerifierCopies 0 0 start plans
  let terminalFirst := start+mbqcPlanEdgeRounds plans
  (start ≤ past.length → past.length < terminalFirst →
    let sizes := verify.map MBQCVerifierCopy.rounds
    ∃ (i : Fin verify.length) (e : BrickworkEdge),
      (mbqcCopyAtRound sizes (past.length-start)).1 = i.val ∧
      (brickworkEdges verify[i].layout.rows verify[i].layout.columns)[(mbqcCopyAtRound sizes (past.length-start)).2]? = some e ∧
      msg = (verify[i].layout.replay verify[i].choice keys maskTape V x past).edgeMessage e) ∧
  (terminalFirst ≤ past.length → past.length-terminalFirst < (verify.map MBQCVerifierCopy.terminalRounds).sum →
    ∃ (i : Fin verify.length) (row : ℕ),
      mbqcCopyAtRound (verify.map MBQCVerifierCopy.terminalRounds) (past.length-terminalFirst) = (i.val,row) ∧
      let q := verify[i]
      let k := (q.layout.replay q.choice keys maskTape V x past).outputKey q.layout.columns row
      msg = List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand k.1 k.2))))

set_option maxHeartbeats 600000 in
/-- The ordered dispatcher and native schedule determine each recorded
copy replay, including on paths with arbitrary physical reports. -/
theorem adaptiveRecords_eq_of_dispatch (plans : List MBQCCopyPlan) (keys : List Key) (maskTape : Str)
    (V : ClassicalVerifier) (x : Str) (P : Prover) (next : Transcript → Str) (start : ℕ)
    (sourceTrace : Transcript) (data work : ℕ)
    (hData : data + mbqcVertexCount (dimensions plans) ≤ work)
    (hWork : work + mbqcVertexCount (dimensions plans)*7 ≤ P.n)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hCap : 1 ≤ V.msgBound x)
    (hNext : ∀ past, past.take sourceTrace.length = sourceTrace →
      CopyReplayDispatch plans keys maskTape V x past sourceTrace.length (next past))
    (a : Path P start (mbqcPlanEdgeRounds plans + ((dimensions plans).map Prod.fst).sum))
    (hSteps : let placed := placedMBQCSteps data work (dimensions plans) hData hWork
      ∀ j < mbqcPlanEdgeRounds plans + ((dimensions plans).map Prod.fst).sum,
        ((placed.1 ++ placed.2).map some)[j]? = some P.steps[start+j]?) :
    let records := adaptiveRecords P next start _ a sourceTrace
    let full := sourceTrace ++ records.map Prod.snd
    records = placedRecords (MBQCCopyBanks.bank data work (dimensions plans) hData hWork)
      (jobs (dimensions plans) (replay plans sourceTrace.length keys maskTape V x full)) := by
  intro records full
  let copies := dimensions plans
  let verify := mbqcVerifierCopies 0 0 sourceTrace.length plans
  let bank := MBQCCopyBanks.bank data work copies hData hWork
  let E := mbqcPlanEdgeRounds plans
  let T := (copies.map Prod.fst).sum
  let B := replay plans sourceTrace.length keys maskTape V x full
  let C := placedRecords bank (jobs copies B)
  have hSize : C.length = E+T := placedRecords_length copies bank B hCols
  have hFields : ∀ j < E+T, (C.map Prod.fst)[j]? = some P.steps[start+j]? := by
    intro j hj
    change ((placedRecords (MBQCCopyBanks.bank data work copies hData hWork) (jobs copies B)).map Prod.fst)[j]? = _
    rw [steps_match]
    exact hSteps j hj
  apply adaptiveRecords_eq_of_fields P next start (E+T) a sourceTrace C hSize hFields
  intro j act want hAct hWant
  let past := full.take (sourceTrace.length+j)
  have hj : j < E+T := hSize ▸ (List.getElem?_eq_some_iff.mp hWant).1
  have hPast : past.length = sourceTrace.length+j := by
    have hR : records.length = E+T := adaptiveRecords_length P next start _ a sourceTrace
    simp only [past,List.length_take,full,List.length_append,List.length_map,hR]
    omega
  have hFrozen : past.take sourceTrace.length = sourceTrace := by
    change (full.take (sourceTrace.length+j)).take sourceTrace.length = sourceTrace
    rw [List.take_take, min_eq_left (by omega)]
    exact List.take_append_length
  have hActual := adaptiveRecords_at P next start (E+T) a sourceTrace j act hAct
  have hMessage : act.2.1 = next past := hActual.2.1
  have hWordLen : act.2.2.length = (want.1.map fun s => s.outW.length).getD 0 := by
    have hMap := hFields j hj
    rw [List.getElem?_map,hWant,Option.map_some] at hMap
    rw [hActual.2.2,hActual.1,Option.some.inj hMap]
  have hTrace : full[sourceTrace.length+j]? = some act.2 := by
    change (sourceTrace ++ records.map Prod.snd)[sourceTrace.length+j]? = _
    rw [List.getElem?_append_right (by omega),show sourceTrace.length+j-sourceTrace.length = j by omega,
      List.getElem?_map,hAct]
    rfl
  have hDispatch := hNext past hFrozen
  unfold CopyReplayDispatch at hDispatch
  by_cases hEdge : j < E
  · obtain ⟨v,e,hIndex,hEdgeAt,hSend⟩ := hDispatch.1 (by omega) (by omega)
    let i : Fin copies.length := ⟨v.val,by simpa only [verify,mbqcVerifierCopies_length,copies,dimensions,List.length_map] using v.isLt⟩
    let q := copy plans sourceTrace.length i
    let off := (mbqcCopyAtRound (copies.map MBQCDimensions.edgeRounds) j).2
    have hSizes : verify.map MBQCVerifierCopy.rounds = copies.map MBQCDimensions.edgeRounds :=
      mbqcVerifierCopies_orderedRounds 0 0 sourceTrace.length plans
    change (mbqcCopyAtRound (verify.map MBQCVerifierCopy.rounds) (past.length-sourceTrace.length)).1 = v.val at hIndex
    change (brickworkEdges q.layout.rows q.layout.columns)[(mbqcCopyAtRound (verify.map MBQCVerifierCopy.rounds)
      (past.length-sourceTrace.length)).2]? = some e at hEdgeAt
    rw [show past.length-sourceTrace.length = j by omega,hSizes] at hIndex hEdgeAt
    have hAt : mbqcCopyAtRound (copies.map MBQCDimensions.edgeRounds) j = (i.val,off) := Prod.ext hIndex rfl
    have hOnCopy : (brickworkEdges q.layout.rows q.layout.columns)[off]? = some e := hEdgeAt
    have hOnGrid : (brickworkEdges copies[i].1 copies[i].2)[off]? = some e := by
      rwa [copy_rows,copy_cols] at hOnCopy
    have hWantAt := placedRecords_edges_at copies bank B j hEdge i off hAt e hOnGrid
    rw [hWant] at hWantAt
    let L := MBQCQuantumGrid.affine copies[i].1 copies[i].2
    have hWantEq : want = remapRecord (bank i) (MBQCRecordedCopy.edgeRecord L (B i) e) := Option.some.inj hWantAt
    have hIn : e.inGrid copies[i].1 copies[i].2 :=
      brickworkEdges_inGrid _ _ (List.mem_iff_getElem?.mpr ⟨off,hOnGrid⟩)
    have hSent : next past = (q.layout.replay q.choice keys maskTape V x past).edgeMessage e := hSend
    rw [hWantEq,native_edge_width (bank i) L (B i) e hIn] at hWordLen
    rw [hWantEq]
    cases e with
    | vertical r c =>
      exact Prod.ext (hMessage.trans hSent) (record_eq_empty act.2.2 hWordLen)
    | horizontal r c =>
      have hGrid : r < q.layout.rows ∧ c+1 < q.layout.columns := by
        rw [copy_rows,copy_cols]
        exact ⟨hIn.1,hIn.2.2.2⟩
      have hHor := brickworkHorizontalRound_getElem? hGrid.1 hGrid.2
      have hOff := (List.getElem?_inj (List.getElem?_eq_some_iff.mp hOnCopy).1 (brickworkEdges_nodup _ _)).mp
        (hOnCopy.trans hHor.symm)
      have hAbs := absolute_edge_index plans sourceTrace.length j i off hAt
      rw [hOff] at hAbs
      obtain ⟨b,hRaw⟩ := record_eq_single act.2.2 hWordLen
      have hRead : (B i).report r c = b := by
        apply q.layout.report_eq_single q.choice keys maskTape V x full r c act.2.1 b hCap
        rw [hAbs,hTrace]
        exact congrArg some (Prod.ext rfl hRaw)
      have hMsg := q.layout.horizontalMessage_take_round q.choice keys maskTape V x full r c hGrid.1
      change (q.layout.replay q.choice keys maskTape V x (full.take (q.layout.firstRound+_))).horizontalMessage r c = _ at hMsg
      rw [hAbs] at hMsg
      change next past = List.ofFn (phaseBits ((q.layout.replay q.choice keys maskTape V x past).horizontalMessage r c)) at hSent
      change act.2 = (List.ofFn (phaseBits ((B i).horizontalMessage r c)),[(B i).report r c])
      exact Prod.ext ((hMessage.trans hSent).trans (congrArg (fun v => List.ofFn (phaseBits v)) hMsg))
        (hRaw.trans (congrArg (fun v => [v]) hRead.symm))
  · have hSizes : verify.map MBQCVerifierCopy.terminalRounds = copies.map Prod.fst := terminal_sizes plans sourceTrace.length hCols
    have hFirst : sourceTrace.length+E ≤ past.length := by omega
    have hWithin : past.length-(sourceTrace.length+E) < (verify.map MBQCVerifierCopy.terminalRounds).sum := by
      rw [hSizes]
      change past.length-(sourceTrace.length+E) < T
      omega
    obtain ⟨v,r,hAt,hSend⟩ := hDispatch.2 hFirst hWithin
    let i : Fin copies.length := ⟨v.val,by simpa only [mbqcVerifierCopies_length,copies,dimensions,List.length_map] using v.isLt⟩
    let q := copy plans sourceTrace.length i
    have hPastAt : past.length-(sourceTrace.length+E) = j-E := by omega
    rw [hSizes,hPastAt] at hAt
    have hI := mbqcCopyAtRound_within (show j-E < (copies.map Prod.fst).sum by change j-E<T; omega)
    obtain ⟨i',hIt,hRt⟩ := hI
    rw [hAt] at hIt hRt
    change v.val = i'.val at hIt
    change r < (copies.map Prod.fst)[i'.val] at hRt
    have hr : r < copies[i].1 := by
      change r < (copies[v.val]'i.isLt).1
      simpa only [List.getElem_map,← hIt] using hRt
    let row : Fin copies[i].1 := ⟨r,hr⟩
    have hR := placedRecords_terminal_at copies bank B hCols (j-E) i row hAt
    change C[E+(j-E)]? = _ at hR
    rw [show E+(j-E) = j by omega,hWant] at hR
    have hWantEq := Option.some.inj hR
    have hEmpty : act.2.2 = [] := record_eq_empty _ (by rw [hWordLen,hWantEq]; rfl)
    have hQ : q ∈ verify := List.getElem_mem _
    have hDone := (mbqcVerifierCopies_bounded sourceTrace.length plans q hQ).2
    have hKey := q.layout.outputKey_take_after_edges q.choice keys maskTape V x full (sourceTrace.length+j) r
      (by rwa [copy_rows]) (by change q.layout.firstRound+q.rounds ≤ _; omega)
    have hColsEq := copy_cols plans sourceTrace.length i
    let kPast := (q.layout.replay q.choice keys maskTape V x past).outputKey q.layout.columns r
    let kFull := (B i).outputKey copies[i].2 r
    have hPastFull : kPast = kFull := hKey.trans
      (congrArg (fun cols => (q.layout.replay q.choice keys maskTape V x full).outputKey cols r) hColsEq)
    let packet (key : Key) := MBQCNativeTerminal.packet (fun _ : Fin copies[i].1 => key) row
    have hSent : next past = packet kPast := hSend
    rw [hWantEq]
    change act.2 = (packet kFull,[])
    exact Prod.ext ((hMessage.trans hSent).trans (congrArg packet hPastFull)) hEmpty


set_option maxHeartbeats 600000 in
/-- The MBQC front stage and the honest placed native schedule give the
same record consumed by every local copy replay. The source transcript prefix is
frozen, while the edge reports are read from this very native path. -/
theorem adaptiveRecords_eq (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) (plans : List MBQCCopyPlan)
    (P : Prover) (next : Transcript → Str) (start : ℕ) (sourceTrace : Transcript) (data work : ℕ)
    (hData : data + mbqcVertexCount (dimensions plans) ≤ work)
    (hWork : work + mbqcVertexCount (dimensions plans)*7 ≤ P.n)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hSetup : setup (V.view x tape sourceTrace) = p.encode) (hValid : p.Valid)
    (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hCap : 1 ≤ V.msgBound x)
    (hNext : ∀ tr, RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape tr sourceTrace.length p plans (next tr))
    (hKept : p.modes.length ≤ (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (sourceTrace.map fun row => row.2.take (V.msgBound x))).retained.length)
    (a : Path P start (mbqcPlanEdgeRounds plans + ((dimensions plans).map Prod.fst).sum))
    (hSteps : let placed := placedMBQCSteps data work (dimensions plans) hData hWork
      ∀ j < mbqcPlanEdgeRounds plans + ((dimensions plans).map Prod.fst).sum,
        ((placed.1 ++ placed.2).map some)[j]? = some P.steps[start+j]?) :
    let records := adaptiveRecords P next start _ a sourceTrace
    let full := sourceTrace ++ records.map Prod.snd
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (sourceTrace.map fun row => row.2.take (V.msgBound x))
    let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
    records = placedRecords (MBQCCopyBanks.bank data work (dimensions plans) hData hWork)
      (jobs (dimensions plans) (replay plans sourceTrace.length keys maskTape V x full)) := by
  intro records full log keys
  apply adaptiveRecords_eq_of_dispatch plans keys maskTape V x P next start sourceTrace data work hData hWork hCols hCap _ a hSteps
  intro past hFrozen
  have hFront := (hNext past hValid).2
  rw [hFrozen] at hFront
  exact hFront hSetup hKept hModes hPlans

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
