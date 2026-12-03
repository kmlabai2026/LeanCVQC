import Theorems.Lem_QSampVerif_ProtocolFrontOutputReplay
import Theorems.Lem_QSampVerif_ProtocolCanonicalFinishHistory
import Theorems.Lem_QSampVerif_ProtocolSourceGroupedTerminalKeys

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord TriorthogonalCCZ
open scoped Classical

attribute [local irreducible] protocolScale

noncomputable section

private theorem reportAt_from_drop (history : Transcript) (cap start j : ℕ) (h : start ≤ j) :
    ((history.drop start).map (fun row => row.2.take cap)).getD (j-start) [] =
      (history.getD j ([],[])).2.take cap := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_drop,
    show start+(j-start) = j by omega]
  cases history[j]? <;> simp

private theorem getD_append_empty (words : List Str) (j : ℕ) :
    (words++[[]]).getD j [] = words.getD j [] := by
  by_cases h : j < words.length
  · simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
  · simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_of_not_gt h),
      List.getElem?_eq_none (Nat.le_of_not_gt h),Option.getD_none]
    cases j-words.length <;> rfl

private theorem reports_eq_of_copy_suffix (history prior post : Transcript) (cap : ℕ)
    (h : (history.drop prior.length).map (fun row => row.2.take cap) = post.map (fun row => row.2.take cap) ++ [[]]) :
    ∀ j ≥ prior.length, (history.getD j ([],[])).2.take cap = ((prior++post).getD j ([],[])).2.take cap := by
  intro j hj
  rw [← reportAt_from_drop history cap prior.length j hj,← reportAt_from_drop (prior++post) cap prior.length j hj,
    h,List.drop_append_length,getD_append_empty]

private theorem terminalKeyAt_eq_cap (A B : ClassicalVerifier) (x : Str) (h : A.msgBound x = B.msgBound x)
    (first : ℕ) (copies : List MBQCVerifierCopy) (keys : List Key) (mask : Str) (tr : Transcript) (slot : ℕ) :
    mbqcTerminalKeyAt first copies keys mask A x tr slot = mbqcTerminalKeyAt first copies keys mask B x tr slot := by
  unfold mbqcTerminalKeyAt MBQCCopyLayout.replay
  simp only [h]

/-- The actual accepted history attached to a canonical copy path has
exactly its serialized terminal key bank and the original copy offset.
The extra disclosure reply is empty and does not alter any replay bit. -/
theorem protocolPreparedFinish_recordedKeys
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCap : V.msgBound = front.msgBound)
    (lam : ℕ) (C : TargetCircuit) (referenceTape tape : Str) (history prior post : Transcript) (bell : Str) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let r := p.side
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let w := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let start := 2*N+1
    let m := mbqcPlanVertices plans
    let keyTape := mbqcKeyTape referenceTape w m
    let maskTape := mbqcMaskTape referenceTape w m
    ∀ (axes : Fin (r*r) → Fin 9 → Axis) (bits : Fin (r*r) → Qubits 9),
      let log := rspTagLabelLog r axes (fun i => List.ofFn (bits i))
      let keys := rspMBQCKeyList log m keyTape
      let copies := mbqcVerifierCopies 0 0 prior.length plans
      prior.length = start →
      ProtocolPreparedFinishHistory S p front V x (referenceTape.drop w) (List.ofFn fun i => (axes i,bits i))
        (protocolFinishRaw (V.msgBound x) (([],bell)::post)) (tape,history) →
      protocolCCZRecordedKeys S V lam C boundary tape history p =
        (List.range (copies.map MBQCVerifierCopy.terminalRounds).sum).map
          (mbqcTerminalKeyAt (prior.length+mbqcPlanEdgeRounds plans) copies keys maskTape front x (prior++post)) := by
  intro x boundary plans p r N w start m keyTape maskTape axes bits log keys copies hPrior hHistory
  let raw := (history.take start).map (fun row => row.2.take (V.msgBound x))
  let original := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
    (sourceFirstDecoder p.evalCode) tape raw
  have hTape : tape.drop w = referenceTape.drop w := hHistory.2.2.1
  have hPlans : protocolRosterPlansFromTape lam C boundary tape = plans :=
    protocolRosterPlansFromTape_eq_of_drop lam C w boundary tape referenceTape
      (hFront.sourceCoins_le_preparationOffset lam C referenceTape) hTape
  have hLabels : original.retainedLabels = log.retainedLabels :=
    hHistory.2.2.2.1.trans (rspTagLabelLog_retainedLabels axes bits).symm
  have hAt (j : ℕ) : tape.getD (w+j) false = referenceTape.getD (w+j) false := by
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_drop] using congrArg (fun s : Str => s.getD j false) hTape
  have hKeys : mbqcKeyTape tape w m = keyTape := by
    apply congrArg List.ofFn
    funext i
    exact hAt i.val
  have hMask : mbqcMaskTape tape w m = maskTape := by
    apply congrArg List.ofFn
    funext i
    simpa only [Nat.add_assoc] using hAt (4*m+i.val)
  have hDrop : (history.drop prior.length).map (fun row => row.2.take (V.msgBound x)) =
      post.map (fun row => row.2.take (V.msgBound x)) ++ [[]] := by
    rw [hPrior]
    exact hHistory.2.2.2.2
  have hReplies (j : ℕ) (hj : start ≤ j) :
      ((history.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
      (((prior++post).getD j ([],[])).2.take (V.msgBound x)).getD 0 false :=
    congrArg (fun s : Str => s.getD 0 false) (reports_eq_of_copy_suffix history prior post (V.msgBound x) hDrop j
      (hPrior.le.trans hj))
  have hKeyList : rspMBQCKeyList original m (mbqcKeyTape tape w m) = keys := by
    rw [hKeys]
    exact rspMBQCKeyList_eq_of_retainedLabels original log m keyTape hLabels
  let copies' := mbqcVerifierCopies 0 0 start plans
  have hActual : protocolCCZRecordedKeys S V lam C boundary tape history p =
      (List.range (copies'.map MBQCVerifierCopy.terminalRounds).sum).map
        (mbqcTerminalKeyAt (start+mbqcPlanEdgeRounds plans) copies' keys maskTape V x history) := by
    unfold protocolCCZRecordedKeys
    simp only [hPlans]
    change (List.range (copies'.map MBQCVerifierCopy.terminalRounds).sum).map
      (mbqcTerminalKeyAt (start+mbqcPlanEdgeRounds plans) copies' (rspMBQCKeyList original m (mbqcKeyTape tape w m))
        (mbqcMaskTape tape w m) V x history) = _
    rw [hKeyList,hMask]
  refine hActual.trans ((mbqcTerminalKeyLog_eq_of_sourceLog start plans keys maskTape V x history (prior++post) hReplies).trans ?_)
  change (List.range (copies'.map MBQCVerifierCopy.terminalRounds).sum).map
    (mbqcTerminalKeyAt (start+mbqcPlanEdgeRounds plans) copies' keys maskTape V x (prior++post)) = _
  have hCopies : copies = copies' := congrArg (fun j => mbqcVerifierCopies 0 0 j plans) hPrior
  rw [hPrior,hCopies]
  apply List.map_congr_left
  intro slot _
  exact terminalKeyAt_eq_cap V front x (congrFun hCap x) _ _ _ _ _ slot

end

end QSampVerif.HNTest.NativeMeasurement
