import Theorems.Lem_QSampVerif_RSPMBQCSharedReplay
import Theorems.Lem_QSampVerif_ProtocolDistillationKeyBank

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity MBQCPadWord NativeFixedTranscript

noncomputable section

theorem terminalReplayKeyIndex_lt (plans : List MBQCCopyPlan) (start : ℕ)
    (i : Fin (dimensions plans).length) (hCol : 0 < (dimensions plans)[i].2) (r : Fin (dimensions plans)[i].1) :
    mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 start plans) i.val r.val <
      ((mbqcVerifierCopies 0 0 start plans).map MBQCVerifierCopy.terminalRounds).sum := by
  let copies := mbqcVerifierCopies 0 0 start plans
  let sizes := copies.map MBQCVerifierCopy.terminalRounds
  have hi : i.val < sizes.length := by simpa only [sizes,copies,List.length_map,mbqcVerifierCopies_length] using i.isLt
  have hWidth : sizes[i.val] = (dimensions plans)[i].1 := by
    change (copies.map MBQCVerifierCopy.terminalRounds)[i.val]'hi = _
    rw [List.getElem_map]
    have hC : 0 < (copy plans start i).layout.columns := copy_cols plans start i ▸ hCol
    change (copy plans start i).terminalRounds = _
    rw [MBQCVerifierCopy.terminalRounds,if_pos hC,copy_rows]
  have hPrefix : (sizes.take (i.val+1)).sum ≤ sizes.sum := by
    conv_rhs => rw [← List.take_append_drop (i.val+1) sizes]
    simp only [List.sum_append,Nat.le_add_right]
  rw [List.take_succ_eq_append_getElem hi,List.sum_append,List.sum_singleton,hWidth] at hPrefix
  change (sizes.take i.val).sum + r.val < sizes.sum
  exact (Nat.add_lt_add_left r.isLt _).trans_le hPrefix

/-- The serialized terminal record is exactly the two specialized pad bits
from the full replay used to identify the selected leaf's quantum output. -/
theorem terminalKeyAt_replay (plans : List MBQCCopyPlan) (start : ℕ)
    (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : Transcript)
    (i : Fin (dimensions plans).length) (hCol : 0 < (dimensions plans)[i].2) (r : Fin (dimensions plans)[i].1) :
    let copies := mbqcVerifierCopies 0 0 start plans
    let first := start+mbqcPlanEdgeRounds plans
    let B := (replay plans start keys mask V x tr i).outputKey (dimensions plans)[i].2 r.val
    mbqcTerminalKeyAt first copies keys mask V x tr (mbqcTerminalKeyIndex copies i.val r.val) =
      [decide (B.1 = 1),decide (downgradePhase B.1 B.2 = 1)] := by
  intro copies first B
  let j : Fin copies.length := ⟨i.val,by simpa only [copies,mbqcVerifierCopies_length,List.length_map] using i.isLt⟩
  let p := copy plans start i
  have hC : 0 < p.layout.columns := copy_cols plans start i ▸ hCol
  have hR : r.val < p.layout.rows := by rw [copy_rows]; exact r.isLt
  have hWidth : r.val < copies[j].terminalRounds := by
    change r.val < p.terminalRounds
    rwa [MBQCVerifierCopy.terminalRounds,if_pos hC]
  have hMember : p ∈ copies := List.getElem_mem j.isLt
  have hEdge : p.layout.firstRound + (brickworkEdges p.layout.rows p.layout.columns).length ≤ first :=
    (mbqcVerifierCopies_bounded start plans p hMember).2
  let slot := mbqcTerminalKeyIndex copies i.val r.val
  have hKey := p.layout.outputKey_take_after_edges p.choice keys mask V x tr (first+slot) r.val hR
    (hEdge.trans (Nat.le_add_right _ _))
  have hB : (p.layout.replay p.choice keys mask V x tr).outputKey p.layout.columns r.val = B := by
    change (p.layout.replay p.choice keys mask V x tr).outputKey p.layout.columns r.val =
      (p.layout.replay p.choice keys mask V x tr).outputKey (dimensions plans)[i].2 r.val
    rw [copy_cols]
  have hs := mbqcTerminalKeyAt_copy first copies keys mask V x tr j r.val hWidth
  exact hs.trans (congrArg (fun k : Key => [decide (k.1 = 1),decide (downgradePhase k.1 k.2 = 1)]) (hKey.trans hB))

end

end QSampVerif.HNTest.RSPMBQCSharedReplay

namespace QSampVerif.PreparationLeafPlacement

open QAlgorithms QAlgorithms.Complexity MBQCPadWord NativeFixedTranscript Distillation HNTest.RSPMBQCSharedReplay

noncomputable section

variable {k : PreparationTreeKind} {v base ambient start : ℕ} {plans : List MBQCCopyPlan}
    (L : PreparationLeafPlacement k v base ambient start plans)

def compactCopyIndex (a : Fin L.selected.length) : Fin (dimensions plans).length :=
  ⟨(L.copyIndex a).val,by simpa only [mbqcVerifierCopies_length,List.length_map] using (L.copyIndex a).isLt⟩

theorem compactCopy_shape (a : Fin L.selected.length) : (dimensions plans)[L.compactCopyIndex a] = k.dimensions v := by
  have hShape := (L.fits L.selected[a] (List.getElem_mem a.isLt)).choose_spec.1
  change ((copy plans start (L.compactCopyIndex a)).layout.rows,(copy plans start (L.compactCopyIndex a)).layout.columns) = _ at hShape
  simpa only [copy_rows,copy_cols,Prod.mk.eta] using hShape

/-- The original accepted distillation bank parses the exact X and Z pads
of the authenticated terminal packet at the same physical row. -/
theorem distillationBank_terminalKey (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : Transcript)
    (a : Fin L.selected.length) (r : Fin (k.resourceRows v)) :
    let copies := mbqcVerifierCopies 0 0 start plans
    let words := (List.range (copies.map MBQCVerifierCopy.terminalRounds).sum).map
      (mbqcTerminalKeyAt (start+mbqcPlanEdgeRounds plans) copies keys mask V x tr)
    let parsed := terminalDistillationLeaves (n := k.resourceRows v) (L.distillationBank words) a.val
    let j := L.compactCopyIndex a
    let replayed := (replay plans start keys mask V x tr j).outputKey (dimensions plans)[j].2 r.val
    (parsed.1 r,parsed.2 r) = (replayed.1,downgradePhase replayed.1 replayed.2) := by
  intro copies words parsed j replayed
  have hShape : (dimensions plans)[j] = k.dimensions v := L.compactCopy_shape a
  have hCol : 0 < (dimensions plans)[j].2 := by rw [hShape]; simp [PreparationTreeKind.dimensions]
  have hR : r.val < (dimensions plans)[j].1 := by rw [hShape]; exact r.isLt.trans_le (k.resourceRows_le v)
  let row : Fin (dimensions plans)[j].1 := ⟨r.val,hR⟩
  let offset := mbqcTerminalKeyIndex copies j.val 0
  let slot := mbqcTerminalKeyIndex copies j.val r.val
  have hSlot : slot = offset+r.val := by simp [slot,offset,mbqcTerminalKeyIndex]
  have hSlotBound : slot < (copies.map MBQCVerifierCopy.terminalRounds).sum := terminalReplayKeyIndex_lt plans start j hCol row
  have hWordBound : slot < words.length := by simpa [words] using hSlotBound
  have hRowBound : r.val < ((words.drop offset).take (k.resourceRows v)).length := by
    simp only [List.length_take,List.length_drop]
    omega
  have hBank : (L.distillationBank words).getD a.val ([],[]) =
      (wireList (List.ofFn fun t : Fin (k.resourceRows v) => L.placement (a,t)), (words.drop offset).take (k.resourceRows v)) := by
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp only [distillationBank,List.getElem_ofFn]
    rfl
  have hDigit (b : ZMod 2) : ((decide (b = 1)).toNat : ZMod 2) = b := by decide +revert
  have hRecord : ((L.distillationBank words).getD a.val ([],[])).2.getD r.val [] =
      [decide (replayed.1 = 1),decide (downgradePhase replayed.1 replayed.2 = 1)] := by
    rw [hBank,List.getD_eq_getElem _ _ hRowBound,List.getElem_take,List.getElem_drop]
    have hWord : words[offset+r.val]'(hSlot ▸ hWordBound) = mbqcTerminalKeyAt (start+mbqcPlanEdgeRounds plans) copies keys mask V x tr slot := by
      simp only [words,List.getElem_map,List.getElem_range,hSlot]
    rw [hWord]
    exact terminalKeyAt_replay plans start keys mask V x tr j hCol row
  unfold parsed terminalDistillationLeaves
  change (terminalPauliDigit 0 (((L.distillationBank words).getD a.val ([],[])).2.getD r.val []),
    terminalPauliDigit 1 (((L.distillationBank words).getD a.val ([],[])).2.getD r.val [])) = _
  rw [hRecord]
  simp only [terminalPauliDigit,show (0 : Fin 2).val = 0 from rfl,show (1 : Fin 2).val = 1 from rfl,
    List.getD_cons_zero,List.getD_cons_succ,hDigit]

end

end QSampVerif.PreparationLeafPlacement
