import Theorems.Lem_QSampVerif_RSPMBQCSelectedOutput
import Theorems.Lem_QSampVerif_MBQCCopyReveal
import Theorems.Lem_QSampVerif_MBQCOutputRecords

set_option autoImplicit false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement MBQCPadWord MBQCRecordedCopy
open scoped Classical

noncomputable section

private theorem realPosition_lt (plans : List MBQCCopyPlan) (i : Fin (mbqcRealPositions plans).length) :
    (mbqcRealPositions plans)[i] < (dimensions plans).length := by
  have hMem : (mbqcRealPositions plans)[i] ∈ mbqcRealPositions plans := List.getElem_mem _
  have hIn := List.mem_range.mp (List.mem_filter.mp hMem).1
  simpa only [dimensions,List.length_map] using hIn

/-- The revealed selected copies embed the first requested real outputs in
the increasing copy order used by the literal simulator packet. -/
def revealSelection (plans : List MBQCCopyPlan) (needed : ℕ) (hFit : needed ≤ (mbqcRealPositions plans).length) :
    Fin needed ↪ Fin (dimensions plans).length where
  toFun j := ⟨(mbqcRealPositions plans)[Fin.castLE hFit j],realPosition_lt plans (Fin.castLE hFit j)⟩
  inj' := by
    intro i j h
    have hn : (mbqcRealPositions plans).Nodup := List.Nodup.filter _ (List.nodup_range)
    have hGet := List.nodup_iff_injective_get.mp hn
    exact (Fin.castLE_injective hFit) (hGet (congrArg Fin.val h))

theorem revealSelection_word (plans : List MBQCCopyPlan) (needed : ℕ) (hFit : needed ≤ (mbqcRealPositions plans).length) :
    mbqcRunReveal needed plans = tup [mbqcRealMask plans,
      tup (List.ofFn (fun j => unary (revealSelection plans needed hFit j).val))] := by
  unfold mbqcRunReveal
  have hLen : ((mbqcRealPositions plans).take needed).length = needed := by
    rw [List.length_take,min_eq_left hFit]
  have he : (((mbqcRealPositions plans).take needed).map unary) =
      List.ofFn (fun j => unary (revealSelection plans needed hFit j).val) := by
    apply List.ext_getElem
    · simp only [List.length_map,hLen,List.length_ofFn]
    · intro j _ _
      simp only [List.getElem_map,List.getElem_take,List.getElem_ofFn]
      rfl
  rw [he]

theorem revealSelection_real (plans : List MBQCCopyPlan) (needed : ℕ) (hFit : needed ≤ (mbqcRealPositions plans).length)
    (j : Fin needed) : (planAt plans (revealSelection plans needed hFit j)).shape.trapColor = none := by
  let i := revealSelection plans needed hFit j
  have hMem : i.val ∈ mbqcRealPositions plans := List.getElem_mem _
  have hReal := (List.mem_filter.mp hMem).2
  change (mbqcRealMask plans).getD i.val false = true at hReal
  have hi : i.val < (mbqcRealMask plans).length := by simpa only [mbqcRealMask,List.length_map,dimensions] using i.isLt
  rw [List.getD_eq_getElem _ _ hi] at hReal
  have hi' : i.val < (plans.map fun p => p.choice.isReal).length := hi
  have hMapped : ((plans.map fun p => p.choice.isReal)[i.val]'hi') = true := hReal
  rw [List.getElem_map] at hMapped
  change (planAt plans i).choice.isReal = true at hMapped
  change (planAt plans i).shape.trapColor = none
  cases h : (planAt plans i).shape.trapColor with
  | none => rfl
  | some color => simp [MBQCCopyPlan.choice,h,MBQCCopyChoice.isReal] at hMapped

/-- The terminal address used in the compact selected-output theorem
coincides row by row with the verifier's terminal address word. -/
theorem compact_terminalWire (plans : List MBQCCopyPlan) (start : ℕ) (i : Fin (dimensions plans).length)
    (hCols : 0 < (dimensions plans)[i].2) (row : Fin (dimensions plans)[i].1)
    (hAddr : (copy plans start i).layout.firstVertex+(copy plans start i).layout.columns*(copy plans start i).layout.rows ≤
      (compactMBQCProver (dimensions plans)).n) :
    let copies := dimensions plans
    let m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let bank := MBQCCopyBanks.bank (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
    let p := copy plans start i
    bank i (terminalAddress copies[i] hCols row) =
      mbqcOutputWire 0 p ((copy_cols plans start i).symm ▸ hCols) (Nat.zero_add _ ▸ hAddr)
        (Fin.cast (copy_rows plans start i).symm row) := by
  intro copies m P bank p
  have hC : 0 < copies[i].2 := hCols
  let c : Fin copies[i].2 := ⟨copies[i].2-1,by omega⟩
  have hOrder := (bank_data plans m le_rfl (show m+m*7 ≤ P.n from le_rfl) i row c).1
  apply Fin.ext
  calc
    _ = mbqcPlanVertices (plans.take i.val)+c.val*copies[i].1+row.val := hOrder
    _ = _ := ?_
  rw [mbqcOutputWire_isDataVertex]
  have hFirst : p.layout.firstVertex = mbqcPlanVertices (plans.take i.val) := by change (copy plans start i).layout.firstVertex = _; rw [copy_info]
  have hCol : p.layout.columns = copies[i].2 := copy_cols plans start i
  have hRows : p.layout.rows = copies[i].1 := copy_rows plans start i
  simp only [MBQCCopyLayout.vertexIndex,hFirst,hCol,hRows,Fin.val_cast,c,Nat.zero_add]

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
