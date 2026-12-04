import Theorems.Lem_QSampVerif_NativeSourceLocalCosts
import Theorems.Lem_QSampVerif_NativeMarkedKeepCompiler

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

private theorem sourceRoundCost_list {n : ℕ} (steps : List (RoundStep n)) (B : RoundStep n) (h : B ∈ steps) :
    B.inW.length+numInstr B.circ+B.outW.length ≤
      (steps.map fun s => s.inW.length+numInstr s.circ+s.outW.length).sum :=
  List.le_sum_of_mem (List.mem_map.mpr ⟨B,h,rfl⟩)

theorem nativeSourceOriginalRoundCost_le (P : Prover) (k i : ℕ) (second : Bool) :
    let B := nativeOriginalSourceStep P k i second
    B.inW.length+numInstr B.circ+B.outW.length ≤ P.size := by
  intro B
  let j := 2*i+second.toNat
  let C := markedOriginalStep P j
  have hCost : C.inW.length+numInstr C.circ+C.outW.length ≤ P.size := by
    by_cases hj : j < P.steps.length
    · have h : C = P.steps[j] := by simp only [C,markedOriginalStep,List.getElem?_eq_getElem hj,Option.getD_some]
      rw [h]
      exact (sourceRoundCost_list P.steps P.steps[j] (List.getElem_mem hj)).trans (Nat.le_add_left _ _)
    · simp [C,markedOriginalStep,List.getElem?_eq_none (Nat.le_of_not_gt hj),numInstr]
  change (C.inW.map _).length+numInstr (Steane.embedCircuit _ C.circ)+(C.outW.map _).length ≤ _
  simp only [List.length_map,NativeRoutedLookup.embedCircuit_numInstr]
  exact hCost

end QSampVerif.HNTest.NativeLabel
