import Theorems.Lem_QSampVerif_NativeSourceLocalCosts
import Theorems.Lem_QSampVerif_NativeMarkedKeepCompiler

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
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

private theorem sourceTagWidth_eq (n : ℕ) : regularTagWidth n = n+117 := by
  have h (b a : ℕ) : NativeFiniteChoice.width b a = b+2*a := by
    induction a with
    | zero => rfl
    | succ a ih => simp only [NativeFiniteChoice.width,ih]; omega
  change NativeFiniteChoice.width (n+1) 58 = n+117
  rw [h]

/-- The live source width grows by the same finite register at every
retained original attempt. -/
theorem nativeSourceLiveWidth_eq (n k : ℕ) : nativeSourceWidth n k = n+117*k := by
  induction k with
  | zero => simp only [nativeSourceWidth,Nat.mul_zero,Nat.add_zero]
  | succ k ih =>
    change regularTagWidth (nativeSourceWidth n k) = _
    rw [sourceTagWidth_eq,ih]
    omega

/-- The native extraction and reserved response cost are bounded
uniformly in the prover's actual submitted gate and wire counts. -/
theorem nativeSourceOriginalReservedCost_le (P : Prover) (k i : ℕ) (anchor : Fin 9) :
    let w := nativeSourceWidth P.n k
    let B := nativeOriginalSourceStep P k i true
    let U := reentryResponseStep B anchor []
    let ext := 92+152^58*(48*(w+P.size)+3)+8*(w+P.size)
    numInstr (nativeMarkedExtraction B anchor) + regularTagWidth w + numInstr U.circ + U.outW.length ≤
      8*ext+2*w+117+P.size := by
  intro w B U ext
  have hB : B.inW.length+numInstr B.circ+B.outW.length ≤ P.size := nativeSourceOriginalRoundCost_le P k i true
  have hParity : parityFactorBudget B ≤ 8*(w+P.size) := by
    unfold parityFactorBudget
    omega
  have hFlag : numInstr (flaggedPauliDilation B anchor) ≤ 58+152^58*(48*(w+P.size)+3)+3 := by
    have hf := flaggedPauliDilation_size B anchor
    change _ ≤ 58+152^58*(6*parityFactorBudget B+3)+3 at hf
    have hScale : 6*parityFactorBudget B+3 ≤ 48*(w+P.size)+3 := by omega
    exact hf.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (152^58) hScale) 58) 3)
  have hExtract : numInstr (nativeMarkedExtraction B anchor) ≤ ext := by
    have he := nativeMarkedExtraction_size_le B anchor
    unfold ext
    omega
  let c := nativeMarkedExtraction B anchor
  have hResponse : numInstr U.circ ≤ 7*numInstr c+w+numInstr B.circ := by
    change numInstr (inverseNativeCircuit c ++
      Steane.embedCircuit (regularTagInputWire w) (B.nativeResponse [])) ≤ _
    have hAppend {n : ℕ} (G H : Layered n) : numInstr (G++H) = numInstr G+numInstr H := by simp [numInstr]
    rw [hAppend,NativeRoutedLookup.embedCircuit_numInstr]
    have hInv : numInstr (inverseNativeCircuit c) ≤ 7*numInstr c := inverseNativeCircuit_numInstr_le c
    have hNative := B.nativeResponse_numInstr_le []
    omega
  have hOut : U.outW.length = B.outW.length := List.length_map _
  have hW := sourceTagWidth_eq w
  change numInstr c+regularTagWidth w+numInstr U.circ+U.outW.length ≤ _
  change numInstr c ≤ ext at hExtract
  omega

end QSampVerif.HNTest.NativeLabel
