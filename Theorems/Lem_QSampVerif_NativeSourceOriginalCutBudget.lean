import Theorems.Lem_QSampVerif_NativeSourceOriginalRoundCost
import Theorems.Lem_QSampVerif_NativeSourceIdealClockCall

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript

/-- The selected ciphertext uses the original first reply and reserved
continuation with no formatter workspace. One polynomial bounds its
literal tape, placeholder, and the resource parameters of the comparison. -/
theorem nativeSourceOriginalCutResources_polynomial :
    ∃ p : Polynomial ℕ, ∀ (P : Prover) (k i : ℕ) (anchor : Fin 9) (B : ℕ),
      P.size ≤ B → k ≤ B →
      let m := nativeSourceWidth P.n k
      let first := nativeOriginalSourceStep P k i false
      let next := nativeOriginalSourceStep P k i true
      let second := reentryResponseStep next anchor []
      nativeSourceAttemptTapeWidth first.outW.length second.outW.length 0 ≤ p.eval B ∧
      numInstr (nativeSourceRetainedWordLoggedCall first next [] anchor [] 0).call.circuit ≤ p.eval B ∧
      first.inW.length+numInstr first.circ+first.outW.length ≤ p.eval B ∧
      numInstr (nativeMarkedExtraction next anchor)+regularTagWidth m+numInstr second.circ+second.outW.length ≤ p.eval B := by
  let X : Polynomial ℕ := Polynomial.X
  let ext := 92+Polynomial.C (152^58)*(48*(119*X)+3)+8*(119*X)
  let p := 8*ext+3*(118*X)+4*X+187
  refine ⟨p,?_⟩
  intro P k i anchor B hP hK m first next second
  have hN : P.n ≤ P.size := Nat.le_add_right _ _
  have hM : m ≤ 118*B := by
    change nativeSourceWidth P.n k ≤ _
    rw [nativeSourceLiveWidth_eq]
    omega
  have hFirst : first.inW.length+numInstr first.circ+first.outW.length ≤ B :=
    (nativeSourceOriginalRoundCost_le P k i false).trans hP
  have hNext : next.inW.length+numInstr next.circ+next.outW.length ≤ B :=
    (nativeSourceOriginalRoundCost_le P k i true).trans hP
  have hSecond : second.outW.length = next.outW.length := List.length_map _
  have hCount : m+P.size ≤ 119*B := by omega
  have hSize : 92+152^58*(48*(m+P.size)+3)+8*(m+P.size) ≤ ext.eval B := by
    simp only [ext,X,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left (152^58)
      (show 48*(m+P.size)+3 ≤ 48*(119*B)+3 by omega)) 92) (Nat.mul_le_mul_left 8 hCount)
  let reserve := numInstr (nativeMarkedExtraction next anchor)+regularTagWidth m+numInstr second.circ+second.outW.length
  have hReserve : reserve ≤ 8*ext.eval B+2*m+117+P.size := by
    have h := nativeSourceOriginalReservedCost_le P k i anchor
    change reserve ≤ 8*(92+152^58*(48*(m+P.size)+3)+8*(m+P.size))+2*m+117+P.size at h
    exact h.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hSize) (2*m)) 117) P.size)
  have hCircuit : numInstr (nativeSourceRetainedWordLoggedCall first next [] anchor [] 0).call.circuit ≤
      m+numInstr first.circ+first.outW.length+reserve+18 := by
    let word : Layered (regularTagWidth m) := []
    have hEmpty : numInstr word = 0 := rfl
    have h := (nativeSourceRetainedWordLoggedCall_resources first next [] anchor word 0).2.2
    rw [hEmpty] at h
    change numInstr (nativeSourceRetainedWordLoggedCall first next [] anchor [] 0).call.circuit ≤
      m+numInstr first.circ+first.outW.length+(numInstr (nativeMarkedExtraction next anchor)+0+18+
        regularTagWidth m+numInstr second.circ+second.outW.length) at h
    unfold reserve
    omega
  have hTape : nativeSourceAttemptTapeWidth first.outW.length second.outW.length 0 ≤ 2*B+52 := by
    rw [nativeSourceAttemptTapeWidth_eq,hSecond]
    omega
  change _ ≤ p.eval B ∧ _ ≤ p.eval B ∧ _ ≤ p.eval B ∧ reserve ≤ p.eval B
  simp only [p,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
  omega

end QSampVerif.HNTest.NativeLabel
