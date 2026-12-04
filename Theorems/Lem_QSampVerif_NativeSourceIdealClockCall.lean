import Theorems.Lem_QSampVerif_NativeSourceIdealRetainedAverage
import Theorems.Lem_QSampVerif_NativeSourceLoggedPhaseBudget

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6900

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript NativePauliTag
open scoped Classical

private theorem sourceIdealWord_numInstr {n : ℕ} (axes : SourceAxisRequest) (twirl : IdealTwirlCoins) :
    numInstr (nativeIdealTwirlWord n twirl++reconstructionCircuit (retainedLabelLayout n) axes) ≤ 48904 := by
  have hAppend (U W : Layered (regularTagWidth n)) : numInstr (U++W) = numInstr U+numInstr W := by simp [numInstr]
  let j : Fin 19 := ⟨18,by decide⟩
  have hTwirl : numInstr (nativeTwirlPrefixWord n 18 twirl.2) ≤ 133 := by
    simpa only [nativeTwirlOuterWord,Bool.false_eq_true,if_false,List.nil_append,j] using
      nativeTwirlOuterWord_size n j false twirl.2
  have hBit : numInstr (if twirl.1 then bitPhaseWord (retainedFlagWire n) else []) ≤ 2 := by
    cases twirl.1 <;> simp [bitPhaseWord,numInstr]
  have hReconstruct := reconstructionCircuit_size_le (retainedLabelLayout n) axes
  rw [nativeIdealTwirlWord,hAppend,hAppend]
  omega

/-- The ideal retained stage uses the same physical ports for every
original ciphertext and its own independently sampled twirl. -/
noncomputable def nativeSourceIdealClockCall {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9) (work : ℕ)
    (a : NativeSourceRetainedAdvice S κ L (.inl false)) :
    NativeSourceLoggedCall n (regularTagWidth n)
      (nativeSourceAttemptTapeWidth first.outW.length (reentryResponseStep next anchor []).outW.length work) :=
  nativeSourceRetainedWordLoggedCall first next (nativeSourceSelectedMessage S κ L reference a.1) anchor
    (nativeIdealTwirlWord n a.2++reconstructionCircuit (retainedLabelLayout n) axes) work

theorem nativeSourceIdealClockCall_resources {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9) (work : ℕ)
    (a : NativeSourceRetainedAdvice S κ L (.inl false)) :
    let T := nativeSourceIdealClockCall S κ L first next anchor axes reference work a
    let second := reentryResponseStep next anchor []
    T.call.input = regularTagInputWire n ∧ T.tests = [] ∧
      numInstr T.call.circuit ≤ n+numInstr first.circ+first.outW.length+
        (numInstr (nativeMarkedExtraction next anchor)+48904+18+regularTagWidth n+numInstr second.circ+second.outW.length) := by
  intro T second
  refine ⟨rfl,rfl,?_⟩
  let r := first.outW.length
  let s := second.outW.length
  let F := nativeSourceAttemptFirstRaw r s work
  let A := nativeSourceAttemptAnswer r s work
  let R := nativeSourceAttemptSecondRaw r s work
  let msg := nativeSourceSelectedMessage S κ L reference a.1
  let word := nativeIdealTwirlWord n a.2++reconstructionCircuit (retainedLabelLayout n) axes
  let tape := nativeSourceAttemptTapeWidth r s work
  change numInstr (nativeSourceCanonicalRetainedCall first next msg anchor word work).circuit ≤ _
  rw [nativeSourceCanonicalRetainedCall_circuit]
  change numInstr (nativeSourceTapeFixedRetainedWord first next msg anchor word F A R) ≤ _
  have hAppend {u : ℕ} (U W : Layered u) : numInstr (U++W) = numInstr U+numInstr W := by simp [numInstr]
  have hFirst := nativeSourceFixedReply_size first msg F
  have hWord := sourceIdealWord_numInstr (n := n) axes (a.2 : IdealTwirlCoins)
  have hMove := nativeSourceTapeReentry_move_size (n := n) A
  have hReply := nativeSourceFixedReply_size second [] R
  simp only [nativeSourceTapeFixedRetainedWord,nativeSourceTapeRetainedWord,hAppend,NativeRoutedLookup.embedCircuit_numInstr]
  change numInstr (nativeSourceFixedReply first msg F) +
    (numInstr (nativeMarkedExtraction next anchor)+numInstr word+
      (numInstr (nativeSourceTapeReentryLayout n tape A).moveLabel+numInstr (nativeSourceFixedReply second [] R))) ≤ _
  change numInstr word ≤ 48904 at hWord
  change numInstr (nativeSourceTapeReentryLayout n tape A).moveLabel ≤ 18 at hMove
  omega

end QSampVerif.HNTest.NativeLabel
