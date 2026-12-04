import Theorems.Lem_QSampVerif_NativeSourceMarkedHistoryInputs
import Theorems.Lem_QSampVerif_NativeSourceOriginalWindows

set_option autoImplicit false
set_option maxRecDepth 9600
set_option maxHeartbeats 2250000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

private theorem sourceRawWord_cast {n m : ℕ} (h : m = n) (raw : Qubits n) :
    List.ofFn (raw ∘ Fin.cast h) = List.ofFn raw := by
  subst m
  rfl

/-- Placing the original prover chart retypes the raw vector without
changing either the sent ciphertext or the original measured word. -/
theorem nativeSourceOriginalPacket_place {n m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (core : Fin n ↪ Fin m) (first : RoundStep n) (question : Question 9) (r : SourceRecord S κ L first) :
    let A := placeSourceRound core first
    let a : SourceRecord S κ L A := (r.1,r.2.1,r.2.2 ∘ Fin.cast (placeSourceRound_report_length core first))
    nativeSourceOriginalPacket S κ L A question a = nativeSourceOriginalPacket S κ L first question r := by
  intro A a
  apply Prod.ext
  · rfl
  · exact sourceRawWord_cast (placeSourceRound_report_length core first) r.2.2

/-- The old decoded preparation label reads the same raw answer after
the original response is placed on its retained chart. -/
theorem oldSourceLabel_place {n m : ℕ} (S : QFHEScheme) (κ L : ℕ) (core : Fin n ↪ Fin m)
    (first : RoundStep n) (axes : SourceAxisRequest) (decode : RSPFirstDecoder) (r : SourceRecord S κ L first) :
    let A := placeSourceRound core first
    let a : SourceRecord S κ L A := (r.1,r.2.1,r.2.2 ∘ Fin.cast (placeSourceRound_report_length core first))
    oldSourceLabel S κ L A axes decode a = oldSourceLabel S κ L first axes decode r := by
  intro A a
  let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
  let keys := S.gen κ L (List.ofFn r.1)
  let msg := tup [keys.2,S.enc κ keys.1 q (List.ofFn r.2.1)]
  change decode S keys.1 q msg (List.ofFn (r.2.2 ∘ Fin.cast (placeSourceRound_report_length core first))) =
    decode S keys.1 q msg (List.ofFn r.2.2)
  rw [sourceRawWord_cast]

end QSampVerif.HNTest.NativeLabel
