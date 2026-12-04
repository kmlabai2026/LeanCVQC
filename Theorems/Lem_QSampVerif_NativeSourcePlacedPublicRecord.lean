import Theorems.Lem_QSampVerif_NativeSourceScheduledReplySum

set_option autoImplicit false
set_option maxRecDepth 9600
set_option maxHeartbeats 2400000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- Retyping preserves the ciphertext, the two original raw
outcomes and the protected label supplied by the retained stage. -/
theorem nativeSourceRawPacket_place {n m : ℕ} (S : QFHEScheme) (κ L : ℕ) (core : Fin n ↪ Fin m)
    (first next : RoundStep n) (q : Question 9) (r : SourceRecord S κ L first) (raw : Qubits next.outW.length)
    (label : Qubits 9) :
    let A := placeSourceRound core first
    let a : SourceRecord S κ L A := (r.1,r.2.1,r.2.2 ∘ Fin.cast (placeSourceRound_report_length core first))
    let p := nativeSourceOriginalPacket S κ L first q r
    let p' := nativeSourceOriginalPacket S κ L A q a
    (p'.1,tup [p'.2,List.ofFn (raw ∘ Fin.cast (placeSourceRound_report_length core next))],label) =
      (p.1,tup [p.2,List.ofFn raw],label) := by
  intro A a p p'
  have hp : p' = p := nativeSourceOriginalPacket_place S κ L core first q r
  rw [hp,nativeSourceRawWord_place core next raw]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
