import Theorems.Lem_QSampVerif_NativeSourceTapeFixedRetainedWord
import Theorems.Lem_QSampVerif_NativeSourceMarkedMatrixReply

set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 8000

namespace QSampVerif.HNTest.NativeLabel
open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix
attribute [local irreducible] nativeMarkedSecondLinear retainedRecordedKet retainedSignedDataChart sourceSignedDilation

private theorem sourceWordKet_reserved {n : ℕ} (first next : RoundStep n) (message : Str) (anchor : Fin 9)
    (word : Layered (regularTagWidth n)) (ψ : QState n) (u : Qubits first.outW.length) (v : Qubits 9)
    (b : Qubits next.outW.length) :
    nativeSourceRetainedWordKet first next message anchor word ψ u v b =
      nativeMarkedSecondLinear next anchor [] b (nativeSourceRetainedWordPreparedKet first next message anchor word ψ u v) := by
  let reserve := nativeMarkedSecondLinear next anchor [] b
  exact (nativeSourceRetainedWordKet.eq_1 first next message anchor word ψ u v b).trans
    (congrArg (fun x : QState (regularTagWidth n) => reserve x)
      (nativeSourceRetainedWordPreparedKet.eq_1 first next message anchor word ψ u v).symm)

private theorem sourceReservedMatrix_of_prepared {n : ℕ} (next : RoundStep n) (anchor : Fin 9) (b : Qubits next.outW.length)
    (prepared φ : QState (regularTagWidth n)) (h : φ = prepared) :
    nativeMarkedSecondLinear next anchor [] b prepared = nativeMarkedReservedMatrix next anchor [] b *ᵥ φ :=
  (congrArg (fun x : QState (regularTagWidth n) => nativeMarkedSecondLinear next anchor [] b x) h).symm.trans
    (nativeMarkedReservedMatrix_apply next anchor [] b φ).symm

/-- The original retained word acts by the reserved matrix on its
prepared ket. -/
theorem nativeSourceRetainedWordKet_matrix {n : ℕ} (first next : RoundStep n) (message : Str) (anchor : Fin 9)
    (word : Layered (regularTagWidth n)) (ψ : QState n) (u : Qubits first.outW.length) (v : Qubits 9)
    (b : Qubits next.outW.length) (φ : QState (regularTagWidth n))
    (hPrepared : φ = nativeSourceRetainedWordPreparedKet first next message anchor word ψ u v) :
    nativeSourceRetainedWordKet first next message anchor word ψ u v b = nativeMarkedReservedMatrix next anchor [] b *ᵥ φ :=
  (sourceWordKet_reserved first next message anchor word ψ u v b).trans
    (sourceReservedMatrix_of_prepared next anchor b _ φ hPrepared)

end QSampVerif.HNTest.NativeLabel
