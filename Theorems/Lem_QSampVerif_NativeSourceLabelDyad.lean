import Theorems.Lem_QSampVerif_NativeSourceLabelSecond

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

/-- A labelled shape with the source width retained explicitly. -/
noncomputable def nativeSourceLabelDyad {n : ℕ} (k : ℕ) (labels : List (Qubits 9))
    (ket : QState (nativeSourceWidth n k)) :
    List (Qubits 9) →₀ Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ :=
  Finsupp.single labels (Matrix.vecMulVec ket (star ket))

end QSampVerif.HNTest.NativeLabel
