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

/-- Recorded first replies and their quantum branches on the chart
that the original reserved response sees. -/
structure NativeSourceReservedBranches (m : ℕ) (R : Type*) where
  record : R → NativeSourcePublicRecord
  state : R → QState (regularTagWidth m)

namespace NativeSourceReservedBranches

noncomputable def paths {n : ℕ} (k : ℕ) {R : Type*} (T : NativeSourceReservedBranches (nativeSourceWidth n k) R) (rows : Finset R)
    (history : List NativeSourcePublicRecord) : NativeSourceKetHistory n (k+1) :=
  ∑ r ∈ rows, Finsupp.single (history++[T.record r],T.state r) 1

noncomputable def density {m : ℕ} {R : Type*} (T : NativeSourceReservedBranches m R) (rows : Finset R)
    (B : RoundStep m) (anchor : Fin 9) (labels : List (Qubits 9)) :
    List (Qubits 9) →₀ Matrix (Qubits (regularTagWidth m)) (Qubits (regularTagWidth m)) ℂ :=
  ∑ r ∈ rows, ∑ b : Qubits B.outW.length,
    let φ := nativeMarkedSecondLinear B anchor [] b (T.state r)
    Finsupp.single (labels++[(T.record r).2.2]) (Matrix.vecMulVec φ (star φ))

end NativeSourceReservedBranches

end QSampVerif.HNTest.NativeLabel
