import Theorems.Lem_QSampVerif_NativeSourceOriginalWindows

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2200000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical BigOperators Matrix

attribute [local irreducible] nativeMarkedSecondLinear nativeRetainedSecondTransform

/-- The measured reserved reply acts on each pure chart branch by the
original response and appends its complete raw word to the record. -/
theorem nativeRetainedSecondTransform_dyad {n : ℕ} (k : ℕ) (next : RoundStep (nativeSourceWidth n k))
    (anchor : Fin 9) (history : List NativeSourcePublicRecord) (packet : NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth n (k+1))) :
    nativeRetainedSecondTransform k next anchor (Finsupp.single (history ++ [packet]) (Matrix.vecMulVec ψ (star ψ))) =
      ∑ raw : Qubits next.outW.length,
        let x := (nativeMarkedSecondLinear next anchor [] raw).toMatrix' *ᵥ ψ
        Finsupp.single (history ++ [(packet.1,tup [packet.2.1,List.ofFn raw],packet.2.2)]) (Matrix.vecMulVec x (star x)) := by
  rw [nativeRetainedSecondTransform_single]
  simp only [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

end QSampVerif.HNTest.NativeLabel
