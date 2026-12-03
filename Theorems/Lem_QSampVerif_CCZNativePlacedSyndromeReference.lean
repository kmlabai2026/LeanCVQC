import Theorems.Lem_QSampVerif_CCZNativePlacedSyndromeLoad

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

theorem syndromeInputFiberBase_decoderFuture (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    (x : Qubits ambient) :
    P.decoderFutureAmplitude node π keys 0 (P.syndromeInputFiberBase node member x) =
      P.decoderFutureAmplitude node π keys 0 x :=
  P.decoderFutureAmplitude_syndromeFiber node member π keys x

private theorem complex_four_swap {a b c d e f : ℂ} (h₁ : c = e) (h₂ : d = f) :
    a * (b * (c * d)) = a * (b * f * e) := by
  rw [h₁,h₂]
  ac_rfl

/-- A preserved syndrome reference carries the exact initially loaded
decoder resources and untouched earlier records through the next stage. -/
theorem honestSyndromeDecoderInput_loadedProduct {R : Type*} (memory : Qubits ambient → R)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78) (decoderKeys : DecoderPairKeys v) (η : R → ℂ)
    (x : Qubits ambient) (hMemory : memory (P.syndromeInputFiberBase node member x) = memory x) :
    P.honestSyndromeDecoderInput node member memory π keys decoderKeys η x =
      phasedOuterCipher π (syndromeDataKeys keys) (P.decoderWorkingReport node member 0 x) *
        (P.placedSyndromeFreshColumn node member π keys x * P.decoderFutureAmplitude node π decoderKeys 0 x * η (memory x)) :=
  (P.honestSyndromeDecoderInput_placedData node member memory π keys decoderKeys η x).trans
    (complex_four_swap (congrArg η hMemory) (P.syndromeInputFiberBase_decoderFuture node member π decoderKeys x))

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
