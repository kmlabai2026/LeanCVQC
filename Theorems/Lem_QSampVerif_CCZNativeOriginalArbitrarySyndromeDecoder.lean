import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderArbitraryDensity
import Theorems.Lem_QSampVerif_CCZNativeOriginalArbitrarySyndrome
import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeDecoderDensity

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

/-- The original syndrome-to-decoder handoff for an arbitrary live
data and reference amplitude, summing exactly the consumed decoder
keys while holding every original complete response fixed. -/
theorem originalNodeArbitrarySyndromeDecoder_conditioned {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (o : OriginalDecoderOutsidePads v) (ψ : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ)
    (step : RoundStep n) (msg : Str) (raw : Qubits step.outW.length)
    (K : Word v × Word v → Matrix (Qubits n) (RegisterBasis v 42 × P.Ref node member) ℂ)
    (y : Word v) (q : Word v × Word v) :
    let m : ℕ → ℕ := fun _ => 1*(3*7^v+3*7^v)
    let path := originalDecoderLiteralReadPath cap F π decoded
    let key (p : OriginalDecoderPauliTape v) :=
      (originalDecoderSplitInputPads v).symm ((originalDecoderPadTape v).symm p,o)
    let ξ (p : OriginalDecoderPauliTape v) :=
      let x (r : P.Ref node member) := P.originalDecoderFullInputBasis node member (0,r)
      let D (a : RegisterBasis v 42) (r : P.Ref node member) := ψ a (x r).2.2.2 *
        ∏ j : Fin 11, encryptedHadamardResource v π ((key p).2 j).1 ((key p).2 j).2
          ((x r).1 ⟨j,Nat.zero_le _⟩).2 ((x r).2.2.1 j)
      nativeOriginalSyndromeRetainedInput (P.syndromePlace node member) π (key p).1
        (syndromeReadProduct D (clearSyndromeAncillas v))
    let I := answerOperator step msg raw
    let W := P.originalDecoderFullSyndromePrepare node member
    let G := I * K q * Wᴴ
    let T := originalDecoderRetainedPad π o (1 : Matrix (P.OriginalDecoderExternalReference node member) (P.OriginalDecoderExternalReference node member) ℂ)
    let row := P.originalSyndromeArbitraryClearRow node member π (y+q.1) ψ
    let φ := P.originalDecoderClearRows node member row
    (Fintype.card (OriginalDecoderPauliTape v) : ℂ)⁻¹ • (∑ p : OriginalDecoderPauliTape v,
      nativePacketPhysicalSuffix m path.step path.msg path.raw path.select path.accept 0 11 p
        (amplitudeDensity (I *ᵥ (retainedDecodedPauliBranch K y q *ᵥ ξ p)))) =
      ∑ p : OriginalDecoderPauliTape v,
        originalDecoderLiteralClearDensity π cap F decoded (originalDecoderAbsolutePauliTape p) φ
          (originalDecoderDirectOuter cap F π decoded p G * T) := by
  intro m path key ξ I W G T row φ
  let U (p : OriginalDecoderPauliTape v) := P.originalDecoderArbitrarySyndromeInput node member π (key p).1 (key p).2 row
  have hRow (p : OriginalDecoderPauliTape v) :
      amplitudeDensity (I *ᵥ (retainedDecodedPauliBranch K y q *ᵥ ξ p)) = amplitudeDensity (I *ᵥ (K q *ᵥ U p)) := by
    rw [syndromeDecoderDensity_mulVec I,syndromeDecoderDensity_mulVec I]
    exact congrArg (fun ρ => I*ρ*Iᴴ)
      (P.originalNodeArbitrarySyndrome_retainedDensity node member π (key p).1 (key p).2 K y q ψ)
  simp only [hRow]
  exact P.originalDecoderFullSyndromeArbitraryDensity node member π cap F decoded o row step msg raw (K q)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
