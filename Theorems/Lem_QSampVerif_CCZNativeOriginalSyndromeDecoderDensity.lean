import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeRetainedDensity
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderActualDensity

set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 9800
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] originalDecoderSplitInputPads originalDecoderPadTape originalDecoderLiteralReadPath
  nativeOriginalSyndromeRetainedInput CCZGlobalPreparationLayout.originalDecoderFullSyndromePrepare

/-- An arbitrary original reply applies its rectangular operator on
both sides of the carried amplitude density. -/
theorem syndromeDecoderDensity_mulVec {A B : Type*} [Fintype A] (G : Matrix B A ℂ) (ψ : A → ℂ) :
    amplitudeDensity (G *ᵥ ψ) = G * amplitudeDensity ψ * Gᴴ := by
  rw [amplitudeDensity,amplitudeDensity,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev SynKeys (v : ℕ) := SyndromeRegisters (Pad (Positions v))

/-- Fix an actual syndrome Pauli row and sum the original decoder
consumed-pad fiber. The same clean syndrome coefficient factors out,
while the inverse CNOT answer, eleven complete Bell replies and
arbitrary outer ciphertext operator stay on their original charts. -/
theorem originalNodeCleanSyndromeDecoder_conditioned {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (o : OriginalDecoderOutsidePads v) (η : P.Ext node member → ℂ)
    (step : RoundStep n) (msg : Str) (raw : Qubits step.outW.length)
    (K : Word v × Word v → Matrix (Qubits n) (RegisterBasis v 42 × P.Ref node member) ℂ)
    (y : Word v) (q : SynKeys v) (hy : y ∈ nativeOriginalSyndromeAccept v π) :
    let m : ℕ → ℕ := fun _ => 1*(3*7^v+3*7^v)
    let path := originalDecoderLiteralReadPath cap F π decoded
    let key (p : OriginalDecoderPauliTape v) :=
      (originalDecoderSplitInputPads v).symm ((originalDecoderPadTape v).symm p,o)
    let U (p : OriginalDecoderPauliTape v) :=
      P.originalDecoderSyndromeFreshInput node member π (key p).2 η
    let φ (p : OriginalDecoderPauliTape v) :=
      syndromeReadProduct (sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase (U p)))
        (clearSyndromeAncillas v)
    let ξ (p : OriginalDecoderPauliTape v) :=
      nativeOriginalSyndromeRetainedInput (P.syndromePlace node member) π (key p).1 (φ p)
    let s := nativeOriginalSyndromeMaskEquiv v q
    let I := answerOperator step msg raw
    let W := P.originalDecoderFullSyndromePrepare node member
    let G := I * K s * Wᴴ
    let T := originalDecoderRetainedPad π o (1 : Matrix (P.Ext node member) (P.Ext node member) ℂ)
    let ψ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (originalDecoderEncodedLogicalInput (v := v) (decodedPhaseInput η))
    let c := originalSyndromeReferenceScalar π y q
    (Fintype.card (OriginalDecoderPauliTape v) : ℂ)⁻¹ • (∑ p : OriginalDecoderPauliTape v,
      nativePacketPhysicalSuffix m path.step path.msg path.raw path.select path.accept 0 11 p
        (amplitudeDensity (I *ᵥ (retainedDecodedPauliBranch K y s *ᵥ ξ p)))) =
      if compatibleSyndromes 0 ((0,0) : CoordinateFrame v) (unpermuteSyndromeFlips π q) then
        (c * star c) • ∑ p : OriginalDecoderPauliTape v,
          originalDecoderLiteralClearDensity π cap F decoded (originalDecoderAbsolutePauliTape p) ψ
            (originalDecoderDirectOuter cap F π decoded p G * T)
      else 0 := by
  intro m path key U φ ξ s I W G T ψ c
  let d (p : OriginalDecoderPauliTape v) (a : RegisterBasis v 42 × P.Ref node member) :=
    applyRegisterPads π (key p).1 (sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase (U p))) a.1 a.2
  let L (p : OriginalDecoderPauliTape v) :=
    nativePacketPhysicalSuffix m path.step path.msg path.raw path.select path.accept 0 11 p
  have hRows (p : OriginalDecoderPauliTape v) :
      amplitudeDensity (retainedDecodedPauliBranch K y s *ᵥ ξ p) =
        if compatibleSyndromes 0 ((0,0) : CoordinateFrame v) (unpermuteSyndromeFlips π q)
        then (c * star c) • amplitudeDensity (K s *ᵥ d p) else 0 :=
    nativeOriginalSyndromeClean_retainedDensity (P.syndromePlace node member) π (key p).1
      (originalDecoderSyndromeLogicalPhase (U p)) K y q hy
  change (Fintype.card (OriginalDecoderPauliTape v) : ℂ)⁻¹ • (∑ p, L p _) = _
  simp only [syndromeDecoderDensity_mulVec I,hRows]
  by_cases h : compatibleSyndromes 0 ((0,0) : CoordinateFrame v) (unpermuteSyndromeFlips π q)
  · rw [if_pos h]
    simp only [if_pos h,Matrix.mul_smul,Matrix.smul_mul,map_smul,← Finset.smul_sum]
    rw [smul_comm (Fintype.card (OriginalDecoderPauliTape v) : ℂ)⁻¹ (c * star c)]
    apply congrArg ((c * star c) • ·)
    simp only [← syndromeDecoderDensity_mulVec I]
    have hDecoder := P.originalDecoderFullSyndromeCleanDensity node member π cap F decoded o η step msg raw (K s)
    dsimp only at hDecoder
    exact hDecoder
  · simp only [if_neg h,Matrix.mul_zero,Matrix.zero_mul,map_zero,Finset.sum_const_zero,smul_zero]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
