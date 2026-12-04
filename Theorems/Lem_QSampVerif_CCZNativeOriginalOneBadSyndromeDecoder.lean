import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderActualOneBad
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderSyndromeCoefficient
import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeDecoderDensity

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection NativeFixedTranscript Distillation
open scoped Classical Matrix

attribute [local irreducible] originalDecoderSplitInputPads originalDecoderPadTape originalDecoderLiteralReadPath
  nativeOriginalSyndromeRetainedInput originalDecoderFullSyndromePrepare

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev SynKeys (v : ℕ) := SyndromeRegisters (Pad (Positions v))

/-- Fix the actual syndrome Pauli row for one bad original child. Its
coherent coefficient remains on the original external coordinates,
and the subsequent physical reply average yields the same literal
inverse-CNOT and Bell ciphertext operator for every clear refinement. -/
theorem originalNodeOneBadSyndromeDecoder_conditioned {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (bad : Fin 14) (M : P.Ext node member → Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (o : OriginalDecoderOutsidePads v) (η : P.Ext node member → ℂ)
    (step : RoundStep n) (msg : Str) (raw : Qubits step.outW.length)
    (K : Word v × Word v → Matrix (Qubits n) (RegisterBasis v 42 × P.Ref node member) ℂ)
    (y : Word v) (q : SynKeys v) (hy : y ∈ nativeOriginalSyndromeAccept v π) :
    let m : ℕ → ℕ := fun _ => 1*(3*7^v+3*7^v)
    let path := originalDecoderLiteralReadPath cap F π decoded
    let key (p : OriginalDecoderPauliTape v) :=
      (originalDecoderSplitInputPads v).symm ((originalDecoderPadTape v).symm p,o)
    let U (p : OriginalDecoderPauliTape v) := P.originalDecoderSyndromeFreshInput node member π (key p).2 η
    let ext (r : P.Ref node member) := (P.originalDecoderFullInputBasis node member (0,r)).2.2.2
    let D (p : OriginalDecoderPauliTape v) := sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase (U p))
    let ξ (p : OriginalDecoderPauliTape v) := nativeOriginalSyndromeRetainedInput (P.syndromePlace node member) π (key p).1
      (syndromeReadProduct (fun a r => syndromeLiveOperator bad (M (ext r)) (D p) a r) (clearSyndromeAncillas v))
    let s := nativeOriginalSyndromeMaskEquiv v q
    let I := answerOperator step msg raw
    let W := P.originalDecoderFullSyndromePrepare node member
    let G := I * K s * Wᴴ
    let T := originalDecoderRetainedPad π o (1 : Matrix (P.Ext node member) (P.Ext node member) ℂ)
    let η' (t : P.Ext node member) := oneBadCoefficient v bad (M t) (unpermuteSyndromeFlips π q) * η t
    let ψ := originalDecoderReconstructedRows π bad q η'
    let c := originalSyndromeReferenceScalar π y q
    (Fintype.card (OriginalDecoderPauliTape v) : ℂ)⁻¹ • (∑ p : OriginalDecoderPauliTape v,
      nativePacketPhysicalSuffix m path.step path.msg path.raw path.select path.accept 0 11 p
        (amplitudeDensity (I *ᵥ (retainedDecodedPauliBranch K y s *ᵥ ξ p)))) =
      (c * star c) • ∑ p : OriginalDecoderPauliTape v,
        originalDecoderLiteralClearDensity π cap F decoded (originalDecoderAbsolutePauliTape p) ψ
          (originalDecoderDirectOuter cap F π decoded p G * T) := by
  intro m path key U ext D ξ s I W G T η' ψ c
  let coeff (t : P.Ext node member) := oneBadCoefficient v bad (M t) (unpermuteSyndromeFlips π q)
  let R := reconstructedTriple bad (unpermuteSyndromeFlips π q)
  let d (p : OriginalDecoderPauliTape v) (a : RegisterBasis v 42 × P.Ref node member) :=
    let J := P.originalDecoderSyndromeFreshInput node member π (key p).2 η'
    let H := sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase J)
    applyRegisterPads π (key p).1 (syndromeLivePauli bad R H) a.1 a.2
  let L (p : OriginalDecoderPauliTape v) :=
    nativePacketPhysicalSuffix m path.step path.msg path.raw path.select path.accept 0 11 p
  have hRows (p : OriginalDecoderPauliTape v) :
      amplitudeDensity (retainedDecodedPauliBranch K y s *ᵥ ξ p) =
        (c * star c) • amplitudeDensity (K s *ᵥ d p) := by
    let d' (a : RegisterBasis v 42 × P.Ref node member) :=
      coeff (ext a.2) * applyRegisterPads π (key p).1 (syndromeLivePauli bad R (D p)) a.1 a.2
    have h₀ : amplitudeDensity (retainedDecodedPauliBranch K y s *ᵥ ξ p) =
        (c * star c) • amplitudeDensity (K s *ᵥ d') :=
      nativeOriginalSyndromeOneBad_retainedDensity (P.syndromePlace node member) π (key p).1 bad (M ∘ ext)
        (originalDecoderSyndromeLogicalPhase (U p)) K y q hy
    have h₁ : d' = d p := funext fun a =>
      P.originalDecoderSyndromeFreshInput_coefficient node member π (key p).1 (key p).2 bad R η coeff a.1 a.2
    exact h₀.trans (congrArg (fun u => (c * star c) • amplitudeDensity (K s *ᵥ u)) h₁)
  change (Fintype.card (OriginalDecoderPauliTape v) : ℂ)⁻¹ • (∑ p, L p _) = _
  simp only [syndromeDecoderDensity_mulVec I,hRows,Matrix.mul_smul,Matrix.smul_mul,map_smul,← Finset.smul_sum]
  rw [smul_comm (Fintype.card (OriginalDecoderPauliTape v) : ℂ)⁻¹ (c * star c)]
  apply congrArg ((c * star c) • ·)
  simp only [← syndromeDecoderDensity_mulVec I]
  exact P.originalDecoderFullSyndromeOneBadDensity node member π cap F decoded bad q o η' step msg raw (K s)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
