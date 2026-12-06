import Theorems.Lem_QSampVerif_CCZNativeOriginalArbitraryNodeTailDensity
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderArbitraryRetire

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev InactiveKeys (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev InactiveReports (v : ℕ) := OriginalDecoderInactiveSlot → Report v

private theorem decoderClearDensity_conjInstances {v n : ℕ} {R O : Type*}
    (i j : Fintype (OriginalDecoderPadReference v R))
    (d e : DecidableEq (OriginalDecoderPadReference v R))
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (decoded : Fin 11 → BellLabel) (q : ℕ → NativeMeasuredWord (BellWidth v) × NativeMeasuredWord (BellWidth v))
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ)
    (G : Matrix O (OriginalDecoderPadReference v R) ℂ)
    (U : Matrix (OriginalDecoderPadReference v R) (OriginalDecoderPadReference v R) ℂ) :
    (letI := i; letI := d; originalDecoderLiteralClearDensity π cap F decoded q φ (G * U)) =
      (letI := j; letI := e; originalDecoderLiteralClearDensity π cap F decoded q φ (G * U)) := by
  cases Subsingleton.elim i j
  cases Subsingleton.elim d e
  rfl

private theorem decoderActiveDensity_conjInstances {v : ℕ} {R O : Type*}
    [Fintype R]
    (f g : Fintype (OriginalDecoderPadReference v R))
    (d e : DecidableEq (RegisterBasis v 3 × R))
    (T : Matrix (OriginalDecoderPadReference v R) (OriginalDecoderPadReference v R) ℂ)
    (a : OriginalDecoderPadReference v R → ℂ)
    (E : OriginalDecoderPadReference v R ≃ (OriginalDecoderInactiveSlot → Report v) × RegisterBasis v 3 × R)
    (live : Matrix (RegisterBasis v 3 × R) (RegisterBasis v 3 × R) ℂ)
    (G : Matrix O ((OriginalDecoderInactiveSlot → Report v) × RegisterBasis v 3 × R) ℂ)
    (r : OriginalDecoderInactiveSlot → Report v) :
    (letI := f; letI := d
     let H := discardedResourceResidual G r
     let σ := live * traceExtracted ((amplitudeDensity (T *ᵥ a)).submatrix E.symm E.symm) * liveᴴ
     H * σ * Hᴴ) =
    (letI := g; letI := e
     let H := discardedResourceResidual G r
     let σ := live * traceExtracted ((amplitudeDensity (T *ᵥ a)).submatrix E.symm E.symm) * liveᴴ
     H * σ * Hᴴ) := by
  cases Subsingleton.elim f g
  cases Subsingleton.elim d e
  rfl

/-- The original decoder's clear row, with the active original pad
and the inactive decoder coordinates traced out. -/
noncomputable def originalDecoderNativeActiveRow
    (π : Equiv.Perm (Positions v)) (decoded : Fin 11 → BellLabel) (k : RegisterKeys v 3)
    (a : P.OriginalDecoderRetainedBasis node member → ℂ) :
    Matrix (RegisterBasis v 3 × P.OriginalDecoderExternalReference node member) (RegisterBasis v 3 × P.OriginalDecoderExternalReference node member) ℂ :=
  let E := originalDecoderActiveBasis v (P.OriginalDecoderExternalReference node member)
  let D := originalDecoderReceiverFrame (R := P.OriginalDecoderExternalReference node member) (v := v) decoded
  let live := packetBankPadMatrix π k ⊗ₖ (1 : Matrix (P.OriginalDecoderExternalReference node member) (P.OriginalDecoderExternalReference node member) ℂ)
  live * traceExtracted ((amplitudeDensity (Dᴴ *ᵥ a)).submatrix E.symm E.symm) * liveᴴ

/-- The active arbitrary output of the original syndrome and decoder,
with the discarded ciphertext word and the original native live pad. -/
noncomputable def originalNodeArbitraryTailActiveDensity {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (k : RegisterKeys v 3)
    (D : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ)
    (K : Word v × Word v → Matrix (Qubits n) (RegisterBasis v 42 × P.Ref node member) ℂ) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  let W := P.originalDecoderFullSyndromePrepare node member
  let J := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
  let BF := originalNodeFieldSuffix F 143
  let m : ℕ → ℕ := fun _ => BellWidth v
  let path := originalDecoderLiteralReadPath cap BF π decoded
  let w i := path.select i (path.raw i)
  let test (i : ℕ) (_ : NativeMeasuredWord (BellWidth v)) := path.accept i
  let Y := FutureUseOutcomes m w test 0 11
  let E := originalDecoderActiveBasis v (P.OriginalDecoderExternalReference node member)
  if 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length then
    ∑ s : Word v × Word v, ∑ z ∈ nativeOriginalSyndromeAccept v π,
      let φ := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π (z+s.1) D)
      let B := J * K s * Wᴴ
      ∑ d : OriginalDecoderPauliTape v,
        let G := originalDecoderDirectOuter cap BF π decoded d B
        let H (i : InactiveReports v) := discardedResourceResidual (G.submatrix id E.symm) i
        ∑ y : Y,
          let a := originalDecoderLiteralClearRow π cap BF decoded (originalDecoderAbsolutePauliTape d) φ y
          let σ := P.originalDecoderNativeActiveRow node member π decoded k a
          ∑ i : InactiveReports v, H i * σ * (H i)ᴴ
  else 0

/-- Retiring the original inactive decoder keys in the actual node
clear expansion leaves the arbitrary coherent parent on its original
three-packet chart. The outer operator depends on the retired native
ciphertext word and every complete original response. -/
theorem originalNodeArbitraryTailClearDensity_active {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (k : RegisterKeys v 3)
    (D : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ)
    (K : Word v × Word v → Matrix (Qubits n) (RegisterBasis v 42 × P.Ref node member) ℂ) :
    let old (i : InactiveKeys v) := (originalDecoderFinalActivePadTape π decoded).symm (i,k)
    (Fintype.card (InactiveKeys v) : ℂ)⁻¹ • ∑ i : InactiveKeys v,
      P.originalNodeArbitraryTailClearDensity node member π cap F decoded (old i) D K =
    P.originalNodeArbitraryTailActiveDensity node member π cap F decoded k D K := by
  intro old
  unfold originalNodeArbitraryTailActiveDensity
  let W := P.originalDecoderFullSyndromePrepare node member
  let J := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
  let BF := originalNodeFieldSuffix F 143
  by_cases hw : 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length
  · simp only [originalNodeArbitraryTailClearDensity,hw,if_true]
    rw [Finset.sum_comm,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_comm,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro d _
    let φ := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π (z+s.1) D)
    let G := originalDecoderDirectOuter cap BF π decoded d (J * K s * Wᴴ)
    have H := originalDecoderLiteralClearDensity_inactiveAverage π cap BF decoded (originalDecoderAbsolutePauliTape d) k φ G
    dsimp only [φ,G,BF,J,W,old] at H ⊢
    refine Eq.trans ?_ (Eq.trans H ?_)
    · let mult := (Fintype.card (InactiveKeys v) : ℂ)⁻¹
      change mult • _ = mult • _
      apply congrArg (fun M : Matrix (Qubits n) (Qubits n) ℂ => mult • M)
      apply Finset.sum_congr rfl
      intro i _
      apply decoderClearDensity_conjInstances
    · apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro r _
      unfold originalDecoderNativeActiveRow
      apply decoderActiveDensity_conjInstances
  · simp only [originalNodeArbitraryTailClearDensity,hw,if_false,Finset.sum_const_zero,smul_zero]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
