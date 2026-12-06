import Theorems.Lem_QSampVerif_CCZNativeOriginalRetiredBellMass
import Theorems.Lem_QSampVerif_CCZNativeOriginalFirstHighReference

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev N := 14*10
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Syn (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

private theorem commuteLabelAverage {B L O : Type*} [Fintype B] [Fintype L] [Fintype O]
    (a c : ℝ) (f : B → L → O → ℝ) :
    (∑ b, a * ∑ l, c * ∑ o, f b l o) = a * ∑ l, c * ∑ o, ∑ b, f b l o := by
  rw [← Finset.mul_sum,Finset.sum_comm]
  apply congrArg (a * ·)
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.mul_sum,Finset.sum_comm]

/-- Original physical cell for a fixed complete Fourier history, with
both retired banks on their actual physical packet charts and the
original retained parent key averaged independently. -/
noncomputable def originalNodeRetiredBellRefinementMass {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (q : Mask v) (syn : Syn v) (d : OriginalDecoderPauliTape v)
    (ξ : NativeUseLayerBareRegister v 0 (P.Passive node member) → ℂ)
    (G : Matrix (Qubits n) (OriginalDecoderPadReference v (P.Ext node member)) ℂ) : ℝ :=
    let T := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
    let D (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b) :=
      P.originalNodeArbitraryDecoderData node member split tr
        (fun w r => nativeUseLayerPhysicalClearRead v split tr π raw b q y ξ (T.symm (w,r)))
    let φ (s : SynWord v) (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b) :=
      P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π
        (s+(nativeOriginalSyndromeMaskEquiv v syn).1) (D b y))
    ∑ s ∈ nativeOriginalSyndromeAccept v π, ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b,
      ∑ decoded : Fin 11 → BellLabel,
        (Fintype.card (RegisterKeys v 3) : ℝ)⁻¹ * ∑ k : RegisterKeys v 3,
          (P.originalNodeRetiredBellCell node member π cap F decoded d k (φ s b y) G).trace.re

/-- The original physical cell for the one-bad family agrees exactly
with its complete reconstructed Bell refinement mass. -/
theorem originalNodeRetiredBellRefinementMass_oneBad {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (bad : Fin 14) (q : Mask v) (syn : Syn v) (d : OriginalDecoderPauliTape v)
    (magic : CoordinateTriple v → ℂ) (η : P.Passive node member → ℂ)
    (G : Matrix (Qubits n) (OriginalDecoderPadReference v (P.Ext node member)) ℂ) :
    P.originalNodeRetiredBellRefinementMass node member split tr π cap F raw q syn d
      (P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad magic η)) G =
      P.originalNodeOneBadDecoderMass node member split tr π cap F raw bad q syn d magic η G := by
  unfold originalNodeRetiredBellRefinementMass originalNodeOneBadDecoderMass
  dsimp only
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro y _
  simp only [P.originalNodeRetiredBellCell_averageActive_trace]
  exact commuteLabelAverage _ _ _

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
