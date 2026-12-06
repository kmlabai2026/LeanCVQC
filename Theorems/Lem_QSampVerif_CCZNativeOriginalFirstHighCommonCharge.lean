import Theorems.Lem_QSampVerif_CCZNativeOriginalPhysicalFrontierCharge
import Theorems.Lem_QSampVerif_CCZNativeOriginalFirstHighParentReference
import Theorems.Lem_QSampVerif_CCZNativeOriginalFirstHighUseTail

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker MatrixOrder ComplexOrder

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev N := 14*10
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Rest := P.OriginalDecoderNoLowerReference node member
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Old (v : ℕ) := OriginalDecoderOutsideData → Report v
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev Read (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :=
  {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad} ⊕ (Fin 11 × Fin 2)

attribute [local irreducible] originalNodeRetiredBellRefinementMass originalNodeOneBadDecoderMass
  originalDecoderDirectOuter nativePacketResponsePauli
  originalNodeFrontierBellOuter originalNodeClearWorkingInput

private theorem decoderCharge_nonneg {w : ℕ} {R B : Type*} [Fintype R] [Fintype B]
    (Ω : Matrix (OriginalDecoderPadReference w R) (OriginalDecoderPadReference w R) ℂ)
    (Q : Matrix B (OriginalDecoderPadReference w R) ℂ) (hΩ : Ω.PosSemidef) :
    0 ≤ originalDecoderReferenceMass Ω Q :=
  (Complex.nonneg_iff.mp (hΩ.mul_mul_conjTranspose_same Q).trace_nonneg).1

/-- Both types of first-high read use the same actual complete original
node reference. The fixed-history estimate holds for every coherent
outside input, including one chosen using the other physical coin data. -/
theorem originalNodeRetiredFirstHigh_commonCharge {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (bad : Fin 14) (q : Mask v) (s : SynWord v × SynWord v) (d : OriginalDecoderPauliTape v)
    (aux : UseAuxiliaryPads (Pad (Positions v))) (magic : CoordinateTriple v → ℂ) (η : P.Passive node member → ℂ)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr N (P.Load node member)) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw j)).take cap).length)
    (hMagic : nativePlainMass magic ≤ 1)
    (j : Read split bad)
    (hFirst : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = some j)
    (raw : Fin 14 → UseRawRecord v := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)) :
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let BF := originalNodeFieldSuffix F 143
    let syn := (nativeOriginalSyndromeMaskEquiv v).symm s
    let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
    let G' := P.originalNodeUseTerminalOuter node member split tr records G
    let W := P.originalDecoderFullSyndromePrepare node member
    let B := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
    let K := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
      (G'*Sᴴ) (F.raw 141) s
    let Q := originalDecoderDirectOuter cap BF (Equiv.refl _) (fun _ => (false,false)) d ((B*K)*Wᴴ)
    let L := P.originalDecoderLowerBasis node member
    let D := P.originalNodeParentReferenceEquiv node member split tr
    let ξ : P.Rest node member → ℂ := fun a => η (D a).2
    let Ω := (liveReference (SyndromeRetiredBank v) (amplitudeDensity ξ)).submatrix L L
    let μ := originalDecoderReferenceMass (liveReference (Old v) (liveReference (RegisterBasis v 11) Ω)) Q
    let t := oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) syn
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) j
    P.originalNodeRetiredBellRefinementMass node member split tr π cap BF raw q syn d
        (P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad magic η)) Q ≤
      if t.map π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) j).unchecked then μ else 0 := by
  intro records BF syn S G' W B K Q L D ξ Ω μ t
  cases j with
  | inr j =>
    have h := P.originalNodeOneBadDecoderFirstHigh_fixedTape node member split tr π cap BF raw bad q syn d j
      aux magic η Q hWidth hMagic hFirst
    dsimp only at h
    rw [P.originalNodeRetiredBellRefinementMass_oneBad]
    exact h
  | inl j =>
    by_cases hTrap : t.map π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) (.inl j)).unchecked
    · rw [if_pos hTrap]
      let ψ u := originalNodeOneBadChildColumn v bad magic (fun _ : Unit => 1) u ()
      have hψ : (fun u r => ψ u * η r) = originalNodeOneBadChildColumn v bad magic η := by
        funext u r
        simp only [ψ,originalNodeOneBadChildColumn,mul_one]
      have hWeight : nativePlainMass ψ ≤ 1 := (originalNodeOneBadChildColumn_weight bad magic).trans_le hMagic
      have hQ := P.originalNodeCiphertextTail_fixedUseRecord node member split tr records G
        (Equiv.refl _) cap F (fun _ => (false,false)) s d
      dsimp only at hQ
      have hBudget := P.originalNodeRetiredBellRefinementMass_arbitrary_le node member
        split tr π cap BF raw q syn d records Q hQ ψ η
      dsimp only at hBudget
      have hRef := P.originalNodeFirstHighBell_parentReference node member split tr records G
        (Equiv.refl _) cap F (fun _ => (false,false)) s d η
      dsimp only at hRef
      rw [hψ] at hBudget
      have hΩ : Ω.PosSemidef := (liveReference_pos _ (Matrix.posSemidef_vecMulVec_self_star ξ)).submatrix L
      have hρ := liveReference_pos (L := Old v) _ (liveReference_pos (L := RegisterBasis v 11) _ hΩ)
      have hμ : 0 ≤ μ := decoderCharge_nonneg _ Q hρ
      refine hBudget.trans ?_
      rw [← hRef]
      exact (mul_le_mul_of_nonneg_right hWeight hμ).trans_eq (one_mul μ)
    · rw [if_neg hTrap]
      exact (P.originalNodeRetiredBellRefinementMass_firstHighUse_zero node member split tr π cap BF raw bad q syn d
        magic η Q j hFirst hTrap).le

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
