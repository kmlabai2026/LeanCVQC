import Theorems.Lem_QSampVerif_CCZNativeOriginalFirstHighPhysicalCell
import Theorems.Lem_QSampVerif_CCZNativeOriginalFirstHighUseZero

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev N := 14*10
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Syn (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N

private theorem runAddressedCnotCipher_zero {w n : ℕ} {R : Type*} (gs : List (Fin 2 ↪ Fin n)) :
    runAddressedCnotCipher (v := w) (Ref := R) id gs (fun _ _ => 0) = fun _ _ => 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change runAddressedCnotCipher id gs (physicalCNOTAt g (fun _ (_ : R) => 0)) = _
    exact ih

private theorem originalSyndromeArbitraryClearRow_zero (π : Equiv.Perm (Positions v)) (s : SynWord v) :
    P.originalSyndromeArbitraryClearRow node member π s (fun _ _ => 0) = fun _ _ => 0 := by
  funext a r
  have h : syndromeReadProduct (fun _ (_ : P.Ext node member) => 0) (clearSyndromeAncillas v) = fun _ _ => 0 := by
    funext w r
    simp [syndromeReadProduct]
  simp [originalSyndromeArbitraryClearRow,runSyndromeCipher_eq_word,h,runAddressedCnotCipher_zero,physicalSyndromeRead]

private theorem originalDecoderClearRows_zero :
    P.originalDecoderClearRows node member (fun _ _ => 0) = fun _ _ => 0 := by
  funext w a
  simp [originalDecoderClearRows,originalDecoderClearPacked,originalDecoderPackedInput,
    runThreeBlockCnot_eq_word,runAddressedCnotCipher_zero]

private theorem traceExtracted_zero {A R : Type*} [Fintype A] :
    traceExtracted (0 : Matrix (A × R) (A × R) ℂ) = 0 := by
  ext a b
  simp [traceExtracted]

private theorem originalNodeRetiredBellCell_zero {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (k : RegisterKeys v 3) (Q : Matrix (Qubits n) (P.Ret node member) ℂ) :
    P.originalNodeRetiredBellCell node member π cap F decoded d k (fun _ _ => 0) Q = 0 := by
  unfold originalNodeRetiredBellCell
  have hr (y : OriginalDecoderLabelOutcomes π cap F decoded) :
      originalDecoderLiteralClearRow π cap F decoded (originalDecoderAbsolutePauliTape d)
        (fun _ (_ : P.Ret node member) => 0) y = 0 := by
    funext a
    simp [originalDecoderLiteralClearRow,measureRawPairs]
  simp [hr,originalDecoderNativeActiveRow,amplitudeDensity,traceExtracted_zero]

/-- An early first-high trap hit contributes zero in the complete
original accepted tail. Both original physical retirements and the
full native ciphertext history are retained. -/
theorem originalNodeRetiredBellRefinementMass_firstHighUse_zero {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (bad : Fin 14) (q : Mask v) (syn : Syn v) (d : OriginalDecoderPauliTape v)
    (magic : CoordinateTriple v → ℂ) (η : P.Passive node member → ℂ)
    (Q : Matrix (Qubits n) (P.Ret node member) ℂ)
    (j : {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad})
    (hFirst : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = some (.inl j))
    (hTrap : ¬ (oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) syn
        (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) (.inl j)).map π.symm.toEmbedding ⊆
      (oneBadReadBasis (split := split) (bad := bad) (.inl j)).unchecked) :
    P.originalNodeRetiredBellRefinementMass node member split tr π cap F raw q syn d
      (P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad magic η)) Q = 0 := by
  unfold originalNodeRetiredBellRefinementMass
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro y _
  have hUse := originalNodeOneBadUseClearRow_firstHigh_zero split tr π raw b bad q y magic η syn
    (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) j hFirst hTrap
  change nativeUseLayerPhysicalClearRead v split tr π raw b q y
    (P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad magic η)) = 0 at hUse
  have hData : P.originalNodeArbitraryDecoderData node member split tr (fun _ _ => 0) = fun _ _ => 0 := rfl
  simp only [hUse,Pi.zero_apply,hData,
    originalSyndromeArbitraryClearRow_zero,originalDecoderClearRows_zero,originalNodeRetiredBellCell_zero,
    Matrix.trace_zero,Complex.zero_re,Finset.sum_const_zero,mul_zero]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
