import Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierBellRow
import Theorems.Lem_QSampVerif_CCZNativeOriginalArbitraryNodeDensity
import Theorems.Lem_QSampVerif_CCZNativeOriginalTailParentHistories
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeCompressedOperator

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev N := 14*10
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Lower := SyndromeRetiredBank
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

/-- A pure original Bell entry after the two clear and the two
ciphertext retirements, with the complete raw-use bank retained. -/
noncomputable def originalNodeRetiredBellDyad {n : ℕ}
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (b : Fin 14 → UseDecodedRecord) (decoded : Fin 11 → BellLabel)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr 0 (P.Load node member)) ℂ)
    (live : RegisterKeys v 3) (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (c : P.Passive node member → ℂ)
    (q : Mask v) (y : Outcomes v split tr π (nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)) b)
    (s : Syn v × Syn v) (w : Syn v) (d : OriginalDecoderPauliTape v)
    (z : OriginalDecoderLabelOutcomes π cap (originalNodeFieldSuffix F 143) decoded)
    (i j : Inactive v) (l t : Lower v) : Matrix (Qubits n) (Qubits n) ℂ :=
  let C := P.originalNodeRetiredParentChart node member split tr
  let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
  let records (a : Fin 14) := (useBankRawRecordEquiv v).symm (raw a)
  let Q := P.originalNodeCompressedCiphertextOperator node member split tr cap F q s d G
  let K := P.originalNodeFrontierBellOuter node member split tr records Q i l
  let row := P.originalNodeFrontierClearBellRow node member split tr π cap (originalNodeFieldSuffix F 143)
    raw b q y (w+s.1) decoded d z ψ c
  let φ (a : RegisterBasis v 3 × P.Passive node member) :=
    P.originalNodeDoubleRetiredClearColumn node member π decoded live row j t (C.symm (a,records))
  amplitudeDensity (K *ᵥ φ)

attribute [local irreducible] NativePacketReadPath.fixedDirectPauliOperator
  nativeUseLayerPrepareAt originalDecoderDirectOuter nativePacketResponsePauli
  originalNodeDoubleRetiredClearColumn originalNodeCompressedCiphertextOperator

/-- All clear original compatible Bell histories expand the exact
physical tail after the original use outcomes, on common ciphertext
maps with every original retired basis label explicit. -/
theorem originalNodeAfterEncoderHistories_retiredBellDyads {n : ℕ}
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (b : Fin 14 → UseDecodedRecord) (decoded : Fin 11 → BellLabel)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr 0 (P.Load node member)) ℂ)
    (live : RegisterKeys v 3) (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (c : P.Passive node member → ℂ) :
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let records (a : Fin 14) := (useBankRawRecordEquiv v).symm (raw a)
    let BF := originalNodeFieldSuffix F 143
    P.originalNodeAfterEncoderHistories node member split tr π b records cap F G
      (P.originalNodeClearWorkingInput node member (fun u r => ψ u * c r))
      (fun _ => P.originalNodeArbitraryTailRetiredDensity node member π cap F decoded live) =
    if 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length then
      ∑ q : Mask v, ∑ y : Outcomes v split tr π raw b, ∑ s : Syn v × Syn v, ∑ w ∈ nativeOriginalSyndromeAccept v π,
        ∑ d : OriginalDecoderPauliTape v, ∑ z : OriginalDecoderLabelOutcomes π cap BF decoded,
          ∑ i : Inactive v, ∑ l : Lower v, ∑ j : Inactive v, ∑ t : Lower v,
            P.originalNodeRetiredBellDyad node member split tr π cap F b decoded G live ψ c q y s w d z i j l t
    else 0 := by
  intro raw records BF
  by_cases h : 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length
  · rw [if_pos h]
    unfold originalNodeAfterEncoderHistories
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro y _
    let UF := originalNodeFieldSuffix F 1
    let O : Matrix (Qubits n) (NativeUseLayerRegister v split tr N (P.Load node member)) ℂ :=
      (nativeCCZOriginalLayerReadPath cap UF π split tr b).fixedDirectPauliOperator
        (C := fun k => NativeUseLayerRegister v split tr k (P.Load node member))
        (nativeUseLayerPrepareAt v split tr) 0 N q G
    let T := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
    let D := P.originalNodeArbitraryDecoderData node member split tr
      (fun w t => nativeUseLayerPhysicalClearRead v split tr π raw b q y
        (P.originalNodeClearWorkingInput node member (fun u r => ψ u * c r)) (T.symm (w,t)))
    change P.originalNodeArbitraryTailRetiredDensity node member π cap F decoded live D
      (P.originalNodeUseTerminalOuter node member split tr records O) = _
    have hTail := P.originalNodeArbitraryTailRetiredDensity_parentHistories node member split tr records
      O π cap F decoded live D
    dsimp only at hTail
    rw [if_pos h] at hTail
    refine hTail.trans ?_
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro d _
    have hQ := P.originalNodeCompressedCiphertextOperator_of_guards node member split tr π b decoded cap F q s d G
    dsimp only at hQ
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro t _
    let A := P.originalNodeRetiredParentChart node member split tr
    let row := P.originalNodeFrontierClearBellRow node member split tr π cap BF raw b q y (w+s.1) decoded d z ψ c
    let φ (a : RegisterBasis v 3 × P.Passive node member) :=
      P.originalNodeDoubleRetiredClearColumn node member π decoded live row j t (A.symm (a,records))
    let term (Q : Matrix (Qubits n) (P.OriginalDecoderRetainedBasis node member) ℂ) :=
      amplitudeDensity (P.originalNodeFrontierBellOuter node member split tr records Q i l *ᵥ φ)
    exact congrArg term hQ
  · rw [if_neg h]
    unfold originalNodeAfterEncoderHistories
    simp only [originalNodeArbitraryTailRetiredDensity,if_neg h,Finset.sum_const_zero]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
