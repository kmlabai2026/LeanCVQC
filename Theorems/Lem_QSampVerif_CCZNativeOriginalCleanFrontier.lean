import Theorems.Lem_QSampVerif_CCZNativeOriginalOutsideBellRow
import Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierBellRow
import Theorems.Lem_QSampVerif_CCZNativeOriginalOneBadTailCell
import Theorems.Lem_QSampVerif_CCZNativeOriginalOneBadLowBudget
import Theorems.Lem_QSampVerif_CCZNativeOriginalRetiredBellMass

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8500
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
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Tail (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev BellWord (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

private noncomputable def originalKeyMean {I A : Type*} [Fintype I] (f : I → Matrix A A ℂ) : Matrix A A ℂ :=
  (Fintype.card I : ℂ)⁻¹ • ∑ i, f i

private theorem originalKeyMean_sum {I J A : Type*} [Fintype I] (s : Finset J) (f : I → J → Matrix A A ℂ) :
    originalKeyMean (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, originalKeyMean (fun i => f i j) := by
  simp only [originalKeyMean,Finset.smul_sum]
  exact Finset.sum_comm

private theorem originalKeyMean_smul {I A : Type*} [Fintype I] (f : I → Matrix A A ℂ) (a : ℂ) :
    originalKeyMean (fun i => a • f i) = a • originalKeyMean f := by
  rw [originalKeyMean,originalKeyMean,← Finset.smul_sum,smul_comm]

private theorem originalKeyMean_zero {I A : Type*} [Fintype I] :
    originalKeyMean (fun _ : I => (0 : Matrix A A ℂ)) = 0 := by
  simp [originalKeyMean]

private theorem ketDensity_smul {A : Type*} (c : ℂ) (x : A → ℂ) :
    amplitudeDensity (c • x) = (↑(‖c‖ ^ 2) : ℂ) • amplitudeDensity x := by
  ext a b
  simp only [amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,Pi.smul_apply,smul_eq_mul,star_mul,
    Matrix.smul_apply]
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← Complex.star_def]
  ring

/-- For a low one-bad original node cell, averaging the original
unopened alternates produces the exact authenticated parent on the
next physical frontier with its actual retained pad and scalar weight. -/
theorem originalNodeOneBadLowBellFrontier_mean {n : ℕ}
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (records : Use v) (tail : Tail v)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) (bad : Fin 14) (q : Mask v)
    (y : Outcomes v split tr π raw b) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (magic : CoordinateTriple v → ℂ)
    (s : SynWord v) (syn : SyndromeRegisters (Pad (Positions v))) (hs : s ∈ nativeOriginalSyndromeAccept v π)
    (d : OriginalDecoderPauliTape v) (k : RegisterKeys v 3)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr N (P.Load node member)) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw j)).take cap).length)
    (hLow : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = none)
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (column : MagicSource depth → RegisterBasis v 3 → ℂ)
    {done future : List (CCZTreeNode depth)} (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member done ρ) (hExt : P.TreeExternal member external) :
    let E := originalNodeKeyTapeEquiv node member tr
    let B := P.fullNodeBankBasis node member
    let out := P.originalArbitraryFrontierOutside member gates reports hDigits hSlots column done future node ρ external
    let η (u : OriginalNodeUnopenedKeys v) (r : P.Passive node member) :=
      P.originalNodePreparedInactiveColumn node member π (E.symm (opened,u)).1 order r * out (B.symm (0,r.2))
    let BF := originalNodeFieldSuffix F 143
    let sm := nativeOriginalSyndromeMaskEquiv v syn
    let C := P.originalNodeUseTerminalOuter node member split tr records G
    let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
    let W := P.originalDecoderFullSyndromePrepare node member
    let J := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
    let H := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
      (C*Sᴴ) (F.raw 141) sm
    let Q := originalDecoderDirectOuter cap BF π decoded d ((J*H)*Wᴴ)
    let R := originalDecoderRetainedPauli (Ref := P.Ext node member) (originalDecoderReconstructedOutsidePauli bad syn)
    let T := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
    let ξ u := P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad magic (η u))
    let D u := P.originalNodeArbitraryDecoderData node member split tr
      (fun w r => nativeUseLayerPhysicalClearRead v split tr π raw b q y (ξ u) (T.symm (w,r)))
    let φ u := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π (s+sm.1) (D u))
    let c := originalNodeOneBadBellScalar split tr π raw b bad q y magic s syn
    let pads := originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).2
    let old : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩)
    let bell (j : Fin 11) := originalDecoderClippedBell v cap (BF.raw j.val)
    let parent : RegisterBasis v 3 → ℂ := authenticatedMagicColumn π k
    (Fintype.card (Fin 11 → BellWord v) : ℂ) • originalKeyMean (fun u =>
      P.originalNodeRetiredBellCell node member π cap BF decoded d k (φ u) Q) =
    if bellPairHistoryPasses v 11 π e f then
      (↑(originalDecoderCleanWeight π old decoded bell) : ℂ) •
      (∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, ∑ x : SyndromeRetiredBank v,
        (↑(‖c (fun i j => x (i,j))‖ ^ 2) : ℂ) •
          P.originalNodeFrontierParentRow node member gates reports hDigits hSlots split tr records tail (Q*R)
              i l parent column done future ρ external)
    else 0 := by
  intro E B out η BF sm C S W J H Q R T ξ D φ c pads e f old bell parent
  let L := P.originalDecoderActiveLowerBasis node member
  let M (i : Inactive v) := originalDecoderReconstructedResidual bad syn Q i
  let K (i : Inactive v) (l : SyndromeRetiredBank v) := P.originalNodeRetiredParentOperator node member split tr records
    (discardedResourceResidual ((M i).submatrix id L.symm) l)
  have hCell (u : OriginalNodeUnopenedKeys v) :
      (Fintype.card (Fin 11 → BellWord v) : ℂ) •
        P.originalNodeRetiredBellCell node member π cap BF decoded d k (φ u) Q =
      if bellPairHistoryPasses v 11 π e f then
        (↑(originalDecoderCleanWeight π old decoded bell) : ℂ) •
          ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, ∑ x : SyndromeRetiredBank v,
            amplitudeDensity (c (fun i j => x (i,j)) • (K i l *ᵥ originalDecoderLiveMagicColumn π k (η u)))
      else 0 :=
    P.originalNodeOneBadTailCell_original node member split tr records π cap F decoded raw b bad q y aux magic
      (η u) s syn hs d k G hWidth hLow
  rw [← originalKeyMean_smul]
  by_cases hb : bellPairHistoryPasses v 11 π e f
  · simp only [hCell,if_pos hb,originalKeyMean_smul,originalKeyMean_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro x _
    simp only [ketDensity_smul,originalKeyMean_smul]
    congr 1
    have hK : K i l = P.originalNodeFrontierBellOuter node member split tr records (Q*R) i l := by
      let contract (H : Matrix (Qubits n) (RegisterBasis v 3 × P.Ext node member) ℂ) :=
        P.originalNodeRetiredParentOperator node member split tr records
          (discardedResourceResidual (H.submatrix id L.symm) l)
      exact congrArg contract (originalDecoderReconstructedResidual_enumeration
        (P.originalDecoderRetainedBasis_fintype node member) bad syn Q i)
    rw [hK]
    exact (P.originalArbitraryFrontier_unopenedParent_mean node member gates reports hDigits hSlots
      split tr (records,tail,i,l) (P.originalNodeFrontierBellOuter node member split tr records (Q*R) i l)
      π opened order column parent hOrder ρ external hρ hExt).2
  · simp only [hCell,if_neg hb,originalKeyMean_zero]

/-- The clean original Bell response on a fixed ciphertext chart
carries the exact independently padded outside state. -/
theorem originalNodeOneBadLowBellOutside_mean {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (records : Use v) (tail : Tail v)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) (bad : Fin 14) (q : Mask v)
    (y : Outcomes v split tr π raw b) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (magic : CoordinateTriple v → ℂ)
    (s : SynWord v) (syn : SyndromeRegisters (Pad (Positions v))) (hs : s ∈ nativeOriginalSyndromeAccept v π)
    (d : OriginalDecoderPauliTape v) (k : RegisterKeys v 3)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr N (P.Load node member)) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw j)).take cap).length)
    (hLow : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = none)
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (out : QState ambient) (hOut : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) out) :
    let E := originalNodeKeyTapeEquiv node member tr
    let B := P.fullNodeBankBasis node member
    let η (u : OriginalNodeUnopenedKeys v) (r : P.Passive node member) :=
      P.originalNodePreparedInactiveColumn node member π (E.symm (opened,u)).1 order r * out (B.symm (0,r.2))
    let BF := originalNodeFieldSuffix F 143
    let sm := nativeOriginalSyndromeMaskEquiv v syn
    let C := P.originalNodeUseTerminalOuter node member split tr records G
    let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
    let W := P.originalDecoderFullSyndromePrepare node member
    let J := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
    let H := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
      (C*Sᴴ) (F.raw 141) sm
    let Q := originalDecoderDirectOuter cap BF π decoded d ((J*H)*Wᴴ)
    let R := originalDecoderRetainedPauli (Ref := P.Ext node member) (originalDecoderReconstructedOutsidePauli bad syn)
    let T := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
    let ξ u := P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad magic (η u))
    let D u := P.originalNodeArbitraryDecoderData node member split tr
      (fun w r => nativeUseLayerPhysicalClearRead v split tr π raw b q y (ξ u) (T.symm (w,r)))
    let φ u := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π (s+sm.1) (D u))
    let c := originalNodeOneBadBellScalar split tr π raw b bad q y magic s syn
    let pads := originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).2
    let old : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩)
    let bell (j : Fin 11) := originalDecoderClippedBell v cap (BF.raw j.val)
    let parent : RegisterBasis v 3 → ℂ := authenticatedMagicColumn π k
    (Fintype.card (Fin 11 → BellWord v) : ℂ) • originalKeyMean (fun u =>
      P.originalNodeRetiredBellCell node member π cap BF decoded d k (φ u) Q) =
    if bellPairHistoryPasses v 11 π e f then
      (↑(originalDecoderCleanWeight π old decoded bell) : ℂ) •
      (∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, ∑ x : SyndromeRetiredBank v,
        (↑(‖c (fun i j => x (i,j))‖ ^ 2) : ℂ) •
          P.originalNodeOutsideParentRow node member split tr records tail (Q*R)
              i l parent out)
    else 0 := by
  intro E B η BF sm C S W J H Q R T ξ D φ c pads e f old bell parent
  let L := P.originalDecoderActiveLowerBasis node member
  let M (i : Inactive v) := originalDecoderReconstructedResidual bad syn Q i
  let K (i : Inactive v) (l : SyndromeRetiredBank v) := P.originalNodeRetiredParentOperator node member split tr records
    (discardedResourceResidual ((M i).submatrix id L.symm) l)
  have hCell (u : OriginalNodeUnopenedKeys v) :
      (Fintype.card (Fin 11 → BellWord v) : ℂ) •
        P.originalNodeRetiredBellCell node member π cap BF decoded d k (φ u) Q =
      if bellPairHistoryPasses v 11 π e f then
        (↑(originalDecoderCleanWeight π old decoded bell) : ℂ) •
          ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, ∑ x : SyndromeRetiredBank v,
            amplitudeDensity (c (fun i j => x (i,j)) • (K i l *ᵥ originalDecoderLiveMagicColumn π k (η u)))
      else 0 :=
    P.originalNodeOneBadTailCell_original node member split tr records π cap F decoded raw b bad q y aux magic
      (η u) s syn hs d k G hWidth hLow
  rw [← originalKeyMean_smul]
  by_cases hb : bellPairHistoryPasses v 11 π e f
  · simp only [hCell,if_pos hb,originalKeyMean_smul,originalKeyMean_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro x _
    simp only [ketDensity_smul,originalKeyMean_smul]
    congr 1
    have hK : K i l = P.originalNodeFrontierBellOuter node member split tr records (Q*R) i l := by
      let contract (H : Matrix (Qubits n) (RegisterBasis v 3 × P.Ext node member) ℂ) :=
        P.originalNodeRetiredParentOperator node member split tr records
          (discardedResourceResidual (H.submatrix id L.symm) l)
      exact congrArg contract (originalDecoderReconstructedResidual_enumeration
        (P.originalDecoderRetainedBasis_fintype node member) bad syn Q i)
    rw [hK]
    exact P.originalNodeUnopenedParent_mean node member split tr (records,tail,i,l) (P.originalNodeFrontierBellOuter node member split tr records (Q*R) i l)
      π opened order parent out hOut
  · simp only [hCell,if_neg hb,originalKeyMean_zero]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
