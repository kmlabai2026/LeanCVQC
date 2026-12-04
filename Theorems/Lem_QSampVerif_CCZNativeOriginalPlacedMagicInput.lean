import Theorems.Lem_QSampVerif_CCZNativeOriginalInitialMagicColumns
import Theorems.Lem_QSampVerif_CCZNativePlacedUseEncodedInput

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Load := P.OriginalNodeLoadedReference node member

theorem originalNodeLoadedWorkingPads_child
    (tr : Fin 4 ≃ Bool × Fin 2) (K : CCZNodeAuxPacket → Pad (Positions v))
    (child : Fin 14 → RegisterKeys v 3) (i : Fin 14) (j : Fin 3) :
    nativeUseOriginalWorkingPads (originalNodeUsePads node member tr K child i) (j.castAdd 3) = child i j := by
  rw [originalNodeLoadedWorkingPads]
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  unfold originalNodeUseInput
  change (match e.symm (e (.inl j)) with
    | .inl r => child i r
    | .inr r => runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys K) (transversalAddress i r)) = _
  rw [Equiv.symm_apply_apply]

theorem originalNodeLoadedWorkingPads_encoder
    (tr : Fin 4 ≃ Bool × Fin 2) (K : CCZNodeAuxPacket → Pad (Positions v))
    (child : Fin 14 → RegisterKeys v 3) (i : Fin 14) (j : Fin 3) :
    nativeUseOriginalWorkingPads (originalNodeUsePads node member tr K child i) (j.natAdd 3) =
      runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys K) (transversalAddress i j) := by
  rw [originalNodeLoadedWorkingPads]
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  unfold originalNodeUseInput
  change (match e.symm (e (.inr j)) with
    | .inl r => child i r
    | .inr r => runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys K) (transversalAddress i r)) = _
  rw [Equiv.symm_apply_apply]

/-- The actual original post-encoder input amplitude, under the original
child ledger keys and completed outer-code pad keys. All unopened native
resource products occupy their original loaded coordinates. -/
theorem originalNodeLoadedGoodInput_factor
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord)
    (ψ : Qubits 42 → P.Load node member → ℂ) (x : Qubits ambient) :
    let p := originalNodeUsePads node member tr K child
    let a := P.originalNodeLoadedInputBasis node member split tr x
    let z := nativeUseLayerInitialEquiv v split tr _ a
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    let enc := runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys K)
    let good (i : Fin 14) :=
      authenticatedMagicColumn π (child i) (fun j => P.decoderPacketReport x (node.childPacket member i j))
    let resource (i : Fin 14) := nativeUseOriginalCipherResourceTail v split tr π (p i) (b i) 0 10 (z.1 i).2
    (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ
      nativeUseClearLayerEncode v split tr b 0
        (nativeUseLayerLoadMagic (fun d r => ψ (transversalQuestions.symm d) r))) a =
      (∏ i, good i) * (∏ i, resource i) *
        encodeRegister v 42 π enc ψ (ambientPacketBasis place x).1 z.2 := by
  intro p a z place enc good resource
  let k (i : Fin 14) := nativeUseOriginalWorkingPads (p i)
  let y := (ambientPacketBasis place x).1
  let m (i : Fin 14) := authenticatedMagicColumn π (k i ∘ Fin.castAdd 3) ((z.1 i).1 ∘ Fin.castAdd 3)
  have h (i : Fin 14) : m i = good i := by
    unfold m good
    have hk : k i ∘ Fin.castAdd 3 = child i := funext (originalNodeLoadedWorkingPads_child node member tr K child i)
    have hg : (z.1 i).1 ∘ Fin.castAdd 3 = fun j => P.decoderPacketReport x (node.childPacket member i j) :=
      funext (P.originalNodeLoadedInputBasis_child node member split tr x i)
    rw [hk,hg]
  have hKey (i : Fin 14) (r : Fin 3) : k i (r.natAdd 3) = enc (transversalAddress i r) :=
    originalNodeLoadedWorkingPads_encoder node member tr K child i r
  have hRow (i : Fin 14) (r : Fin 3) : (z.1 i).1 (r.natAdd 3) = y (transversalAddress i r) :=
    P.originalNodeLoadedInputBasis_encoder node member split tr x i r
  rw [nativeUseLayerOriginalPadMatrix_loadMagic]
  change (∏ i, m i) * (∏ i, resource i) *
      (∑ d : NativeUseLayerData, (∏ i : Fin 14, ∏ j : Fin 3,
        cipherBasis v π (k i (j.natAdd 3)) (d i j) ((z.1 i).1 (j.natAdd 3))) *
        ψ (transversalQuestions.symm d) z.2) = _
  simp only [h,hKey,hRow]
  apply congrArg (((∏ i, good i) * ∏ i, resource i) * ·)
  rw [← transversalQuestions.sum_comp]
  unfold encodeRegister
  apply Finset.sum_congr rfl
  intro d _
  let e : Fin 14 × Fin 3 ≃ Fin 42 := (Equiv.prodComm _ _).trans finProdFinEquiv
  let f (j : Fin 42) := cipherBasis v π (enc j) (d j) (y j)
  have hProd : (∏ i : Fin 14, ∏ j : Fin 3,
      cipherBasis v π (enc (transversalAddress i j)) (transversalQuestions d i j) (y (transversalAddress i j))) =
      ∏ j : Fin 42, cipherBasis v π (enc j) (d j) (y j) := by
    change (∏ i : Fin 14, ∏ j : Fin 3, f (e (i,j))) = ∏ j, f j
    exact (Fintype.prod_prod_type (f ∘ e)).symm.trans (e.prod_comp f)
  rw [hProd,Equiv.symm_apply_apply]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
