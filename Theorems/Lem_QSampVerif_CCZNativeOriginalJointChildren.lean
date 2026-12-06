import Theorems.Lem_QSampVerif_CCZNativeOriginalInitialArbitrary
import Theorems.Lem_QSampVerif_CCZNativeOriginalPlacedMagicInput

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode PauliBinary CCZInjection Distillation
open scoped Classical Matrix

private abbrev Working (v : ℕ) := Fin 14 → RegisterBasis v 6
private abbrev Children (v : ℕ) := Fin 14 → RegisterBasis v 3

/-- The entire original 84-packet working pad acts as the original
signed coordinate permutation, also on jointly correlated child data. -/
theorem nativeUseInitialWorkingPadMatrix_mulVec {v : ℕ} (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) (φ : Working v → ℂ) (a : Working v) :
    let k (i : Fin 14) := nativeUseOriginalWorkingPads (p i)
    let pull (i : Fin 14) (j : Fin 6) := rawZIndex π (k i j) (a i j)
    let phase (i : Fin 14) (j : Fin 6) := sign ((k i j).z ⬝ᵥ (a i j+(k i j).x))
    (nativeUseInitialWorkingPadMatrix π p *ᵥ φ) a = (∏ i, ∏ j, phase i j) * φ pull := by
  intro k pull phase
  let M := nativeUseInitialWorkingPadMatrix π p
  change (M *ᵥ φ) a = _
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single pull]
  · have h : M a pull = ∏ i, ∏ j, phase i j := by
      unfold M nativeUseInitialWorkingPadMatrix
      simp only [Matrix.of_apply,packetBankPadMatrix,show ∀ i, pull i = fun j => rawZIndex π (k i j) (a i j) from fun _ => rfl]
      simp only [if_true,phase,k]
    exact congrArg (· * φ pull) h
  · intro b _ hb
    obtain ⟨i,hi⟩ := not_forall.mp (fun h => hb (funext h))
    have hz : M a b = 0 := by
      unfold M nativeUseInitialWorkingPadMatrix
      simp only [Matrix.of_apply]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact if_neg hi
    simp only [hz,zero_mul]
  · simp

private def outerWorkingReports {v : ℕ} (a : Working v) : RegisterBasis v 42 :=
  fun k =>
    let i := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm k
    a i.2 (i.1.natAdd 3)

private theorem outerWorkingReports_at {v : ℕ} (a : Working v) (i : Fin 14) (j : Fin 3) :
    outerWorkingReports a (transversalAddress i j) = a i (j.natAdd 3) := by
  unfold outerWorkingReports transversalAddress
  rw [Equiv.symm_apply_apply]

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ref := L.OriginalNodeLoadedReference node member

/-- On the original post-encoder physical placement, the actual
working pad acts on each original child and each encoded data packet
in its own coordinates. The fifteen inputs may carry one coherent
joint clear amplitude. -/
theorem originalNodeInitialWorkingPad_jointChildren
    [Fintype (L.Ref node member)] [DecidableEq (L.Ref node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord)
    (ψ : Children v → RegisterBasis v 42 → L.Ref node member → ℂ) (x : Qubits ambient) :
    let p := originalNodeUsePads node member tr K child
    let e := L.originalNodeLoadedInputBasis node member split tr
    let E := nativeUseLayerInitialEquiv v split tr (L.Ref node member)
    let z := E (e x)
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) L.place
    let enc := runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys K)
    let data := (ambientPacketBasis place x).1
    let kids (i : Fin 14) (j : Fin 3) := L.decoderPacketReport x (node.childPacket member i j)
    let kidPull (i : Fin 14) (j : Fin 3) := rawZIndex π (child i j) (kids i j)
    let kidPhase := ∏ i : Fin 14, ∏ j : Fin 3, sign ((child i j).z ⬝ᵥ (kids i j+(child i j).x))
    let φ (a : Working v) (r : L.Ref node member) :=
      ψ (fun i j => a i (j.castAdd 3)) (outerWorkingReports a) r
    let ξ (a : NativeUseLayerRegister v split tr 0 (L.Ref node member)) :=
      φ (fun i => ((E a).1 i).1) (E a).2 * ∏ i, nativeUseClearResourceTail v split tr (b i) 0 10 ((E a).1 i).2
    (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ ξ) (e x) =
      kidPhase * applyRegisterPads π enc (ψ kidPull) data z.2 *
        ∏ i, nativeUseOriginalCipherResourceTail v split tr π (p i) (b i) 0 10 (z.1 i).2 := by
  intro p e E z place enc data kids kidPull kidPhase φ ξ
  let a (i : Fin 14) := (z.1 i).1
  let k (i : Fin 14) := nativeUseOriginalWorkingPads (p i)
  let pull (i : Fin 14) (j : Fin 6) := rawZIndex π (k i j) (a i j)
  let phase (i : Fin 14) (j : Fin 6) := sign ((k i j).z ⬝ᵥ (a i j+(k i j).x))
  have h := nativeUseLayerOriginalPadMatrix_initial_arbitrary v split tr π p b φ (e x)
  dsimp only at h
  change (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ ξ) (e x) =
    (nativeUseInitialWorkingPadMatrix π p *ᵥ (fun u => φ u z.2)) a *
      ∏ i, nativeUseOriginalCipherResourceTail v split tr π (p i) (b i) 0 10 (z.1 i).2 at h
  rw [h,nativeUseInitialWorkingPadMatrix_mulVec]
  change ((∏ i, ∏ j, phase i j) * φ pull z.2) * _ = _
  have hA (i : Fin 14) (j : Fin 3) : a i (j.castAdd 3) = kids i j :=
    L.originalNodeLoadedInputBasis_child node member split tr x i j
  have hK (i : Fin 14) (j : Fin 3) : k i (j.castAdd 3) = child i j :=
    originalNodeLoadedWorkingPads_child node member tr K child i j
  have hD (i : Fin 14) (j : Fin 3) : a i (j.natAdd 3) = data (transversalAddress i j) :=
    L.originalNodeLoadedInputBasis_encoder node member split tr x i j
  have hE (i : Fin 14) (j : Fin 3) : k i (j.natAdd 3) = enc (transversalAddress i j) :=
    originalNodeLoadedWorkingPads_encoder node member tr K child i j
  have hKid : (fun i j => pull i (j.castAdd 3)) = kidPull := by
    funext i j
    simp only [pull,kidPull,hA,hK]
  let address : Fin 14 × Fin 3 ≃ Fin 42 := (Equiv.prodComm _ _).trans finProdFinEquiv
  let encoderPull (j : Fin 42) := rawZIndex π (enc j) (data j)
  let encoderPhase (j : Fin 42) := sign ((enc j).z ⬝ᵥ (data j+(enc j).x))
  have hData : outerWorkingReports pull = encoderPull := by
    funext j
    obtain ⟨⟨i,g⟩,rfl⟩ := address.surjective j
    change outerWorkingReports pull (transversalAddress i g) = encoderPull (transversalAddress i g)
    rw [outerWorkingReports_at]
    simp only [pull,encoderPull,hD,hE]
  have hPhase : (∏ i, ∏ j, phase i j) = kidPhase * ∏ j, encoderPhase j := by
    simp only [Fin.prod_univ_add (a := 3) (b := 3),Finset.prod_mul_distrib]
    have hl : (∏ i : Fin 14, ∏ j : Fin 3, phase i (j.castAdd 3)) = kidPhase := by
      simp only [phase,kidPhase,hA,hK]
    have hr : (∏ i : Fin 14, ∏ j : Fin 3, phase i (j.natAdd 3)) = ∏ j, encoderPhase j := by
      simp only [phase,hD,hE]
      change (∏ i, ∏ j, (encoderPhase ∘ address) (i,j)) = ∏ j, encoderPhase j
      exact (Fintype.prod_prod_type (encoderPhase ∘ address)).symm.trans (address.prod_comp encoderPhase)
    rw [hl,hr]
  rw [hPhase]
  unfold φ
  rw [hKid,hData,registerPads_explicit]
  simp only [mul_assoc,encoderPhase,encoderPull]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
