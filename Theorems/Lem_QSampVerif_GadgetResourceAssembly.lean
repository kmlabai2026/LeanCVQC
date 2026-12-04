import Theorems.Lem_QSampVerif_GadgetRoutedLayers
import Theorems.Lem_QSampVerif_GadgetResourceEndpoints

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TrapCode

open scoped Classical

/-- Tensor encoding distributes over physically disjoint input groups. -/
theorem indexedCipherColumn_sum {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {v : ℕ} (π : Equiv.Perm (Positions v)) (k : I ⊕ J → Pad (Positions v)) (a : I ⊕ J → Report v)
    (f : (I → Bool) → ℂ) (g : (J → Bool) → ℂ) :
    indexedCipherColumn π k (fun b => f (b ∘ Sum.inl) * g (b ∘ Sum.inr)) a =
      indexedCipherColumn π (k ∘ Sum.inl) f (a ∘ Sum.inl) *
        indexedCipherColumn π (k ∘ Sum.inr) g (a ∘ Sum.inr) := by
  unfold indexedCipherColumn
  dsimp only
  let e := Equiv.sumArrowEquivProdArrow I J Bool
  rw [← Equiv.sum_comp e.symm (fun b : I ⊕ J → Bool =>
    (∏ s, cipherBasis v π (k s) (b s) (a s)) * (f (b ∘ Sum.inl) * g (b ∘ Sum.inr))),
    Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Fintype.prod_sum_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hL : e.symm (b,s) ∘ Sum.inl = b := funext (Equiv.sumArrowEquivProdArrow_symm_apply_inl b s)
  have hR : e.symm (b,s) ∘ Sum.inr = s := funext (Equiv.sumArrowEquivProdArrow_symm_apply_inr b s)
  simp only [hL,hR,Equiv.sumArrowEquivProdArrow_symm_apply_inl,Equiv.sumArrowEquivProdArrow_symm_apply_inr,e,Function.comp_apply]
  ac_rfl

end QSampVerif.TrapCode

namespace QSampVerif.GardenHose

open QAlgorithms PauliBinary TrapCode Distillation
open scoped Matrix Classical

private abbrev Sites (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2) :=
  BellResourceSite (controlledInputSites s t)

private noncomputable def augmentedLabels (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2) (b : Sites s t → Bool) :
    Fin 8 → BellLabel := (bellPacketSplit (controlledInputSites s t)).symm ((fun _ => false),b)

/-- The clear logical resource on the original combined CNOT endpoint index. -/
noncomputable def cnotResourcePlain (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2)
    (c : Bool) (w : NativeCNOTResourceEndpoint s t → Bool) : ℂ :=
  gadgetInputs s t c bundleCNOT (tensorTracks (fun _ (_ : Unit) => 1) (fun y _ => cnotLowerTrack y))
    (augmentedLabels s t (w ∘ Sum.inl)) ((trackBitsEquiv t).symm (w ∘ Sum.inr),())

private theorem augmentedLabels_site (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2)
    (b : Sites s t → Bool) (q : Sites s t) : bellPacketBits 8 (augmentedLabels s t b) q.1 = b q := by
  let e := bellPacketSplit (controlledInputSites s t)
  exact congrArg (fun (p : Qubits 2 × (Sites s t → Bool)) => p.2 q) (e.apply_symm_apply ((fun _ => false),b))

/-- Reindex the literal selected CNOT resource as one authenticated column. -/
theorem controlledResourceCipher_indexed {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool) (a : Sites split tracks → Report v) (tail : Fin 4 → Report v) :
    controlledResourceCipher split tracks π p q output c a tail =
      indexedCipherColumn π (Sum.elim (packetData p q ∘ Subtype.val) output)
        (cnotResourcePlain split tracks c) (Sum.elim a tail) := by
  let E := Equiv.sumArrowEquivProdArrow (Sites split tracks) (Fin 4) Bool
  unfold controlledResourceCipher indexedCipherColumn selectedCNOTResource controlledBellInput encodeTracks
  rw [← Equiv.sum_comp E.symm (fun w : NativeCNOTResourceEndpoint split tracks → Bool =>
    (∏ i, cipherBasis v π ((Sum.elim (packetData p q ∘ Subtype.val) output) i) (w i) ((Sum.elim a tail) i)) *
      cnotResourcePlain split tracks c w), Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Equiv.sum_comp (trackBitsEquiv tracks).symm]
  apply Finset.sum_congr rfl
  intro z _
  have hL : E.symm (u,z) ∘ Sum.inl = u := funext (Equiv.sumArrowEquivProdArrow_symm_apply_inl u z)
  have hR : E.symm (u,z) ∘ Sum.inr = z := funext (Equiv.sumArrowEquivProdArrow_symm_apply_inr u z)
  simp only [Fintype.prod_sum_type,cnotResourcePlain,hL,hR,E,Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
    outputKernel,cipherBasis,augmentedLabels,Equiv.apply_symm_apply]
  ac_rfl

private def allLogicalEndpoints (l : Fin 8 → BellLabel) (out : Fin 4 → Bool) :
    NativeControlledEndpoint → Bool := Sum.elim (bellPacketBits 8 l) out

private theorem chart_site (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2)
    (w : NativeCNOTResourceEndpoint s t → Bool) (q : GadgetMemberEndpoint 2 ⊕ Fin 2) :
    (w ∘ (controlledResourceEndpointEquiv s t).symm) q =
      allLogicalEndpoints (augmentedLabels s t (w ∘ Sum.inl)) (w ∘ Sum.inr)
        ((controlledEndpointEquiv s t).symm (.inr q)) := by
  let e := controlledResourceEndpointEquiv s t
  have h := controlledResourceEndpointEquiv_apply s t (e.symm q)
  rw [e.apply_symm_apply] at h
  rw [show (controlledEndpointEquiv s t).symm (.inr q) = includeResourceEndpoint s t (e.symm q) from
    (congrArg (controlledEndpointEquiv s t).symm h).trans (Equiv.symm_apply_apply _ _)]
  change w (e.symm q) = _
  generalize hq : e.symm q = b
  rcases b with site | j
  · exact (augmentedLabels_site s t (w ∘ Sum.inl) site).symm
  · rfl

private theorem trackBits_symm (t : Fin 4 ≃ Bool × Fin 2) (b : Fin 4 → Bool) :
    (trackBitsEquiv t).symm b =
      ((bitsEquiv 2).symm (fun i => b (t.symm (false,i))), (bitsEquiv 2).symm (fun i => b (t.symm (true,i)))) := rfl

private theorem cnotResourcePlain_components (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2)
    (c : Bool) (w : NativeCNOTResourceEndpoint s t → Bool) :
    let y := w ∘ (controlledResourceEndpointEquiv s t).symm
    cnotResourcePlain s t c w = decoratedRoutedMember c 0 1 (y ∘ Sum.inl) *
      cnotLowerTrack ((bitsEquiv 2).symm (y ∘ Sum.inr)) := by
  dsimp only
  let E := controlledResourceEndpointEquiv s t
  let y := w ∘ E.symm
  let m := y ∘ Sum.inl
  let l := augmentedLabels s t (w ∘ Sum.inl)
  let out : Fin 4 → Bool := w ∘ Sum.inr
  let i := (splitLayerLabels s l).1
  let o := (splitLayerLabels s l).2
  have hChart (q : GadgetMemberEndpoint 2 ⊕ Fin 2) : y q =
      allLogicalEndpoints l out ((controlledEndpointEquiv s t).symm (.inr q)) := chart_site s t w q
  have hI0 : memberLayerEndpoints m true 0 = endpoints t i := by
    unfold memberLayerEndpoints endpoints
    rw [trackBits_symm]
    apply Prod.ext <;> apply congrArg (bitsEquiv 2).symm <;> funext j <;>
      change y (.inl _) = _ <;> rw [hChart] <;> rfl
  have hI1 : memberLayerEndpoints m true 1 = controls t o := by
    unfold memberLayerEndpoints controls
    rw [trackBits_symm]
    apply Prod.ext <;> apply congrArg (bitsEquiv 2).symm <;> funext j <;>
      change y (.inl _) = _ <;> rw [hChart] <;> rfl
  have hO0 : memberLayerEndpoints m false 0 = endpoints t o := by
    unfold memberLayerEndpoints endpoints
    rw [trackBits_symm]
    apply Prod.ext <;> apply congrArg (bitsEquiv 2).symm <;> funext j <;>
      change y (.inl _) = _ <;> rw [hChart] <;> rfl
  have hO1 : memberLayerEndpoints m false 1 = (trackBitsEquiv t).symm out := by
    unfold memberLayerEndpoints
    rw [trackBits_symm]
    apply Prod.ext <;> apply congrArg (bitsEquiv 2).symm <;> funext j <;>
      change y (.inl _) = _ <;> rw [hChart] <;> rfl
  have hDummy : (bitsEquiv 2).symm (y ∘ Sum.inr) = (controls t i).2 := by
    unfold controls
    rw [trackBits_symm]
    apply congrArg (bitsEquiv 2).symm
    funext j
    change y (.inr j) = _
    rw [hChart]
    rfl
  change cnotResourcePlain s t c w = decoratedRoutedMember c 0 1 m * cnotLowerTrack ((bitsEquiv 2).symm (y ∘ Sum.inr))
  rw [decoratedRoutedMember_layers,hI0,hI1,hO0,hO1,hDummy]
  unfold cnotResourcePlain gadgetInputs layerInputs tensorTracks
  simp only [one_mul]
  change (cnotLowerTrack (controls t i).2 * resourceLayer c bundleCNOT (controls t o) (endpoints t i)) *
    resourceLayer c 1 ((trackBitsEquiv t).symm out) (endpoints t o) = _
  ring

/-- The literal CNOT packet kernel is the actual decorated selected member
with the two independently authenticated lower-track zero blocks adjoined. -/
theorem controlledResourceCipher_selected_member {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool) (a : Sites split tracks → Report v) (out : Fin 4 → Report v) :
    let pads := controlledResourceReindex split tracks (packetData p q ∘ Subtype.val) output
    let word := controlledResourceReindex split tracks a out
    let member := word ∘ Sum.inl
    let mPads := pads ∘ Sum.inl
    controlledResourceCipher split tracks π p q output c a out =
      wordGadgetMemberPad (nativeGadgetMemberBasis π (fun j => (mPads j).x))
        (nativeGadgetMemberBasis π (fun j => (mPads j).z))
        (gadgetMemberPhysicalAmplitudes c false ∘ memberTerminalCnot 0 1)
        (nativeGadgetMemberBasis π member) *
      indexedCipherColumn π (pads ∘ Sum.inr) (fun b => cnotLowerTrack ((bitsEquiv 2).symm b)) (word ∘ Sum.inr) := by
  dsimp only
  rw [controlledResourceCipher_indexed]
  let E := (controlledResourceEndpointEquiv split tracks).symm
  rw [← indexedCipherColumn_reindex E]
  have h (b : GadgetMemberEndpoint 2 ⊕ Fin 2 → Bool) :
      cnotResourcePlain split tracks c (b ∘ E.symm) =
        decoratedRoutedMember c 0 1 (b ∘ Sum.inl) * cnotLowerTrack ((bitsEquiv 2).symm (b ∘ Sum.inr)) := by
    rw [cnotResourcePlain_components]
    have hComp : (b ∘ E.symm) ∘ E = b := by funext j; simp only [Function.comp_apply,Equiv.symm_apply_apply]
    change decoratedRoutedMember c 0 1 (((b ∘ E.symm) ∘ E) ∘ Sum.inl) *
      cnotLowerTrack ((bitsEquiv 2).symm (((b ∘ E.symm) ∘ E) ∘ Sum.inr)) = _
    rw [hComp]
  rw [show (fun b => cnotResourcePlain split tracks c (b ∘ E.symm)) = _ from funext h,
    indexedCipherColumn_sum π (Sum.elim (packetData p q ∘ Subtype.val) output ∘ E) (Sum.elim a out ∘ E)
      (decoratedRoutedMember c 0 1) (fun b => cnotLowerTrack ((bitsEquiv 2).symm b)),
    indexedCipherColumn_decoratedRoutedMember c 0 1 (by decide)]
  rfl

end QSampVerif.GardenHose
