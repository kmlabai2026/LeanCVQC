import Theorems.Lem_QSampVerif_GadgetIndexedCNOT

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace QSampVerif.GardenHose

open QAlgorithms PauliBinary TrapCode Distillation
open scoped Matrix Classical

/-- The four endpoint bundles of one member, retaining the two logical
upper/lower tracks used by native teleportation. -/
def memberLayerEndpoints (b : GadgetMemberEndpoint 2 → Bool) (layer : Bool) (side : Fin 2) : Tracks (Fin 2) :=
  ((bitsEquiv 2).symm (fun j => b ((layer,false,j),side)),
    (bitsEquiv 2).symm (fun j => b ((layer,true,j),side)))

private theorem bellPairLogical_endpoint (a b : Bool) :
    bellPairLogical a b = bellEndpointValue (if a then 1 else 0) (if b then 1 else 0) := by
  cases a <;> cases b <;> simp [bellPairLogical,bellEndpointValue,Complex.ofReal_inv]

private theorem bitsEquiv_symm_at {n : ℕ} (b : Qubits n) (i : Fin n) :
    (bitsEquiv n).symm b i = if b i then 1 else 0 := rfl

/-- A bare logical ordered member is exactly its two routed native layers. -/
theorem bareRoutedMember_layers (c : Bool) (b : GadgetMemberEndpoint 2 → Bool) :
    bareRoutedMember 2 c false b =
      resourceLayer c 1 (memberLayerEndpoints b true 1) (memberLayerEndpoints b true 0) *
        resourceLayer c 1 (memberLayerEndpoints b false 1) (memberLayerEndpoints b false 0) := by
  rw [resourceLayer_identity_bellEndpoints,resourceLayer_identity_bellEndpoints]
  cases c <;>
    simp only [bareRoutedMember,Fintype.prod_prod_type,Fintype.prod_bool,slotLogical,
      Bool.false_and,Bool.false_eq_true,if_false,memberSwapEndpoint,Equiv.coe_fn_mk,
      show ¬(1 : Fin 2) = 0 by decide,Bool.xor_false,Bool.xor_true,Bool.not_true,Bool.not_false,
      route,if_true,Prod.swap,memberLayerEndpoints,bitsEquiv_symm_at,bellPairLogical_endpoint] <;> ring

private theorem memberLayerEndpoints_cnot_other (b : GadgetMemberEndpoint 2 → Bool) (layer : Bool) (side : Fin 2)
    (h : (layer,side) ≠ (true,(1 : Fin 2))) :
    memberLayerEndpoints (Function.update b (lowerInputSecond 1)
      (b (lowerInputSecond 0) ^^ b (lowerInputSecond 1))) layer side = memberLayerEndpoints b layer side := by
  have hOff (lower : Bool) (k : Fin 2) : (((layer,lower,k),side) : GadgetMemberEndpoint 2) ≠ lowerInputSecond 1 :=
    fun e => h (congrArg (fun (p : GadgetMemberEndpoint 2) => (p.1.1,p.2)) e)
  unfold memberLayerEndpoints
  simp only [Function.update_of_ne (hOff false _), Function.update_of_ne (hOff true _)]

private theorem memberLayerEndpoints_cnot_input (b : GadgetMemberEndpoint 2 → Bool) :
    let p := memberLayerEndpoints b true 1
    memberLayerEndpoints (Function.update b (lowerInputSecond 1)
      (b (lowerInputSecond 0) ^^ b (lowerInputSecond 1))) true 1 = (p.1,bundleCNOTWord p.2) := by
  dsimp only [memberLayerEndpoints]
  apply Prod.ext
  · apply congrArg (bitsEquiv 2).symm
    funext j
    apply Function.update_of_ne
    intro h
    exact Bool.false_ne_true (congrArg (fun (p : GadgetMemberEndpoint 2) => p.1.2.1) h)
  · funext j
    fin_cases j
    · rfl
    · change (if b (lowerInputSecond 0) ^^ b (lowerInputSecond 1) then (1 : ZMod 2) else 0) =
        (if b (lowerInputSecond 1) then (1 : ZMod 2) else 0) + (if b (lowerInputSecond 0) then 1 else 0)
      cases b (lowerInputSecond 0) <;> cases b (lowerInputSecond 1) <;> rfl

/-- The member selected by the original masked control has exactly a routed
CNOT input layer followed by an undecorated routed output layer. -/
theorem decoratedRoutedMember_layers (c : Bool) (b : GadgetMemberEndpoint 2 → Bool) :
    decoratedRoutedMember c 0 1 b =
      resourceLayer c bundleCNOT (memberLayerEndpoints b true 1) (memberLayerEndpoints b true 0) *
        resourceLayer c 1 (memberLayerEndpoints b false 1) (memberLayerEndpoints b false 0) := by
  unfold decoratedRoutedMember
  rw [bareRoutedMember_layers,memberLayerEndpoints_cnot_input,
    memberLayerEndpoints_cnot_other b true 0 (by decide),
    memberLayerEndpoints_cnot_other b false 1 (by decide),
    memberLayerEndpoints_cnot_other b false 0 (by decide)]
  rw [resourceLayer_identity_bellEndpoints,resourceLayer_cnot_bellEndpoints]

end QSampVerif.GardenHose
