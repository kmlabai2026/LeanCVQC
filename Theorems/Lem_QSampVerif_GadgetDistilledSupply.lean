import Theorems.Lem_QSampVerif_GadgetResourceAssembly

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QSampVerif.GardenHose

open QAlgorithms TrapCode Distillation PauliBinary
open scoped Classical

private abbrev Block (v : ℕ) := 3 * 7 ^ v

/-- The private common trap permutation relates the original within-endpoint
source coordinates to the evaluator's physical report basis. -/
def nativeGadgetBasisEquiv {v m : ℕ} (π : Equiv.Perm (Positions v)) :
    (GadgetMemberEndpoint m → Report v) ≃ GadgetMemberBasis v m where
  toFun := nativeGadgetMemberBasis π
  invFun member ep j := member (ep, finProdFinEquiv (π.symm j))
  left_inv a := by
    funext ep j
    change a ep (π ((finProdFinEquiv : Positions v ≃ Fin (Block v)).symm (finProdFinEquiv (π.symm j)))) = _
    rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  right_inv b := by
    funext i
    rcases i with ⟨ep,j⟩
    change b (ep,finProdFinEquiv (π.symm (π ((finProdFinEquiv : Positions v ≃ Fin (Block v)).symm j)))) = _
    rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply]

private def cnotTrial {v w : ℕ} (layout : GadgetEndpoint 2 × Fin (Block v) ≃ Fin w)
    (order : Bool) (depth : ℕ) (leaves : LeafPads w depth) : Section11GadgetTrial v :=
  ⟨2,w,depth,layout,order,.cnot 0 1 (by decide),leaves⟩

private def cnotTrialRootPad {v w : ℕ} (layout : GadgetEndpoint 2 × Fin (Block v) ≃ Fin w)
    (depth : ℕ) (leaves : LeafPads w depth) : (Fin w → ZMod 2) × (Fin w → ZMod 2) :=
  (gadgetTerminalLowerCNOT layout 0 1 (by decide)).padUpdate
    (distillationTreePadEquiv (gadgetPublicPattern layout false) depth leaves).1

/-- Original root pads of the selected physical member in native packet
coordinates. Both masks are transported by the same endpoint chart. -/
def distilledCnotMemberPads {v w : ℕ} (π : Equiv.Perm (Positions v))
    (layout : GadgetEndpoint 2 × Fin (Block v) ≃ Fin w) (selected : Bool)
    (depth : ℕ) (leaves : LeafPads w depth) : GadgetMemberEndpoint 2 → Pad (Positions v) :=
  let key := cnotTrialRootPad layout depth leaves
  let e := nativeGadgetBasisEquiv π
  fun j => ⟨e.symm (splitGadgetMembers layout key.1 selected) j,e.symm (splitGadgetMembers layout key.2 selected) j⟩

/-- The native wire-key table after loading the two original data blocks,
selected sixteen-endpoint gadget and two independent zero blocks. -/
def distilledCnotPacketPads {v w : ℕ} (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (layout : GadgetEndpoint 2 × Fin (Block v) ≃ Fin w) (control order : Bool)
    (depth : ℕ) (leaves : LeafPads w depth) (live dummy : Fin 2 → Pad (Positions v)) :
    NativeControlledEndpoint → Pad (Positions v) :=
  let member := distilledCnotMemberPads π layout (control ^^ order) depth leaves
  Sum.elim live (Sum.elim member dummy) ∘ controlledEndpointEquiv split tracks

theorem distilledCnotPacketPads_data {v w : ℕ} (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (layout : GadgetEndpoint 2 × Fin (Block v) ≃ Fin w) (control order : Bool) (depth : ℕ)
    (leaves : LeafPads w depth) (live dummy : Fin 2 → Pad (Positions v)) :
    let k := distilledCnotPacketPads π split tracks layout control order depth leaves live dummy
    packetData (fun i => k (.inl (i,false))) (fun i => k (.inl (i,true))) ∘ controlledInputSites split tracks = live := by
  dsimp only
  funext i
  let m := distilledCnotMemberPads π layout (control ^^ order) depth leaves
  change Sum.elim live (Sum.elim m dummy) ((controlledEndpointEquiv split tracks) (.inl (controlledInputSites split tracks i))) = _
  rw [controlledEndpointEquiv_data]
  rfl

private theorem distilledResourcePads {v w : ℕ} (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (layout : GadgetEndpoint 2 × Fin (Block v) ≃ Fin w) (control order : Bool) (depth : ℕ)
    (leaves : LeafPads w depth) (live dummy : Fin 2 → Pad (Positions v)) :
    let k := distilledCnotPacketPads π split tracks layout control order depth leaves live dummy
    controlledResourceReindex split tracks (packetData (fun i => k (.inl (i,false)))
      (fun i => k (.inl (i,true))) ∘ Subtype.val) (fun i => k (.inr i)) =
        Sum.elim (distilledCnotMemberPads π layout (control ^^ order) depth leaves) dummy := by
  dsimp only
  let e := controlledResourceEndpointEquiv split tracks
  let k := distilledCnotPacketPads π split tracks layout control order depth leaves live dummy
  let m := distilledCnotMemberPads π layout (control ^^ order) depth leaves
  funext x
  let onPacket := packetData (fun i => k (.inl (i,false))) (fun i => k (.inl (i,true)))
  change (Sum.elim (onPacket ∘ Subtype.val) (fun i => k (.inr i))) (e.symm x) = _
  have h := controlledResourceEndpointEquiv_apply split tracks (e.symm x)
  rw [e.apply_symm_apply] at h
  have hTuple (i : NativeCNOTResourceEndpoint split tracks) :
      (Sum.elim (onPacket ∘ Subtype.val) (fun j => k (.inr j))) i = k (includeResourceEndpoint split tracks i) := by
    rcases i with p | j
    · rcases p with ⟨⟨j,side⟩,h⟩
      cases side <;> rfl
    · rfl
  rw [hTuple]
  change Sum.elim live (Sum.elim m dummy) ((controlledEndpointEquiv split tracks) (includeResourceEndpoint split tracks (e.symm x))) = _
  rw [← h]
  rfl

/-- The actual native packet amplitude consumes the masked selected output
of the honest ordered distillation trial, with precisely its surviving pad
keys, and tensors the original independently prepared two lower zeros. -/
theorem controlledResourceCipher_from_distilled_member {v w : ℕ} (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (layout : GadgetEndpoint 2 × Fin (Block v) ≃ Fin w) (control order : Bool) (depth : ℕ)
    (leaves : LeafPads w depth) (live dummy : Fin 2 → Pad (Positions v))
    (a : BellResourceSite (controlledInputSites split tracks) → Report v) (out : Fin 4 → Report v) :
    let k := distilledCnotPacketPads π split tracks layout control order depth leaves live dummy
    let all := controlledResourceReindex split tracks a out
    controlledResourceCipher split tracks π (fun i => k (.inl (i,false))) (fun i => k (.inl (i,true)))
      (fun i => k (.inr i)) control a out =
      (cnotTrial layout order depth leaves).memberTarget (control ^^ order) (nativeGadgetMemberBasis π (all ∘ Sum.inl)) *
        indexedCipherColumn π dummy (fun b => cnotLowerTrack ((bitsEquiv 2).symm b)) (all ∘ Sum.inr) := by
  dsimp only
  rw [controlledResourceCipher_selected_member]
  simp only [distilledResourcePads,Function.comp_apply,Sum.elim_inl]
  let root := cnotTrialRootPad layout depth leaves
  let j := control ^^ order
  let e := nativeGadgetBasisEquiv (m := 2) π
  have hX : nativeGadgetMemberBasis π (fun i => (distilledCnotMemberPads π layout j depth leaves i).x) =
      splitGadgetMembers layout root.1 j := by
    change e (e.symm (splitGadgetMembers layout root.1 j)) = _
    exact e.apply_symm_apply _
  have hZ : nativeGadgetMemberBasis π (fun i => (distilledCnotMemberPads π layout j depth leaves i).z) =
      splitGadgetMembers layout root.2 j := by
    change e (e.symm (splitGadgetMembers layout root.2 j)) = _
    exact e.apply_symm_apply _
  rw [hX,hZ]
  unfold cnotTrial Section11GadgetTrial.memberTarget
  change _ * _ = wordGadgetMemberPad (splitGadgetMembers layout root.1 j) (splitGadgetMembers layout root.2 j)
    (gadgetMemberPhysicalAmplitudes (j ^^ order) false ∘ memberTerminalCnot 0 1) _ * _
  rw [show (j ^^ order) = control from maskedRoute control order]
  rfl

end QSampVerif.GardenHose
