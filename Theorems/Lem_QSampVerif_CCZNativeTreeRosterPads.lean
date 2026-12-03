import Theorems.Lem_QSampVerif_CCZNativeTreePreparedGadgets

set_option autoImplicit false
set_option maxRecDepth 5800
set_option maxHeartbeats 2050000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation GardenHose CCZGlobalPreparationLayout
open scoped Classical

private theorem controlledEndpoint_left_false (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 8) (j : Fin 4) (h : split i = Sum.inl j) :
    controlledEndpointEquiv split tr (.inl (i,false)) =
      (if (tr j).1 then .inr (.inr (tr j).2) else .inl (tr j).2) := by
  change ((match split i with
    | .inl l => if (tr l).1 then .inr (.inr (tr l).2) else .inl (tr l).2
    | .inr l => .inr (.inl ((true,tr l),1))) : OrderedControlledEndpoint) = _
  rw [h]

private theorem controlledEndpoint_left_true (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 8) (j : Fin 4) (h : split i = Sum.inl j) :
    controlledEndpointEquiv split tr (.inl (i,true)) = .inr (.inl ((true,tr j),0)) := by
  change ((match split i with
    | .inl l => .inr (.inl ((true,tr l),0))
    | .inr l => .inr (.inl ((false,tr l),0))) : OrderedControlledEndpoint) = _
  rw [h]

private theorem controlledEndpoint_right_false (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 8) (j : Fin 4) (h : split i = Sum.inr j) :
    controlledEndpointEquiv split tr (.inl (i,false)) = .inr (.inl ((true,tr j),1)) := by
  change ((match split i with
    | .inl l => if (tr l).1 then .inr (.inr (tr l).2) else .inl (tr l).2
    | .inr l => .inr (.inl ((true,tr l),1))) : OrderedControlledEndpoint) = _
  rw [h]

private theorem controlledEndpoint_right_true (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 8) (j : Fin 4) (h : split i = Sum.inr j) :
    controlledEndpointEquiv split tr (.inl (i,true)) = .inr (.inl ((false,tr j),0)) := by
  change ((match split i with
    | .inl l => .inr (.inl ((true,tr l),0))
    | .inr l => .inr (.inl ((false,tr l),0))) : OrderedControlledEndpoint) = _
  rw [h]

/-- Sample an invocation's original pad table at the exact live input slots
and the independently addressed preparation root packets. -/
def nodeUseOriginalPads {v : ℕ} (tr : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (i : Fin 14) (K : CCZNodeAuxPacket → Pad (Positions v)) (incoming : RegisterKeys v 6) : OriginalUsePads v :=
  let pack := (padComponents (Positions v)).symm
  let recv : UsePadSlot → Pad (Positions v)
    | .inl r => incoming r
    | .inr (.inl g) => K (CCZNodeAuxPacket.useH i g 1)
    | .inr (.inr (g,j)) => K (CCZNodeAuxPacket.gadget i g ((selected g,false,tr j),1))
  (pack ∘ recv, fun g => pack (K (CCZNodeAuxPacket.useH i g 0)), fun g =>
    { lowerInput := fun j => pack (K (CCZNodeAuxPacket.lower i g j))
      firstLeft := fun j => pack (K (CCZNodeAuxPacket.gadget i g ((selected g,true,tr j),0)))
      firstRight := fun j => pack (K (CCZNodeAuxPacket.gadget i g ((selected g,true,tr j),1)))
      secondLeft := fun j => pack (K (CCZNodeAuxPacket.gadget i g ((selected g,false,tr j),0))) })

theorem nodeUseOriginalPads_input {v : ℕ} (tr : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (i : Fin 14) (K : CCZNodeAuxPacket → Pad (Positions v)) (incoming : RegisterKeys v 6) (r : Fin 6) :
    originalNativeUseKeys (nodeUseOriginalPads tr selected i K incoming) (useWire r) = incoming r :=
  (padComponents (Positions v)).apply_symm_apply _

theorem nodeUseOriginalPads_hadamard {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (selected : Fin 3 → Bool)
    (i : Fin 14) (K : CCZNodeAuxPacket → Pad (Positions v)) (incoming : RegisterKeys v 6)
    (b : UseDecodedRecord) (g : Fin 4) (s : Fin 2) :
    (literalUseReplayAux split tr π (nodeUseOriginalPads tr selected i K incoming) b).hadamard g s =
      K (CCZNodeAuxPacket.useH i g s) := by
  fin_cases s
  · exact (padComponents (Positions v)).apply_symm_apply _
  · exact (padComponents (Positions v)).apply_symm_apply _

private theorem nodeUseOriginalPads_measure {v depth : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (K : CCZNodeAuxPacket → Pad (Positions v)) (incoming : RegisterKeys v 6)
    (key : NativeUseKeys v) (g : Fin 3) (a b : Fin 6)
    (s : BellResourceSite (controlledInputSites split tr)) :
    let aux := (originalNativeUseAux (nodeUseOriginalPads tr (member node i) i K incoming)).2 g
    let read := nativeControlledReadKeys split tr aux key a b
    packetData read.1 read.2 s.val =
      K (controlledUseResourceAddress node member i g (nativeControlledResourceRole split tr s)) := by
  intro aux read
  have hu (t : Fin 2) : aux.lowerInput t = K (CCZNodeAuxPacket.lower i g t) :=
    (padComponents (Positions v)).apply_symm_apply _
  have hl (t : Fin 4) : aux.firstLeft t = K (CCZNodeAuxPacket.gadget i g ((member node i g,true,tr t),0)) :=
    (padComponents (Positions v)).apply_symm_apply _
  have hr (t : Fin 4) : aux.firstRight t = K (CCZNodeAuxPacket.gadget i g ((member node i g,true,tr t),1)) :=
    (padComponents (Positions v)).apply_symm_apply _
  have hSecond (t : Fin 4) : aux.secondLeft t = K (CCZNodeAuxPacket.gadget i g ((member node i g,false,tr t),0)) :=
    (padComponents (Positions v)).apply_symm_apply _
  have hRole := nativeControlledResourceRole_eq split tr s
  obtain ⟨⟨j,side⟩,hs⟩ := s
  let endpoint := nativeControlledResourceRole split tr ⟨(j,side),hs⟩
  change packetData read.1 read.2 (j,side) =
    K (controlledUseResourceAddress node member i g endpoint)
  change controlledEndpointEquiv split tr (.inl (j,side)) = .inr endpoint at hRole
  unfold read
  cases side with
  | false =>
    rcases hSplit : split j with t | t
    · rw [controlledEndpoint_left_false split tr j t hSplit] at hRole
      by_cases hLower : (tr t).1 = true
      · simp only [hLower,if_true] at hRole
        simp only [packetData,nativeControlledReadKeys,hSplit,hLower,if_true,Bool.false_eq_true,if_false,← Sum.inr.inj hRole,
          controlledUseResourceAddress,hu]
      · rw [if_neg hLower] at hRole
        cases hRole
    · rw [controlledEndpoint_right_false split tr j t hSplit] at hRole
      simp only [packetData,nativeControlledReadKeys,hSplit,Bool.false_eq_true,if_false,← Sum.inr.inj hRole,controlledUseResourceAddress,hr]
  | true =>
    rcases hSplit : split j with t | t
    · rw [controlledEndpoint_left_true split tr j t hSplit] at hRole
      simp only [packetData,nativeControlledReadKeys,hSplit,if_true,← Sum.inr.inj hRole,controlledUseResourceAddress,hl]
    · rw [controlledEndpoint_right_true split tr j t hSplit] at hRole
      simp only [packetData,nativeControlledReadKeys,hSplit,if_true,← Sum.inr.inj hRole,controlledUseResourceAddress,hSecond]

/-- The analytic controlled Bell key chart now reads exactly the selected
post-four-ary member's independently prepared rows and its lower zeros,
regardless of the running input-data keys. -/
theorem nodeUseOriginalPads_controlled {v depth : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (K : CCZNodeAuxPacket → Pad (Positions v)) (incoming : RegisterKeys v 6)
    (z : UseDecodedRecord) (g : Fin 3) :
    let aux := literalUseReplayAux split tr π (nodeUseOriginalPads tr (member node i) i K incoming) z
    controlledResourceReindex split tr (packetData (aux.left g) (aux.right g) ∘ Subtype.val) (aux.output g) =
      K ∘ controlledUseResourceAddress node member i g := by
  intro aux
  let e := controlledResourceEndpointEquiv split tr
  funext j
  obtain ⟨q,rfl⟩ := e.surjective j
  unfold controlledResourceReindex e
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rcases q with s | out
  · have he := (controlledResourceEndpointEquiv_apply split tr (.inl s)).trans (nativeControlledResourceRole_eq split tr s)
    rw [Sum.inr.inj he]
    exact nodeUseOriginalPads_measure split tr node member i K incoming
      (nativeUsePreGroupKeys split tr π z (originalNativeUseKeys (nodeUseOriginalPads tr (member node i) i K incoming)) (.controlled g))
      g (![0,0,1] g) (![1,2,2] g) s
  · have he := (controlledResourceEndpointEquiv_apply split tr (.inr out)).trans (controlledEndpointEquiv_output split tr out)
    rw [Sum.inr.inj he]
    exact (padComponents (Positions v)).apply_symm_apply _

end QSampVerif.TriorthogonalCCZ
