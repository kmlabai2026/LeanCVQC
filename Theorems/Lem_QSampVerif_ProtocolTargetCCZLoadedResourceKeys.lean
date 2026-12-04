import Theorems.Lem_QSampVerif_ProtocolTargetCCZPreparedMembers
import Theorems.Lem_QSampVerif_CCZNativeBoundaryPadMatrices

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7800

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation TriorthogonalCCZ GardenHose
open scoped Classical

/-- The controlled bank prepared before any native read uses the
original selected member and two original lower zero packet keys.
Its keys are the same when the two running live pads change. -/
theorem targetCCZLoadedControlledResourceKeys {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (selected : Fin 3 → Bool)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) (b : UseDecodedRecord) (g : Fin 3) :
    let p := targetCCZOriginalUsePads tracks selected key
    let original := originalNativeUseKeys p
    let data := nativeControlledReadKeys split tracks (originalNativeUseAux p |>.2 g) original (![0,0,1] g) (![1,2,2] g)
    controlledResourceReindex split tracks (packetData data.1 data.2 ∘ Subtype.val)
      (fun j => original (useControlledEndpoint g j)) =
        Sum.elim (fun r : GadgetMemberEndpoint 2 => key (.inr (.gadget g ((selected g,r.1),r.2))))
          (fun j => key (.inr (.lower g j))) := by
  intro p original data
  let order : Fin 3 → Bool := fun _ => false
  have hOrder : orderedNativeUseMembers selected order = selected := by
    funext j
    simp only [orderedNativeUseMembers,order,Bool.xor_false]
  have h := (targetCCZOrderedPadTable_resource split tracks π selected order key b).2 g
  simp only [hOrder] at h
  let aux := literalUseReplayAux split tracks π p b
  have hData : (fun s : BellResourceSite (controlledInputSites split tracks) => packetData data.1 data.2 s.val) =
      (fun s : BellResourceSite (controlledInputSites split tracks) => packetData (aux.left g) (aux.right g) s.val) := by
    funext s
    change packetData data.1 data.2 s.val =
      packetData (nativeUseGroupMeasuredPads split tracks π b original (originalNativeUseAux p) (.controlled g)).1
        (nativeUseGroupMeasuredPads split tracks π b original (originalNativeUseAux p) (.controlled g)).2 s.val
    change packetData data.1 data.2 s.val =
      packetData (nativeControlledReadKeys split tracks (originalNativeUseAux p |>.2 g)
        (nativeUsePreGroupKeys split tracks π b original (.controlled g)) (![0,0,1] g) (![1,2,2] g)).1
        (nativeControlledReadKeys split tracks (originalNativeUseAux p |>.2 g)
          (nativeUsePreGroupKeys split tracks π b original (.controlled g)) (![0,0,1] g) (![1,2,2] g)).2 s.val
    exact nativeControlledReadKeys_resource_independent split tracks (originalNativeUseAux p |>.2 g)
      original (nativeUsePreGroupKeys split tracks π b original (.controlled g)) (![0,0,1] g) (![1,2,2] g) s
  change controlledResourceReindex split tracks (fun s => packetData data.1 data.2 s.val)
    (fun j => original (useControlledEndpoint g j)) = _
  rw [hData]
  change controlledResourceReindex split tracks (packetData (aux.left g) (aux.right g) ∘ Subtype.val) (aux.output g) = _
  rw [h]
  funext r
  rcases r with r | j
  · rcases r with ⟨a,s⟩
    rcases hs : selected g with _ | _ <;> simp only [targetCCZOrderedPadTable,Function.comp_apply,targetUseControlledPacket,
      Sum.elim_inl,targetUseMemberPacket,nativeUseMemberPacketPerm,Equiv.coe_fn_mk,order,hs] <;> rfl
  · rfl

end QSampVerif
