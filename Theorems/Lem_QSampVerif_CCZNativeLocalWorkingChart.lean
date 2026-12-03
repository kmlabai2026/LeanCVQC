import Theorems.Lem_QSampVerif_CCZNativeLocalUseBank
import Theorems.Lem_QSampVerif_CCZNativeUseWorking

set_option autoImplicit false
set_option maxRecDepth 4700
set_option maxHeartbeats 2100000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms CCZInjection TrapCode Distillation GardenHose

private theorem useBankResolved_eq_local (i : Fin 14) (r : UseBankPacket) :
    useBankResolved i r = nativeLocalBankResolve i r := by
  rcases r with r | (h | (g | l)) <;> rfl

/-- The actual selected eight-pair command in a relative bank reads the
current two working roles and the specified member's genuine auxiliary
endpoints in the native Bell pair order. -/
theorem nativeLocalUseRole_controlled (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (g : Fin 3) (p : Fin 8 × Bool) :
    nativeLocalUseRole split tracks selected i (cczUseControlCut g) (cczUseControlledRoleIndex g p) =
      match controlledEndpointEquiv split tracks (.inl p) with
      | .inl r => useBankWorkingRole selected (cczUseControlCut g).castSucc (nativeUseControlledWorkingSite g r)
      | .inr (.inl e) => .inr (.inr (.inl (g,((selected g,e.1),e.2))))
      | .inr (.inr r) => .inr (.inr (.inr (g,r))) := by
  apply nativeLocalBankResolve_injective i
  rw [nativeLocalUseRole_resolve,cczUseReadRole_controlled]
  rcases controlledEndpointEquiv split tracks (.inl p) with r | (e | r)
  · rw [← useBankResolved_eq_local]
    exact useWorkingRole_eq_active (fun _ => selected) i (cczUseControlCut g) (nativeUseControlledWorkingSite g r)
  · change Sum.inr (if selected g then CCZNodeAuxPacket.gadget i g ((true,e.1),e.2)
      else CCZNodeAuxPacket.gadget i g ((false,e.1),e.2)) =
        (Sum.inr (CCZNodeAuxPacket.gadget i g ((selected g,e.1),e.2)) : CCZResolvedUsePacket)
    cases selected g <;> rfl
  · change Sum.inr (if selected 0 then CCZNodeAuxPacket.lower i g r else CCZNodeAuxPacket.lower i g r) =
      (Sum.inr (CCZNodeAuxPacket.lower i g r) : CCZResolvedUsePacket)
    rw [ite_self]

/-- Place the current working register within an arbitrary full native
invocation bank. Earlier teleported addresses have been replaced. -/
noncomputable def nativeLocalWorkingPlace {v ambient : ℕ} (selected : Fin 3 → Bool) (s : Fin 11)
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient) :
    Fin (nativeUseWorkingCount s) × Fin (3*7^v) ↪ Fin ambient :=
  let e : Fin (nativeUseWorkingCount s) ↪ UseBankPacket :=
    ⟨useBankWorkingRole selected s,useBankWorkingRole_injective selected s⟩
  (((e.trans useBankPacketIndex.toEmbedding).prodMap (Function.Embedding.refl _)).trans place)

namespace CCZGlobalPreparationLayout

/-- The original Section 10 working placement is exactly the same local
register seen by the node-independent bank operator. -/
theorem useWorkingPlace_eq_local {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (s : Fin 11) : P.useWorkingPlace node member i s =
      nativeLocalWorkingPlace (member node i) s (P.useBankPlace node member i) := by
  apply Function.Embedding.ext
  rintro ⟨r,j⟩
  change P.place (node.useBankPacket member i (useBankWorkingRole (member node i) s r),j) =
    P.useBankPlace node member i (useBankPacketIndex (useBankWorkingRole (member node i) s r),j)
  rw [P.useBankPlace_packet]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
