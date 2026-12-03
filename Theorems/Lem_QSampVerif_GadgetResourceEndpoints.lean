import Theorems.Lem_QSampVerif_GadgetNativeResourceChart

set_option autoImplicit false

namespace QSampVerif.GardenHose

open TrapCode Distillation
open scoped Classical

abbrev NativeCNOTResourceEndpoint (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :=
  BellResourceSite (controlledInputSites split tracks) ⊕ Fin 4

/-- Embed a resource endpoint at its original physical packet location. -/
def includeResourceEndpoint (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    NativeCNOTResourceEndpoint split tracks → NativeControlledEndpoint
  | .inl q => .inl q.1
  | .inr j => .inr j

private noncomputable def nativeRoleSplit (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    Fin 2 ⊕ NativeCNOTResourceEndpoint split tracks ≃ NativeControlledEndpoint :=
  let sel := controlledInputSites split tracks
  let U := ((Equiv.ofInjective sel sel.injective).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl fun j => j ∈ Set.range sel)
  (Equiv.sumAssoc _ _ _).symm.trans (U.sumCongr (Equiv.refl _))

private theorem nativeRoleSplit_data (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 2) :
    nativeRoleSplit split tracks (.inl i) = .inl (controlledInputSites split tracks i) := rfl

private theorem nativeRoleSplit_resource (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (x : NativeCNOTResourceEndpoint split tracks) :
    nativeRoleSplit split tracks (.inr x) = includeResourceEndpoint split tracks x := by cases x <;> rfl

private def removeLeftGroup {A B C : Type*} (E : A ⊕ B ≃ A ⊕ C) (h : ∀ a, E (.inl a) = .inl a) (b : B) : C :=
  match he : E (.inr b) with
  | .inr c => c
  | .inl a => False.elim (Sum.inr_ne_inl (E.injective (he.trans (h a).symm)))

private theorem removeLeftGroup_apply {A B C : Type*} (E : A ⊕ B ≃ A ⊕ C)
    (h : ∀ a, E (.inl a) = .inl a) (b : B) : Sum.inr (removeLeftGroup E h b) = E (.inr b) := by
  unfold removeLeftGroup
  split
  · symm; assumption
  · rename_i a he
    exact (Sum.inr_ne_inl (E.injective (he.trans (h a).symm))).elim

private noncomputable def removeLeftEquiv {A B C : Type*} (E : A ⊕ B ≃ A ⊕ C)
    (h : ∀ a, E (.inl a) = .inl a) : B ≃ C :=
  Equiv.ofBijective (removeLeftGroup E h) ⟨fun x y he => Sum.inr.inj (E.injective
    ((removeLeftGroup_apply E h x).symm.trans ((congrArg Sum.inr he).trans (removeLeftGroup_apply E h y)))), by
    intro c
    obtain ⟨p,hp⟩ := E.surjective (Sum.inr c)
    rcases p with a | b
    · rw [h] at hp
      cases hp
    · exact ⟨b,Sum.inr.inj ((removeLeftGroup_apply E h b).trans hp)⟩⟩

private theorem nativeToOrdered_data (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (a : Fin 2) : ((nativeRoleSplit split tracks).trans (controlledEndpointEquiv split tracks)) (.inl a) = .inl a := by
  rw [Equiv.trans_apply,nativeRoleSplit_data,controlledEndpointEquiv_data]

/-- All 18 native resource endpoints excluding live data are exactly the 16
selected gadget endpoints plus the two original lower-track dummy blocks. -/
noncomputable def controlledResourceEndpointEquiv (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) : NativeCNOTResourceEndpoint split tracks ≃ GadgetMemberEndpoint 2 ⊕ Fin 2 :=
  removeLeftEquiv ((nativeRoleSplit split tracks).trans (controlledEndpointEquiv split tracks)) (nativeToOrdered_data split tracks)

theorem controlledResourceEndpointEquiv_apply (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (x : NativeCNOTResourceEndpoint split tracks) :
    Sum.inr (controlledResourceEndpointEquiv split tracks x) =
      controlledEndpointEquiv split tracks (includeResourceEndpoint split tracks x) := by
  change Sum.inr (removeLeftGroup ((nativeRoleSplit split tracks).trans (controlledEndpointEquiv split tracks))
    (nativeToOrdered_data split tracks) x) = _
  rw [removeLeftGroup_apply,Equiv.trans_apply,nativeRoleSplit_resource]

/-- Read a physical gadget or dummy endpoint from the original resource
packets, in the member layout used by the distillation theorem. -/
noncomputable def controlledResourceReindex {A : Type*} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (packets : BellResourceSite (controlledInputSites split tracks) → A)
    (out : Fin 4 → A) : GadgetMemberEndpoint 2 ⊕ Fin 2 → A :=
  Sum.elim packets out ∘ (controlledResourceEndpointEquiv split tracks).symm

end QSampVerif.GardenHose
