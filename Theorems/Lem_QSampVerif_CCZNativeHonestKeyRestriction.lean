import Theorems.Lem_QSampVerif_CCZNativeHonestReplayData

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1650000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection GardenHose

private theorem useWire_ne {a b : Fin 6} (h : a ≠ b) : useWire a ≠ useWire b :=
  fun he => h (Sum.inl.inj he)

private theorem useWire_ne_hadamard (a : Fin 6) (h : Fin 4) : useWire a ≠ useHadamardEndpoint h :=
  Sum.inl_ne_inr

private theorem useWire_ne_controlled (a : Fin 6) (g : Fin 3) (j : Fin 4) : useWire a ≠ useControlledEndpoint g j :=
  Sum.inl_ne_inr

/-- The live working-key CNOT is the restriction of the verifier's global
key permutation to its original working slots. -/
theorem registerCNOTKeys_useWire {v n : ℕ} (f : Fin n ↪ Fin 6) (a : Fin 2 ↪ Fin n)
    (p : NativeUseKeys v) :
    registerCNOTKeys a (p ∘ useWire ∘ f) =
      useCNOTKeys (f (a 0)) (f (a 1)) (fun h => (by decide : (0 : Fin 2) ≠ 1) (a.injective (f.injective h))) p ∘
        useWire ∘ f := by
  funext j
  by_cases hj : j ∈ Set.range a
  · obtain ⟨r,rfl⟩ := hj
    unfold registerCNOTKeys
    rw [selectedRegister_symm_used]
    fin_cases r
    · exact (useCNOTKeys_left _ _ _ p).symm
    · exact (useCNOTKeys_right _ _ _ p).symm
  · unfold registerCNOTKeys
    rw [selectedRegister_symm_unused a _ _ ⟨j,hj⟩]
    change p (useWire (f j)) = _
    apply Eq.symm
    refine useCNOTKeys_away _ _ _ p _ ?_ ?_
    · exact useWire_ne (fun h => hj ⟨0,(f.injective h).symm⟩)
    · exact useWire_ne (fun h => hj ⟨1,(f.injective h).symm⟩)

/-- A retained H recipient takes the fresh endpoint key and its decoded
frame at exactly the altered original working coordinate. -/
theorem registerHadamardKeys_useWire {v n : ℕ} (f : Fin n ↪ Fin 6) (a : Fin n)
    (π : Equiv.Perm (Positions v)) (g : Fin 4) (label : BellLabel) (p : NativeUseKeys v) :
    Function.update (p ∘ useWire ∘ f) a
      (absorbLogicalFrame π (p (useHadamardEndpoint g)) label.1 label.2) =
      useHKeys π (f a) g label p ∘ useWire ∘ f := by
  funext j
  by_cases h : j = a
  · subst j
    rw [Function.update_self]
    exact (useHKeys_live π (f a) g label p).symm
  · rw [Function.update_of_ne h]
    exact (useHKeys_away π (f a) g label p (useWire (f j)) (useWire_ne (fun he => h (f.injective he)))
      (useWire_ne_hadamard (f j) g)).symm

/-- Both controlled upper keys are the restrictions of the verifier's
literal controlled pad update, with off-site keys preserved. -/
theorem registerControlledKeys_useWire {v n : ℕ} (f : Fin n ↪ Fin 6) (a : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (g : Fin 3) (c : Bool) (label : Fin 8 → BellLabel) (p : NativeUseKeys v) :
    controlledRegisterKeys a split tr π (p ∘ useWire ∘ f) (fun j => p (useControlledEndpoint g j)) c label =
      useControlledCNOTKeys split tr π g (f (a 0)) (f (a 1)) c label p ∘ useWire ∘ f := by
  let h : f (a 0) ≠ f (a 1) := fun he => (by decide : (0 : Fin 2) ≠ 1) (a.injective (f.injective he))
  funext j
  by_cases hj : j ∈ Set.range a
  · obtain ⟨r,rfl⟩ := hj
    unfold controlledRegisterKeys
    rw [selectedRegister_symm_used]
    have hKey := useControlledCNOTKeys_live split tr π g (f (a 0)) (f (a 1)) h c label p
    fin_cases r
    · exact (congrArg Prod.fst hKey).symm
    · exact (congrArg Prod.snd hKey).symm
  · unfold controlledRegisterKeys
    rw [selectedRegister_symm_unused a _ _ ⟨j,hj⟩]
    change p (useWire (f j)) = _
    apply Eq.symm
    refine useControlledCNOTKeys_away split tr π g (f (a 0)) (f (a 1)) c label p _ ?_ ?_ ?_
    · exact useWire_ne (fun he => hj ⟨0,(f.injective he).symm⟩)
    · exact useWire_ne (fun he => hj ⟨1,(f.injective he).symm⟩)
    · exact useWire_ne_controlled (f j) g

/-- A decoded frame patch is the restriction of the corresponding global
verifier pad update. -/
theorem registerFrameKeys_useWire {v n : ℕ} (f : Fin n ↪ Fin 6) (a : Fin n)
    (π : Equiv.Perm (Positions v)) (x z : Bool) (p : NativeUseKeys v) :
    Function.update (p ∘ useWire ∘ f) a (absorbLogicalFrame π (p (useWire (f a))) x z) =
      usePauliKeys π (f a) x z p ∘ useWire ∘ f := by
  funext j
  by_cases h : j = a
  · subst j
    rw [Function.update_self]
    exact (usePauliKeys_at π (f a) x z p).symm
  · rw [Function.update_of_ne h]
    exact (usePauliKeys_away π (f a) x z p (useWire (f j)) (useWire_ne (fun he => h (f.injective he)))).symm

end QSampVerif.TriorthogonalCCZ
