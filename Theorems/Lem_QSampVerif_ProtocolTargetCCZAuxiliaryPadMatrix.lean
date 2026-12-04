import Theorems.Lem_QSampVerif_ProtocolTargetCCZLoadedInputChart
import Theorems.Lem_QSampVerif_ProtocolTargetCCZLoadedResourceKeys
import Theorems.Lem_QSampVerif_ProtocolTargetPacketPadProducts

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation TriorthogonalCCZ GardenHose
open scoped Classical Matrix Kronecker

private abbrev Tail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :=
  NativeUseResourceTail v split tracks 0 10

private theorem targetCCZResourceTailPad_byGate {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
    (a c : Tail v split tracks) :
    let A := targetCCZLoadedAuxByGate v split tracks a
    let C := targetCCZLoadedAuxByGate v split tracks c
    let M := nativeUseResourcePadMatrix v split tracks π p
    nativeUseResourceTailPadMatrix v split tracks π p 0 10 a c =
      (∏ g : Fin 4, M (.hadamard g) (A.1 g) (C.1 g)) *
        ∏ g : Fin 3, M (.controlled g) (A.2 g) (C.2 g) := by
  intro A C M
  let h (g : Fin 4) := M (.hadamard g) (A.1 g) (C.1 g)
  let d (g : Fin 3) := M (.controlled g) (A.2 g) (C.2 g)
  rcases a with ⟨a₀,u₀,a₁,c₀,a₂,u₁,c₁,u₂,c₂,a₃,u₃⟩
  rcases c with ⟨b₀,v₀,b₁,e₀,b₂,v₁,e₁,v₂,e₂,b₃,v₃⟩
  have h₀ : (u₀ : Unit) = v₀ := @Subsingleton.elim Unit inferInstance u₀ v₀
  have h₁ : (u₁ : Unit) = v₁ := @Subsingleton.elim Unit inferInstance u₁ v₁
  have h₂ : (u₂ : Unit) = v₂ := @Subsingleton.elim Unit inferInstance u₂ v₂
  have h₃ : (u₃ : Unit) = v₃ := @Subsingleton.elim Unit inferInstance u₃ v₃
  have hEmpty₀ : nativeUseResourcePadMatrix v split tracks π p (nativeUseLayerGroup 1) u₀ v₀ = 1 := by
    change M (.direct 0) u₀ v₀ = 1
    simp only [M,nativeUseResourcePadMatrix,Matrix.one_apply,h₀,if_true]
  have hEmpty₁ : nativeUseResourcePadMatrix v split tracks π p (nativeUseLayerGroup 5) u₁ v₁ = 1 := by
    change M (.direct 1) u₁ v₁ = 1
    simp only [M,nativeUseResourcePadMatrix,Matrix.one_apply,h₁,if_true]
  have hEmpty₂ : nativeUseResourcePadMatrix v split tracks π p (nativeUseLayerGroup 7) u₂ v₂ = 1 := by
    change M (.direct 2) u₂ v₂ = 1
    simp only [M,nativeUseResourcePadMatrix,Matrix.one_apply,h₂,if_true]
  change _ = (∏ g : Fin 4, h g) * ∏ g : Fin 3, d g
  simp only [nativeUseResourceTailPadMatrix,Matrix.kroneckerMap_apply,Fin.prod_univ_four,Fin.prod_univ_three,
    Nat.reduceAdd,hEmpty₀,hEmpty₁,hEmpty₂,Matrix.one_apply,h₃,if_true,one_mul,mul_one]
  change h 0 * (h 1 * (d 0 * (h 2 * (d 1 * (d 2 * h 3))))) = _
  ring

private theorem targetCCZControlledPad_ports {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (selected : Fin 3 → Bool)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) (b : UseDecodedRecord) (g : Fin 3)
    (a c : (NativeUseGroup.controlled g).resources v split tracks) :
    let p := targetCCZOriginalUsePads tracks selected key
    let ports := Sum.elim (fun u : GadgetMemberEndpoint 2 => key (.inr (.gadget g ((selected g,u.1),u.2))))
      (fun j => key (.inr (.lower g j)))
    nativeUseResourcePadMatrix v split tracks π p (.controlled g) a c =
      packetBankPadMatrix π ports (controlledResourceReindex split tracks a.1 a.2)
        (controlledResourceReindex split tracks c.1 c.2) := by
  intro p ports
  let data := nativeControlledReadKeys split tracks (originalNativeUseAux p |>.2 g) (originalNativeUseKeys p)
    (![0,0,1] g) (![1,2,2] g)
  let front (j : BellResourceSite (controlledInputSites split tracks)) := packetData data.1 data.2 j.val
  let back (j : Fin 4) := originalNativeUseKeys p (useControlledEndpoint g j)
  let E := controlledResourceEndpointEquiv split tracks
  let key₀ := Sum.elim front back
  have hKey : key₀ ∘ E.symm = ports := targetCCZLoadedControlledResourceKeys split tracks π selected key b g
  have hSplit := packetBankPadMatrix_tensor π key₀
  have hRel := packetBankPadMatrix_relabel E.symm π key₀
  rw [hKey] at hRel
  have hEntry := (congrArg (fun M => M a c) hSplit).symm
  have hReindex := congrArg (fun M => M (controlledResourceReindex split tracks a.1 a.2)
    (controlledResourceReindex split tracks c.1 c.2)) hRel
  change (packetBankPadMatrix π front ⊗ₖ packetBankPadMatrix π back) a c = _
  refine hEntry.trans ?_
  change packetBankPadMatrix π key₀ (Sum.elim a.1 a.2) (Sum.elim c.1 c.2) = _
  have hMove (q : (NativeUseGroup.controlled g).resources v split tracks) :
      controlledResourceReindex split tracks q.1 q.2 ∘ E = Sum.elim q.1 q.2 := by
    funext j
    simp only [controlledResourceReindex,Function.comp_apply,E,Equiv.symm_apply_apply]
  simpa only [Matrix.submatrix_apply,Equiv.symm_symm,hMove] using hReindex

private theorem targetCCZHadamardPad_ports {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (selected : Fin 3 → Bool)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) (g : Fin 4) :
    nativeUseResourcePadMatrix v split tracks π (targetCCZOriginalUsePads tracks selected key) (.hadamard g) =
      packetPairPadMatrix v π (key (.inr (.hadamard g 0))) (key (.inr (.hadamard g 1))) := by
  rw [nativeUseResourcePadMatrix,targetCCZOriginalUsePads_aux,targetCCZOriginalUsePads_keys]
  rfl

private theorem targetCCZAuxPacket_prod {S : Type*} [CommMonoid S]
    (F : TargetCCZAuxPacket → S) (selected : Fin 3 → Bool) :
    (∏ u, F u) =
      (∏ g : Fin 4, ∏ r : Fin 2, F (.hadamard g r)) *
        (∏ g : Fin 3, (∏ r : GadgetMemberEndpoint 2, F (.gadget g ((selected g,r.1),r.2))) *
          ∏ r : Fin 2, F (.lower g r)) *
        ∏ g : Fin 3, ∏ r : GadgetMemberEndpoint 2, F (.gadget g ((!(selected g),r.1),r.2)) := by
  have hGadget (g : Fin 3) :
      (∏ u : GadgetEndpoint 2, F (.gadget g u)) =
        (∏ r : GadgetMemberEndpoint 2, F (.gadget g ((selected g,r.1),r.2))) *
          ∏ r : GadgetMemberEndpoint 2, F (.gadget g ((!(selected g),r.1),r.2)) := by
    let E : GadgetEndpoint 2 ≃ Bool × GadgetMemberEndpoint 2 := Equiv.prodAssoc _ _ _
    rw [← Equiv.prod_comp E.symm (fun u => F (.gadget g u)),Fintype.prod_prod_type]
    rw [Fintype.prod_bool]
    cases selected g
    · simp only [Bool.not_false,E,Equiv.prodAssoc_symm_apply]
      ac_rfl
    · simp only [Bool.not_true,E,Equiv.prodAssoc_symm_apply]
  rw [← Equiv.prod_comp targetCCZAuxPacketEquiv.symm F]
  simp only [Fintype.prod_sum_type]
  change (∏ p : Fin 4 × Fin 2, F (.hadamard p.1 p.2)) *
    ((∏ p : Fin 3 × GadgetEndpoint 2, F (.gadget p.1 p.2)) * (∏ p : Fin 3 × Fin 2, F (.lower p.1 p.2))) = _
  rw [Fintype.prod_prod_type (fun p : Fin 4 × Fin 2 => F (.hadamard p.1 p.2)),
    Fintype.prod_prod_type (fun p : Fin 3 × GadgetEndpoint 2 => F (.gadget p.1 p.2)),
    Fintype.prod_prod_type (fun p : Fin 3 × Fin 2 => F (.lower p.1 p.2))]
  simp_rw [hGadget,Finset.prod_mul_distrib]
  ac_rfl

/-- The original independent CCZ ancillary pads, including every
unopened member endpoint, agree with the actual loaded native matrix. -/
theorem targetCCZLoadedAuxPad_matrix {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (selected : Fin 3 → Bool)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) (b : UseDecodedRecord) :
    let p := targetCCZOriginalUsePads tracks selected key
    let E := targetCCZLoadedAuxEquiv v split tracks selected
    let inactive := (packetBankPadMatrix π (fun g : Fin 3 × GadgetMemberEndpoint 2 =>
      key (.inr (.gadget g.1 ((!(selected g.1),g.2.1),g.2.2))))).submatrix
        (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm
    (packetBankPadMatrix π (key ∘ Sum.inr)).submatrix E.symm E.symm =
      nativeUseResourceTailPadMatrix v split tracks π p 0 10 ⊗ₖ inactive := by
  intro p E inactive
  ext a c
  let K (p : TargetCCZAuxPacket) (s t : Report v) :=
    if t = rawZIndex π (key (.inr p)) s then
      PauliBinary.sign ((key (.inr p)).z ⬝ᵥ (s+(key (.inr p)).x)) else 0
  let F (j : TargetCCZAuxPacket) := K j (E.symm a j) (E.symm c j)
  let A := targetCCZLoadedAuxByGate v split tracks a.1
  let C := targetCCZLoadedAuxByGate v split tracks c.1
  let M := nativeUseResourcePadMatrix v split tracks π p
  have hLeft : ((packetBankPadMatrix π (key ∘ Sum.inr)).submatrix E.symm E.symm) a c = ∏ j, F j :=
    packetBankPadMatrix_entry_prod π (key ∘ Sum.inr) (E.symm a) (E.symm c)
  have hHad (g : Fin 4) : (∏ r : Fin 2, F (.hadamard g r)) = M (.hadamard g) (A.1 g) (C.1 g) := by
    have h₁ (r : Fin 2) : E.symm a (.hadamard g r) = ![(A.1 g).1,(A.1 g).2] r :=
      targetCCZLoadedAuxEquiv_symm_hadamard v split tracks selected a g r
    have h₂ (r : Fin 2) : E.symm c (.hadamard g r) = ![(C.1 g).1,(C.1 g).2] r :=
      targetCCZLoadedAuxEquiv_symm_hadamard v split tracks selected c g r
    change _ = nativeUseResourcePadMatrix v split tracks π p (.hadamard g) (A.1 g) (C.1 g)
    rw [targetCCZHadamardPad_ports split tracks π selected key g]
    have hPair := congrArg (fun N => N (A.1 g) (C.1 g))
      (packetBankPadMatrix_pair π (fun r => key (.inr (.hadamard g r))))
    simp only [Matrix.submatrix_apply,packetBankPadMatrix_entry_prod] at hPair
    simpa only [F,K,h₁,h₂] using hPair
  have hControlled (g : Fin 3) :
      ((∏ r : GadgetMemberEndpoint 2, F (.gadget g ((selected g,r.1),r.2))) * ∏ r : Fin 2, F (.lower g r)) =
        M (.controlled g) (A.2 g) (C.2 g) := by
    let aPort := controlledResourceReindex split tracks (A.2 g).1 (A.2 g).2
    let cPort := controlledResourceReindex split tracks (C.2 g).1 (C.2 g).2
    have h₁a (r : GadgetMemberEndpoint 2) : E.symm a (.gadget g ((selected g,r.1),r.2)) = aPort (.inl r) := by
      simpa only [if_true] using targetCCZLoadedAuxEquiv_symm_gadget v split tracks selected a g (selected g) r
    have h₁c (r : GadgetMemberEndpoint 2) : E.symm c (.gadget g ((selected g,r.1),r.2)) = cPort (.inl r) := by
      simpa only [if_true] using targetCCZLoadedAuxEquiv_symm_gadget v split tracks selected c g (selected g) r
    have h₂a (r : Fin 2) : E.symm a (.lower g r) = aPort (.inr r) :=
      targetCCZLoadedAuxEquiv_symm_lower v split tracks selected a g r
    have h₂c (r : Fin 2) : E.symm c (.lower g r) = cPort (.inr r) :=
      targetCCZLoadedAuxEquiv_symm_lower v split tracks selected c g r
    have h := targetCCZControlledPad_ports split tracks π selected key b g (A.2 g) (C.2 g)
    change _ = M (.controlled g) (A.2 g) (C.2 g)
    rw [show M (.controlled g) (A.2 g) (C.2 g) = _ from h]
    simp only [packetBankPadMatrix_entry_prod,Fintype.prod_sum_type,F,K,h₁a,h₁c,h₂a,h₂c,Sum.elim_inl,Sum.elim_inr]
    rfl
  have hInactive :
      (∏ g : Fin 3, ∏ r : GadgetMemberEndpoint 2, F (.gadget g ((!(selected g),r.1),r.2))) = inactive a.2 c.2 := by
    have hNe (g : Fin 3) : (!(selected g)) ≠ selected g := by cases selected g <;> decide
    have h₁ (g : Fin 3) (r : GadgetMemberEndpoint 2) : E.symm a (.gadget g ((!(selected g),r.1),r.2)) = a.2 g r := by
      simpa only [if_neg (hNe g)] using targetCCZLoadedAuxEquiv_symm_gadget v split tracks selected a g (!(selected g)) r
    have h₂ (g : Fin 3) (r : GadgetMemberEndpoint 2) : E.symm c (.gadget g ((!(selected g),r.1),r.2)) = c.2 g r := by
      simpa only [if_neg (hNe g)] using targetCCZLoadedAuxEquiv_symm_gadget v split tracks selected c g (!(selected g)) r
    simp only [inactive,Matrix.submatrix_apply,packetBankPadMatrix_entry_prod,Fintype.prod_prod_type,F,K,h₁,h₂]
    rfl
  rw [hLeft,targetCCZAuxPacket_prod F selected]
  simp_rw [hHad,hControlled,hInactive]
  change _ = nativeUseResourceTailPadMatrix v split tracks π p 0 10 a.1 c.1 * inactive a.2 c.2
  rw [targetCCZResourceTailPad_byGate]

end QSampVerif
