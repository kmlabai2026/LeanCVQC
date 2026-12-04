import Theorems.Lem_QSampVerif_ProtocolTargetInitialCipherProduct

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 15000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation TriorthogonalCCZ PauliBinary
open scoped Classical Matrix

private noncomputable def targetPacketPhase {v : ℕ} (p : Pad (Positions v)) (x : Report v) : ℂ :=
  PauliBinary.sign (p.z ⬝ᵥ (x+p.x))

private theorem targetCipherBasis_factor {v : ℕ} (π : Equiv.Perm (Positions v)) (p : Pad (Positions v))
    (b : Bool) (x : Report v) :
    cipherBasis v π p b x = targetPacketPhase p x * cipherBasis v (Equiv.refl _) ⟨0,0⟩ b (rawZIndex π p x) := by
  simp only [cipherBasis,encrypt,targetPacketPhase,rawZIndex,zero_dotProduct,PauliBinary.sign_zero,add_zero,Equiv.coe_refl,
    Function.comp_id,one_mul]

private theorem targetHadamardCipher_factor {v : ℕ} (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (x y : Report v) :
    encryptedHadamardResource v π p q x y = (targetPacketPhase p x * targetPacketPhase q y) *
      encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (rawZIndex π p x) (rawZIndex π q y) := by
  simp only [encryptedHadamardResource,encryptPair,targetPacketPhase,rawZIndex,PauliBinary.sign_add,zero_dotProduct,
    PauliBinary.sign_zero,add_zero,Equiv.coe_refl,Function.comp_id,one_mul]

private theorem targetIndexedCipher_factor {v : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (π : Equiv.Perm (Positions v)) (p : I → Pad (Positions v)) (φ : (I → Bool) → ℂ) (x : I → Report v) :
    indexedCipherColumn π p φ x = (∏ i, targetPacketPhase (p i) (x i)) *
      indexedCipherColumn (Equiv.refl _) (fun _ => ⟨0,0⟩) φ (fun i => rawZIndex π (p i) (x i)) := by
  unfold indexedCipherColumn
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← mul_assoc,← Finset.prod_mul_distrib]
  exact congrArg (· * φ b) (Finset.prod_congr rfl fun i _ => targetCipherBasis_factor π (p i) (b i) (x i))

noncomputable def targetCipherCCZAux {v : ℕ} (π : Equiv.Perm (Positions v))
    (p : UseBankAux → Pad (Positions v)) (x : UseBankAux → Report v) : ℂ :=
  targetCCZPreparedAuxColumn π (Sum.elim (fun _ => ⟨0,0⟩) p) (Sum.elim (fun _ => 0) x ∘ useBankPacketIndex.symm)

private def targetAuxHadamard (p : Fin 4 × Fin 2) : UseBankAux := .inl p
private def targetAuxLower (p : Fin 3 × Fin 2) : UseBankAux := .inr (.inr p)
private def targetAuxMember (g : Fin 3) (m : Bool) (p : GadgetMemberEndpoint 2) : UseBankAux :=
  .inr (.inl (g,((m,p.1),p.2)))

private theorem targetCipherCCZAux_grouped {v : ℕ} (π : Equiv.Perm (Positions v))
    (p : UseBankAux → Pad (Positions v)) (x : UseBankAux → Report v) :
    targetCipherCCZAux π p x =
      (∏ i : Fin 4, encryptedHadamardResource v π (p (targetAuxHadamard (i,0))) (p (targetAuxHadamard (i,1)))
        (x (targetAuxHadamard (i,0))) (x (targetAuxHadamard (i,1)))) *
      ∏ g : Fin 3, (∏ m : Bool, indexedCipherColumn π (p ∘ targetAuxMember g m) (decoratedRoutedMember m 0 1)
        (x ∘ targetAuxMember g m)) * ∏ r : Fin 2, cipherBasis v π (p (targetAuxLower (g,r))) false (x (targetAuxLower (g,r))) := by
  let pad := Sum.elim (fun _ : Fin 6 => (⟨0,0⟩ : Pad (Positions v))) p
  let basis := Sum.elim (fun _ : Fin 6 => (0 : Report v)) x ∘ useBankPacketIndex.symm
  have hKey (g : Fin 3) (m : Bool) : pad ∘ targetUseMemberPacket g m = p ∘ targetAuxMember g m := rfl
  have hBasis (g : Fin 3) (m : Bool) : basis ∘ useBankPacketIndex ∘ targetUseMemberPacket g m = x ∘ targetAuxMember g m := by
    funext r
    change Sum.elim _ x (useBankPacketIndex.symm (useBankPacketIndex (targetUseMemberPacket g m r))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  change targetCCZPreparedAuxColumn π pad basis = _
  unfold targetCCZPreparedAuxColumn
  simp only [hKey,hBasis]
  congr 1
  · apply Finset.prod_congr rfl
    intro g _
    simp only [pad,basis,Function.comp_apply,Equiv.symm_apply_apply]
    rfl
  · apply Finset.prod_congr rfl
    intro g _
    apply congrArg ((∏ member : Bool, indexedCipherColumn π (p ∘ targetAuxMember g member)
      (decoratedRoutedMember member 0 1) (x ∘ targetAuxMember g member)) * ·)
    apply Finset.prod_congr rfl
    intro r _
    simp only [pad,basis,Function.comp_apply,Equiv.symm_apply_apply]
    rfl

set_option maxHeartbeats 2100000 in
private theorem targetCipherCCZAux_factor {v : ℕ} (π : Equiv.Perm (Positions v))
    (p : UseBankAux → Pad (Positions v)) (x : UseBankAux → Report v) :
    targetCipherCCZAux π p x = (∏ i, targetPacketPhase (p i) (x i)) *
      targetCipherCCZAux (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun i => rawZIndex π (p i) (x i)) := by
  let phase (i : UseBankAux) := targetPacketPhase (p i) (x i)
  let y (i : UseBankAux) := rawZIndex π (p i) (x i)
  let hh := targetAuxHadamard
  let zz := targetAuxLower
  let gg := targetAuxMember
  have hPhase :
      (∏ i : UseBankAux, phase i) =
        (∏ i : Fin 4, phase (hh (i,0))*phase (hh (i,1))) *
        ∏ g : Fin 3, (∏ m : Bool, ∏ r : GadgetMemberEndpoint 2, phase (gg g m r)) * ∏ r : Fin 2, phase (zz (g,r)) := by
    have hBase : (∏ i : UseBankAux, phase i) =
        (∏ p : Fin 4 × Fin 2, phase (.inl p)) *
        ((∏ p : Fin 3 × GadgetEndpoint 2, phase (.inr (.inl p))) *
        (∏ p : Fin 3 × Fin 2, phase (.inr (.inr p)))) := by
      rw [Fintype.prod_sum_type phase]
      exact congrArg ((∏ p : Fin 4 × Fin 2, phase (.inl p)) * ·)
        (Fintype.prod_sum_type (fun p : (Fin 3 × GadgetEndpoint 2) ⊕ (Fin 3 × Fin 2) => phase (.inr p)))
    have hHF : (∏ p : Fin 4 × Fin 2, phase (.inl p)) =
        ∏ i : Fin 4, phase (hh (i,0))*phase (hh (i,1)) := by
      rw [Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun i _ => Fin.prod_univ_two _
    have hGF : (∏ p : Fin 3 × GadgetEndpoint 2, phase (.inr (.inl p))) =
        ∏ g : Fin 3, ∏ m : Bool, ∏ r : GadgetMemberEndpoint 2, phase (gg g m r) := by
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro g _
      let E : Bool × GadgetMemberEndpoint 2 ≃ GadgetEndpoint 2 := (Equiv.prodAssoc Bool (GadgetMemberSlot 2) (Fin 2)).symm
      have he := E.prod_comp (fun r => phase (.inr (.inl (g,r))))
      rw [Fintype.prod_prod_type] at he
      exact he.symm
    have hZF : (∏ p : Fin 3 × Fin 2, phase (.inr (.inr p))) = ∏ g : Fin 3, ∏ r : Fin 2, phase (zz (g,r)) :=
      Fintype.prod_prod_type _
    rw [hBase,hHF,hGF,hZF]
    exact congrArg ((∏ i : Fin 4, phase (hh (i,0))*phase (hh (i,1))) * ·) (Finset.prod_mul_distrib.symm)
  have hLeft := targetCipherCCZAux_grouped π p x
  have hRight := targetCipherCCZAux_grouped (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) y
  change targetCipherCCZAux π p x = (∏ i, phase i) * targetCipherCCZAux (Equiv.refl _) (fun _ => ⟨0,0⟩) y
  rw [hLeft,hRight,hPhase]
  have hH :
      (∏ i : Fin 4, encryptedHadamardResource v π (p (hh (i,0))) (p (hh (i,1))) (x (hh (i,0))) (x (hh (i,1)))) =
        (∏ i : Fin 4, phase (hh (i,0))*phase (hh (i,1))) *
        ∏ i : Fin 4, encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (y (hh (i,0))) (y (hh (i,1))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ =>
      targetHadamardCipher_factor π (p (hh (i,0))) (p (hh (i,1))) (x (hh (i,0))) (x (hh (i,1)))
  have hG (g : Fin 3) :
      (∏ m : Bool, indexedCipherColumn π (p ∘ gg g m) (decoratedRoutedMember m 0 1) (x ∘ gg g m)) =
        (∏ m : Bool, ∏ r : GadgetMemberEndpoint 2, phase (gg g m r)) *
          ∏ m : Bool, indexedCipherColumn (Equiv.refl _) (fun _ => ⟨0,0⟩)
            (decoratedRoutedMember m 0 1) (y ∘ gg g m) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun m _ =>
      targetIndexedCipher_factor π (p ∘ gg g m) (decoratedRoutedMember m 0 1) (x ∘ gg g m)
  have hZ (g : Fin 3) :
      (∏ r : Fin 2, cipherBasis v π (p (zz (g,r))) false (x (zz (g,r)))) =
        (∏ r : Fin 2, phase (zz (g,r))) *
        ∏ r : Fin 2, cipherBasis v (Equiv.refl _) ⟨0,0⟩ false (y (zz (g,r))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ => targetCipherBasis_factor π (p (zz (g,r))) false (x (zz (g,r)))
  rw [hH]
  conv_lhs =>
    enter [2,2,g]
    rw [hG g,hZ g]
  simp only [Finset.prod_mul_distrib]
  ac_rfl

/-- The clear CCZ auxiliary tensor receives exactly the physical pads
of the original H, decorated CNOT and lower-zero resource packets. -/
theorem targetClearCCZAux_padProduct {v : ℕ} (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (p : TargetCCZAuxPacket → Pad (Positions v)) (x : TargetCCZAuxPacket → Report v) :
    (packetBankPadMatrix π p *ᵥ targetClearCCZAux order) x =
      targetCipherCCZAux π (p ∘ targetCCZFreshAuxRole order) (x ∘ targetCCZFreshAuxRole order) := by
  rw [packetBankPadMatrix_mulVec]
  change (∏ i, targetPacketPhase (p i) (x i)) *
    targetClearCCZAux order (fun i => rawZIndex π (p i) (x i)) = _
  rw [targetCipherCCZAux_factor]
  let E := targetCCZFreshAuxRoleEquiv order
  have h : (∏ i, targetPacketPhase (p (E i)) (x (E i))) = ∏ i, targetPacketPhase (p i) (x i) :=
    E.prod_comp (fun i => targetPacketPhase (p i) (x i))
  change _ = (∏ i, targetPacketPhase (p (E i)) (x (E i))) * _
  rw [h]
  rfl

/-- The physical supplied CCZ column is the selected verified magic
triple times the same original prepared H, CNOT and zero auxiliaries. -/
theorem targetCCZGateFreshPad_originalColumn {v : ℕ} (π : Equiv.Perm (Positions v))
    (p : TargetCCZPhysicalFreshPads v) (order : Fin 3 → Bool) (x : TargetCCZGateFreshBasis v) :
    (targetCCZGateFreshPad π p *ᵥ targetClearCCZFresh order) x =
      authenticatedMagicColumn π (padComponents _ ∘ p.1) x.1 *
      targetCipherCCZAux π ((padComponents _ ∘ p.2) ∘ targetCCZFreshAuxRole order) (x.2 ∘ targetCCZFreshAuxRole order) := by
  rw [targetCCZGateFreshPad_clear_product,targetClearCCZAux_padProduct]

end QSampVerif
