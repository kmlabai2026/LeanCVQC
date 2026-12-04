import Theorems.Lem_QSampVerif_ProtocolTargetClearFresh
import Theorems.Lem_QSampVerif_CCZNativeClearState

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TargetClearResourceComponents

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation TriorthogonalCCZ GardenHose PauliBinary
open scoped Classical

private abbrev Tail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :=
  NativeUseResourceTail v split tracks 0 10

theorem targetClearResourceTail_product (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (a : Tail v split tracks) :
    let byGate := targetCCZLoadedAuxByGate v split tracks a
    nativeUseClearResourceTail v split tracks b 0 10 a =
      (∏ g : Fin 4, nativeUseClearResource v split tracks b (.hadamard g) (byGate.1 g)) *
      ∏ g : Fin 3, nativeUseClearResource v split tracks b (.controlled g) (byGate.2 g) := by
  intro byGate
  obtain ⟨h₀,u₀,h₁,c₀,h₂,u₁,c₁,u₂,c₂,h₃,u₃⟩ := a
  cases u₀; cases u₁; cases u₂; cases u₃
  rw [Fin.prod_univ_four,Fin.prod_univ_three]
  have hH₀ : byGate.1 0 = h₀ := rfl
  have hH₁ : byGate.1 1 = h₁ := rfl
  have hH₂ : byGate.1 2 = h₂ := rfl
  have hH₃ : byGate.1 3 = h₃ := rfl
  have hC₀ : byGate.2 0 = c₀ := rfl
  have hC₁ : byGate.2 1 = c₁ := rfl
  have hC₂ : byGate.2 2 = c₂ := rfl
  rw [hH₀,hH₁,hH₂,hH₃,hC₀,hC₁,hC₂]
  simp only [nativeUseClearResourceTail]
  change nativeUseClearResource v split tracks b (.hadamard 0) h₀ * (1 *
    (nativeUseClearResource v split tracks b (.hadamard 1) h₁ *
    (nativeUseClearResource v split tracks b (.controlled 0) c₀ *
    (nativeUseClearResource v split tracks b (.hadamard 2) h₂ * (1 *
    (nativeUseClearResource v split tracks b (.controlled 1) c₁ * (1 *
    (nativeUseClearResource v split tracks b (.controlled 2) c₂ *
    (nativeUseClearResource v split tracks b (.hadamard 3) h₃ * 1))))))))) =
    (nativeUseClearResource v split tracks b (.hadamard 0) h₀ *
      nativeUseClearResource v split tracks b (.hadamard 1) h₁ *
      nativeUseClearResource v split tracks b (.hadamard 2) h₂ *
      nativeUseClearResource v split tracks b (.hadamard 3) h₃) *
      (nativeUseClearResource v split tracks b (.controlled 0) c₀ *
        nativeUseClearResource v split tracks b (.controlled 1) c₁ *
        nativeUseClearResource v split tracks b (.controlled 2) c₂)
  simp only [one_mul,mul_one]
  ac_rfl

theorem targetClearControlledResource_product (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (g : Fin 3)
    (a : (NativeUseGroup.controlled g).resources v split tracks) :
    let word := controlledResourceReindex split tracks a.1 a.2
    nativeUseClearResource v split tracks b (.controlled g) a =
      indexedCipherColumn (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩)
        (decoratedRoutedMember (useDecodedBit b.2.2 g) 0 1) (word ∘ Sum.inl) *
      ∏ s : Fin 2, cipherBasis v (Equiv.refl _) ⟨0,0⟩ false (word (.inr s)) := by
  intro word
  let π := Equiv.refl (Positions v)
  let zero : Pad (Positions v) := ⟨0,0⟩
  let c := useDecodedBit b.2.2 g
  change controlledResourceCipher split tracks π (fun _ => zero) (fun _ => zero) (fun _ => zero) c a.1 a.2 = _
  rw [controlledResourceCipher_selected_member]
  have hKey : controlledResourceReindex split tracks (packetData (fun _ => zero) (fun _ => zero) ∘ Subtype.val)
      (fun _ => zero) = fun _ => zero := by
    funext i
    unfold controlledResourceReindex
    rw [Function.comp_apply]
    rcases (controlledResourceEndpointEquiv split tracks).symm i with r | r
    · simp [packetData]
    · rfl
  rw [hKey,← indexedCipherColumn_decoratedRoutedMember c (0 : Fin 2) 1 (by decide)]
  congr 1
  have hz (x : Qubits 2) : (bitsEquiv 2).symm x = 0 ↔ x = fun _ => false := by
    constructor
    · intro h
      exact (bitsEquiv 2).symm.injective (h.trans rfl)
    · rintro rfl
      rfl
  unfold indexedCipherColumn cnotLowerTrack
  simp only [hz,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rfl

theorem selectTwoMemberProduct {A : Type*} (f : Bool → A → ℂ) (c : Bool) (yes no : A) (s : ℂ) :
    (∏ b : Bool, f b (if b = c then yes else no)) * s = (f c yes * s) * f (!c) no := by
  rw [Fintype.prod_bool]
  cases c <;> simp only [reduceCtorEq,if_true,if_false,Bool.not_false,Bool.not_true] <;> ac_rfl

theorem nativeLoadedAux_hadamard (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (order : Fin 3 → Bool) (b : UseDecodedRecord)
    (x : Tail v split tracks × (Fin 3 → GadgetMemberEndpoint 2 → Report v))
    (bank : TargetCCZAuxPacket → Report v) :
    let chosen := useDecodedBit b.2.2
    let selected := orderedNativeUseMembers chosen order
    let E := targetCCZLoadedAuxEquiv v split tracks selected
    let active := targetCCZLoadedAuxByGate v split tracks x.1
    let A := Sum.elim (fun _ : Fin 6 => (0 : Report v)) (bank ∘ targetCCZFreshAuxRole order) ∘ useBankPacketIndex.symm
    let _ctrl (g : Fin 3) := controlledResourceReindex split tracks (active.2 g).1 (active.2 g).2
    E.symm x = bank →
    (∀ (g : Fin 4) (r : Fin 2), A (useBankPacketIndex (.inr (.inl (g,r)))) = ![(active.1 g).1,(active.1 g).2] r) := by
  intro chosen selected E active A ctrl hBank g r
  simp only [A,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr,targetCCZFreshAuxRole]
  have h := targetCCZLoadedAuxEquiv_symm_hadamard v split tracks selected x g r
  change E.symm x (.hadamard g r) = ![(active.1 g).1,(active.1 g).2] r at h
  rwa [hBank] at h

theorem nativeLoadedAux_member (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (order : Fin 3 → Bool) (b : UseDecodedRecord)
    (x : Tail v split tracks × (Fin 3 → GadgetMemberEndpoint 2 → Report v))
    (bank : TargetCCZAuxPacket → Report v) :
    let chosen := useDecodedBit b.2.2
    let selected := orderedNativeUseMembers chosen order
    let E := targetCCZLoadedAuxEquiv v split tracks selected
    let active := targetCCZLoadedAuxByGate v split tracks x.1
    let A := Sum.elim (fun _ : Fin 6 => (0 : Report v)) (bank ∘ targetCCZFreshAuxRole order) ∘ useBankPacketIndex.symm
    let ctrl (g : Fin 3) := controlledResourceReindex split tracks (active.2 g).1 (active.2 g).2
    E.symm x = bank →
    (∀ (g : Fin 3) (c : Bool), A ∘ useBankPacketIndex ∘ targetUseMemberPacket g c =
      if c = chosen g then ctrl g ∘ Sum.inl else x.2 g) := by
  intro chosen selected E active A ctrl hBank g c
  funext r
  simp only [A,Function.comp_apply,Equiv.symm_apply_apply,targetUseMemberPacket,Sum.elim_inr,targetCCZFreshAuxRole]
  have h := targetCCZLoadedAuxEquiv_symm_gadget v split tracks selected x g (xor c (order g)) r
  change E.symm x (.gadget g ((xor c (order g),r.1),r.2)) =
    if xor c (order g) = selected g then ctrl g (.inl r) else x.2 g r at h
  rw [hBank] at h
  rw [h]
  by_cases h : c = chosen g
  · simp only [h,selected,orderedNativeUseMembers,if_true]
    rfl
  · have h' : xor c (order g) ≠ selected g := by
      intro he
      apply h
      have hTwice (u o : Bool) : xor (xor u o) o = u := by cases u <;> cases o <;> rfl
      have he' := congrArg (fun u => xor u (order g)) he
      change xor (xor c (order g)) (order g) = xor (xor (chosen g) (order g)) (order g) at he'
      rwa [hTwice,hTwice] at he'
    simp only [if_neg h',if_neg h]

theorem nativeLoadedAux_lower (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (order : Fin 3 → Bool) (b : UseDecodedRecord)
    (x : Tail v split tracks × (Fin 3 → GadgetMemberEndpoint 2 → Report v))
    (bank : TargetCCZAuxPacket → Report v) :
    let chosen := useDecodedBit b.2.2
    let selected := orderedNativeUseMembers chosen order
    let E := targetCCZLoadedAuxEquiv v split tracks selected
    let active := targetCCZLoadedAuxByGate v split tracks x.1
    let A := Sum.elim (fun _ : Fin 6 => (0 : Report v)) (bank ∘ targetCCZFreshAuxRole order) ∘ useBankPacketIndex.symm
    let ctrl (g : Fin 3) := controlledResourceReindex split tracks (active.2 g).1 (active.2 g).2
    E.symm x = bank →
    (∀ (g : Fin 3) (r : Fin 2), A (useBankPacketIndex (targetUseLowerPacket g r)) = ctrl g (.inr r)) := by
  intro chosen selected E active A ctrl hBank g r
  simp only [A,Function.comp_apply,Equiv.symm_apply_apply,targetUseLowerPacket,Sum.elim_inr,targetCCZFreshAuxRole]
  have h := targetCCZLoadedAuxEquiv_symm_lower v split tracks selected x g r
  change E.symm x (.lower g r) = ctrl g (.inr r) at h
  rwa [hBank] at h

theorem targetClearCCZAux_compactProduct (v : ℕ) (order : Fin 3 → Bool)
    (bank : TargetCCZAuxPacket → Report v) (h : Fin 4 → BellRecord v)
    (m : Fin 3 → Bool → GadgetMemberEndpoint 2 → Report v) (z : Fin 3 → Fin 2 → Report v)
    (hH : ∀ (g : Fin 4) (r : Fin 2), bank (.hadamard g r) = ![(h g).1,(h g).2] r)
    (hM : ∀ (g : Fin 3) (c : Bool) (x : GadgetMemberEndpoint 2),
      bank (.gadget g ((xor c (order g),x.1),x.2)) = m g c x)
    (hZ : ∀ (g : Fin 3) (s : Fin 2), bank (.lower g s) = z g s) :
    let π := Equiv.refl (Positions v)
    let p : Pad (Positions v) := ⟨0,0⟩
    targetClearCCZAux order bank =
      (∏ g : Fin 4, encryptedHadamardResource v π p p (h g).1 (h g).2) *
        ∏ g : Fin 3, (∏ c : Bool, indexedCipherColumn π (fun _ => p) (decoratedRoutedMember c 0 1) (m g c)) *
          ∏ s : Fin 2, cipherBasis v π p false (z g s) := by
  intro π p
  unfold targetClearCCZAux targetCCZPreparedAuxColumn
  simp only [Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr,targetCCZFreshAuxRole,targetUseLowerPacket]
  have hWord (g : Fin 3) (c : Bool) :
      (Sum.elim (fun _ => 0) (bank ∘ targetCCZFreshAuxRole order) ∘ useBankPacketIndex.symm) ∘
        useBankPacketIndex ∘ targetUseMemberPacket g c = m g c := by
    funext x
    simp only [Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr,targetUseMemberPacket,targetCCZFreshAuxRole,hM]
  simp only [hH,hWord,hZ,Matrix.cons_val_zero,Matrix.cons_val_one]
  rfl

theorem targetLoadedAux_mulProducts (a p q : ℂ) (f g h : Fin 3 → ℂ)
    (hp : p = a * ∏ j, g j) (hq : q = ∏ j, h j) (hf : ∀ j, f j = g j * h j) :
    a * (∏ j, f j) = p * q := by
  rw [hp,hq,Finset.prod_congr rfl (fun j _ => hf j),Finset.prod_mul_distrib,mul_assoc]

end QSampVerif.TargetClearResourceComponents
