import Theorems.Lem_QSampVerif_CCZNativeBoundaryKeys

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open TrapCode GardenHose Distillation

/-- The physical data-coordinate mask of an unpadded logical frame. -/
def clearFramePad (v : ℕ) (f : Bool × Bool) : Pad (Positions v) :=
  ⟨dataMask f.1,dataMask f.2⟩

theorem clearFramePad_zero (v : ℕ) : clearFramePad v (false,false) = ⟨0,0⟩ := by
  have h : dataMask (ι := Fin (7^v)) false = 0 := by funext i; simp [dataMask]
  simp [clearFramePad,h]

private theorem clearFramePad_absorb (v : ℕ) (f : Bool × Bool) :
    clearFramePad v f = absorbLogicalFrame (Equiv.refl _) ⟨0,0⟩ f.1 f.2 := by
  simp [clearFramePad, absorbLogicalFrame, logicalPhysicalMask]

/-- Endpoint keys for an initially clear controlled resource after its actual
two Bell layers. -/
def controlledFrameDecodedKeys (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (c : Fin 3) : Fin 4 → Pad (Positions v) :=
  let i := layerReports tr (splitLayerLabels split (b.2.1 c)).1
  let j := layerReports tr (splitLayerLabels split (b.2.1 c)).2
  updateOutputKeys tr (Equiv.refl _) (fun _ => ⟨0,0⟩)
    (gadgetOutputFrames cnotFrameUpdate (useDecodedBit b.2.2 c) i j)

/-- Physical lower keys of a clear controlled resource after decoding. -/
def controlledFrameLowerKeys (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (c : Fin 3) : Fin 2 → Pad (Positions v) :=
  trackKeys tr (controlledFrameDecodedKeys v split tr b c) true

private theorem controlledFrameLower_at (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (c : Fin 3) (j : Fin 2) :
    controlledFrameLowerKeys v split tr b c j = clearFramePad v (nativeUseControlledFrame split tr b c true j) := by
  rw [clearFramePad_absorb]
  exact absorb_nativeUseControlledFrame split tr (Equiv.refl _) b c true (fun _ => ⟨0,0⟩) j

private theorem controlledFrameUpper_used (v : ℕ) {n : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (select : Fin 2 ↪ Fin n) (c : Fin 3) (j : Fin 2) :
    controlledRegisterKeys (v := v) select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (useDecodedBit b.2.2 c) (b.2.1 c) (select j) = clearFramePad v (nativeUseControlledFrame split tr b c false j) := by
  rw [controlledRegisterKeys, selectedRegister_symm_used, clearFramePad_absorb]
  exact absorb_nativeUseControlledFrame split tr (Equiv.refl _) b c false (fun _ => ⟨0,0⟩) j

theorem controlledFrameUpper_unused (v : ℕ) {n : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (select : Fin 2 ↪ Fin n) (c : Fin 3)
    (j : Fin n) (hj : j ∉ Set.range select) :
    controlledRegisterKeys (v := v) select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (useDecodedBit b.2.2 c) (b.2.1 c) j = (⟨0,0⟩ : Pad (Positions v)) := by
  exact selectedRegister_symm_unused select _ _ ⟨j,hj⟩

/-- The first clear controlled correction matches the decoded upper frame exactly. -/
theorem nativeUseFirstControlled_workFrameKeys (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) :
    let select := useAddressPair (0 : Fin 5) 1 (by decide)
    let k := controlledRegisterKeys (v := v) select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (useDecodedBit b.2.2 0) (b.2.1 0)
    (fun j : Fin 5 => clearFramePad v (nativeUseWorkingFrame split tr b 3 j)) =
      k := by
  dsimp only
  let select := useAddressPair (0 : Fin 5) 1 (by decide)
  let k := controlledRegisterKeys (v := v) select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
    (useDecodedBit b.2.2 0) (b.2.1 0)
  funext j
  fin_cases j
  · exact (controlledFrameUpper_used v split tr b select 0 0).symm
  · exact (controlledFrameUpper_used v split tr b select 0 1).symm
  · have h : clearFramePad v (false,false) = k 2 :=
      (clearFramePad_zero v).trans ((controlledFrameUpper_unused v split tr b select 0 2
        (by rintro ⟨i, hi⟩; fin_cases i <;> cases hi)).symm)
    exact h
  · have h : clearFramePad v (false,false) = k 3 :=
      (clearFramePad_zero v).trans ((controlledFrameUpper_unused v split tr b select 0 3
        (by rintro ⟨i, hi⟩; fin_cases i <;> cases hi)).symm)
    exact h
  · have h : clearFramePad v (false,false) = k 4 :=
      (clearFramePad_zero v).trans ((controlledFrameUpper_unused v split tr b select 0 4
        (by rintro ⟨i, hi⟩; fin_cases i <;> cases hi)).symm)
    exact h

/-- The second clear controlled correction matches the decoded upper frame and the following logical X exactly. -/
theorem nativeUseSecondControlled_workFrameKeys (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) :
    let select := useAddressPair (0 : Fin 4) 2 (by decide)
    let k := controlledRegisterKeys (v := v) select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (useDecodedBit b.2.2 1) (b.2.1 1)
    (fun j : Fin 4 => clearFramePad v (nativeUseWorkingFrame split tr b 6 j)) =
      Function.update k 1 (clearFramePad v (useDecodedBit b.2.2 1,false)) := by
  dsimp only
  let select := useAddressPair (0 : Fin 4) 2 (by decide)
  let k := controlledRegisterKeys (v := v) select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
    (useDecodedBit b.2.2 1) (b.2.1 1)
  let p := clearFramePad v (useDecodedBit b.2.2 1,false)
  funext j
  fin_cases j
  · exact (controlledFrameUpper_used v split tr b select 1 0).symm.trans
      ((Function.update_of_ne (show (0 : Fin 4) ≠ 1 by decide) p k).symm)
  · exact (Function.update_self (1 : Fin 4) p k).symm
  · exact (controlledFrameUpper_used v split tr b select 1 1).symm.trans
      ((Function.update_of_ne (show (2 : Fin 4) ≠ 1 by decide) p k).symm)
  · have h : clearFramePad v (false,false) = k 3 :=
      (clearFramePad_zero v).trans ((controlledFrameUpper_unused v split tr b select 1 3
        (by rintro ⟨i, hi⟩; fin_cases i <;> cases hi)).symm)
    exact h.trans ((Function.update_of_ne (show (3 : Fin 4) ≠ 1 by decide) p k).symm)

/-- The third clear controlled correction matches the decoded upper frame and the following logical X exactly. -/
theorem nativeUseThirdControlled_workFrameKeys (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) :
    let select := useAddressPair (1 : Fin 3) 2 (by decide)
    let k := controlledRegisterKeys (v := v) select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (useDecodedBit b.2.2 2) (b.2.1 2)
    (fun j : Fin 3 => clearFramePad v (nativeUseWorkingFrame split tr b 8 j)) =
      Function.update k 0 (clearFramePad v (useDecodedBit b.2.2 2,false)) := by
  dsimp only
  let select := useAddressPair (1 : Fin 3) 2 (by decide)
  let k := controlledRegisterKeys (v := v) select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
    (useDecodedBit b.2.2 2) (b.2.1 2)
  let p := clearFramePad v (useDecodedBit b.2.2 2,false)
  funext j
  fin_cases j
  · exact (Function.update_self (0 : Fin 3) p k).symm
  · exact (controlledFrameUpper_used v split tr b select 2 0).symm.trans
      ((Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide) p k).symm)
  · exact (controlledFrameUpper_used v split tr b select 2 1).symm.trans
      ((Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide) p k).symm)

/-- The first lower frame acts on the two newly retired packets in their
literal order and leaves every earlier lower packet untouched. -/
theorem nativeUseFirstControlled_lowerFrameKeys (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) :
    (fun j : Fin (0+2) => clearFramePad v (nativeUseLowerFrame split tr b 3 j)) =
      Fin.append (fun _ : Fin 0 => ⟨0,0⟩)
        (controlledFrameLowerKeys v split tr b 0) := by
  funext j
  fin_cases j
  · change clearFramePad v (nativeUseControlledFrame split tr b 0 true 0) =
      Fin.append (fun _ : Fin 0 => ⟨0,0⟩) (controlledFrameLowerKeys v split tr b 0) (Fin.natAdd 0 (0 : Fin 2))
    rw [Fin.append_right]
    exact (controlledFrameLower_at v split tr b 0 0).symm
  · change clearFramePad v (nativeUseControlledFrame split tr b 0 true 1) =
      Fin.append (fun _ : Fin 0 => ⟨0,0⟩) (controlledFrameLowerKeys v split tr b 0) (Fin.natAdd 0 (1 : Fin 2))
    rw [Fin.append_right]
    exact (controlledFrameLower_at v split tr b 0 1).symm


/-- The second lower frame acts on the two newly retired packets in their
literal order and leaves every earlier lower packet untouched. -/
theorem nativeUseSecondControlled_lowerFrameKeys (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) :
    (fun j : Fin (2+2) => clearFramePad v (nativeUseLowerFrame split tr b 6 j)) =
      Fin.append (fun _ : Fin 2 => ⟨0,0⟩)
        (controlledFrameLowerKeys v split tr b 1) := by
  funext j
  fin_cases j
  · change clearFramePad v (false,false) = Fin.append (fun _ : Fin 2 => ⟨0,0⟩)
       (controlledFrameLowerKeys v split tr b 1) (Fin.castAdd 2 (0 : Fin 2))
    rw [Fin.append_left, clearFramePad_zero]
  · change clearFramePad v (false,false) = Fin.append (fun _ : Fin 2 => ⟨0,0⟩)
       (controlledFrameLowerKeys v split tr b 1) (Fin.castAdd 2 (1 : Fin 2))
    rw [Fin.append_left, clearFramePad_zero]
  · change clearFramePad v (nativeUseControlledFrame split tr b 1 true 0) =
      Fin.append (fun _ : Fin 2 => ⟨0,0⟩) (controlledFrameLowerKeys v split tr b 1) (Fin.natAdd 2 (0 : Fin 2))
    rw [Fin.append_right]
    exact (controlledFrameLower_at v split tr b 1 0).symm
  · change clearFramePad v (nativeUseControlledFrame split tr b 1 true 1) =
      Fin.append (fun _ : Fin 2 => ⟨0,0⟩) (controlledFrameLowerKeys v split tr b 1) (Fin.natAdd 2 (1 : Fin 2))
    rw [Fin.append_right]
    exact (controlledFrameLower_at v split tr b 1 1).symm


/-- The third lower frame acts on the two newly retired packets in their
literal order and leaves every earlier lower packet untouched. -/
theorem nativeUseThirdControlled_lowerFrameKeys (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) :
    (fun j : Fin (4+2) => clearFramePad v (nativeUseLowerFrame split tr b 8 j)) =
      Fin.append (fun _ : Fin 4 => ⟨0,0⟩)
        (controlledFrameLowerKeys v split tr b 2) := by
  funext j
  fin_cases j
  · change clearFramePad v (false,false) = Fin.append (fun _ : Fin 4 => ⟨0,0⟩)
       (controlledFrameLowerKeys v split tr b 2) (Fin.castAdd 2 (0 : Fin 4))
    rw [Fin.append_left, clearFramePad_zero]
  · change clearFramePad v (false,false) = Fin.append (fun _ : Fin 4 => ⟨0,0⟩)
       (controlledFrameLowerKeys v split tr b 2) (Fin.castAdd 2 (1 : Fin 4))
    rw [Fin.append_left, clearFramePad_zero]
  · change clearFramePad v (false,false) = Fin.append (fun _ : Fin 4 => ⟨0,0⟩)
       (controlledFrameLowerKeys v split tr b 2) (Fin.castAdd 2 (2 : Fin 4))
    rw [Fin.append_left, clearFramePad_zero]
  · change clearFramePad v (false,false) = Fin.append (fun _ : Fin 4 => ⟨0,0⟩)
       (controlledFrameLowerKeys v split tr b 2) (Fin.castAdd 2 (3 : Fin 4))
    rw [Fin.append_left, clearFramePad_zero]
  · change clearFramePad v (nativeUseControlledFrame split tr b 2 true 0) =
      Fin.append (fun _ : Fin 4 => ⟨0,0⟩) (controlledFrameLowerKeys v split tr b 2) (Fin.natAdd 4 (0 : Fin 2))
    rw [Fin.append_right]
    exact (controlledFrameLower_at v split tr b 2 0).symm
  · change clearFramePad v (nativeUseControlledFrame split tr b 2 true 1) =
      Fin.append (fun _ : Fin 4 => ⟨0,0⟩) (controlledFrameLowerKeys v split tr b 2) (Fin.natAdd 4 (1 : Fin 2))
    rw [Fin.append_right]
    exact (controlledFrameLower_at v split tr b 2 1).symm


end QSampVerif.CCZInjection
