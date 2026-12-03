import Theorems.Lem_QSampVerif_ProtocolPreparationBankCoordinates

set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary TrapCopy MBQCPadWord
open scoped Classical Matrix

noncomputable section

def bankReport (k : PreparationTreeKind) (v : ℕ) (x : Qubits (k.physicalWires v)) : RegisterBasis v k.logicalWires :=
  fun j p => if x (k.bankChart v (.inl (j,p))) then 1 else 0

def reportPerm (v : ℕ) (π : Equiv.Perm (Fin (3*7^v))) : Equiv.Perm (Positions v) :=
  (finProdFinEquiv.trans π).trans finProdFinEquiv.symm

theorem bankReport_data (k : PreparationTreeKind) (v : ℕ) (x : Qubits (k.physicalWires v)) (j : Fin k.logicalWires) :
    bitsOfZMod (dataPart (k.bankReport v x j)) = x ∘ k.dataWire v j := by
  funext i
  simp only [bankReport,bitsOfZMod,dataPart,bankChart_data,Function.comp_apply]
  cases x (k.dataWire v j i) <;> decide

theorem bankReport_zeroTraps (k : PreparationTreeKind) (v : ℕ) (x : Qubits (k.physicalWires v)) (j : Fin k.logicalWires) :
    zeroTraps (k.bankReport v x j) ↔ ∀ i, x (k.bankChart v (.inl (j,(1,i)))) = false := by
  unfold zeroTraps bankReport
  apply forall_congr'
  intro i
  cases x (k.bankChart v (.inl (j,(1,i)))) <;> decide

theorem bankReport_preparationPullback (k : PreparationTreeKind) (v : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (x : Qubits (k.physicalWires v)) (j : Fin k.logicalWires) :
    k.bankReport v (k.preparationPullback v π x) j = k.bankReport v x j ∘ reportPerm v π := by
  funext p
  simp only [bankReport,Function.comp_apply,bankChart_inl,preparationPullback_block,reportPerm,Equiv.trans_apply,Equiv.apply_symm_apply]

private theorem plusAmplitude (b : Bool) : equatorialState 0 b = (Real.sqrt 2 : ℂ)⁻¹ := by
  cases b <;> simp [equatorialState]

private theorem blockTrapAmplitude (k : PreparationTreeKind) (v : ℕ) (x : Qubits (k.physicalWires v))
    (j : Fin k.logicalWires) :
    (∏ p : Positions v, if k.bankChart v (.inl (j,p)) ∉ k.dataSupport v then
      k.inputKet v (k.bankChart v (.inl (j,p))) (x (k.bankChart v (.inl (j,p)))) else 1) =
      if zeroTraps (k.bankReport v x j) then plusTrapScale (Fin (7^v)) else 0 := by
  rw [Fintype.prod_prod_type,Fin.prod_univ_three]
  simp only [k.bankChart_mem_dataSupport,k.bankChart_mem_resetWires,inputKet]
  have hZero : (∏ i : Fin (7^v), (Pi.single false (1 : ℂ) : Bool → ℂ) (x (k.bankChart v (.inl (j,(1,i)))))) =
      if zeroTraps (k.bankReport v x j) then (1 : ℂ) else 0 := by
    rw [k.bankReport_zeroTraps]
    split_ifs with h
    · simp [h]
    · obtain ⟨i,hi⟩ : ∃ i, x (k.bankChart v (.inl (j,(1,i)))) ≠ false := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Pi.single_eq_of_ne hi 1)
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  simp only [if_pos h10,if_pos h12,if_pos h20,ne_self_iff_false,not_true_eq_false,if_false,Finset.prod_const_one,one_mul]
  rw [hZero]
  simp only [plusAmplitude,Finset.prod_const,Finset.card_univ,plusTrapScale]
  split_ifs <;> simp

theorem trapAndControl_eq (k : PreparationTreeKind) (v : ℕ) (x : Qubits (k.physicalWires v)) :
    k.trapAndControl v x = (∏ j, if zeroTraps (k.bankReport v x j) then plusTrapScale (Fin (7^v)) else 0) *
      equatorialState 0 (x (Fin.last (k.resourceRows v))) := by
  let f (w : Fin (k.physicalWires v)) := if w ∉ k.dataSupport v then k.inputKet v w (x w) else (1 : ℂ)
  have hProduct : k.trapAndControl v x = ∏ w, f w := by
    unfold trapAndControl f
    rw [Finset.prod_ite,Finset.prod_const_one,mul_one]
    exact (Finset.prod_subtype (p := fun w => w ∉ k.dataSupport v) _ (fun _ => by simp) (fun w => k.inputKet v w (x w))).symm
  rw [hProduct,← (k.bankChart v).prod_comp f,Fintype.prod_sum_type,Fintype.prod_prod_type]
  have hBlock (j : Fin k.logicalWires) : (∏ p, f (k.bankChart v (.inl (j,p)))) =
      if zeroTraps (k.bankReport v x j) then plusTrapScale (Fin (7^v)) else 0 := k.blockTrapAmplitude v x j
  have hControl (i : Fin 1) : f (k.bankChart v (.inr i)) = equatorialState 0 (x (Fin.last (k.resourceRows v))) := by
    let ctrl : Fin (k.physicalWires v) := Fin.last (k.resourceRows v)
    have hOff : ctrl ∉ k.resetWires v := k.resetWires_control_off v
    unfold f
    rw [if_pos (k.bankChart_control_off_dataSupport v i),bankChart_control]
    change (if ctrl ∈ k.resetWires v then Pi.single false 1 else equatorialState 0) (x ctrl) = equatorialState 0 (x ctrl)
    rw [if_neg hOff]
  simp [hBlock,hControl]

private theorem bankReport_update_control (k : PreparationTreeKind) (v : ℕ) (x : Qubits (k.physicalWires v)) (b : Bool) :
    k.bankReport v (Function.update x (Fin.last (k.resourceRows v)) b) = k.bankReport v x := by
  funext j p
  have hOff : k.bankChart v (.inl (j,p)) ≠ Fin.last (k.resourceRows v) := by
    intro h
    rw [← k.bankChart_control v (0 : Fin 1)] at h
    exact Sum.inl_ne_inr ((k.bankChart v).injective h)
  simp only [bankReport,Function.update_of_ne hOff]

private theorem cipherBasis_unpadded (v : ℕ) (π : Equiv.Perm (Positions v)) (b : Bool) (a : Report v) :
    cipherBasis v π ⟨0,0⟩ b a =
      (CSS.logicalState v b).ofLp (bitsOfZMod (dataPart (a ∘ π))) *
        (if zeroTraps (a ∘ π) then plusTrapScale (Fin (7^v)) else 0) := by
  simp only [cipherBasis,encrypt,rawZIndex,add_zero,zero_dotProduct,sign,encodeWithTraps]
  by_cases h : zeroTraps (a ∘ π)
  · rw [if_pos h,if_pos h,Finset.sum_eq_single b]
    · simp [mul_comm]
    · intro a _ h
      simp [h]
    · simp
  · simp [h]

/-- The full original private preparation slots produce the trap-code
encoding on its literal resource wires, with a separable common control. -/
theorem run_preparationSlots_trapEncoding (k : PreparationTreeKind) (v : ℕ) (hv : 1 ≤ v)
    (order : Bool) (π : Equiv.Perm (Fin (3*7^v))) (x : Qubits (k.physicalWires v)) :
    runLayer ((k.preparationSlots v π order).filterMap id) (MBQCRecordedCopy.plusRows (k.physicalWires v)) x =
      encodeRegister v k.logicalWires (reportPerm v π) (fun _ => ⟨0,0⟩)
        (fun b (_ : Unit) => runLayer (k.logicalWord order) (zeroState k.logicalWires) b) (k.bankReport v x) () *
          equatorialState 0 (x (Fin.last (k.resourceRows v))) := by
  let ψ := runLayer (k.logicalWord order) (zeroState k.logicalWires)
  let enc (b : Qubits k.logicalWires) := blockProduct (k.dataWire v) (fun j => (CSS.logicalState v (b j)).ofLp) (k.trapAndControl v)
  have hEnc (b : Qubits k.logicalWires) (y : Qubits (k.physicalWires v)) :
      enc b y = (∏ j, cipherBasis v (Equiv.refl _) ⟨0,0⟩ (b j) (k.bankReport v y j)) *
        equatorialState 0 (y (Fin.last (k.resourceRows v))) := by
    have hId (j : Fin k.logicalWires) : k.bankReport v y j ∘ (Equiv.refl (Positions v)) = k.bankReport v y j := rfl
    simp only [enc,blockProduct,cipherBasis_unpadded,hId,bankReport_data,
      trapAndControl_eq,Finset.prod_mul_distrib,mul_assoc]
  have hControl (y : Qubits (k.physicalWires v)) (bit : Bool) :
      (∑ b, ψ b • enc b) (Function.update y (Fin.last (k.resourceRows v)) bit) = (∑ b, ψ b • enc b) y := by
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hEnc,bankReport_update_control,plusAmplitude]
  unfold preparationSlots
  rw [List.filterMap_append]
  have hSome (gs : List (Instr (k.physicalWires v))) : (gs.map some).filterMap id = gs := by
    induction gs with
    | nil => rfl
    | cons g gs ih => exact congrArg (g :: ·) ih
  rw [hSome,show runLayer (_ ++ _) _ = runLayer ((k.privatePermutation v π).filterMap id)
    (runLayer (k.inputReset v ++ (k.logicalWord order).map (Steane.embedInstr (k.logicalInput v)) ++ k.dataEncoding v)
      (MBQCRecordedCopy.plusRows (k.physicalWires v))) from List.foldl_append ..,k.run_preparationEncoding v hv]
  change runLayer ((k.privatePermutation v π).filterMap id) (∑ b, ψ b • enc b) x = _
  rw [k.run_privatePermutation v π _ hControl]
  change (∑ b, ψ b • enc b) (k.preparationPullback v π x) = _
  unfold encodeRegister
  rw [Finset.sum_mul]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hEnc,preparationPullback_control,bankReport_preparationPullback]
  apply Finset.sum_congr rfl
  intro b _
  simp only [cipherBasis_unpadded]
  unfold ψ
  ac_rfl

end

end QSampVerif.PreparationTreeKind
