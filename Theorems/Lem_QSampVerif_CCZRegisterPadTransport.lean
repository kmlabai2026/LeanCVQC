import Theorems.Lem_QSampVerif_CCZPhysicalOuterBudget
import Theorems.Lem_QSampVerif_CCZUseActiveKeys

set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix

private noncomputable def packetPhase {v : ℕ} (p : Pad (Positions v)) (a : Report v) : ℂ :=
  PauliBinary.sign (p.z ⬝ᵥ (a + p.x))

/-- Apply the separately tracked Pauli pads to arbitrary jointly loaded
packets, including inputs outside every authentication code space. -/
noncomputable def applyPacketPads {Packet Ref : Type*} [Fintype Packet] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (keys : Packet → Pad (Positions v))
    (ψ : (Packet → Report v) → Ref → ℂ) (a : Packet → Report v) (r : Ref) : ℂ :=
  (∏ j, packetPhase (keys j) (a j)) * ψ (fun j => rawZIndex π (keys j) (a j)) r

noncomputable abbrev applyRegisterPads {Ref : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n)
    (ψ : RegisterBasis v n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) : ℂ :=
  applyPacketPads π keys ψ a r

/-- Physical routing simply permutes the packet pad table. Arbitrary future
resources and prover workspace are carried through in the reference state. -/
theorem applyPacketPads_relabel {I J Ref : Type*} [Fintype I] [Fintype J] {v : ℕ}
    (e : I ≃ J) (π : Equiv.Perm (Positions v)) (keys : J → Pad (Positions v))
    (ψ : (J → Report v) → Ref → ℂ) (a : J → Report v) (r : Ref) :
    applyPacketPads π (keys ∘ e) (fun x => ψ (x ∘ e.symm)) (a ∘ e) r =
      applyPacketPads π keys ψ a r := by
  let phase (j : J) := packetPhase (keys j) (a j)
  change (∏ j : I, phase (e j)) *
      ψ ((fun i : I => rawZIndex π (keys (e i)) (a (e i))) ∘ e.symm) r =
    (∏ j : J, phase j) * ψ (fun j => rawZIndex π (keys j) (a j)) r
  rw [Equiv.prod_comp e phase]
  have h : (fun i : I => rawZIndex π (keys (e i)) (a (e i))) ∘ e.symm =
      fun j : J => rawZIndex π (keys j) (a j) := by
    funext j
    simp
  rw [h]

private theorem cipherBasis_eq_phase_times_clear (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Pad (Positions v)) (bit : Bool) (a : Report v) :
    cipherBasis v π k bit a = packetPhase k a *
      cipherBasis v (Equiv.refl _) ⟨0,0⟩ bit (rawZIndex π k a) := by
  simp only [cipherBasis, encrypt, packetPhase, rawZIndex, zero_dotProduct,
    PauliBinary.sign_zero, add_zero, Equiv.coe_refl, Function.comp_id, one_mul]

/-- The arbitrary-state pad transport acts as the usual authenticated
encryption when its input is an unpadded encoded physical register. -/
theorem applyRegisterPads_encodeRegister {Ref : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n)
    (ψ : Qubits n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) :
    applyRegisterPads π keys (encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ) a r =
      encodeRegister v n π keys ψ a r := by
  unfold applyRegisterPads applyPacketPads encodeRegister
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [cipherBasis_eq_phase_times_clear v π, Finset.prod_mul_distrib, mul_assoc]

private abbrev OffControl {n : ℕ} (select : Fin 2 ↪ Fin n) := {i : Fin n // i ∉ Set.range select}

private noncomputable def complementPadAmplitude {Ref : Type*} {v n : ℕ}
    (select : Fin 2 ↪ Fin n) (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n)
    (ψ : RegisterBasis v n → Ref → ℂ) (a b : Report v)
    (r : (OffControl select → Report v) × Ref) : ℂ :=
  (∏ j : OffControl select, packetPhase (keys j.1) (r.1 j)) *
    ψ ((selectedRegister select (Report v)).symm (![a,b],fun j =>
      rawZIndex π (keys j.1) (r.1 j))) r.2

private theorem applyRegisterPads_pair {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n) (ψ : RegisterBasis v n → Ref → ℂ)
    (a : RegisterBasis v n) (r : Ref) :
    applyRegisterPads π keys ψ a r = encryptPair π (keys (select 0)) (keys (select 1))
      (complementPadAmplitude select π keys ψ) (a (select 0)) (a (select 1)) ((fun j => a j.1),r) := by
  unfold applyRegisterPads applyPacketPads encryptPair complementPadAmplitude
  rw [← Equiv.prod_comp (selectedBankSplit select), Fintype.prod_sum_type]
  simp only [selectedBankSplit_chosen, selectedBankSplit_remaining, Fin.prod_univ_two, packetPhase,
    PauliBinary.sign_add, mul_assoc]
  have hParts : (fun j => rawZIndex π (keys j) (a j)) =
      (selectedRegister select (Report v)).symm
        (![rawZIndex π (keys (select 0)) (a (select 0)),rawZIndex π (keys (select 1)) (a (select 1))],
          fun j => rawZIndex π (keys j.1) (a j.1)) := by
    apply (selectedRegister select (Report v)).injective
    refine Prod.ext ?_ ?_
    · funext i
      simp only [selectedRegister_apply_used, Equiv.apply_symm_apply, Function.comp_apply]
      fin_cases i <;> rfl
    · simp only [selectedRegister_apply_unused, Equiv.apply_symm_apply]
  rw [hParts]

private theorem complementPadAmplitude_cnot {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n) (ψ : RegisterBasis v n → Ref → ℂ) :
    complementPadAmplitude select π (registerCNOTKeys select keys) (physicalCNOTAt select ψ) =
      cnot (complementPadAmplitude select π keys ψ) := by
  funext a b r
  have keyAway (j : OffControl select) : registerCNOTKeys select keys j.1 = keys j.1 := by
    simp [registerCNOTKeys]
  simp only [complementPadAmplitude, physicalCNOTAt, cnot, keyAway]
  congr 1
  apply congrArg (fun x => ψ x r.2)
  apply (selectedRegister select (Report v)).injective
  refine Prod.ext ?_ ?_
  · funext i
    simp only [selectedRegister_apply_used, Equiv.apply_symm_apply, Function.comp_apply]
    fin_cases i
    · simp
    · simp
  · funext j
    have hne : j.1 ≠ select 1 := fun h => j.2 ⟨1,h.symm⟩
    simp [Function.update_of_ne hne]

/-- The literal physical CNOT transports the full-register pad according to
the same verifier update even on a malformed input or entangled reference. -/
theorem physicalCNOTAt_applyRegisterPads {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n) (ψ : RegisterBasis v n → Ref → ℂ)
    (a : RegisterBasis v n) (r : Ref) :
    physicalCNOTAt select (applyRegisterPads π keys ψ) a r =
      applyRegisterPads π (registerCNOTKeys select keys) (physicalCNOTAt select ψ) a r := by
  have neq : select (0 : Fin 2) ≠ select 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (select.injective h)
  let x := Function.update a (select 1) (a (select 1) + a (select 0))
  change applyRegisterPads π keys ψ x r = _
  rw [applyRegisterPads_pair select, applyRegisterPads_pair select, complementPadAmplitude_cnot]
  have hS : (fun j : OffControl select => x j.1) = (fun j => a j.1) := by
    funext j
    exact Function.update_of_ne (fun h => j.2 ⟨1,h.symm⟩) _ _
  simp only [hS, x, Function.update_of_ne neq, Function.update_self]
  have hKey0 : registerCNOTKeys select keys (select 0) =
      (cnotPadUpdate (keys (select 0)) (keys (select 1))).1 := by simp [registerCNOTKeys]
  have hKey1 : registerCNOTKeys select keys (select 1) =
      (cnotPadUpdate (keys (select 0)) (keys (select 1))).2 := by simp [registerCNOTKeys]
  rw [hKey0, hKey1]
  exact cnot_encryptPair π (keys (select 0)) (keys (select 1)) (complementPadAmplitude select π keys ψ)
    (a (select 0)) (a (select 1)) ((fun j => a j.1),r)


end QSampVerif.TrapCode

namespace QSampVerif.CCZInjection

open TrapCode

/-- Each transversal CNOT preceding a loaded cut pushes exactly the virtual
verifier key update through an arbitrary physical state. -/
theorem nativeUseCNOTAt_applyRegisterPads {Ref : Type*} {v n : ℕ}
    (hn : n ≤ 6) (i j : Fin n) (h : i ≠ j)
    (π : Equiv.Perm (Positions v)) (keys : NativeUseKeys v)
    (ψ : RegisterBasis v n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) :
    let select := useAddressPair i j h
    let after := useCNOTKeys (Fin.castLE hn i) (Fin.castLE hn j) (fun e => h (Fin.ext (congrArg (fun j : Fin 6 => j.val) e))) keys
    physicalCNOTAt select (applyRegisterPads π (activeUseKeys hn keys) ψ) a r =
      applyRegisterPads π (activeUseKeys hn after) (physicalCNOTAt select ψ) a r := by
  dsimp only
  rw [activeUseKeys_cnot]
  exact physicalCNOTAt_applyRegisterPads (useAddressPair i j h) π (activeUseKeys hn keys) ψ a r

end QSampVerif.CCZInjection
