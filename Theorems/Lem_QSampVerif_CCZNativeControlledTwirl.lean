import Theorems.Lem_QSampVerif_CCZNativeControlledPauliHistory
import Theorems.Lem_QSampVerif_CCZPhysicalBellTwirl

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose PauliBinary Distillation
open scoped Matrix Classical

private abbrev OffControl {n : ℕ} (select : Fin 2 ↪ Fin n) := {j : Fin n // j ∉ Set.range select}
private abbrev CipherBasis (v n : ℕ) (Ref : Type*) := RegisterBasis v n × Ref
private abbrev ControlledBasis (v : ℕ) {n : ℕ} (select : Fin 2 ↪ Fin n) (Ref : Type*) :=
  (Fin 4 → Report v) × ((OffControl select → Report v) × Ref)

private noncomputable def packetPadPhase {v : ℕ} (p : Pad (Positions v)) (a : Report v) : ℂ :=
  PauliBinary.sign (p.z ⬝ᵥ (a + p.x))

private theorem cipherBasis_separatePad (v : ℕ) (π : Equiv.Perm (Positions v))
    (p : Pad (Positions v)) (b : Bool) (x : Report v) :
    cipherBasis v π p b x = packetPadPhase p x *
      cipherBasis v (Equiv.refl _) ⟨0,0⟩ b (rawZIndex π p x) := by
  simp only [cipherBasis, encrypt, packetPadPhase, rawZIndex, zero_dotProduct,
    PauliBinary.sign_zero, add_zero, Equiv.coe_refl, Function.comp_id, one_mul]

/-- The initialized controlled resource before pads on its measured packets.
The lower and upper live endpoint keys are already part of the state. -/
noncomputable def controlledResourceBeforePads {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (a : BellResourceSite (controlledInputSites split tr) → Report v) (out : Fin 4 → Report v) : ℂ :=
  ∑ z, (∏ i : BellResourceSite (controlledInputSites split tr),
    cipherBasis v (Equiv.refl _) ⟨0,0⟩ (z i) (a i)) * selectedCNOTResource split tr π output c z out

private theorem controlledResourceCipher_separatePads {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (a : BellResourceSite (controlledInputSites split tr) → Report v) (out : Fin 4 → Report v) :
    controlledResourceCipher split tr π p q output c a out =
      (∏ i : BellResourceSite (controlledInputSites split tr), packetPadPhase (packetData p q i.1) (a i)) *
        controlledResourceBeforePads split tr π output c (fun i => rawZIndex π (packetData p q i.1) (a i)) out := by
  unfold controlledResourceCipher controlledResourceBeforePads
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  simp only [cipherBasis_separatePad v π, Finset.prod_mul_distrib, mul_assoc]

private theorem controlled_packetPhases_split {v : ℕ}
    (slots : Fin 2 ↪ Fin 8 × Bool) (p q : Fin 8 → Pad (Positions v)) (w : Fin 8 → BellRecord v) :
    let k := packetData p q
    let a := packetData (fun i => (w i).1) (fun i => (w i).2)
    (∏ i, PauliBinary.sign ((p i).z ⬝ᵥ ((w i).1 + (p i).x) + (q i).z ⬝ᵥ ((w i).2 + (q i).x))) =
      (∏ j, packetPadPhase (k (slots j)) (a (slots j))) *
        (∏ j : BellResourceSite slots, packetPadPhase (k j.1) (a j.1)) := by
  dsimp only
  let h (j : Fin 8 × Bool) := packetPadPhase (packetData p q j)
    (packetData (fun i => (w i).1) (fun i => (w i).2) j)
  let E : Fin 2 ⊕ BellResourceSite slots ≃ Fin 8 × Bool :=
    ((Equiv.ofInjective slots slots.injective).sumCongr (Equiv.refl _)).trans
      (Equiv.sumCompl fun j => j ∈ Set.range slots)
  have hPairs : (∏ j, h j) = ∏ i, PauliBinary.sign
      ((p i).z ⬝ᵥ ((w i).1 + (p i).x) + (q i).z ⬝ᵥ ((w i).2 + (q i).x)) := by
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.prod_bool, PauliBinary.sign_add]
    exact mul_comm _ _
  rw [← hPairs, ← Equiv.prod_comp E h, Fintype.prod_sum_type]
  rfl

/-- Put the two addressed incoming ciphertext packets in their physical Bell
slots, followed by the actual prepared auxiliary resource. -/
noncomputable def nativeControlledPreparation {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (output : Fin 4 → Pad (Positions v)) (c : Bool) (Ref : Type*) :
    Matrix ((Fin 8 → BellRecord v) × ControlledBasis v select Ref) (CipherBasis v n Ref) ℂ :=
  Matrix.of fun row col =>
    let packet := packetData (fun i => (row.1 i).1) (fun i => (row.1 i).2)
    if col = ((selectedRegister select (Report v)).symm
        (packet ∘ controlledInputSites split tr,row.2.2.1),row.2.2.2) then
      controlledResourceBeforePads split tr π output c (fun i => packet i.1) row.2.1
    else 0

theorem nativeControlledPreparation_apply {Ref : Type*} [Fintype Ref] {v n : ℕ}
    (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (ψ : RegisterBasis v n → Ref → ℂ) (w : Fin 8 → BellRecord v) (s : ControlledBasis v select Ref) :
    (nativeControlledPreparation select split tr π output c Ref *ᵥ (fun j => ψ j.1 j.2)) (w,s) =
      let packet := packetData (fun i => (w i).1) (fun i => (w i).2)
      ψ ((selectedRegister select (Report v)).symm
        (packet ∘ controlledInputSites split tr,s.2.1)) s.2.2 *
        controlledResourceBeforePads split tr π output c (fun i => packet i.1) s.1 := by
  simp only [nativeControlledPreparation, Matrix.of_apply, Matrix.mulVec, dotProduct, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact mul_comm _ _

/-- Pad only the two addressed incoming data packets of this controlled cut. -/
noncomputable def padControlledInput {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (key : Fin 2 → Pad (Positions v))
    (ψ : RegisterBasis v n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) : ℂ :=
  (∏ j, packetPadPhase (key j) (a (select j))) *
    ψ ((selectedRegister select (Report v)).symm
      ((fun j => rawZIndex π (key j) (a (select j))),fun j => a j.1)) r

/-- Putting the original measured pads on the compiled cut yields precisely
the loaded native controlled gadget, even on arbitrary ciphertext inputs. -/
theorem nativeControlledPreparation_withPads {Ref : Type*} [Fintype Ref] {v n : ℕ}
    (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (ψ : RegisterBasis v n → Ref → ℂ) (w : Fin 8 → BellRecord v) (s : ControlledBasis v select Ref) :
    encryptBellPackets v 8 π p q (fun u t =>
      (nativeControlledPreparation select split tr π output c Ref *ᵥ (fun j => ψ j.1 j.2)) (u,t)) w s =
      let slots := controlledInputSites split tr
      let packet := packetData (fun i => (w i).1) (fun i => (w i).2)
      padControlledInput select π (packetData p q ∘ slots) ψ
        ((selectedRegister select (Report v)).symm (packet ∘ slots,s.2.1)) s.2.2 *
        controlledResourceCipher split tr π p q output c (fun j => packet j.1) s.1 := by
  dsimp only
  let slots := controlledInputSites split tr
  let packet := packetData (fun i => (w i).1) (fun i => (w i).2)
  have hUnpad (i : Fin 8 × Bool) :
      packetData (fun j => rawZIndex π (p j) (w j).1) (fun j => rawZIndex π (q j) (w j).2) i =
        rawZIndex π (packetData p q i) (packet i) := by
    rcases i with ⟨j,b⟩
    cases b <;> rfl
  dsimp only [encryptBellPackets]
  rw [controlled_packetPhases_split slots p q w, nativeControlledPreparation_apply,
    controlledResourceCipher_separatePads]
  have hUnpadFun : packetData (fun j => rawZIndex π (p j) (w j).1)
      (fun j => rawZIndex π (q j) (w j).2) = fun i => rawZIndex π (packetData p q i) (packet i) :=
    funext hUnpad
  rw [hUnpadFun]
  simp only [padControlledInput, selectedRegister_symm_used, selectedRegister_symm_unused,
    Function.comp_def, slots, packet]
  ring

/-- Restore the actual selected output addresses and leave the original
spectators in their same register coordinates. -/
noncomputable def controlledOutputRegister {Ref : Type*} {v n : ℕ}
    (select : Fin 2 ↪ Fin n) (tr : Fin 4 ≃ Bool × Fin 2)
    (s : ControlledBasis v select Ref) : RegisterBasis v n :=
  (selectedRegister select (Report v)).symm ((fun j => s.1 (tr.symm (false,j))),s.2.1)

/-- Keep all lower-track values as a physical coordinate of the result. -/
def controlledOutputLower {Ref : Type*} {v n : ℕ} {select : Fin 2 ↪ Fin n}
    (tr : Fin 4 ≃ Bool × Fin 2) (s : ControlledBasis v select Ref) : Fin 2 → Report v :=
  fun j => s.1 (tr.symm (true,j))

private theorem controlledOutputTracks {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : ControlledBasis v select Ref) :
    joinCipherTracks tr (controlledOutputRegister select tr s ∘ select) (controlledOutputLower tr s) = s.1 := by
  funext j
  unfold joinCipherTracks controlledOutputLower controlledOutputRegister
  simp only [Function.comp_apply, selectedRegister_symm_used]
  cases h : tr j with
  | mk b k =>
    have hInv : tr.symm (b,k) = j := by rw [← h, Equiv.symm_apply_apply]
    cases b <;> simp only [Bool.false_eq_true, if_true, if_false, hInv]

/-- A compiled Pauli term has exactly the physical addressed controlled-gadget
amplitude, including both output tracks and all untouched ciphertext. -/
theorem nativeControlledPreparation_attacked {Ref : Type*} [Fintype Ref] {v n : ℕ}
    (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q e f : Fin 8 → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (ψ : RegisterBasis v n → Ref → ℂ) (raw : Fin 8 → BellRecord v) (s : ControlledBasis v select Ref) :
    attackedPhysicalBellPackets v 8 e f (encryptBellPackets v 8 π p q (fun u t =>
        (nativeControlledPreparation select split tr π output c Ref *ᵥ (fun j => ψ j.1 j.2)) (u,t))) raw s =
      attackedNativeControlledCNOTAt select split tr π p q e f output c
        (padControlledInput select π (packetData p q ∘ controlledInputSites split tr) ψ)
        raw (controlledOutputLower tr s) (controlledOutputRegister select tr s) s.2.2 := by
  rw [attackedNativeControlledCNOTAt_eq_physicalPackets, controlledOutputTracks]
  unfold attackedPhysicalBellPackets
  congr 1
  funext w
  rw [nativeControlledPreparation_withPads]
  simp only [controlledOutputRegister, selectedRegister_symm_unused]

private abbrev ControlledPadTable (v : ℕ) :=
  (Fin 8 → Pad (Positions v)) × (Fin 8 → Pad (Positions v))
private abbrev ControlledWord (v : ℕ) := Fin (8 * (3 * 7 ^ v + 3 * 7 ^ v)) → ZMod 2

private noncomputable instance (v : ℕ) : Fintype (ControlledPadTable v) :=
  Fintype.ofEquiv _ (physicalBellPadEquiv v 8).symm

/-- The full arbitrary-operator Fourier expansion of the literal native
controlled-gadget read, at each actual retained Bell report. Both tracks
and the addressed spectator registers remain available to its residual. -/
theorem nativeControlledUseRound_twirl_attackedDyads {Ref B : Type*} [Fintype Ref] [DecidableEq Ref] {v n : ℕ}
    (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (M : Matrix (ControlledWord v × B) (ControlledWord v × ControlledBasis v select Ref) ℂ)
    (raw : Fin 8 → BellRecord v) (decoded : Fin 8 → BellLabel)
    (ψ χ : RegisterBasis v n → Ref → ℂ) :
    let a := physicalBellUseRound v 8 π (nativeControlledPreparation select split tr π output c Ref) M raw decoded
    (∑ p : ControlledPadTable v,
      if decodeBellPairs v 8 π p.1 p.2 raw = some decoded then
        ∑ faults : ControlledPadTable v,
          let R := retainedPauliResidual a.attack (bellFaultWord v 8 faults.1 faults.2) a.raw
          let F (φ : RegisterBasis v n → Ref → ℂ) := R *ᵥ (fun s : ControlledBasis v select Ref =>
            attackedNativeControlledCNOTAt select split tr π p.1 p.2 faults.1 faults.2 output c
              (padControlledInput select π (packetData p.1 p.2 ∘ controlledInputSites split tr) φ)
              raw (controlledOutputLower tr s) (controlledOutputRegister select tr s) s.2.2)
          Matrix.vecMulVec (F ψ) (star (F χ))
      else 0) = (Fintype.card (ControlledWord v) : ℂ) •
        acceptingTwirlRound a.prepare a.attack a.accept a.raw
          (Matrix.vecMulVec (fun x => ψ x.1 x.2) (star (fun x => χ x.1 x.2))) := by
  dsimp only
  have h := physicalBellUseRound_twirl_attackedPackets v 8 π
    (nativeControlledPreparation select split tr π output c Ref) M raw decoded
      (fun x => ψ x.1 x.2) (fun x => χ x.1 x.2)
  dsimp only at h
  have hVector (p q e f : Fin 8 → Pad (Positions v)) (φ : RegisterBasis v n → Ref → ℂ) :
    attackedPhysicalBellPackets v 8 e f (encryptBellPackets v 8 π p q (fun u t =>
      (nativeControlledPreparation select split tr π output c Ref *ᵥ (fun j => φ j.1 j.2)) (u,t))) raw =
      (fun s : ControlledBasis v select Ref => attackedNativeControlledCNOTAt select split tr π p q e f output c
        (padControlledInput select π (packetData p q ∘ controlledInputSites split tr) φ)
        raw (controlledOutputLower tr s) (controlledOutputRegister select tr s) s.2.2) := by
    funext s
    exact nativeControlledPreparation_attacked select split tr π p q e f output c φ raw s
  simpa only [hVector] using h

end QSampVerif.CCZInjection
