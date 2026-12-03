import Theorems.Lem_QSampVerif_CCZNativeShiftedTrapDecode
import Theorems.Lem_QSampVerif_CCZNativeLowWeightHadamardSlice
import Theorems.Lem_QSampVerif_CCZNativeLowWeightControlledSlice

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose Distillation
open scoped Matrix Classical

private abbrev W (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

private theorem directLoaded_trap_zero {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (φ : Qubits (n+1) → Ref → ℂ) (w : Fin (3 * 7^v) → ZMod 2) (b : Bool)
    (e : Pad (Positions v)) (hW : w ∈ strictUseMeasurementWords basis v π b)
    (hTrap : ¬ (basis.flipSupport e).map π.symm.toEmbedding ⊆ basis.unchecked) (x : RegisterBasis v n × Ref) :
    let P := lastPacketPreparation v n Ref
    let ψ (a : RegisterBasis v (n+1) × Ref) :=
      encodeRegister v (n+1) (Equiv.refl _) (fun _ => ⟨0,0⟩) φ a.1 a.2
    (preparePhysicalDirectRead v basis π P *ᵥ ψ) (w+(directWordPad v basis e).1,x) = 0 := by
  dsimp only
  let P := lastPacketPreparation v n Ref
  let zero := fun _ : Fin (n+1) => (⟨0,0⟩ : Pad (Positions v))
  let ψ := fun x : RegisterBasis v (n+1) × Ref => encodeRegister v (n+1) (Equiv.refl _) zero φ x.1 x.2
  let τ (d : Bool) (s : RegisterBasis v n × Ref) :=
    encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun x t => φ (Fin.snoc x d) t) s.1 s.2
  have hInput (raw : Report v) (s : RegisterBasis v n × Ref) :
      (P *ᵥ ψ) (raw,s) = encodeWithTraps v τ raw s := by
    rw [show (P *ᵥ ψ) (raw,s) = encodeRegister v (n+1) (Equiv.refl _) zero φ (Fin.snoc s.1 raw) s.2 from
      lastPacketPreparation_apply v n _ raw s, encodeRegister_last_as_packet]
    simp only [encrypt, zero, zero_dotProduct, PauliBinary.sign_zero, one_mul, rawZIndex, add_zero,
      Equiv.coe_refl, Function.comp_id, τ]
  exact physicalDirectRead_acceptedSlice_trap_zero v basis π P ψ τ hInput w b e hW hTrap x

private theorem hadamardLoaded_trap_zero {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n)
    (φ : Qubits n → Ref → ℂ) (w : Fin (1 * (3 * 7^v + 3 * 7^v)) → ZMod 2) (b : BellLabel)
    (e f : Pad (Positions v)) (hW : w ∈ strictBellWords v 1 π (fun _ => b))
    (hTrap : ¬ (((MeasurementBasis.x).flipSupport e).map π.symm.toEmbedding ⊆ (MeasurementBasis.x).unchecked ∧
      ((MeasurementBasis.z).flipSupport f).map π.symm.toEmbedding ⊆ (MeasurementBasis.z).unchecked))
    (x : RegisterBasis v n × Ref) :
    let P := loadedHadamardPreparation v n i Ref
    let ψ (a : LoadedHadamardBasis v n Ref) :=
      encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) φ a.2.1 a.2.2 *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ a.1.1 a.1.2
    (preparePhysicalBellRead v 1 π P *ᵥ ψ) (w+bellPacketFaultWord v 1 (fun _ => e) (fun _ => f),x) = 0 := by
  dsimp only
  rw [loadedHadamardPhysicalRead_apply, physicalHadamardAt_factor]
  have hReport := nativeBell_shifted_decode_trap_zero v 1 π (fun _ => e) (fun _ => f) w (fun _ => b) hW
    (fun h => hTrap (h 0))
  let raw := (packBellWords v 1).symm (w+bellPacketFaultWord v 1 (fun _ => e) (fun _ => f))
  let rd (j : Fin 1) : BellRecord v := ((raw j).1 ∘ π,(raw j).2 ∘ π)
  have hBell : decodeBellPairs v 1 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) rd = none :=
    (decodeBellPairs_clearPerm v 1 π raw).trans hReport
  have hSingle : decodeBell v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (rd 0) = none := by
    cases h : decodeBell v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (rd 0) with
    | none => rfl
    | some label =>
      have hh := (decodeBellPairs_eq_some v 1 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) rd (fun _ => label)).2
        (fun j => by rw [Subsingleton.elim j (0 : Fin 1)]; exact h)
      rw [hBell] at hh
      cases hh
  unfold rd raw at hSingle
  rw [hSingle]

private theorem controlledLoaded_trap_zero {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (c : Bool)
    (φ : Qubits n → Ref → ℂ) (w : Fin (8 * (3 * 7^v + 3 * 7^v)) → ZMod 2) (b : Fin 8 → BellLabel)
    (e f : Fin 8 → Pad (Positions v)) (hW : w ∈ strictBellWords v 8 π b)
    (hTrap : ¬ ∀ j, ((MeasurementBasis.x).flipSupport (e j)).map π.symm.toEmbedding ⊆ (MeasurementBasis.x).unchecked ∧
       ((MeasurementBasis.z).flipSupport (f j)).map π.symm.toEmbedding ⊆ (MeasurementBasis.z).unchecked)
    (x : LoadedControlledSurvivors v select Ref) :
    let P := loadedControlledPreparation v select split tr Ref
    let zero {k : Type} : k → Pad (Positions v) := fun _ => ⟨0,0⟩
    let ψ (a : LoadedControlledBasis v (n := n) split tr Ref) :=
      encodeRegister v n (Equiv.refl _) zero φ a.2.1 a.2.2 *
        controlledResourceCipher split tr (Equiv.refl _) zero zero zero c a.1.1 a.1.2
    (preparePhysicalBellRead v 8 π P *ᵥ ψ) (w+bellPacketFaultWord v 8 e f,x) = 0 := by
  let y := w+bellPacketFaultWord v 8 e f
  let raw := (packBellWords v 8).symm y
  let rd (j : Fin 8) : BellRecord v := ((raw j).1 ∘ π,(raw j).2 ∘ π)
  let E := loadedControlledOutputEquiv v select tr Ref
  obtain ⟨⟨down,a,r⟩,rfl⟩ := E.symm.surjective x
  dsimp only
  rw [loadedControlledPhysicalRead_apply]
  let zero {k : Type} : k → Pad (Positions v) := fun _ => ⟨0,0⟩
  have hKeys : packetData (zero (k := Fin 8)) zero ∘ controlledInputSites split tr =
      zero ∘ select := by
    funext j
    simp [packetData, zero]
  have hReport := nativeBell_shifted_decode_trap_zero v 8 π e f w b hW hTrap
  have hBell : decodeBellPairs v 8 (Equiv.refl _) zero zero rd = none :=
    (decodeBellPairs_clearPerm v 8 π raw).trans hReport
  exact physicalControlledCNOTAt_reject select split tr (Equiv.refl _) zero zero zero zero c hKeys φ rd hBell a down r

/-- Logical size of the working slice presented to each loaded physical read. -/
def nativeUseLoadedWorkingCount : NativeUseGroup → ℕ
  | .hadamard h => nativeHadamardCount h
  | .controlled c => nativeControlledCount c
  | .direct d => nativeDirectCount d + 1

/-- The exact clear loaded ciphertext before the raw-word operator. Earlier
retired packets and unopened banks are ordinary retained spectators. -/
noncomputable def nativeUseLoadedClearState {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) :
    (g : NativeUseGroup) → (Qubits (nativeUseLoadedWorkingCount g) → Ref → ℂ) → g.loadedBasis v split tr Ref → ℂ
  | .hadamard h, φ, a =>
    encodeRegister v (nativeHadamardCount h) (Equiv.refl _) (fun _ => ⟨0,0⟩) φ a.2.1 a.2.2 *
      encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ a.1.1 a.1.2
  | .controlled c, φ, a =>
    encodeRegister v (nativeControlledCount c) (Equiv.refl _) (fun _ => ⟨0,0⟩) φ a.2.1 a.2.2 *
      controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (useDecodedBit b.2.2 c) a.1.1 a.1.2
  | .direct d, φ, a =>
    encodeRegister v (nativeDirectCount d+1) (Equiv.refl _) (fun _ => ⟨0,0⟩) φ a.1 a.2

private noncomputable instance {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup) :
    Fintype (g.loadedBasis v split tr Ref) := by
  cases g <;> dsimp [NativeUseGroup.loadedBasis] <;> infer_instance

/-- Every actual loaded native read has zero amplitude on the shifted
compatible word if any checked physical packet is hit, even for a high
weight fault and arbitrary entangled retained registers. -/
theorem nativeUseLoaded_trap_zero {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (g : NativeUseGroup)
    (φ : Qubits (nativeUseLoadedWorkingCount g) → Ref → ℂ)
    (w : W v g) (q : W v g × W v g) (hW : w ∈ nativeUseGroupAcceptSet v π b g)
    (hTrap : ¬ nativeUseGroupAvoidsTrap v π g q) (x : g.survivingBasis v Ref) :
    let a := loadedNativeUseRound (Ref := Ref) (Out := Unit) v split tr (Equiv.refl _) g default default 0
    (a.prepare *ᵥ nativeUseLoadedClearState v split tr b g φ) (nativeUseGroupClearWordEquiv v π g (w+q.1),x) = 0 := by
  cases g with
  | hadamard h =>
    let P := loadedHadamardPreparation v (nativeHadamardCount h) (nativeHadamardAddress h) Ref
    let ψ := nativeUseLoadedClearState v split tr b (.hadamard h) φ
    let e := nativeUseFaultPacket v (.hadamard h) q false
    let f := nativeUseFaultPacket v (.hadamard h) q true
    have hRead := congrArg (fun M => (M *ᵥ ψ) (w+q.1,x)) (preparePhysicalBellRead_clear_rows v 1 π P)
    change (preparePhysicalBellRead v 1 π P *ᵥ ψ) (w+q.1,x) =
      (preparePhysicalBellRead v 1 (Equiv.refl _) P *ᵥ ψ) (bellClearWordEquiv v 1 π (w+q.1),x) at hRead
    refine hRead.symm.trans ?_
    rw [← nativeUseHadamardFaultWord_eq v h q]
    exact hadamardLoaded_trap_zero v _ π _ φ w (b.1 h) e f hW (mt (nativeUseHadamard_avoidsTrap v π h q).2 hTrap) x
  | controlled c =>
    let P := loadedControlledPreparation v (nativeControlledSelect c) split tr Ref
    let ψ := nativeUseLoadedClearState v split tr b (.controlled c) φ
    let e (j : Fin 8) := nativeUseFaultPacket v (.controlled c) q (j,false)
    let f (j : Fin 8) := nativeUseFaultPacket v (.controlled c) q (j,true)
    have hRead := congrArg (fun M => (M *ᵥ ψ) (w+q.1,x)) (preparePhysicalBellRead_clear_rows v 8 π P)
    change (preparePhysicalBellRead v 8 π P *ᵥ ψ) (w+q.1,x) =
      (preparePhysicalBellRead v 8 (Equiv.refl _) P *ᵥ ψ) (bellClearWordEquiv v 8 π (w+q.1),x) at hRead
    refine hRead.symm.trans ?_
    rw [← nativeUseControlledFaultWord_eq v c q]
    exact controlledLoaded_trap_zero v _ π _ split tr (useDecodedBit b.2.2 c) φ w (b.2.1 c)
      e f hW (mt (nativeUseControlled_avoidsTrap v π c q).2 hTrap) x
  | direct d =>
    let P := lastPacketPreparation v (nativeDirectCount d) Ref
    let ψ := nativeUseLoadedClearState v split tr b (.direct d) φ
    let B := nativeDirectBasis d
    let e := nativeUseFaultPacket v (.direct d) q ()
    have hRead := congrArg (fun M => (M *ᵥ ψ) (w+q.1,x)) (preparePhysicalDirectRead_clear_rows v B π P)
    change (preparePhysicalDirectRead v B π P *ᵥ ψ) (w+q.1,x) =
      (preparePhysicalDirectRead v B (Equiv.refl _) P *ᵥ ψ) (directClearWordEquiv v π (w+q.1),x) at hRead
    refine hRead.symm.trans ?_
    rw [← nativeUseDirectFaultWord_eq v d q]
    exact directLoaded_trap_zero v _ B π φ w (useDecodedBit b.2.2 d) e hW
      (mt (nativeUseDirect_avoidsTrap v π d q).2 hTrap) x

end QSampVerif.CCZInjection
