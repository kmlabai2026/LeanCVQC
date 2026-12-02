import Theorems.Lem_QSampVerif_AuthenticatedControlledResource
import Theorems.Lem_QSampVerif_CCZPhysicalBellPauliHistory
import Theorems.Lem_QSampVerif_EncryptedGardenHoseRawRecord

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose PauliBinary
open scoped Matrix Classical

/-- The actual controlled invocation with a fixed post-CNOT physical Pauli
history across its two Bell layers. The original verifier report is kept
and only the physical amplitude is evaluated at the translated word. -/
noncomputable def attackedNativeControlledCNOTAt {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q e f : Fin 8 → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool) (inState : RegisterBasis v n → Ref → ℂ)
    (raw : Fin 8 → BellRecord v) (down : Fin 2 → Report v) (a : RegisterBasis v n) (r : Ref) : ℂ :=
  (∏ i, PauliBinary.sign ((raw i).1 ⬝ᵥ (e i).x) * PauliBinary.sign ((f i).z ⬝ᵥ ((raw i).2 + (f i).x))) *
    physicalControlledCNOTAt select split tr π p q output c inState (shiftBellFaultReports e f raw) down a r

/-- The attacked native amplitude is exactly the physical transversal CNOT and
X/Z read of its own resource packet product, even on malformed input packets. -/
theorem attackedNativeControlledCNOTAt_eq_physicalPackets {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q e f : Fin 8 → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool) (inState : RegisterBasis v n → Ref → ℂ)
    (raw : Fin 8 → BellRecord v) (down : Fin 2 → Report v) (a : RegisterBasis v n) (r : Ref) :
    attackedNativeControlledCNOTAt select split tr π p q e f output c inState raw down a r =
      attackedPhysicalBellPackets v 8 e f (fun u (t : (Fin 4 → Report v) × Ref) =>
        let packet := packetData (fun i => (u i).1) (fun i => (u i).2)
        inState ((selectedRegister select (Report v)).symm
          (packet ∘ controlledInputSites split tr, fun j => a j.1)) t.2 *
          controlledResourceCipher split tr π p q output c (fun i => packet i.1) t.1)
        raw (joinCipherTracks tr (a ∘ select) down,r) := by
  rw [attackedPhysicalBellPackets_shiftReports]
  rfl

/-- Every actual raw and lower-track result of the controlled-gadget Pauli term
matches the checked encoded logical Bell packet formula with the same fault. -/
theorem attackedNativeControlledCNOTAt_eq_attackedBellPairs {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (p q e f : Fin 8 → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (hkeys : packetData p q ∘ controlledInputSites split tr = k ∘ select)
    (ψ : Qubits n → Ref → ℂ) (raw : Fin 8 → BellRecord v)
    (a : RegisterBasis v n) (down : Fin 2 → Report v) (r : Ref) :
    attackedNativeControlledCNOTAt select split tr π p q e f output c (encodeRegister v n π k ψ) raw down a r =
      attackedBellPairs v 8 π p q e f (controlledBellInput split tr π output c bundleCNOT
        (fun z t => focusSelectedRegister select π k ψ (bitsEquiv 2 z) t) (fun z _ => cnotLowerTrack z))
        raw (joinCipherTracks tr (a ∘ select) down,(fun j => a j.1,r)) := by
  unfold attackedNativeControlledCNOTAt
  rw [physicalControlledCNOTAt_eq_measure select split tr π k p q output c hkeys,
    attackedBellPairs_shiftReports]

private abbrev Spectators {n : ℕ} (select : Fin 2 ↪ Fin n) := {j : Fin n // j ∉ Set.range select}

/-- Obtain the actual two consumed data keys from their addressed Bell packet
slots while retaining every live spectator key. -/
noncomputable def controlledNativeInputKeys {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (p q : Fin 8 → Pad (Positions v)) (other : Spectators select → Pad (Positions v)) : RegisterKeys v n :=
  (selectedRegister select (Pad (Positions v))).symm
    (packetData p q ∘ controlledInputSites split tr, other)

private theorem controlledNativeInputKeys_used {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (p q : Fin 8 → Pad (Positions v)) (other : Spectators select → Pad (Positions v)) :
    packetData p q ∘ controlledInputSites split tr = controlledNativeInputKeys select split tr p q other ∘ select := by
  funext i
  exact (selectedRegister_symm_used select _ _ i).symm

/-- The actual spectator encoding is independent of the two selected input pads. -/
noncomputable def controlledNativeFocusedState {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (other : Spectators select → Pad (Positions v))
    (ψ : Qubits n → Ref → ℂ) : BinaryWord (Fin 2) → ((Spectators select → Report v) × Ref) → ℂ :=
  fun z => focusSelectedRegister select π
    ((selectedRegister select (Pad (Positions v))).symm (fun _ => ⟨0,0⟩, other)) ψ (bitsEquiv 2 z)

private theorem focusSelectedRegister_controlledNativeInputKeys {Ref : Type*} {v n : ℕ}
    (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (other : Spectators select → Pad (Positions v)) (ψ : Qubits n → Ref → ℂ) :
    (fun z => focusSelectedRegister select π (controlledNativeInputKeys select split tr p q other)
      ψ (bitsEquiv 2 z)) = controlledNativeFocusedState select π other ψ := by
  funext z s
  simp only [controlledNativeFocusedState, controlledNativeInputKeys, focusSelectedRegister,
    selectedRegister_symm_unused]

/-- In the literal controlled invocation, hold the live and lower endpoint
keys fixed and average only the consumed physical packet keys. -/
noncomputable def controlledNativeRawDensity {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (other : Spectators select → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool) (ψ : Qubits n → Ref → ℂ)
    (e f : Fin 8 → Pad (Positions v)) (raw : Fin 8 → BellRecord v) (b : Fin 8 → BellLabel)
    (a a' : RegisterBasis v n) (down down' : Fin 2 → Report v) (r s : Ref) : ℂ :=
  (Fintype.card (BellPads v 8) : ℂ)⁻¹ * ∑ P : BellPads v 8,
    let K := bellPads v 8 P
    let p j := (K j).1
    let q j := (K j).2
    let k := controlledNativeInputKeys select split tr p q other
    let F := attackedNativeControlledCNOTAt select split tr π p q e f output c
      (encodeRegister v n π k ψ) raw
    if decodeBellPairs v 8 π p q raw = some b then F down a r * star (F down' a' s) else 0

/-- The original controlled-CNOT report average removes each fixed low-weight
physical history or rejects. Both output tracks and all spectator coherences
are still present for a joint ciphertext residual. -/
theorem controlledNativeRawDensity_lowWeight {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (other : Spectators select → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool) (ψ : Qubits n → Ref → ℂ)
    (e f : Fin 8 → Pad (Positions v)) (raw : Fin 8 → BellRecord v) (b : Fin 8 → BellLabel)
    (a a' : RegisterBasis v n) (down down' : Fin 2 → Report v) (r s : Ref)
    (he : ∀ j, (MeasurementBasis.x.flipSupport (e j)).card < 3 ^ v)
    (hf : ∀ j, (MeasurementBasis.z.flipSupport (f j)).card < 3 ^ v) :
    controlledNativeRawDensity select split tr π other output c ψ e f raw b a a' down down' r s =
      if bellPairHistoryPasses v 8 π e f then
        let I := layerReports tr (splitLayerLabels split b).1
        let J := layerReports tr (splitLayerLabels split b).2
        let k' := updateOutputKeys tr π output (gadgetOutputFrames cnotFrameUpdate c I J)
        let φ := idealControlledGadget c bundleCNOT (controlledNativeFocusedState select π other ψ)
          (fun z _ => cnotLowerTrack z)
        let σ := plusTrapScale (Fin 2) ^ 8
        (Fintype.card (Fin 8 → BellRecord v) : ℂ)⁻¹ * ((σ * star σ) *
          (encodeTracks tr v π k' φ (joinCipherTracks tr (a ∘ select) down) ((fun j => a j.1),r) *
            star (encodeTracks tr v π k' φ (joinCipherTracks tr (a' ∘ select) down') ((fun j => a' j.1),s))))
      else 0 := by
  let φ := controlledNativeFocusedState select π other ψ
  have hPhysical (p q : Fin 8 → Pad (Positions v)) (a : RegisterBasis v n)
      (down : Fin 2 → Report v) (r : Ref) :
      attackedNativeControlledCNOTAt select split tr π p q e f output c
        (encodeRegister v n π (controlledNativeInputKeys select split tr p q other) ψ) raw down a r =
      attackedBellPairs v 8 π p q e f (controlledBellInput split tr π output c bundleCNOT
        φ (fun z _ => cnotLowerTrack z)) raw (joinCipherTracks tr (a ∘ select) down,((fun j => a j.1),r)) := by
    rw [attackedNativeControlledCNOTAt_eq_attackedBellPairs select split tr π
        (controlledNativeInputKeys select split tr p q other) p q e f output c
        (controlledNativeInputKeys_used select split tr p q other),
      focusSelectedRegister_controlledNativeInputKeys]
  simp only [controlledNativeRawDensity, hPhysical]
  exact controlledGadgetRawDensity_eq split tr π output c bundleCNOT cnotFrameUpdate
    (fun _ => 1) (fun p ψ a t => by simpa only [one_mul] using bundleCNOT_frame p ψ a t)
    (fun _ => by simp) φ (fun z _ => cnotLowerTrack z) e f he hf raw b
      (joinCipherTracks tr (a ∘ select) down,((fun j => a j.1),r))
      (joinCipherTracks tr (a' ∘ select) down',((fun j => a' j.1),s))

/-- The unused controlled-gadget output is a normalized encrypted copy of
its fixed zero track under the actual updated lower keys. -/
noncomputable def encodedCNOTLowerTrack (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (key : Fin 4 → Pad (Positions v)) (down : Fin 2 → Report v) : ℂ :=
  encodeSingleTrack v π (trackKeys tr key true) (fun z (_ : Unit) => cnotLowerTrack z) down ()

theorem encodedCNOTLowerTrack_weight (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (key : Fin 4 → Pad (Positions v)) :
    (∑ down, star (encodedCNOTLowerTrack v tr π key down) * encodedCNOTLowerTrack v tr π key down) = 1 := by
  simp only [mul_comm (star _), encodedCNOTLowerTrack, encodeSingleTrack_weight, cnotLowerTrack,
    apply_ite (star : ℂ → ℂ), star_zero, star_one, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem encodeTracks_controlledCNOT_lower {Ref : Type*} {v : ℕ} (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (key : Fin 4 → Pad (Positions v)) (c : Bool)
    (ψ : BinaryWord (Fin 2) → Ref → ℂ) (up down : Fin 2 → Report v) (r : Ref) :
    encodeTracks tr v π key (idealControlledGadget c bundleCNOT ψ (fun z _ => cnotLowerTrack z))
        (joinCipherTracks tr up down) r =
      encodeSingleTrack v π (trackKeys tr key false) (if c then trackGate bundleCNOT ψ else ψ) up r *
        encodedCNOTLowerTrack v tr π key down := by
  cases c <;> simp only [idealControlledGadget, controlledCNOT_keepsLower, Bool.false_eq_true,
    if_false, if_true, encodeTracks_tensor, encodedCNOTLowerTrack] <;> rfl

/-- Complete low-weight native controlled output. Its upper register has the
literal verifier keys and logical gate. Its independent lower packet remains
available, including off-diagonal entries, for any later ciphertext action. -/
theorem controlledNativeRawDensity_lowWeight_register {Ref : Type*} {v n : ℕ}
    (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (key : RegisterKeys v n)
    (output : Fin 4 → Pad (Positions v)) (c : Bool) (ψ : Qubits n → Ref → ℂ)
    (e f : Fin 8 → Pad (Positions v)) (raw : Fin 8 → BellRecord v) (b : Fin 8 → BellLabel)
    (a a' : RegisterBasis v n) (down down' : Fin 2 → Report v) (r s : Ref)
    (he : ∀ j, (MeasurementBasis.x.flipSupport (e j)).card < 3 ^ v)
    (hf : ∀ j, (MeasurementBasis.z.flipSupport (f j)).card < 3 ^ v) :
    controlledNativeRawDensity select split tr π (fun j => key j.1) output c ψ e f raw b a a' down down' r s =
      if bellPairHistoryPasses v 8 π e f then
        let I := layerReports tr (splitLayerLabels split b).1
        let J := layerReports tr (splitLayerLabels split b).2
        let k' := updateOutputKeys tr π output (gadgetOutputFrames cnotFrameUpdate c I J)
        let L := encodedCNOTLowerTrack v tr π k'
        let U := encodeRegister v n π (controlledRegisterKeys select split tr π key output c b)
          (if c then logicalCNOTAt select ψ else ψ)
        let σ := plusTrapScale (Fin 2) ^ 8
        (Fintype.card (Fin 8 → BellRecord v) : ℂ)⁻¹ *
          ((σ * star σ) * ((U a r * L down) * star (U a' s * L down')))
      else 0 := by
  rw [controlledNativeRawDensity_lowWeight select split tr π _ output c ψ e f raw b a a' down down' r s he hf]
  by_cases h : bellPairHistoryPasses v 8 π e f
  · rw [if_pos h, if_pos h]
    have hFocus : controlledNativeFocusedState select π (fun j => key j.1) ψ =
        fun z => focusSelectedRegister select π key ψ (bitsEquiv 2 z) := by
      funext z t
      simp only [controlledNativeFocusedState, focusSelectedRegister, selectedRegister_symm_unused]
    simp only [encodeTracks_controlledCNOT_lower, hFocus, controlledCNOT_upper_eq_register]
  · rw [if_neg h, if_neg h]

end QSampVerif.CCZInjection
