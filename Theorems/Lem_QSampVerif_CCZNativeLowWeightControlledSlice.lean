import Theorems.Lem_QSampVerif_CCZNativeLowWeightBellSlice
import Theorems.Lem_QSampVerif_CCZNativeControlledPauliHistory

set_option autoImplicit false
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose Distillation
open scoped Matrix Classical

private abbrev ControlledWord (v : ℕ) := Fin (8 * (3 * 7 ^ v + 3 * 7 ^ v)) → ZMod 2

private theorem decodeBell_reindex_unpadded (v : ℕ) (π : Equiv.Perm (Positions v)) (raw : BellRecord v) :
    decodeBell v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (raw.1 ∘ π,raw.2 ∘ π) =
      decodeBell v π ⟨0,0⟩ ⟨0,0⟩ raw := by
  simp only [decodeBell, cnotPadUpdate, add_zero, decodeRawX, decodeRawZ, rawXIndex, rawZIndex,
    Equiv.coe_refl, Function.comp_id]

private theorem decodeBellPairs_reindex_unpadded (v n : ℕ) (π : Equiv.Perm (Positions v))
    (raw : Fin n → BellRecord v) :
    decodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun j => ((raw j).1 ∘ π, (raw j).2 ∘ π)) =
      decodeBellPairs v n π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) raw := by
  cases h₁ : decodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun j => ((raw j).1 ∘ π, (raw j).2 ∘ π)) with
  | none =>
    cases h₂ : decodeBellPairs v n π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) raw with
    | none => rfl
    | some b =>
      exfalso
      have hs := (decodeBellPairs_eq_some v n (Equiv.refl _) _ _
        (fun j => ((raw j).1 ∘ π, (raw j).2 ∘ π)) b).2
        (fun j => (decodeBell_reindex_unpadded v π (raw j)).trans
          ((decodeBellPairs_eq_some v n π _ _ raw b).1 h₂ j))
      rw [h₁] at hs
      cases hs
  | some b =>
    symm
    apply (decodeBellPairs_eq_some v n π _ _ raw b).2
    intro j
    rw [← decodeBell_reindex_unpadded v π (raw j)]
    exact (decodeBellPairs_eq_some v n (Equiv.refl _) _ _ _ b).1 h₁ j

private theorem preparePhysicalBellRead_loadedControlled_apply {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (c : Bool)
    (φ : RegisterBasis v n → Ref → ℂ) (w : ControlledWord v) (a : RegisterBasis v n)
    (down : Fin 2 → Report v) (r : Ref) :
    let P := loadedControlledPreparation v select split tr Ref
    let zero {k : Type} : k → Pad (Positions v) := fun _ => ⟨0,0⟩
    let ψ (s : LoadedControlledBasis v (n := n) split tr Ref) :=
      φ s.2.1 s.2.2 * controlledResourceCipher split tr (Equiv.refl _) zero zero zero c s.1.1 s.1.2
    let raw := (packBellWords v 8).symm w
    let s := (loadedControlledOutputEquiv v select tr Ref).symm (down,a,r)
    (preparePhysicalBellRead v 8 π P *ᵥ ψ) (w,s) =
      physicalControlledCNOTAt select split tr (Equiv.refl _) zero zero zero c φ
        (fun j => ((raw j).1 ∘ π, (raw j).2 ∘ π)) down a r := by
  dsimp only
  rw [preparePhysicalBellRead_apply]
  simp only [loadedControlledPreparation_initialized]
  rfl

/-- The literal controlled-CNOT resource in a clear register implements the
selected logical gate on any working and private reference state. Each
individual lower-packet coordinate and raw Bell report remains present. -/
theorem loadedControlled_nativeSlice_lowWeight {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (c : Bool)
    (φ : Qubits n → Ref → ℂ) (w : ControlledWord v) (b : Fin 8 → BellLabel)
    (e f : Fin 8 → Pad (Positions v))
    (hW : w ∈ strictBellWords v 8 π b)
    (he : ∀ j, ((MeasurementBasis.x).flipSupport (e j)).card < 3 ^ v)
    (hf : ∀ j, ((MeasurementBasis.z).flipSupport (f j)).card < 3 ^ v)
    (a : RegisterBasis v n) (down : Fin 2 → Report v) (r : Ref) :
    let P := loadedControlledPreparation v select split tr Ref
    let zero {k : Type} : k → Pad (Positions v) := fun _ => ⟨0,0⟩
    let ψ (s : LoadedControlledBasis v (n := n) split tr Ref) :=
      encodeRegister v n (Equiv.refl _) zero φ s.2.1 s.2.2 *
        controlledResourceCipher split tr (Equiv.refl _) zero zero zero c s.1.1 s.1.2
    let y := w + bellPacketFaultWord v 8 e f
    let raw := (packBellWords v 8).symm y
    let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
    let s := (loadedControlledOutputEquiv v select tr Ref).symm (down,a,r)
    (preparePhysicalBellRead v 8 π P *ᵥ ψ) (y,s) =
      if bellPairHistoryPasses v 8 π e f then
        controlledCNOTRawScalar split tr (Equiv.refl _) zero zero zero c rd b down *
          encodeRegister v n (Equiv.refl _)
            (controlledRegisterKeys select split tr (Equiv.refl _) zero zero c b)
            (if c then logicalCNOTAt select φ else φ) a r
      else 0 := by
  dsimp only
  rw [preparePhysicalBellRead_loadedControlled_apply]
  let y := w + bellPacketFaultWord v 8 e f
  let raw := (packBellWords v 8).symm y
  let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
  let zero {k : Type} : k → Pad (Positions v) := fun _ => ⟨0,0⟩
  have hKeys : packetData (zero (k := Fin 8)) zero ∘ controlledInputSites split tr =
      zero ∘ select := by
    funext j
    simp [packetData, zero]
  have hDec := (decodeBellPairs_reindex_unpadded v 8 π raw).trans
    (strictBellWords_shifted_lowWeight v 8 π e f w b he hf hW)
  by_cases h : bellPairHistoryPasses v 8 π e f
  · rw [if_pos h]
    exact physicalControlledCNOTAt_factor select split tr (Equiv.refl _) zero zero zero zero c
      hKeys φ rd b (hDec.trans (if_pos h)) a down r
  · rw [if_neg h]
    exact physicalControlledCNOTAt_reject select split tr (Equiv.refl _) zero zero zero zero c
      hKeys φ rd (hDec.trans (if_neg h)) a down r

alias loadedControlledPhysicalRead_apply := preparePhysicalBellRead_loadedControlled_apply
alias decodeBellPairs_clearPerm := decodeBellPairs_reindex_unpadded

end QSampVerif.CCZInjection
