import Theorems.Lem_QSampVerif_AuthenticatedRegisterCNOT
import Theorems.Lem_QSampVerif_CCZPhysicalHonestControlled

set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary GardenHose

/-- The upper track encoding of the selected actual gadget is exactly the
same blockwise physical encoding as the live authenticated register. -/
theorem encodeSingleTrack_eq_register {Ref : Type*} {v m : ℕ}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v m)
    (ψ : Qubits m → Ref → ℂ) (a : RegisterBasis v m) (r : Ref) :
    encodeSingleTrack v π k (fun z t => ψ (bitsEquiv m z) t) a r = encodeRegister v m π k ψ a r := by
  unfold encodeSingleTrack encodeRegister
  rw [← Equiv.sum_comp (bitsEquiv m)]
  rfl

private theorem bitsEquiv_bundleCNOT (z : BinaryWord (Fin 2)) :
    bitsEquiv 2 (bundleCNOTWord z) = ![bitsEquiv 2 z 0, xor (bitsEquiv 2 z 0) (bitsEquiv 2 z 1)] := by
  funext i
  have h (a b : ZMod 2) : decide (a + b = 1) = xor (decide (b = 1)) (decide (a = 1)) := by decide +revert
  fin_cases i
  · rfl
  · simp [bitsOfZMod, bundleCNOTWord, h]

/-- The exact whole-register key after the selected controlled gadget's
second teleportation layer, retaining every unrelated physical block's pad. -/
noncomputable def controlledRegisterKeys {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (key : RegisterKeys v n) (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (b : Fin 8 → BellLabel) : RegisterKeys v n :=
  let i := layerReports tr (splitLayerLabels split b).1
  let j := layerReports tr (splitLayerLabels split b).2
  let kept := trackKeys tr (updateOutputKeys tr π output (gadgetOutputFrames cnotFrameUpdate c i j)) false
  (selectedRegister select (Pad (Positions v))).symm (kept,fun j => key j.1)

/-- The controlled gadget's encrypted upper output is the actual addressed
register with precisely its two updated keys and unchanged spectators. -/
theorem controlledCNOT_upper_eq_register {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n)
    (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (ψ : Qubits n → Ref → ℂ) (b : Fin 8 → BellLabel) (a : RegisterBasis v n) (r : Ref) :
    let φ (z : BinaryWord (Fin 2)) := focusSelectedRegister select π k ψ (bitsEquiv 2 z)
    let I := layerReports tr (splitLayerLabels split b).1
    let J := layerReports tr (splitLayerLabels split b).2
    let out := trackKeys tr (updateOutputKeys tr π output (gadgetOutputFrames cnotFrameUpdate c I J)) false
    encodeSingleTrack v π out (if c then trackGate bundleCNOT φ else φ) (a ∘ select)
      ((fun j : {j : Fin n // j ∉ Set.range select} => a j.1),r) =
    encodeRegister v n π (controlledRegisterKeys select split tr π k output c b)
      (if c then logicalCNOTAt select ψ else ψ) a r := by
  let φ := focusSelectedRegister select π k ψ
  let other := (fun j : {j : Fin n // j ∉ Set.range select} => a j.1)
  let i := layerReports tr (splitLayerLabels split b).1
  let j := layerReports tr (splitLayerLabels split b).2
  let out := trackKeys tr (updateOutputKeys tr π output (gadgetOutputFrames cnotFrameUpdate c i j)) false
  let next := controlledRegisterKeys select split tr π k output c b
  change encodeSingleTrack v π out
    (if c then trackGate bundleCNOT (fun z t => φ (bitsEquiv 2 z) t) else (fun z t => φ (bitsEquiv 2 z) t))
      (a ∘ select) (other,r) = encodeRegister v n π next (if c then logicalCNOTAt select ψ else ψ) a r
  rw [encodeRegister_select select]
  have hKey : next ∘ select = out := funext fun j => selectedRegister_symm_used select _ _ j
  have hFocus (f : Qubits n → Ref → ℂ) : focusSelectedRegister select π next f =
      focusSelectedRegister select π k f := by
    funext a ar
    unfold focusSelectedRegister next controlledRegisterKeys
    simp only [selectedRegister_symm_unused]
  rw [hKey, hFocus]
  cases c
  · exact encodeSingleTrack_eq_register π out φ (a ∘ select) (other,r)
  · have h (z : BinaryWord (Fin 2)) (t : ({j : Fin n // j ∉ Set.range select} → Report v) × Ref) :
        trackGate bundleCNOT (fun z t => φ (bitsEquiv 2 z) t) z t =
          logicalCNOT₂ φ (bitsEquiv 2 z) t := by
      rw [trackGate_bundleCNOT, bitsEquiv_bundleCNOT]
      rfl
    simp only [if_true, focusSelectedRegister_cnot]
    rw [show trackGate bundleCNOT (fun z t => φ (bitsEquiv 2 z) t) =
      (fun z t => logicalCNOT₂ φ (bitsEquiv 2 z) t) from funext fun z => funext (h z)]
    exact encodeSingleTrack_eq_register π out (logicalCNOT₂ φ) (a ∘ select) (other,r)

/-- For a fixed actual raw record and a fixed internal lower-track basis
index, the complete native controlled gadget outputs its exact updated
authenticated register, also on arbitrary entangled spectator coordinates. -/
theorem controlledCNOTRegister_raw {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n)
    (p q : Fin 8 → Pad (Positions v)) (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (ψ : Qubits n → Ref → ℂ) (raw : Fin 8 → BellRecord v) (b : Fin 8 → BellLabel)
    (hb : decodeBellPairs v 8 π p q raw = some b)
    (a : RegisterBasis v n) (down : Fin 2 → Report v) (r : Ref) :
    let φ := focusSelectedRegister select π k ψ
    let other := (fun j : {j : Fin n // j ∉ Set.range select} => a j.1)
    measureRawPairs v 8 (encodeBellPairs v 8 π p q
      (controlledBellInput split tr π output c bundleCNOT
        (fun z t => φ (bitsEquiv 2 z) t) (fun z _ => cnotLowerTrack z)))
      raw (joinCipherTracks tr (a ∘ select) down,(other,r)) =
    controlledCNOTRawScalar split tr π p q output c raw b down *
      encodeRegister v n π (controlledRegisterKeys select split tr π k output c b)
        (if c then logicalCNOTAt select ψ else ψ) a r := by
  dsimp only
  rw [controlledCNOTHonestRawAmplitude split tr π p q output c _ raw b hb]
  exact congrArg (controlledCNOTRawScalar split tr π p q output c raw b down * ·)
    (controlledCNOT_upper_eq_register select split tr π k output c ψ b a r)

end QSampVerif.TrapCode
