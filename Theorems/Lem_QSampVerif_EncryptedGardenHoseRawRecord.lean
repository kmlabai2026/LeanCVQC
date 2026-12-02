import Theorems.Lem_QSampVerif_BellRawRecordUniform
import Theorems.Lem_QSampVerif_EncryptedGardenHoseLowWeight

set_option autoImplicit false

namespace QSampVerif.GardenHose

open QAlgorithms PauliBinary TrapCode
open scoped Matrix Classical

/-- Accepted density for the actual two-layer encrypted gadget at one fixed
physical record, averaged only over its consumed pads. -/
noncomputable def controlledGadgetRawDensity {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (ψ χ : BinaryWord (Fin m) → Ref → ℂ) (eX eZ : Fin N → Pad (Positions v))
    (raw : Fin N → BellRecord v) (b : Fin N → BellLabel)
    (o o' : (Fin n → Report v) × Ref) : ℂ :=
  (Fintype.card (BellPads v N) : ℂ)⁻¹ * ∑ C : BellPads v N,
    let K := bellPads v N C
    let p i := (K i).1
    let q i := (K i).2
    let A := attackedBellPairs v N π p q eX eZ (controlledBellInput split tr π k c E ψ χ) raw
    if decodeBellPairs v N π p q raw = some b then A o * star (A o') else 0

/-- At each original physical record the fixed low-weight history either rejects or
has the exact encrypted Clifford density under the verifier's new endpoint keys.
The uniform physical report factor stays available when a residual reads that report. -/
theorem controlledGadgetRawDensity_eq {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (f : BinaryWord (Fin m) × BinaryWord (Fin m) → BinaryWord (Fin m) × BinaryWord (Fin m))
    (θ : BinaryWord (Fin m) × BinaryWord (Fin m) → ℂ)
    (hc : ∀ (p : BinaryWord (Fin m) × BinaryWord (Fin m))
       (φ : BinaryWord (Fin m) → Ref → ℂ) a t,
      trackGate E (frame p φ) a t = θ p * frame (f p) (trackGate E φ) a t)
    (hθ : ∀ p, θ p * star (θ p) = 1)
    (ψ χ : BinaryWord (Fin m) → Ref → ℂ) (eX eZ : Fin N → Pad (Positions v))
    (heX : ∀ i, (MeasurementBasis.x.flipSupport (eX i)).card < 3 ^ v)
    (heZ : ∀ i, (MeasurementBasis.z.flipSupport (eZ i)).card < 3 ^ v)
    (raw : Fin N → BellRecord v) (b : Fin N → BellLabel)
    (o o' : (Fin n → Report v) × Ref) :
    controlledGadgetRawDensity split tr π k c E ψ χ eX eZ raw b o o' =
    if bellPairHistoryPasses v N π eX eZ then
      let i := layerReports tr (splitLayerLabels split b).1
      let j := layerReports tr (splitLayerLabels split b).2
      let k' := updateOutputKeys tr π k (gadgetOutputFrames f c i j)
      let φ := idealControlledGadget c E ψ χ
      let σ := plusTrapScale (Fin m) ^ 8
      (Fintype.card (Fin N → BellRecord v) : ℂ)⁻¹ *
        ((σ * star σ) * (encodeTracks tr v π k' φ o.1 o.2 * star (encodeTracks tr v π k' φ o'.1 o'.2)))
    else 0 := by
  let U := controlledBellInput split tr π k c E ψ χ
  have h := controlledGadget_lowWeight_raw split tr π k c E ψ χ eX eZ heX heZ raw b o o'
  dsimp only at h
  by_cases hPass : bellPairHistoryPasses v N π eX eZ
  · rw [if_pos hPass] at h ⊢
    have hRaw : controlledGadgetRawDensity split tr π k c E ψ χ eX eZ raw b o o' =
        honestRawBellDensity v N π U raw b o o' :=
      congrArg ((Fintype.card (BellPads v N) : ℂ)⁻¹ * ·) h
    rw [hRaw]
    rw [honestRawBellDensity_uniform]
    let p (_ : Fin N) : Pad (Positions v) := ⟨0, 0⟩
    rw [← reportDensity_parallelEncryptedBell v N π p p U b o o']
    congr 1
    have hIdeal := reportDensity_encryptedControlledGadget split tr π p p k
      c false E f θ hc hθ ψ χ b o.1 o'.1 o.2 o'.2
    simp only [Bool.xor_false, Prod.eta] at hIdeal
    exact hIdeal
  · rw [if_neg hPass] at h ⊢
    exact (congrArg ((Fintype.card (BellPads v N) : ℂ)⁻¹ * ·) h).trans (mul_zero _)

end QSampVerif.GardenHose
