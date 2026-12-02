import Theorems.Lem_QSampVerif_EncryptedGardenHoseTrace
import Theorems.Lem_QSampVerif_TrapCodeLowWeightParallelBell

set_option autoImplicit false

namespace QSampVerif.GardenHose

open QAlgorithms PauliBinary TrapCode
open scoped Matrix Classical

/-- Both layers' measured packets, keeping the encrypted endpoint registers and an
arbitrary reference. The fixed route selects the actual resource before consumption. -/
noncomputable def controlledBellInput {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (ψ χ : BinaryWord (Fin m) → Ref → ℂ) (u : Fin N → BellLabel)
    (out : (Fin n → Report v) × Ref) : ℂ :=
  encodeTracks tr v π k (fun z t => gadgetInputs split tr c E (tensorTracks ψ χ) u (z,t))
    out.1 out.2

/-- Independent X and Z mask components for each consumed packet in the two layers. -/
abbrev ConsumedKeys (v N : ℕ) := Fin N → (Report v × Report v) × (Report v × Report v)

private def asPadTable (v N : ℕ) :
    ConsumedKeys v N ≃ (Fin N → Pad (Positions v) × Pad (Positions v)) :=
  Equiv.piCongrRight fun _ => (padComponents (Positions v)).prodCongr (padComponents (Positions v))

/-- On a fixed raw report and decoded label, a low-weight history in the measured
packets of the actual two-layer encrypted gadget is the matching honest instrument
or zero. Endpoint ciphertexts, their keys, and the reference are retained. -/
theorem controlledGadget_lowWeight_raw {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (ψ χ : BinaryWord (Fin m) → Ref → ℂ) (e f : Fin N → Pad (Positions v))
    (he : ∀ i, (MeasurementBasis.x.flipSupport (e i)).card < 3 ^ v)
    (hf : ∀ i, (MeasurementBasis.z.flipSupport (f i)).card < 3 ^ v)
    (raw : Fin N → BellRecord v) (b : Fin N → BellLabel)
    (o o' : (Fin n → Report v) × Ref) :
    let U := controlledBellInput split tr π k c E ψ χ
    (∑ C : ConsumedKeys v N,
      let K := asPadTable v N C
      let p i := (K i).1
      let q i := (K i).2
      let A := attackedBellPairs v N π p q e f U raw
      if decodeBellPairs v N π p q raw = some b then A o * star (A o') else 0) =
    if bellPairHistoryPasses v N π e f then
      ∑ C : ConsumedKeys v N,
        let K := asPadTable v N C
        let p i := (K i).1
        let q i := (K i).2
        let H := measureRawPairs v N (encodeBellPairs v N π p q U) raw
        if decodeBellPairs v N π p q raw = some b then H o * star (H o') else 0
    else 0 :=
  sumAttackedBellPairs_rawDensity v N π e f _ raw b o o' he hf

/-- The coordinate of the accepted instrument with both Bell layers' raw records
summed and the consumed pads averaged. The output endpoint pads remain fixed. -/
noncomputable def controlledGadgetAttackedDensity {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (ψ χ : BinaryWord (Fin m) → Ref → ℂ) (e f : Fin N → Pad (Positions v))
    (b : Fin N → BellLabel) (o o' : (Fin n → Report v) × Ref) : ℂ :=
  (Fintype.card (ConsumedKeys v N) : ℂ)⁻¹ *
    ∑ C : ConsumedKeys v N,
      let K := asPadTable v N C
      let p i := (K i).1
      let q i := (K i).2
      reportDensity (decodeBellPairs v N π p q)
        (attackedBellPairs v N π p q e f (controlledBellInput split tr π k c E ψ χ)) b o o'

private theorem reportDensity_eq_rawSum {Ω Ref B : Type*} [Fintype Ω] [DecidableEq B]
    (decode : Ω → Option B) (A : Ω → Ref → ℂ) (b : B) (r s : Ref) :
    reportDensity decode A b r s = ∑ raw, if decode raw = some b then A raw r * star (A raw s) else 0 := by
  rw [reportDensity, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro raw _
  by_cases h : decode raw = some b <;> simp [h]

/-- For a low-weight fixed Pauli history, the actual controlled gadget either
rejects or implements the selected Clifford action with its honest Born weight
and exact live endpoint frame. -/
theorem controlledGadget_lowWeight {Ref : Type*} {N n m v : ℕ}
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
    (b : Fin N → BellLabel) (o o' : (Fin n → Report v) × Ref) :
    controlledGadgetAttackedDensity split tr π k c E ψ χ eX eZ b o o' =
    if bellPairHistoryPasses v N π eX eZ then
      let i := layerReports tr (splitLayerLabels split b).1
      let j := layerReports tr (splitLayerLabels split b).2
      let k' := updateOutputKeys tr π k (gadgetOutputFrames f c i j)
      let φ := idealControlledGadget c E ψ χ
      let σ := plusTrapScale (Fin m) ^ 8
      (σ * star σ) * (encodeTracks tr v π k' φ o.1 o.2 * star (encodeTracks tr v π k' φ o'.1 o'.2))
    else 0 := by
  let U := controlledBellInput split tr π k c E ψ χ
  let P (C : ConsumedKeys v N) (i : Fin N) := (asPadTable v N C i).1
  let Q (C : ConsumedKeys v N) (i : Fin N) := (asPadTable v N C i).2
  let D (C : ConsumedKeys v N) := decodeBellPairs v N π (P C) (Q C)
  let A (C : ConsumedKeys v N) := attackedBellPairs v N π (P C) (Q C) eX eZ U
  let H (C : ConsumedKeys v N) := measureRawPairs v N (encodeBellPairs v N π (P C) (Q C) U)
  let i := layerReports tr (splitLayerLabels split b).1
  let j := layerReports tr (splitLayerLabels split b).2
  let k' := updateOutputKeys tr π k (gadgetOutputFrames f c i j)
  let φ := idealControlledGadget c E ψ χ
  let σ := plusTrapScale (Fin m) ^ 8
  let W := (σ * star σ) * (encodeTracks tr v π k' φ o.1 o.2 * star (encodeTracks tr v π k' φ o'.1 o'.2))
  change (Fintype.card (ConsumedKeys v N) : ℂ)⁻¹ * (∑ C, reportDensity (D C) (A C) b o o') =
    if bellPairHistoryPasses v N π eX eZ then W else 0
  have hA (raw : Fin N → BellRecord v) :
      (∑ C, if D C raw = some b then A C raw o * star (A C raw o') else 0) =
      if bellPairHistoryPasses v N π eX eZ then
        ∑ C, if D C raw = some b then H C raw o * star (H C raw o') else 0 else 0 :=
    controlledGadget_lowWeight_raw split tr π k c E ψ χ eX eZ heX heZ raw b o o'
  simp only [reportDensity_eq_rawSum]
  rw [Finset.sum_comm]
  have hh : (∑ raw : Fin N → BellRecord v, ∑ C : ConsumedKeys v N,
      if D C raw = some b then A C raw o * star (A C raw o') else 0) =
      ∑ raw : Fin N → BellRecord v, if bellPairHistoryPasses v N π eX eZ then
        ∑ C : ConsumedKeys v N,
          if D C raw = some b then H C raw o * star (H C raw o') else 0 else 0 :=
    Finset.sum_congr rfl (fun raw _ => hA raw)
  rw [hh]
  by_cases h : bellPairHistoryPasses v N π eX eZ
  · simp only [h, if_true]
    rw [Finset.sum_comm]
    simp only [← reportDensity_eq_rawSum]
    have hW (C : ConsumedKeys v N) : reportDensity (D C) (H C) b o o' = W := by
      have hmasked := reportDensity_encryptedControlledGadget split tr π (P C) (Q C) k
        c false E f θ hc hθ ψ χ b o.1 o'.1 o.2 o'.2
      simp only [Bool.xor_false, Prod.eta] at hmasked
      exact hmasked
    simp only [hW, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (ConsumedKeys v N) : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  · simp [h]

/-- The same low-weight identity survives the physical lower-track discard.
The retained track is exactly the chosen linear Clifford action on arbitrary
data entangled with the reference, encrypted under the updated output keys. -/
theorem controlledGadget_lowWeight_retainedTrack {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (f : BinaryWord (Fin m) × BinaryWord (Fin m) → BinaryWord (Fin m) × BinaryWord (Fin m))
    (θ : BinaryWord (Fin m) × BinaryWord (Fin m) → ℂ)
    (hc : ∀ (p : BinaryWord (Fin m) × BinaryWord (Fin m))
       (φ : BinaryWord (Fin m) → Ref → ℂ) a t,
      trackGate E (frame p φ) a t = θ p * frame (f p) (trackGate E φ) a t)
    (hθ : ∀ p, θ p * star (θ p) = 1)
    (ψ : BinaryWord (Fin m) → Ref → ℂ) (χ : BinaryWord (Fin m) → ℂ)
    (hχ : (∑ z, χ z * star (χ z)) = 1)
    (hE : (∑ z, trackGate E (fun a (_ : Unit) => χ a) z () *
      star (trackGate E (fun a (_ : Unit) => χ a) z ())) = 1)
    (eX eZ : Fin N → Pad (Positions v))
    (heX : ∀ i, (MeasurementBasis.x.flipSupport (eX i)).card < 3 ^ v)
    (heZ : ∀ i, (MeasurementBasis.z.flipSupport (eZ i)).card < 3 ^ v)
    (b : Fin N → BellLabel) (up up' : Fin m → Report v) (r s : Ref) :
    (∑ down : Fin m → Report v,
      controlledGadgetAttackedDensity split tr π k c E ψ (fun z _ => χ z) eX eZ b
        (joinCipherTracks tr up down, r) (joinCipherTracks tr up' down, s)) =
    if bellPairHistoryPasses v N π eX eZ then
      let i := layerReports tr (splitLayerLabels split b).1
      let j := layerReports tr (splitLayerLabels split b).2
      let k' := updateOutputKeys tr π k (gadgetOutputFrames f c i j)
      let φ := if c then trackGate E ψ else ψ
      let σ := plusTrapScale (Fin m) ^ 8
      (σ * star σ) *
        (encodeSingleTrack v π (trackKeys tr k' false) φ up r *
          star (encodeSingleTrack v π (trackKeys tr k' false) φ up' s))
    else 0 := by
  simp only [controlledGadget_lowWeight split tr π k c E f θ hc hθ ψ _ eX eZ heX heZ b]
  by_cases h : bellPairHistoryPasses v N π eX eZ
  · simp only [h, if_true, ← Finset.mul_sum, traceEncodedControlledLower tr π _ c E ψ χ hχ hE up up' r s]
  · simp [h]

end QSampVerif.GardenHose
