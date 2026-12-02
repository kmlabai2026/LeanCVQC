import Theorems.Lem_QSampVerif_EncryptedGardenHoseRawRecord

set_option autoImplicit false

namespace QSampVerif.GardenHose

open PauliBinary TrapCode
open scoped Matrix Classical

/-- Two independent freshly prepared zero ancillas occupy the lower CNOT track. -/
noncomputable def cnotLowerTrack (x : BinaryWord (Fin 2)) : ℂ := if x = 0 then 1 else 0

private theorem cnotLowerTrack_norm :
    (∑ z, cnotLowerTrack z * star (cnotLowerTrack z)) = 1 := by
  simp only [cnotLowerTrack, apply_ite (star : ℂ → ℂ), star_zero, star_one, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem bundleCNOTWord_eq_zero (z : BinaryWord (Fin 2)) :
    bundleCNOTWord z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h0 : z 0 = 0 := congrFun h 0
    have h1 : z 1 + z 0 = 0 := congrFun h 1
    rw [h0, add_zero] at h1
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · rintro rfl
    funext i
    fin_cases i <;> simp [bundleCNOTWord]

/-- Each of the three actual controlled CNOT corrections in one CCZ-use circuit
keeps all eight physical Bell pairs' raw reports. The low-weight accepted branch
is the ideal selected CNOT on the retained track and its exact updated live pads. -/
theorem controlledCNOTRawDensity_retainedTrack {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : Fin 4 → Pad (Positions v)) (c : Bool)
    (ψ : BinaryWord (Fin 2) → Ref → ℂ) (eX eZ : Fin 8 → Pad (Positions v))
    (heX : ∀ i, (MeasurementBasis.x.flipSupport (eX i)).card < 3 ^ v)
    (heZ : ∀ i, (MeasurementBasis.z.flipSupport (eZ i)).card < 3 ^ v)
    (raw : Fin 8 → BellRecord v) (b : Fin 8 → BellLabel) (up up' : Fin 2 → Report v) (r s : Ref) :
    (∑ down : Fin 2 → Report v,
      controlledGadgetRawDensity split tr π k c bundleCNOT ψ (fun z _ => cnotLowerTrack z)
        eX eZ raw b (joinCipherTracks tr up down, r) (joinCipherTracks tr up' down, s)) =
    if bellPairHistoryPasses v 8 π eX eZ then
      let i := layerReports tr (splitLayerLabels split b).1
      let j := layerReports tr (splitLayerLabels split b).2
      let k' := updateOutputKeys tr π k (gadgetOutputFrames cnotFrameUpdate c i j)
      let φ := if c then trackGate bundleCNOT ψ else ψ
      let σ := plusTrapScale (Fin 2) ^ 8
      (Fintype.card (Fin 8 → BellRecord v) : ℂ)⁻¹ * ((σ * star σ) *
        (encodeSingleTrack v π (trackKeys tr k' false) φ up r *
          star (encodeSingleTrack v π (trackKeys tr k' false) φ up' s)))
    else 0 := by
  have hχ : (∑ z, trackGate bundleCNOT (fun a (_ : Unit) => cnotLowerTrack a) z () *
      star (trackGate bundleCNOT (fun a (_ : Unit) => cnotLowerTrack a) z ())) = 1 := by
    simp only [trackGate_bundleCNOT, cnotLowerTrack, bundleCNOTWord_eq_zero]
    exact cnotLowerTrack_norm
  exact controlledGadgetRawDensity_retainedTrack split tr π k c bundleCNOT cnotFrameUpdate
    (fun _ => 1) (fun p φ a t => by simpa only [one_mul] using bundleCNOT_frame p φ a t)
    (fun _ => by simp) ψ cnotLowerTrack cnotLowerTrack_norm hχ eX eZ heX heZ raw b up up' r s

end QSampVerif.GardenHose
