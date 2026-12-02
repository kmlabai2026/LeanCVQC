import Theorems.Lem_QSampVerif_CCZPhysicalGateInstruments

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose PauliBinary
open scoped Classical Matrix

/-- Matrix for the retained, independently encrypted output track. -/
noncomputable def physicalSingleTrackMatrix {m : ℕ} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p : Fin m → Pad (Positions v)) : Matrix (Fin m → Report v) (BinaryWord (Fin m)) ℂ :=
  Matrix.of fun a z => ∏ i,
    encrypt π (p i) (encodeWithTraps v (fun c (_ : Unit) => if c = bitsOfZMod z i then 1 else 0))
      (a i) ()

theorem physicalSingleTrackMatrix_apply {R : Type*} {m : ℕ} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p : Fin m → Pad (Positions v)) (ψ : BinaryWord (Fin m) → R → ℂ)
    (a : Fin m → Report v) (r : R) :
    (physicalSingleTrackMatrix v π p *ᵥ (ψ · r)) a = encodeSingleTrack v π p ψ a r := rfl

/-- One raw physical controlled-CNOT Kraus branch. Selecting a basis word from
the discarded lower output track gives the Kraus index for its partial trace. -/
noncomputable def physicalControlledCNOTKraus {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : Fin 4 → Pad (Positions v)) (c : Bool)
    (p q e f : Fin 8 → Pad (Positions v)) (raw : Fin 8 → BellRecord v)
    (b : Fin 8 → BellLabel) (down : Fin 2 → Report v) :
    Matrix (Fin 2 → Report v) (BinaryWord (Fin 2)) ℂ :=
  if decodeBellPairs v 8 π p q raw = some b then
    (physicalControlledGadgetMatrix split tr π k c bundleCNOT cnotLowerTrack p q e f).submatrix
      (fun up => (raw,joinCipherTracks tr up down)) id
  else 0

private theorem physicalControlledCNOTKraus_apply {R : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : Fin 4 → Pad (Positions v)) (c : Bool)
    (p q e f : Fin 8 → Pad (Positions v)) (raw : Fin 8 → BellRecord v)
    (b : Fin 8 → BellLabel) (down : Fin 2 → Report v)
    (ψ : BinaryWord (Fin 2) → R → ℂ) (up : Fin 2 → Report v) (r : R) :
    (physicalControlledCNOTKraus split tr π k c p q e f raw b down *ᵥ (ψ · r)) up =
      if decodeBellPairs v 8 π p q raw = some b then
        attackedBellPairs v 8 π p q e f
          (controlledBellInput split tr π k c bundleCNOT ψ (fun z _ => cnotLowerTrack z))
          raw (joinCipherTracks tr up down,r)
      else 0 := by
  unfold physicalControlledCNOTKraus
  split
  · exact physicalControlledGadgetMatrix_apply split tr π k c bundleCNOT ψ cnotLowerTrack
      p q e f raw (joinCipherTracks tr up down) r
  · simp only [Matrix.zero_mulVec, Pi.zero_apply]

/-- The matrix family with every physical Bell report retained and the lower output
discarded gives the exact selected-CNOT linear instrument on mixed inputs. -/
theorem physicalControlledCNOTInstrument_eq {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : Fin 4 → Pad (Positions v)) (c : Bool)
    (e f : Fin 8 → Pad (Positions v)) (raw : Fin 8 → BellRecord v) (b : Fin 8 → BellLabel)
    (he : ∀ i, (MeasurementBasis.x.flipSupport (e i)).card < 3 ^ v)
    (hf : ∀ i, (MeasurementBasis.z.flipSupport (f i)).card < 3 ^ v) :
    (∑ down : Fin 2 → Report v,
      (Fintype.card (BellPads v 8) : ℂ)⁻¹ • ∑ C : BellPads v 8,
        let p i := (bellPads v 8 C i).1
        let q i := (bellPads v 8 C i).2
        physicalConjugation (physicalControlledCNOTKraus split tr π k c p q e f raw b down)) =
    if bellPairHistoryPasses v 8 π e f then
      let i := layerReports tr (splitLayerLabels split b).1
      let j := layerReports tr (splitLayerLabels split b).2
      let k' := updateOutputKeys tr π k (gadgetOutputFrames cnotFrameUpdate c i j)
      let σ := plusTrapScale (Fin 2) ^ 8
      ((Fintype.card (Fin 8 → BellRecord v) : ℂ)⁻¹ * (σ * star σ)) •
        physicalConjugation (physicalSingleTrackMatrix v π (trackKeys tr k' false) *
          (if c then bundleCNOT else (1 : Matrix (BinaryWord (Fin 2)) (BinaryWord (Fin 2)) ℂ)))
    else 0 := by
  apply instrument_eq_of_dyads
  intro ψ χ
  let η (x : BinaryWord (Fin 2)) (r : Bool) := if r then χ x else ψ x
  have hη₀ : (η · false) = ψ := rfl
  have hη₁ : (η · true) = χ := rfl
  ext u w
  let P (C : BellPads v 8) (i : Fin 8) := (bellPads v 8 C i).1
  let Q (C : BellPads v 8) (i : Fin 8) := (bellPads v 8 C i).2
  let K (down : Fin 2 → Report v) (C : BellPads v 8) :=
    physicalControlledCNOTKraus split tr π k c (P C) (Q C) e f raw b down
  have hDown (down : Fin 2 → Report v) :
      (Fintype.card (BellPads v 8) : ℂ)⁻¹ *
          (∑ C, (K down C *ᵥ ψ) u * star ((K down C *ᵥ χ) w)) =
      controlledGadgetRawDensity split tr π k c bundleCNOT η (fun z _ => cnotLowerTrack z)
        e f raw b (joinCipherTracks tr u down,false) (joinCipherTracks tr w down,true) := by
    unfold controlledGadgetRawDensity
    apply congrArg ((Fintype.card (BellPads v 8) : ℂ)⁻¹ * ·)
    apply Finset.sum_congr rfl
    intro C _
    dsimp only [K, P, Q]
    rw [← hη₀, ← hη₁, physicalControlledCNOTKraus_apply, physicalControlledCNOTKraus_apply]
    split <;> simp_all
  have h := controlledCNOTRawDensity_retainedTrack split tr π k c η e f he hf raw b u w false true
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
    physicalConjugation_dyad, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  have hSum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 2 → Report v)))
    rfl (fun down _ => hDown down)
  rw [hSum]
  by_cases hp : bellPairHistoryPasses v 8 π e f
  · rw [if_pos hp] at h ⊢
    simp only [LinearMap.smul_apply, Matrix.smul_apply, physicalConjugation_dyad,
      Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, ← Matrix.mulVec_mulVec]
    let i := layerReports tr (splitLayerLabels split b).1
    let j := layerReports tr (splitLayerLabels split b).2
    let k' := updateOutputKeys tr π k (gadgetOutputFrames cnotFrameUpdate c i j)
    let J := physicalSingleTrackMatrix v π (trackKeys tr k' false)
    have hφ (r : Bool) (u : Fin 2 → Report v) :
        (J *ᵥ ((if c then bundleCNOT else 1) *ᵥ (η · r))) u =
        encodeSingleTrack v π (trackKeys tr k' false) (if c then trackGate bundleCNOT η else η) u r := by
      by_cases hc : c
      · simp only [hc, if_true]
        exact physicalSingleTrackMatrix_apply v π _ (trackGate bundleCNOT η) u r
      · simp only [hc, Bool.false_eq_true, if_false, Matrix.one_mulVec]
        exact physicalSingleTrackMatrix_apply v π _ η u r
    have h₀ := hφ false u
    have h₁ := hφ true w
    rw [hη₀] at h₀
    rw [hη₁] at h₁
    dsimp only [J, k', i, j] at h₀ h₁
    rw [h₀, h₁]
    simpa only [mul_assoc] using h
  · rw [if_neg hp] at h ⊢
    simpa only [LinearMap.zero_apply, Matrix.zero_apply] using h

end QSampVerif.CCZInjection
