import Theorems.Lem_QSampVerif_EncryptedControlledCNOTRaw

set_option autoImplicit false

namespace QSampVerif.GardenHose

open QAlgorithms TrapCode PauliBinary
open scoped Matrix Classical

private theorem controlledHonestBellAmplitude {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (p q : Fin N → Pad (Positions v))
    (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (f : BinaryWord (Fin m) × BinaryWord (Fin m) → BinaryWord (Fin m) × BinaryWord (Fin m))
    (θ : BinaryWord (Fin m) × BinaryWord (Fin m) → ℂ)
    (hc : ∀ (p : BinaryWord (Fin m) × BinaryWord (Fin m))
       (φ : BinaryWord (Fin m) → Ref → ℂ) a t,
      trackGate E (frame p φ) a t = θ p * frame (f p) (trackGate E φ) a t)
    (ψ χ : BinaryWord (Fin m) → Ref → ℂ)
    (raw : Fin N → BellRecord v) (b : Fin N → BellLabel)
    (hb : decodeBellPairs v N π p q raw = some b)
    (w : Fin n → Report v) (r : Ref) :
    measureRawPairs v N (encodeBellPairs v N π p q
      (controlledBellInput split tr π k c E ψ χ)) raw (w,r) =
      let i := layerReports tr (splitLayerLabels split b).1
      let j := layerReports tr (splitLayerLabels split b).2
      let α := gadgetOutputFrames f c i j
      let s := (∏ z, bellScale v (p z) (q z) (raw z)) *
        (plusTrapScale (Fin m) ^ 8 * gadgetFramePhase f θ c i j) *
        outputKeyPhase tr π k α.2
      s * encodeTracks tr v π (updateOutputKeys tr π k α)
        (idealControlledGadget c E ψ χ) w r := by
  rw [parallelEncryptedBell_branch v N π p q _ raw b hb]
  unfold controlledBellInput
  rw [logicalBellPairs_encodeTracks]
  have he : (fun z (t : Ref) => logicalBellPairs N
      (fun u s => gadgetInputs split tr c E (tensorTracks ψ χ) u (z,s)) b t) =
      measureGadget c E (layerReports tr (splitLayerLabels split b).1)
        (layerReports tr (splitLayerLabels split b).2) (tensorTracks ψ χ) := by
    funext z t
    exact logicalBellPairs_gadgetInputs split tr c E (tensorTracks ψ χ) b z t
  rw [he]
  dsimp only
  let i := layerReports tr (splitLayerLabels split b).1
  let j := layerReports tr (splitLayerLabels split b).2
  let α := gadgetOutputFrames f c i j
  let β := gadgetFramePhase f θ c i j
  let σ := plusTrapScale (Fin m) ^ 8
  let φ := idealControlledGadget c E ψ χ
  have hG : measureGadget c E i j (tensorTracks ψ χ) = fun z t =>
      (σ * β) * teleportFrame α φ z t := by
    funext z t
    exact measureGadget_outputFrames c E f θ hc i j ψ χ z t
  change _ * encodeTracks tr v π k (measureGadget c E i j (tensorTracks ψ χ)) w r = _
  rw [hG, encodeTracks_scale, encodeTracks_teleportFrame]
  simp only [mul_assoc]
  rfl

/-- The fixed-key amplitude of one raw controlled-CNOT branch, including the
basis word used for the discarded encrypted lower output. -/
noncomputable def controlledCNOTRawScalar {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (k : Fin 4 → Pad (Positions v)) (c : Bool) (raw : Fin 8 → BellRecord v)
    (b : Fin 8 → BellLabel) (down : Fin 2 → Report v) : ℂ :=
  let i := layerReports tr (splitLayerLabels split b).1
  let j := layerReports tr (splitLayerLabels split b).2
  let α := gadgetOutputFrames cnotFrameUpdate c i j
  (∏ z, bellScale v (p z) (q z) (raw z)) *
    (plusTrapScale (Fin 2) ^ 8 * gadgetFramePhase cnotFrameUpdate (fun _ => 1) c i j) *
    outputKeyPhase tr π k α.2 *
    encodeSingleTrack v π (trackKeys tr (updateOutputKeys tr π k α) true)
      (fun z (_ : Unit) => cnotLowerTrack z) down ()

/-- Either branch of the controlled gadget preserves its independent zero lower track. -/
theorem controlledCNOT_keepsLower {R : Type*} :
    trackGate bundleCNOT (fun z (_ : R) => cnotLowerTrack z) = fun z _ => cnotLowerTrack z := by
  funext z r
  have h : ∀ z : BinaryWord (Fin 2), bundleCNOTWord z = 0 ↔ z = 0 := by decide
  simp only [trackGate_bundleCNOT, cnotLowerTrack, h]

private theorem encodeConstantTrack_reference {R : Type*} {m v : ℕ}
    (π : Equiv.Perm (Positions v)) (k : Fin m → Pad (Positions v))
    (χ : BinaryWord (Fin m) → ℂ) (down : Fin m → Report v) (r : R) :
    encodeSingleTrack v π k (fun z (_ : R) => χ z) down r =
      encodeSingleTrack v π k (fun z (_ : Unit) => χ z) down () := rfl

/-- For each accepted raw report and each fixed original incoming pad, the
physical controlled-CNOT output is the selected logical gate encrypted under
the actual upper key, times one input-independent amplitude. -/
theorem controlledCNOTHonestRawAmplitude {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (k : Fin 4 → Pad (Positions v)) (c : Bool)
    (ψ : BinaryWord (Fin 2) → Ref → ℂ) (raw : Fin 8 → BellRecord v) (b : Fin 8 → BellLabel)
    (hb : decodeBellPairs v 8 π p q raw = some b)
    (up down : Fin 2 → Report v) (r : Ref) :
    measureRawPairs v 8 (encodeBellPairs v 8 π p q
      (controlledBellInput split tr π k c bundleCNOT ψ (fun z _ => cnotLowerTrack z)))
      raw (joinCipherTracks tr up down,r) =
    controlledCNOTRawScalar split tr π p q k c raw b down *
      (let i := layerReports tr (splitLayerLabels split b).1
       let j := layerReports tr (splitLayerLabels split b).2
       let α := gadgetOutputFrames cnotFrameUpdate c i j
       encodeSingleTrack v π (trackKeys tr (updateOutputKeys tr π k α) false)
         (if c then trackGate bundleCNOT ψ else ψ) up r) := by
  rw [controlledHonestBellAmplitude split tr π p q k c bundleCNOT cnotFrameUpdate (fun _ => 1)
    (fun p φ a t => by simpa only [one_mul] using bundleCNOT_frame p φ a t) _ _ raw b hb]
  simp only [controlledCNOTRawScalar, idealControlledGadget, controlledCNOT_keepsLower]
  cases c <;> simp only [if_true, Bool.false_eq_true, if_false, encodeTracks_tensor, encodeConstantTrack_reference] <;> ring

/-- At fixed original keys, a decoded controlled-CNOT Bell table has exactly
its logical report weight after summing the raw reports and the lower output. -/
theorem controlledCNOTRawScalar_label_weight {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (k : Fin 4 → Pad (Positions v)) (c : Bool) (b : Fin 8 → BellLabel) :
    (∑ raw ∈ Finset.univ.filter (fun raw => decodeBellPairs v 8 π p q raw = some b),
      ∑ down : Fin 2 → Report v, ‖controlledCNOTRawScalar split tr π p q k c raw b down‖ ^ 2) =
        ‖plusTrapScale (Fin 2) ^ 8‖ ^ 2 := by
  let i := layerReports tr (splitLayerLabels split b).1
  let j := layerReports tr (splitLayerLabels split b).2
  let α := gadgetOutputFrames cnotFrameUpdate c i j
  let β := gadgetFramePhase cnotFrameUpdate (fun _ => 1) c i j
  let η := outputKeyPhase tr π k α.2
  let σ := plusTrapScale (Fin 2) ^ 8
  let L (down : Fin 2 → Report v) :=
    encodeSingleTrack v π (trackKeys tr (updateOutputKeys tr π k α) true)
      (fun z (_ : Unit) => cnotLowerTrack z) down ()
  have unitNorm (a : ℂ) (ha : a * star a = 1) : ‖a‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_one, ← Complex.normSq_eq_norm_sq, Complex.star_def,
      Complex.mul_conj] using ha
  have hβ : ‖β‖ ^ 2 = 1 := unitNorm β
    (gadgetFramePhase_unit cnotFrameUpdate (fun _ => 1) (fun _ => by simp) c i j)
  have hη : ‖η‖ ^ 2 = 1 := unitNorm η (outputKeyPhase_unit tr π k α.2)
  have hL : (∑ down, ‖L down‖ ^ 2) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
    change (∑ down, L down * star (L down)) = 1
    unfold L
    rw [encodeSingleTrack_weight]
    simp only [cnotLowerTrack, apply_ite (star : ℂ → ℂ), star_zero, star_one, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hInner (raw : Fin 8 → BellRecord v) :
      (∑ down, ‖controlledCNOTRawScalar split tr π p q k c raw b down‖ ^ 2) =
        ‖σ‖ ^ 2 * ‖∏ z, bellScale v (p z) (q z) (raw z)‖ ^ 2 := by
    change (∑ down, ‖(∏ z, bellScale v (p z) (q z) (raw z)) * (σ * β) * η * L down‖ ^ 2) = _
    simp only [norm_mul, mul_pow, hβ, hη, mul_one]
    rw [← Finset.mul_sum, hL, mul_one, mul_comm]
  simp only [hInner, ← Finset.mul_sum]
  rw [Finset.sum_filter, ← reportWeight_eq_sum_ite, reportWeight_parallelBellScale, mul_one]

/-- The accepted raw Bell records and the discarded lower output together
carry total Born weight one for every fixed incoming key. -/
theorem controlledCNOTRawScalar_total_weight {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (k : Fin 4 → Pad (Positions v)) (c : Bool) :
    (∑ raw : Fin 8 → BellRecord v, ∑ down : Fin 2 → Report v,
      ‖(decodeBellPairs v 8 π p q raw).elim 0
        (fun b => controlledCNOTRawScalar split tr π p q k c raw b down)‖ ^ 2) = 1 := by
  let D := decodeBellPairs v 8 π p q
  let S := controlledCNOTRawScalar split tr π p q k c
  have hDecode (raw : Fin 8 → BellRecord v) :
      (∑ down : Fin 2 → Report v, ‖(D raw).elim 0 (fun b => S raw b down)‖ ^ 2) =
        ∑ b : Fin 8 → BellLabel, if D raw = some b then ∑ down, ‖S raw b down‖ ^ 2 else 0 := by
    cases h : D raw with
    | none => simp
    | some b => simp
  change (∑ raw, ∑ down : Fin 2 → Report v, ‖(D raw).elim 0 (fun b => S raw b down)‖ ^ 2) = 1
  rw [Finset.sum_congr rfl (fun raw _ => hDecode raw), Finset.sum_comm]
  simp only [← Finset.sum_filter]
  change (∑ b : Fin 8 → BellLabel,
    ∑ raw ∈ Finset.univ.filter (fun raw => decodeBellPairs v 8 π p q raw = some b),
      ∑ down : Fin 2 → Report v, ‖controlledCNOTRawScalar split tr π p q k c raw b down‖ ^ 2) = 1
  simp only [controlledCNOTRawScalar_label_weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hσ : plusTrapScale (Fin 2) = (2 : ℂ)⁻¹ := by
    unfold plusTrapScale
    rw [Fintype.card_fin, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hσ]
  norm_num [BellLabel, Fintype.card_fun, Fintype.card_prod, norm_inv, norm_pow, Complex.norm_ofNat]

end QSampVerif.GardenHose
