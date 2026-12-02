import Theorems.Lem_QSampVerif_EncryptedGardenHose
import Theorems.Lem_QSampVerif_TrapCodePauliFrame

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.GardenHose

open QAlgorithms PauliBinary TrapCode
open scoped Matrix Classical

private def basisBit (b : Bool) : Bool → Unit → ℂ :=
  fun a _ => if a = b then 1 else 0

private def bitPhase (z b : Bool) : ℂ := if z && b then -1 else 1

private theorem logicalFrame_basisBit (x z b : Bool) :
    logicalFrame x z (basisBit b) = fun a t => bitPhase z b * basisBit (xor b x) a t := by
  funext a t
  cases x <;> cases z <;> cases b <;> cases a <;> simp [logicalFrame, basisBit, bitPhase]

private theorem encode_basisBit_scale (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Pad (Positions v)) (a : Report v) (c : ℂ) (b : Bool) :
    encrypt π k (encodeWithTraps v (fun a t => c * basisBit b a t)) a () =
      c * encrypt π k (encodeWithTraps v (basisBit b)) a () := by
  unfold encrypt encodeWithTraps
  by_cases ht : zeroTraps (rawZIndex π k a)
  · simp only [if_pos ht, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  · simp [ht]

private theorem shiftBasisEnc (v : ℕ) (π : Equiv.Perm (Positions v)) (k : Pad (Positions v))
    (x z b : Bool) (a : Report v) :
    bitPhase z b * encrypt π k (encodeWithTraps v (basisBit (xor b x))) a () =
      sign (k.z ⬝ᵥ logicalPhysicalMask π x) *
        encrypt π (absorbLogicalFrame π k x z) (encodeWithTraps v (basisBit b)) a () := by
  have h := encrypt_encodeWithTraps_frame v π k x z (basisBit b) a ()
  rw [logicalFrame_basisBit, encode_basisBit_scale] at h
  exact h

private theorem trackBits_add {n m : ℕ} (e : Fin n ≃ Bool × Fin m)
    (a b : Tracks (Fin m)) (i : Fin n) :
    trackBitsEquiv e (addTracks a b) i = xor (trackBitsEquiv e a i) (trackBitsEquiv e b i) := by
  have h (u v : ZMod 2) : decide (u + v = 1) = xor (decide (u = 1)) (decide (v = 1)) := by
    decide +revert
  unfold trackBitsEquiv
  simp only [Equiv.trans_apply, bitsEquiv_apply, bitsOfZMod, trackWordEquiv, Equiv.coe_fn_mk]
  by_cases hi : (e i).1 = true
  · simp only [if_pos hi, addTracks, Pi.add_apply]
    exact h (a.2 (e i).2) (b.2 (e i).2)
  · simp only [if_neg hi, addTracks, Pi.add_apply]
    exact h (a.1 (e i).2) (b.1 (e i).2)

private theorem trackPhase_eq_product {n m : ℕ} (e : Fin n ≃ Bool × Fin m)
    (a b : Tracks (Fin m)) :
    sign (trackDot a b) = ∏ i, bitPhase (trackBitsEquiv e a i) (trackBitsEquiv e b i) := by
  let f (j : Bool × Fin m) := (if j.1 then a.2 j.2 else a.1 j.2) *
    (if j.1 then b.2 j.2 else b.1 j.2)
  have hd : (∑ i : Fin n, f (e i)) = trackDot a b := by
    rw [Equiv.sum_comp e f]
    simp [f, Fintype.sum_prod_type, trackDot, dotProduct, add_comm]
  rw [← hd]
  have hsum (s : Finset (Fin n)) : sign (∑ i ∈ s, f (e i)) = ∏ i ∈ s, sign (f (e i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i t h ht => simp [Finset.sum_insert, Finset.prod_insert, h, sign_add, ht]
  rw [hsum]
  apply Finset.prod_congr rfl
  intro i _
  let x := if (e i).1 then a.2 (e i).2 else a.1 (e i).2
  let y := if (e i).1 then b.2 (e i).2 else b.1 (e i).2
  change sign (x * y) = bitPhase (decide (x = 1)) (decide (y = 1))
  have h (u : ZMod 2) : u = 0 ∨ u = 1 := by decide +revert
  rcases h x with hx | hx <;> rcases h y with hy | hy <;> simp [hx, hy, bitPhase]

/-- Apply each decoded output frame to the corresponding physical Pauli key. -/
def updateOutputKeys {n m : ℕ} {v : ℕ} (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v))
    (reports : BellReports (Fin m)) : Fin n → Pad (Positions v) :=
  fun i => absorbLogicalFrame π (k i) (trackBitsEquiv tr reports.2 i) (trackBitsEquiv tr reports.1 i)

/-- Global phase of multiplying each decoded output frame into its ciphertext key. -/
noncomputable def outputKeyPhase {n m v : ℕ} (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (x : Tracks (Fin m)) : ℂ :=
  ∏ i, sign ((k i).z ⬝ᵥ logicalPhysicalMask π (trackBitsEquiv tr x i))

private theorem outputKernel_frame {n m v : ℕ} (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v))
    (reports : BellReports (Fin m)) (a : Tracks (Fin m)) (raw : Fin n → Report v) :
    sign (trackDot reports.1 a) * outputKernel tr v π k (addTracks a reports.2) raw =
      outputKeyPhase tr π k reports.2 *
        outputKernel tr v π (updateOutputKeys tr π k reports) a raw := by
  rw [trackPhase_eq_product tr]
  unfold outputKernel outputKeyPhase updateOutputKeys
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [trackBits_add]
  exact shiftBasisEnc v π (k i) (trackBitsEquiv tr reports.2 i) (trackBitsEquiv tr reports.1 i)
    (trackBitsEquiv tr a i) (raw i)

/-- Physical endpoint keys absorb an arbitrary decoded bundle frame. This holds for
jointly encoded and entangled tracks as well as independent input and ancillary tracks. -/
theorem encodeTracks_teleportFrame {Ref : Type*} {n m v : ℕ} (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v))
    (reports : BellReports (Fin m)) (ψ : Tracks (Fin m) → Ref → ℂ)
    (raw : Fin n → Report v) (r : Ref) :
    encodeTracks tr v π k (teleportFrame reports ψ) raw r =
      outputKeyPhase tr π k reports.2 *
        encodeTracks tr v π (updateOutputKeys tr π k reports) ψ raw r := by
  have hi : Function.Involutive (fun a : Tracks (Fin m) => addTracks a reports.2) := by
    intro a
    have h (u s : ZMod 2) : u + s + s = u := by decide +revert
    exact Prod.ext (funext fun i => h (a.1 i) (reports.2.1 i)) (funext fun i => h (a.2 i) (reports.2.2 i))
  let e := hi.toPerm
  unfold encodeTracks
  rw [← Equiv.sum_comp e]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change outputKernel tr v π k (addTracks a reports.2) raw *
      (sign (trackDot reports.1 (addTracks (addTracks a reports.2) reports.2)) *
        ψ (addTracks (addTracks a reports.2) reports.2) r) = _
  have he : addTracks (addTracks a reports.2) reports.2 = a := hi a
  rw [he, mul_left_comm, ← mul_assoc, outputKernel_frame]
  ring

/-- The two-key global phase has unit modulus, so the retained density matrix is exact. -/
theorem outputKeyPhase_unit {n m v : ℕ} (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (x : Tracks (Fin m)) :
    outputKeyPhase tr π k x * star (outputKeyPhase tr π k x) = 1 := by
  unfold outputKeyPhase
  rw [star_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  unfold sign
  split <;> simp

/-- The verifier's output report frames, following both tracks through the selected gadget. -/
def gadgetOutputFrames {ι : Type*}
    (f : BinaryWord ι × BinaryWord ι → BinaryWord ι × BinaryWord ι)
    (c : Bool) (i o : BellReports ι) : BellReports ι :=
  let up := if c then addFrame (lowerReports o) (f (upperReports i))
    else addFrame (upperReports o) (upperReports i)
  let down := if c then addFrame (upperReports o) (lowerReports i)
    else addFrame (lowerReports o) (f (lowerReports i))
  ((up.1, down.1), (up.2, down.2))

/-- Logical action on the two tracks, after putting both output frames into their keys. -/
noncomputable def idealControlledGadget {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (c : Bool) (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ)
    (ψ χ : BinaryWord ι → Ref → ℂ) : Tracks ι → Ref → ℂ :=
  if c then tensorTracks (trackGate E ψ) χ else tensorTracks ψ (trackGate E χ)

private noncomputable def gadgetFramePhase {ι : Type*} [Fintype ι]
    (f : BinaryWord ι × BinaryWord ι → BinaryWord ι × BinaryWord ι)
    (θ : BinaryWord ι × BinaryWord ι → ℂ)
    (c : Bool) (i o : BellReports ι) : ℂ :=
  if c then θ (upperReports i) *
    frameMergePhase (lowerReports o) (f (upperReports i)) *
    frameMergePhase (upperReports o) (lowerReports i)
  else θ (lowerReports i) *
    frameMergePhase (upperReports o) (upperReports i) *
    frameMergePhase (lowerReports o) (f (lowerReports i))

private theorem teleportFrame_tensorTracks {ι Ref : Type*} [Fintype ι]
    (p : BellReports ι) (ψ χ : BinaryWord ι → Ref → ℂ) (out : Tracks ι) (r : Ref) :
    teleportFrame p (tensorTracks ψ χ) out r =
      tensorTracks (frame (upperReports p) ψ) (frame (lowerReports p) χ) out r := by
  simp only [teleportFrame, tensorTracks, frame, upperReports, lowerReports, trackDot, addTracks, sign_add]
  ring

private theorem frame_scale {ι Ref : Type*} [Fintype ι]
    (p : BinaryWord ι × BinaryWord ι) (s : ℂ)
    (ψ : BinaryWord ι → Ref → ℂ) (out : BinaryWord ι) (r : Ref) :
    frame p (fun a t => s * ψ a t) out r = s * frame p ψ out r := by
  unfold frame
  ring

/-- Compute both output pads for a gate whose exact Pauli covariance is known. Hadamard
and CNOT discharge this premise by `bundleH_frame` and `bundleCNOT_frame`. -/
theorem measureGadget_outputFrames {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (c : Bool) (E : Matrix (BinaryWord ι) (BinaryWord ι) ℂ)
    (f : BinaryWord ι × BinaryWord ι → BinaryWord ι × BinaryWord ι)
    (θ : BinaryWord ι × BinaryWord ι → ℂ)
    (hc : ∀ (p : BinaryWord ι × BinaryWord ι) (φ : BinaryWord ι → Ref → ℂ) a t,
      trackGate E (frame p φ) a t = θ p * frame (f p) (trackGate E φ) a t)
    (i o : BellReports ι) (ψ χ : BinaryWord ι → Ref → ℂ) (out : Tracks ι) (r : Ref) :
    measureGadget c E i o (tensorTracks ψ χ) out r =
      (plusTrapScale ι ^ 8 * gadgetFramePhase f θ c i o) *
        teleportFrame (gadgetOutputFrames f c i o) (idealControlledGadget c E ψ χ) out r := by
  have hg (p : BinaryWord ι × BinaryWord ι) (φ : BinaryWord ι → Ref → ℂ) :
      trackGate E (frame p φ) = fun a t => θ p * frame (f p) (trackGate E φ) a t := by
    funext a t
    exact hc p φ a t
  cases c
  · rw [measureGadget_straight, hg]
    simp only [tensorTracks, frame_scale, frame_merge, gadgetFramePhase, Bool.false_eq_true,
      if_false, idealControlledGadget, teleportFrame_tensorTracks, gadgetOutputFrames,
      upperReports, lowerReports, addFrame, frameMergePhase]
    ring
  · rw [measureGadget_crossed, hg]
    simp only [tensorTracks, frame_scale, frame_merge, gadgetFramePhase, if_true,
      idealControlledGadget, teleportFrame_tensorTracks, gadgetOutputFrames, upperReports,
      lowerReports, addFrame, frameMergePhase]
    ring

private theorem sign_unit (z : ZMod 2) : sign z * star (sign z) = 1 := by
  unfold sign
  split <;> simp

private theorem gadgetFramePhase_unit {ι : Type*} [Fintype ι]
    (f : BinaryWord ι × BinaryWord ι → BinaryWord ι × BinaryWord ι)
    (θ : BinaryWord ι × BinaryWord ι → ℂ)
    (hθ : ∀ p, θ p * star (θ p) = 1) (c : Bool) (i o : BellReports ι) :
    gadgetFramePhase f θ c i o * star (gadgetFramePhase f θ c i o) = 1 := by
  have hmul (a b : ℂ) (ha : a * star a = 1) (hb : b * star b = 1) :
      (a * b) * star (a * b) = 1 := by
    rw [star_mul]
    calc
      _ = (a * star a) * (b * star b) := by ring
      _ = 1 := by rw [ha, hb, one_mul]
  cases c <;> unfold gadgetFramePhase <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    apply hmul (ha := hmul (ha := hθ _) (hb := sign_unit _)) (hb := sign_unit _)

private theorem encodeTracks_scale {Ref : Type*} {n m v : ℕ} (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v))
    (a : ℂ) (ψ : Tracks (Fin m) → Ref → ℂ) (raw : Fin n → Report v) (r : Ref) :
    encodeTracks tr v π k (fun z t => a * ψ z t) raw r = a * encodeTracks tr v π k ψ raw r := by
  simp only [encodeTracks, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

/-- End-to-end decoded instrument for honest encrypted controlled-gate consumption.
The public selector chooses the ordered gadget with routing bit `c`. Both output tracks
remain encrypted under the explicit updated keys. The branch scalar is the Born weight
of its decoded Bell records, before the lower track and its keys are discarded. -/
theorem reportDensity_encryptedControlledGadget {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (p q : Fin N → Pad (Positions v))
    (k : Fin n → Pad (Positions v)) (c γ : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (f : BinaryWord (Fin m) × BinaryWord (Fin m) → BinaryWord (Fin m) × BinaryWord (Fin m))
    (θ : BinaryWord (Fin m) × BinaryWord (Fin m) → ℂ)
    (hc : ∀ (p : BinaryWord (Fin m) × BinaryWord (Fin m))
       (φ : BinaryWord (Fin m) → Ref → ℂ) a t,
      trackGate E (frame p φ) a t = θ p * frame (f p) (trackGate E φ) a t)
    (hθ : ∀ p, θ p * star (θ p) = 1)
    (ψ χ : BinaryWord (Fin m) → Ref → ℂ) (b : Fin N → BellLabel)
    (raw raw' : Fin n → Report v) (r s : Ref) :
    reportDensity (decodeBellPairs v N π p q)
      (measureRawPairs v N (encodeBellPairs v N π p q (fun u (rr : (Fin n → Report v) × Ref) =>
        encodeTracks tr v π k (fun z t =>
          gadgetInputs split tr (xor (xor c γ) γ) E (tensorTracks ψ χ) u (z, t)) rr.1 rr.2)))
      b (raw, r) (raw', s) =
      let i := layerReports tr (splitLayerLabels split b).1
      let o := layerReports tr (splitLayerLabels split b).2
      let k' := updateOutputKeys tr π k (gadgetOutputFrames f c i o)
      let φ := idealControlledGadget c E ψ χ
      let σ := plusTrapScale (Fin m) ^ 8
      (σ * star σ) * (encodeTracks tr v π k' φ raw r * star (encodeTracks tr v π k' φ raw' s)) := by
  rw [maskedRoute, reportDensity_encryptedGardenHose]
  dsimp only
  let i := layerReports tr (splitLayerLabels split b).1
  let o := layerReports tr (splitLayerLabels split b).2
  let α := gadgetOutputFrames f c i o
  let β := gadgetFramePhase f θ c i o
  let σ := plusTrapScale (Fin m) ^ 8
  let φ := idealControlledGadget c E ψ χ
  have hG : measureGadget c E i o (tensorTracks ψ χ) =
      fun z t => (σ * β) * teleportFrame α φ z t := by
    funext z t
    exact measureGadget_outputFrames c E f θ hc i o ψ χ z t
  change encodeTracks tr v π k (measureGadget c E i o (tensorTracks ψ χ)) raw r *
    star (encodeTracks tr v π k (measureGadget c E i o (tensorTracks ψ χ)) raw' s) = _
  rw [hG, encodeTracks_scale, encodeTracks_scale, encodeTracks_teleportFrame, encodeTracks_teleportFrame]
  let g := outputKeyPhase tr π k α.2
  let U := encodeTracks tr v π (updateOutputKeys tr π k α) φ raw r
  let V := encodeTracks tr v π (updateOutputKeys tr π k α) φ raw' s
  change (σ * β * (g * U)) * star (σ * β * (g * V)) = (σ * star σ) * (U * star V)
  have hβ : β * star β = 1 := gadgetFramePhase_unit f θ hθ c i o
  have hg : g * star g = 1 := outputKeyPhase_unit tr π k α.2
  calc
    _ = (β * star β) * (g * star g) * ((σ * star σ) * (U * star V)) := by
      simp only [star_mul]
      ring
    _ = _ := by rw [hβ, hg, one_mul, one_mul]

end QSampVerif.GardenHose
