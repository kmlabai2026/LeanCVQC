import Theorems.Lem_QSampVerif_CCZNativeLowWeightBellSlice
import Theorems.Lem_QSampVerif_CCZNativeControlledPauliHistory

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open TrapCode Distillation GardenHose
open scoped Classical Matrix

private theorem sum_shiftedFilter {m : ℕ} (s : Finset (Fin m → ZMod 2)) (q : Fin m → ZMod 2)
    (h : ∀ w ∈ s, w + q ∈ s) (weight : (Fin m → ZMod 2) → ℝ) :
    (∑ w ∈ s, weight (w + q)) = ∑ w ∈ s, weight w := by
  have hq : q + q = 0 := by
    funext i
    exact (by decide : ∀ b : ZMod 2, b+b=0) (q i)
  have hinv (w : Fin m → ZMod 2) : w + q + q = w := by rw [add_assoc,hq,add_zero]
  refine Finset.sum_bij' (fun w _ => w+q) (fun w _ => w+q) ?_ ?_ ?_ ?_ ?_
  · exact h
  · exact h
  · intros; apply hinv
  · intros; apply hinv
  · intros; rfl

/-- Conditional on an undetected low-weight packet, the shifted native X/Z
raw coefficients have exactly unit total weight at the fixed decoded bit. -/
theorem nativeDirectRead_shifted_weight (v : ℕ) (basis : MeasurementBasis)
    (π : Equiv.Perm (Positions v)) (e : Pad (Positions v)) (b : Bool)
    (hLow : (basis.flipSupport e).card < 3 ^ v) (hGood : basis.undetectedFlip v π e) :
    (∑ w ∈ strictUseMeasurementWords basis v π b,
      ‖directUnpaddedScale basis v ((useReportWord v).symm (w + (directWordPad v basis e).1))‖ ^ 2) = 1 := by
  have hShift (w) (hw : w ∈ strictUseMeasurementWords basis v π b) :
      w + (directWordPad v basis e).1 ∈ strictUseMeasurementWords basis v π b := by
    simpa only [strictUseMeasurementWords, Finset.mem_filter, Finset.mem_univ, true_and, hGood, if_true] using
      (strictUseMeasurementWords_shifted_lowWeight v basis π e w b hLow hw)
  rw [sum_shiftedFilter _ _ hShift (fun w => ‖directUnpaddedScale basis v ((useReportWord v).symm w)‖ ^ 2)]
  simp only [strictUseMeasurementWords, Finset.sum_filter]
  rw [← Equiv.sum_comp (useReportWord v)]
  simp only [Equiv.symm_apply_apply, ← reportWeight_eq_sum_ite]
  cases basis with
  | x => exact xBranchScale_weight v π ⟨0,0⟩ b
  | z => exact zBranchScale_weight v π ⟨0,0⟩ b

private theorem strictBellWords_iff_zero (v n : ℕ) (π : Equiv.Perm (Positions v))
    (w : Fin (n * (3 * 7^v + 3 * 7^v)) → ZMod 2) (b : Fin n → BellLabel) :
    w ∈ strictBellWords v n π b ↔
      decodeBellPairs v n π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ((packBellWords v n).symm w) = some b := by
  have hh := physicalBellWordPad_accept v n π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
    ((packBellWords v n).symm w) b
  have hPad : (physicalBellWordPad v n (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)).1 = 0 := by
    funext j
    simp only [physicalBellWordPad, packBellWords, Equiv.coe_fn_mk, Pi.zero_apply]
    split <;> rfl
  simpa only [Equiv.apply_symm_apply, hPad, add_zero] using hh

/-- Conditional on surviving low-weight packet checks, every shifted
compatible Bell table contributes the same total raw weight to the ideal
logical Bell branch as the physical zero-fault read. -/
theorem nativeBellRead_shifted_weight (v n : ℕ) (π : Equiv.Perm (Positions v))
    (e f : Fin n → Pad (Positions v)) (b : Fin n → BellLabel)
    (he : ∀ j, ((MeasurementBasis.x).flipSupport (e j)).card < 3 ^ v)
    (hf : ∀ j, ((MeasurementBasis.z).flipSupport (f j)).card < 3 ^ v)
    (hGood : bellPairHistoryPasses v n π e f) :
    (∑ w ∈ strictBellWords v n π b, ‖∏ j, bellScale v ⟨0,0⟩ ⟨0,0⟩
      ((packBellWords v n).symm (w + bellPacketFaultWord v n e f) j)‖ ^ 2) = 1 := by
  have hShift (w) (hw : w ∈ strictBellWords v n π b) :
      w + bellPacketFaultWord v n e f ∈ strictBellWords v n π b := by
    apply (strictBellWords_iff_zero v n π _ b).2
    exact (strictBellWords_shifted_lowWeight v n π e f w b he hf hw).trans (if_pos hGood)
  rw [sum_shiftedFilter _ _ hShift (fun w => ‖∏ j, bellScale v ⟨0,0⟩ ⟨0,0⟩ ((packBellWords v n).symm w j)‖ ^ 2)]
  have hFilter : strictBellWords v n π b = Finset.univ.filter (fun w =>
      decodeBellPairs v n π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ((packBellWords v n).symm w) = some b) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, strictBellWords_iff_zero]
  rw [hFilter, Finset.sum_filter]
  rw [← Equiv.sum_comp (packBellWords v n)]
  simp only [Equiv.symm_apply_apply, ← reportWeight_eq_sum_ite]
  exact reportWeight_parallelBellScale v n π _ _ b

private theorem clearBellScale_raw_indep (v : ℕ) (r s : BellRecord v) :
    bellScale v ⟨0,0⟩ ⟨0,0⟩ r = bellScale v ⟨0,0⟩ ⟨0,0⟩ s := by
  simp only [bellScale, cnotPadUpdate, add_zero, xBranchScale, zBranchScale, dotProduct_zero,
    zero_dotProduct, PauliBinary.sign_zero]

private theorem clearHadamardCoeff_weight (v : ℕ) (r : BellRecord v) (b : BellLabel) :
    ‖authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ r b‖ ^ 2 =
      (1/4 : ℝ) * ‖bellScale v ⟨0,0⟩ ⟨0,0⟩ r‖ ^ 2 := by
  change ‖bellScale v ⟨0,0⟩ ⟨0,0⟩ r * (((2 : ℂ)⁻¹ * (if b.1 && b.2 then -1 else 1)) *
    PauliBinary.sign ((0 : Report v) ⬝ᵥ logicalPhysicalMask (Equiv.refl _) b.1))‖ ^ 2 = _
  by_cases h : b.1 && b.2 <;>
    simp only [h, if_true, Bool.false_eq_true, if_false, zero_dotProduct, PauliBinary.sign_zero, mul_one, norm_mul,
      norm_inv, Complex.norm_ofNat, norm_neg, norm_one, mul_pow] <;> ring

/-- The exact loaded H coefficient has total hidden raw weight one quarter
for each of the four recorded Bell labels on a surviving low-weight history. -/
theorem nativeHadamardRead_shifted_weight (v : ℕ) (π : Equiv.Perm (Positions v))
    (e f : Pad (Positions v)) (b : BellLabel)
    (he : ((MeasurementBasis.x).flipSupport e).card < 3 ^ v)
    (hf : ((MeasurementBasis.z).flipSupport f).card < 3 ^ v)
    (hGood : (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f) :
    (∑ w ∈ strictBellWords v 1 π (fun _ => b),
      let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
      let raw := (packBellWords v 1).symm y 0
      ‖authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ (raw.1 ∘ π,raw.2 ∘ π) b‖ ^ 2) =
      1/4 := by
  simp only [clearHadamardCoeff_weight]
  rw [← Finset.mul_sum]
  have h := nativeBellRead_shifted_weight v 1 π (fun _ => e) (fun _ => f) (fun _ => b)
    (fun _ => he) (fun _ => hf) (fun _ => hGood)
  simp only [Fin.prod_univ_one] at h
  have hRaw (r : BellRecord v) : bellScale v ⟨0,0⟩ ⟨0,0⟩ (r.1 ∘ π, r.2 ∘ π) =
      bellScale v ⟨0,0⟩ ⟨0,0⟩ r := clearBellScale_raw_indep v _ _
  simp only [hRaw, h, mul_one]

/-- The loaded controlled gadget has the same exact hidden-report weight
on surviving low-weight histories, even when the physical lower track is
retained until the terminal square-norm sum. -/
theorem nativeControlledRead_shifted_weight (v : ℕ) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (c : Bool)
    (e f : Fin 8 → Pad (Positions v)) (b : Fin 8 → BellLabel)
    (he : ∀ j, ((MeasurementBasis.x).flipSupport (e j)).card < 3 ^ v)
    (hf : ∀ j, ((MeasurementBasis.z).flipSupport (f j)).card < 3 ^ v)
    (hGood : bellPairHistoryPasses v 8 π e f) :
    (∑ w ∈ strictBellWords v 8 π b,
      let raw := (packBellWords v 8).symm (w + bellPacketFaultWord v 8 e f)
      let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
      ∑ down : Fin 2 → Report v,
        ‖controlledCNOTRawScalar split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c rd b down‖ ^ 2) = ‖plusTrapScale (Fin 2) ^ 8‖ ^ 2 := by
  let zero {J : Type} : J → Pad (Positions v) := fun _ => ⟨0,0⟩
  let i := layerReports tr (splitLayerLabels split b).1
  let j := layerReports tr (splitLayerLabels split b).2
  let α := gadgetOutputFrames cnotFrameUpdate c i j
  let β := gadgetFramePhase cnotFrameUpdate (fun _ => 1) c i j
  let η := outputKeyPhase tr (Equiv.refl _) zero α.2
  let σ := plusTrapScale (Fin 2) ^ 8
  let L := encodedCNOTLowerTrack v tr (Equiv.refl _) (updateOutputKeys tr (Equiv.refl _) zero α)
  have unitNorm (a : ℂ) (ha : a * star a = 1) : ‖a‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_one, ← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj] using ha
  have hβ : ‖β‖ ^ 2 = 1 := unitNorm β
    (gadgetFramePhase_unit cnotFrameUpdate (fun _ => 1) (fun _ => by simp) c i j)
  have hη : ‖η‖ ^ 2 = 1 := unitNorm η (outputKeyPhase_unit tr (Equiv.refl _) zero α.2)
  have hL : (∑ down, ‖L down‖ ^ 2) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, mul_comm (L _) (star _)]
    exact encodedCNOTLowerTrack_weight v tr (Equiv.refl _) (updateOutputKeys tr (Equiv.refl _) zero α)
  have hInner (raw : Fin 8 → BellRecord v) :
      (∑ down, ‖controlledCNOTRawScalar split tr (Equiv.refl _) zero zero zero c
        (fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)) b down‖ ^ 2) =
        ‖σ‖ ^ 2 * ‖∏ j, bellScale v ⟨0,0⟩ ⟨0,0⟩ (raw j)‖ ^ 2 := by
    change (∑ down, ‖(∏ j, bellScale v ⟨0,0⟩ ⟨0,0⟩ ((raw j).1 ∘ π,(raw j).2 ∘ π)) *
        (σ * β) * η * L down‖ ^ 2) = _
    have hScale (j : Fin 8) : bellScale v ⟨0,0⟩ ⟨0,0⟩ ((raw j).1 ∘ π,(raw j).2 ∘ π) =
        bellScale v ⟨0,0⟩ ⟨0,0⟩ (raw j) := clearBellScale_raw_indep v _ _
    simp only [hScale, norm_mul, mul_pow, hβ, hη, mul_one]
    rw [← Finset.mul_sum, hL, mul_one, mul_comm]
  calc
    _ = ∑ w ∈ strictBellWords v 8 π b,
        ‖σ‖ ^ 2 * ‖∏ j, bellScale v ⟨0,0⟩ ⟨0,0⟩
          ((packBellWords v 8).symm (w + bellPacketFaultWord v 8 e f) j)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro w _
      exact hInner ((packBellWords v 8).symm (w + bellPacketFaultWord v 8 e f))
    _ = _ := by rw [← Finset.mul_sum, nativeBellRead_shifted_weight v 8 π e f b he hf hGood, mul_one]

end QSampVerif.CCZInjection
