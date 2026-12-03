import Theorems.Lem_QSampVerif_GadgetWholePair
import Theorems.Lem_QSampVerif_TrapCodeReportAggregation

set_option autoImplicit false

namespace QSampVerif.Distillation

open CSS PauliBinary

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Block (v : ℕ) := 3 * 7 ^ v

private def trapCoordinateEquiv (n : ℕ) : Word (3 * n) ≃ TrapCode.Block (Fin n) :=
  Equiv.arrowCongr (finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3 * n)).symm (Equiv.refl (ZMod 2))

private theorem encodedFrame_sum (v : ℕ) (ψ : Bool → ℂ) (u : Word (Block v)) :
    (∑ b : Bool, framedTrapLogical v 1 b u * ψ b) =
      TrapCode.encodeWithTraps v (fun b (_ : Unit) => ψ b) (trapCoordinateEquiv (7 ^ v) u) () := by
  classical
  have hz : TrapCode.zeroPart (trapCoordinateEquiv (7 ^ v) u) = trapBlock u 1 := rfl
  have hd : TrapCode.dataPart (trapCoordinateEquiv (7 ^ v) u) = trapBlock u 0 := rfl
  have ht : TrapCode.plusTrapScale (Fin (7 ^ v)) = plusTrapAmplitude (7 ^ v) := by
    simp [TrapCode.plusTrapScale, plusTrapAmplitude]
  unfold TrapCode.encodeWithTraps framedTrapLogical
  rw [TrapCode.zeroTraps_iff, hz, hd, ht]
  by_cases h : trapBlock u 1 = 0
  · simp only [if_pos h, mul_one, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  · simp [h]

private theorem encodedFrame_weight (v : ℕ) (ψ : Bool → ℂ) :
    (∑ u : Word (Block v), ‖∑ b : Bool, framedTrapLogical v 1 b u * ψ b‖ ^ 2) = ∑ b, ‖ψ b‖ ^ 2 := by
  simp only [encodedFrame_sum]
  rw [Equiv.sum_comp (trapCoordinateEquiv (7 ^ v)) (fun u => ‖TrapCode.encodeWithTraps v
    (fun b (_ : Unit) => ψ b) u ()‖ ^ 2)]
  exact TrapCode.encodeWithTraps_preserves_weight v (fun b (_ : Unit) => ψ b) ()

private def pairWordEquiv (n : ℕ) : Word n × Word n ≃ Word (2 * n) where
  toFun p := pairJoin ![p.1, p.2]
  invFun p := (pairBlock p 0, pairBlock p 1)
  left_inv p := by simp
  right_inv x := by
    funext i
    obtain ⟨⟨j, k⟩, rfl⟩ := (finProdFinEquiv : Fin 2 × Fin n ≃ _).surjective i
    fin_cases j <;> simp [pairJoin, pairBlock]

private noncomputable def encodedPairFrame (v : ℕ) (φ : Bool → Bool → ℂ) (x : Word (2 * Block v)) : ℂ :=
  ∑ a : Bool, framedTrapLogical v 1 a (pairBlock x 0) *
    (∑ b : Bool, framedTrapLogical v 1 b (pairBlock x 1) * φ a b)

private theorem encodedPairFrame_weight (v : ℕ) (φ : Bool → Bool → ℂ) :
    vectorWeight (encodedPairFrame v φ) = ∑ a : Bool, ∑ b : Bool, ‖φ a b‖ ^ 2 := by
  unfold vectorWeight
  rw [← Equiv.sum_comp (pairWordEquiv (Block v)), Fintype.sum_prod_type]
  have h (u w : Word (Block v)) :
      encodedPairFrame v φ (pairWordEquiv (Block v) (u, w)) =
        ∑ a : Bool, framedTrapLogical v 1 a u * (∑ b : Bool, framedTrapLogical v 1 b w * φ a b) := by
    simp [encodedPairFrame, pairWordEquiv]
  simp only [h]
  rw [Finset.sum_comm]
  simp only [encodedFrame_weight]
  rw [Finset.sum_comm]
  simp only [encodedFrame_weight]

private theorem bellFrame_normalized (v : ℕ) : vectorWeight (trapPairAmplitudes v false) = 1 := by
  let c := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let φ := fun a b : Bool => if a = b then c else 0
  have h : trapPairAmplitudes v false = encodedPairFrame v φ := by
    funext x
    simp [trapPairAmplitudes, encodedPairFrame, φ, c]
    ring
  rw [h, encodedPairFrame_weight]
  have hc : ‖c‖ ^ 2 = 1 / 2 := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  norm_num [φ, Fintype.sum_bool, hc]

private theorem hadamardRaw_normalized (v : ℕ) : vectorWeight (trapHadamardAmplitudes v) = 1 := by
  have h : trapHadamardAmplitudes v = encodedPairFrame v hadamardPair := by
    funext x
    rw [trapHadamardAmplitudes_eq_encoded]
    unfold encodedPairFrame
    simp only [Fintype.sum_bool]
    ring
  rw [h, encodedPairFrame_weight]
  norm_num [Fintype.sum_bool, hadamardPair, norm_div]

private theorem walsh_weight {n : ℕ} (ψ : Word n → ℂ) : vectorWeight (binaryWalsh ψ) = vectorWeight ψ := by
  have ht : TrapCode.plusTrapScale (Fin n) = plusTrapAmplitude n := by
    simp [TrapCode.plusTrapScale, plusTrapAmplitude]
  simpa only [vectorWeight, TrapCode.fourier, binaryWalsh, ht] using
    TrapCode.fourier_preserves_weight (ι := Fin n) (Ref := Unit) (fun y _ => ψ y) ()

private theorem hadamardFrame_normalized (v : ℕ) : vectorWeight (trapHadamardCommonFrame v) = 1 := by
  rw [← hadamardRaw_normalized v]
  unfold vectorWeight
  rw [← Equiv.sum_comp (pairWordEquiv (Block v)) (fun x => ‖trapHadamardCommonFrame v x‖ ^ 2),
    ← Equiv.sum_comp (pairWordEquiv (Block v)) (fun x => ‖trapHadamardAmplitudes v x‖ ^ 2)]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  have h (w : Word (Block v)) : trapHadamardCommonFrame v (pairWordEquiv (Block v) (u,w)) =
      binaryWalsh (fun y => trapHadamardAmplitudes v (pairWordEquiv (Block v) (u,y))) w := by
    simp [trapHadamardCommonFrame, pairWordEquiv]
  simp only [h]
  exact walsh_weight _

theorem gadgetSlotFrame_normalized (v : ℕ) (isH : Bool) :
    vectorWeight (gadgetSlotFrameAmplitudes v isH) = 1 := by
  cases isH
  · exact bellFrame_normalized v
  · exact hadamardFrame_normalized v

/-- The physical Bell and Hadamard slots each have total Born weight one. -/
theorem gadgetSlotPhysical_normalized (v : ℕ) (isH : Bool) :
    vectorWeight (if isH then trapHadamardAmplitudes v else trapPairAmplitudes v false) = 1 := by
  cases isH
  · exact bellFrame_normalized v
  · exact hadamardRaw_normalized v

/-- The entire physical gadget pair, including every Bell and Hadamard slot,
has unit Born weight in the common frame for either secret pairing. -/
theorem gadgetWholePair_normalized {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret targetH : Bool) : vectorWeight (gadgetWholePairAmplitudes layout secret targetH) = 1 := by
  let e := (Equiv.arrowCongr (gadgetSlotCoordinates layout secret).symm (Equiv.refl (ZMod 2))).trans
    (Equiv.curry (GadgetSlot m) (Fin (2 * Block v)) (ZMod 2))
  let f := fun (slot : GadgetSlot m) (x : Word (2 * Block v)) =>
    ‖gadgetSlotFrameAmplitudes v (gadgetSlotIsH targetH slot) x‖ ^ 2
  unfold vectorWeight gadgetWholePairAmplitudes
  simp only [norm_prod, ← Finset.prod_pow]
  change (∑ x : Word w, ∏ a, f a ((e x) a)) = _
  rw [Equiv.sum_comp e (fun x => ∏ a, f a (x a)), ← Fintype.prod_sum f]
  have h (a : GadgetSlot m) : (∑ y, f a y) = 1 := gadgetSlotFrame_normalized v _
  simp only [h, Finset.prod_const_one]

end QSampVerif.Distillation
