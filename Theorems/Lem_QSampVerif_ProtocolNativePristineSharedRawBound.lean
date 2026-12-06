import Theorems.Lem_QSampVerif_ProtocolNativePristineSharedRawChart

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 15000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeLabel NativeLabel.MarkedSourcePrepass
open scoped Classical

private theorem rawAcceptedNorm_sum_le {I O : Type*} [Fintype O] (s : Finset I) (y : I → O → ℂ) :
    acceptedL1 (∑ i ∈ s, y i) ≤ ∑ i ∈ s, acceptedL1 (y i) := by
  simp only [acceptedL1,Finset.sum_apply]
  refine (Finset.sum_le_sum fun o _ => norm_sum_le (s := s) (f := fun i => y i o)).trans_eq ?_
  exact Finset.sum_comm

private theorem rawAcceptedNorm_real_smul {O : Type*} [Fintype O] (c : ℝ) (h : 0 ≤ c) (y : O → ℂ) :
    acceptedL1 (c • y) = c * acceptedL1 y := by
  simp only [acceptedL1,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg h,Finset.mul_sum]

/-- A centered estimate is accumulated over original raw source
cells after each cell has averaged the full guarded roster fiber.
The reference is folded with the identical source weights and genuine
small-minority support. -/
theorem nativeSourcePristineGraphRawFold_centered_le {S : QFHEScheme} {O : Type*} [Fintype O]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (target : O → ℂ)
    (read : NativeSourcePristineGraphRawReader (S := S) (Y := O → ℂ) P p N K m hK hSize cipher reference T f)
    (bound : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f)
    (hBound : ∀ bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      acceptedL1 (centerAccepted target (read bg full outside raw outTags unchecked tail s tags)) ≤
        bound bg full outside raw outTags unchecked tail s tags) :
    acceptedL1 (centerAccepted target (nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f read)) ≤
      (nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f
        (fun bg full outside raw outTags unchecked tail s tags =>
          (bound bg full outside raw outTags unchecked tail s tags : ℂ))).re := by
  rw [nativeSourcePristineGraphRawFold_map P p N K m hK hSize cipher reference t T f read (centerAccepted target)]
  unfold nativeSourcePristineGraphRawFold nativeSourcePristineGraphOuterFold
  have hComplexRe (c : ℝ) (z : ℂ) : (((c : ℂ) • z).re) = c*z.re := by simp [smul_eq_mul,Complex.mul_re]
  simp only [← Complex.ofReal_natCast,← Complex.ofReal_inv,hComplexRe,Complex.re_sum]
  have hOuter : 0 ≤ (Fintype.card (NativeSourcePristineGraphBackground p.bits N) : ℝ)⁻¹ := by positivity
  have hOuterEq (v : O → ℂ) :
      (((Fintype.card (NativeSourcePristineGraphBackground p.bits N) : ℝ)⁻¹ : ℝ) : ℂ) • v =
        ((Fintype.card (NativeSourcePristineGraphBackground p.bits N) : ℝ)⁻¹) • v := by
    funext o
    simp only [Pi.smul_apply,Complex.real_smul,smul_eq_mul]
  rw [hOuterEq,rawAcceptedNorm_real_smul _ hOuter]
  apply mul_le_mul_of_nonneg_left _ hOuter
  refine (rawAcceptedNorm_sum_le _ _).trans (Finset.sum_le_sum fun bg _ => ?_)
  by_cases hFull :
      (rspSourceKeepWindows (nativeSourcePristineGraphPick p N K cipher bg) (p.side*p.side) N).before.length = p.side*p.side
  · simp only [dif_pos hFull,Complex.smul_re,Complex.re_sum]
    rw [rawAcceptedNorm_real_smul _ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (rawAcceptedNorm_sum_le _ _).trans (Finset.sum_le_sum fun outside _ => ?_)
    unfold nativeSourcePristineRawCellFold
    simp only [Complex.smul_re,Complex.re_sum,Complex.ofReal_re]
    rw [rawAcceptedNorm_real_smul _ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (rawAcceptedNorm_sum_le _ _).trans (Finset.sum_le_sum fun raw _ => ?_)
    refine (rawAcceptedNorm_sum_le _ _).trans (Finset.sum_le_sum fun tagsOutside _ => ?_)
    refine (rawAcceptedNorm_sum_le _ _).trans (Finset.sum_le_sum fun unchecked _ => ?_)
    refine (rawAcceptedNorm_sum_le _ _).trans (Finset.sum_le_sum fun tail _ => ?_)
    refine (rawAcceptedNorm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
    have hs' := (Finset.mem_filter.mp hs).2
    have hW : 0 ≤ nativeSourceFixedOrientationWeight
        ((T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding).map
          (rspTagVertexOrder p.side).toEmbedding) := by
      unfold nativeSourceFixedOrientationWeight
      positivity
    rw [rawAcceptedNorm_real_smul _ hW]
    apply mul_le_mul_of_nonneg_left _ hW
    exact (rawAcceptedNorm_sum_le _ _).trans
      (Finset.sum_le_sum fun tags _ => hBound bg hFull outside raw tagsOutside unchecked tail s tags hs')
  · simp only [dif_neg hFull,Complex.zero_re,acceptedL1,Pi.zero_apply,norm_zero,Finset.sum_const_zero,le_refl]

/-- Replace the raw source readout at precisely the admitted original
cells. The chart keeps the complete raw background and all of its
physical weights. -/
theorem nativeSourcePristineGraphRawFold_congr {S : QFHEScheme} {Y : Type*}
    [AddCommMonoid Y] [Module ℂ Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (left right : NativeSourcePristineGraphRawReader (S := S) (Y := Y) P p N K m hK hSize cipher reference T f)
    (hRead : ∀ bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      left bg full outside raw outTags unchecked tail s tags = right bg full outside raw outTags unchecked tail s tags) :
    nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f left =
      nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f right := by
  unfold nativeSourcePristineGraphRawFold nativeSourcePristineGraphOuterFold
  apply congrArg (_ • ·)
  refine Finset.sum_congr rfl fun bg _ => ?_
  by_cases hFull :
      (rspSourceKeepWindows (nativeSourcePristineGraphPick p N K cipher bg) (p.side*p.side) N).before.length = p.side*p.side
  · simp only [dif_pos hFull]
    apply congrArg (_ • ·)
    refine Finset.sum_congr rfl fun outside _ => ?_
    unfold nativeSourcePristineRawCellFold
    apply congrArg (_ • ·)
    refine Finset.sum_congr rfl fun raw _ => Finset.sum_congr rfl fun outTags _ =>
      Finset.sum_congr rfl fun unchecked _ => Finset.sum_congr rfl fun tail _ =>
        Finset.sum_congr rfl fun s hs => congrArg (_ • ·) ?_
    exact Finset.sum_congr rfl fun tags _ => hRead bg hFull outside raw outTags unchecked tail s tags
      (Finset.mem_filter.mp hs).2
  · simp only [dif_neg hFull]

end QSampVerif.HNTest.NativeMeasurement
