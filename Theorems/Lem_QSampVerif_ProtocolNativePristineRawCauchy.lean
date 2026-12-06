import Theorems.Lem_QSampVerif_ProtocolNativePristineReferencePartition

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 14000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeLabel NativeLabel.MarkedSourcePrepass
open scoped Classical

private def rawCellCauchy (a : Fin 3 → ℂ) : Prop :=
  0 ≤ (a 0).re ∧ 0 ≤ (a 1).re ∧ (a 2).re ≤ Real.sqrt ((a 0).re*(a 1).re)

private theorem rawCellCauchy_zero : rawCellCauchy 0 := by
  simp only [rawCellCauchy,Pi.zero_apply,Complex.zero_re,mul_zero,Real.sqrt_zero,le_rfl,and_self]

private theorem rawCellCauchy_smul (c : ℝ) (hc : 0 ≤ c) (a : Fin 3 → ℂ) (ha : rawCellCauchy a) :
    rawCellCauchy (c • a) := by
  rcases ha with ⟨hl,hr,ht⟩
  simp only [rawCellCauchy,Pi.smul_apply,Complex.smul_re]
  refine ⟨mul_nonneg hc hl,mul_nonneg hc hr,?_⟩
  calc
    _ ≤ c*Real.sqrt ((a 0).re*(a 1).re) := mul_le_mul_of_nonneg_left ht hc
    _ = Real.sqrt ((c*(a 0).re)*(c*(a 1).re)) := by
      rw [show (c*(a 0).re)*(c*(a 1).re) = c^2*((a 0).re*(a 1).re) by ring]
      rw [Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]

private theorem rawCellCauchy_sum {I : Type*} (s : Finset I) (a : I → Fin 3 → ℂ)
    (h : ∀ i ∈ s, rawCellCauchy (a i)) : rawCellCauchy (∑ i ∈ s, a i) := by
  have hL (i : I) (hi : i ∈ s) : 0 ≤ (a i 0).re := (h i hi).1
  have hR (i : I) (hi : i ∈ s) : 0 ≤ (a i 1).re := (h i hi).2.1
  have hL' := Finset.sum_nonneg hL
  simp only [rawCellCauchy,Finset.sum_apply,Complex.re_sum]
  refine ⟨hL',Finset.sum_nonneg hR,?_⟩
  calc
    _ ≤ ∑ i ∈ s, Real.sqrt ((a i 0).re*(a i 1).re) := Finset.sum_le_sum (fun i hi => (h i hi).2.2)
    _ = ∑ i ∈ s, Real.sqrt (a i 0).re*Real.sqrt (a i 1).re :=
      Finset.sum_congr rfl (fun i hi => Real.sqrt_mul (hL i hi) _)
    _ ≤ Real.sqrt (∑ i ∈ s, (a i 0).re)*Real.sqrt (∑ i ∈ s, (a i 1).re) :=
      by
        have hSqL : (∑ i ∈ s, (Real.sqrt (a i 0).re)^2) = ∑ i ∈ s, (a i 0).re :=
          Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hL i hi)
        have hSqR : (∑ i ∈ s, (Real.sqrt (a i 1).re)^2) = ∑ i ∈ s, (a i 1).re :=
          Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hR i hi)
        simpa only [hSqL,hSqR] using Real.sum_mul_le_sqrt_mul_sqrt s
          (fun i => Real.sqrt (a i 0).re) (fun i => Real.sqrt (a i 1).re)
    _ = _ := (Real.sqrt_mul hL' _).symm

private theorem graphRawFold_rawCellCauchy {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (a : NativeSourcePristineGraphRawReader (S := S) (Y := Fin 3 → ℂ) P p N K m hK hSize cipher reference T f)
    (h : ∀ bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      rawCellCauchy (a bg full outside raw outTags unchecked tail s tags)) :
    rawCellCauchy (nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f a) := by
  unfold nativeSourcePristineGraphRawFold nativeSourcePristineGraphOuterFold
  have hAsReal (d : ℕ) (x : Fin 3 → ℂ) : ((d : ℂ)⁻¹) • x = ((d : ℝ)⁻¹) • x := by
    funext i
    simp only [Pi.smul_apply,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,smul_eq_mul]
  rw [hAsReal]
  apply rawCellCauchy_smul _ (by positivity)
  apply rawCellCauchy_sum
  intro bg _
  by_cases hFull :
      (rspSourceKeepWindows (nativeSourcePristineGraphPick p N K cipher bg) (p.side*p.side) N).before.length = p.side*p.side
  · simp only [dif_pos hFull]
    apply rawCellCauchy_smul _ (by positivity)
    apply rawCellCauchy_sum
    intro outside _
    unfold nativeSourcePristineRawCellFold
    apply rawCellCauchy_smul _ (by positivity)
    apply rawCellCauchy_sum
    intro raw _
    apply rawCellCauchy_sum
    intro outTags _
    apply rawCellCauchy_sum
    intro unchecked _
    apply rawCellCauchy_sum
    intro tail _
    apply rawCellCauchy_sum
    intro s hs
    apply rawCellCauchy_smul _ (by unfold nativeSourceFixedOrientationWeight; positivity)
    apply rawCellCauchy_sum
    intro tags _
    exact h bg hFull outside raw outTags unchecked tail s tags (Finset.mem_filter.mp hs).2
  · simp only [dif_neg hFull]
    exact rawCellCauchy_zero

/-- Cauchy–Schwarz on the original common raw source chart combines
the two reference masses after summing physical source records with
their exact weights. It needs a cross bound only on admitted cells. -/
theorem nativeSourcePristineGraphRawFold_cauchy {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (left right cross : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f)
    (h : ∀ bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      let l := left bg full outside raw outTags unchecked tail s tags
      let r := right bg full outside raw outTags unchecked tail s tags
      0 ≤ l ∧ 0 ≤ r ∧ cross bg full outside raw outTags unchecked tail s tags ≤ Real.sqrt (l*r)) :
    let fold (read : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f) :=
      (nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f
        (fun bg full outside raw outTags unchecked tail s tags =>
          (read bg full outside raw outTags unchecked tail s tags : ℂ))).re
    0 ≤ fold left ∧ 0 ≤ fold right ∧ fold cross ≤ Real.sqrt (fold left*fold right) := by
  intro fold
  let value : Fin 3 → NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f :=
    fun i => if i = 0 then left else if i = 1 then right else cross
  let packed : NativeSourcePristineGraphRawReader (S := S) (Y := Fin 3 → ℂ) P p N K m hK hSize cipher reference T f :=
    fun bg full outside raw outTags unchecked tail s tags i =>
      (value i bg full outside raw outTags unchecked tail s tags : ℂ)
  let all := nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f packed
  have hCombined : rawCellCauchy all := by
    apply graphRawFold_rawCellCauchy
    intro bg full outside raw outTags unchecked tail s tags marks hSmall
    have hSmallCell := h bg full outside raw outTags unchecked tail s tags hSmall
    simpa only [packed,rawCellCauchy,value,Complex.ofReal_re,if_pos rfl,if_true,if_false,
      show (1 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide] using hSmallCell
  have hAt (i : Fin 3) : (all i).re = fold (value i) :=
    congrArg Complex.re (nativeSourcePristineGraphRawFold_map P p N K m hK hSize cipher reference t T f packed
      (LinearMap.proj i : (Fin 3 → ℂ) →ₗ[ℂ] ℂ))
  unfold rawCellCauchy at hCombined
  rw [hAt 0,hAt 1,hAt 2] at hCombined
  simpa only [value,if_pos rfl,if_true,if_false,show (1 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide] using hCombined

end QSampVerif.HNTest.NativeMeasurement
