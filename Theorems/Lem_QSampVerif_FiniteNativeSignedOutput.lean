import Theorems.Lem_QSampVerif_NativeFactorizableAcceptance
import Theorems.Lem_QSampVerif_FinalBounds

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- Encode the finite terminal alphabet into the verifier's string output.
All other strings have zero accepted mass. -/
noncomputable def finiteNativeOutput {O : Type*} [Fintype O]
    (encode : O ↪ Str) (mass : O → ℝ) (s : Str) : ℝ :=
  ∑ o, if encode o = s then mass o else 0

theorem finiteNativeOutput_encode {O : Type*} [Fintype O] (encode : O ↪ Str) (mass : O → ℝ) (o : O) :
    finiteNativeOutput encode mass (encode o) = mass o := by
  classical
  unfold finiteNativeOutput
  rw [Finset.sum_eq_single o]
  · simp
  · intro i _ hi
    exact if_neg (fun he => hi (encode.injective he))
  · simp

private theorem finiteNativeOutput_outside {O : Type*} [Fintype O] (encode : O ↪ Str)
    (mass : O → ℝ) (s : Str) (hs : s ∉ Finset.univ.map encode) :
    finiteNativeOutput encode mass s = 0 := by
  unfold finiteNativeOutput
  apply Finset.sum_eq_zero
  intro o _
  apply if_neg
  intro he
  exact hs (Finset.mem_map.mpr ⟨o, Finset.mem_univ o, he⟩)

theorem finiteNativeOutput_hasSum {O : Type*} [Fintype O] (encode : O ↪ Str) (mass : O → ℝ) :
    HasSum (finiteNativeOutput encode mass) (∑ o, mass o) := by
  have h : HasSum (finiteNativeOutput encode mass)
      (∑ s ∈ Finset.univ.map encode, finiteNativeOutput encode mass s) :=
    hasSum_sum_of_ne_finset_zero (fun s hs => finiteNativeOutput_outside encode mass s hs)
  simpa only [Finset.sum_map, finiteNativeOutput_encode] using h

theorem finiteNativeOutput_nonneg {O : Type*} [Fintype O] (encode : O ↪ Str) (mass : O → ℝ)
    (hMass : ∀ o, 0 ≤ mass o) (s : Str) : 0 ≤ finiteNativeOutput encode mass s := by
  unfold finiteNativeOutput
  exact Finset.sum_nonneg fun o _ => by split_ifs; exact hMass o; exact le_rfl

/-- Taking the real part of the signed output cannot enlarge the
centered error for a real target law. -/
theorem acceptedL1_centerAccepted_ofReal_re_le {O : Type*} [Fintype O] (target : O → ℝ) (Y : O → ℂ) :
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (fun o => ((Y o).re : ℂ))) ≤
      acceptedL1 (centerAccepted (fun o => (target o : ℂ)) Y) := by
  unfold acceptedL1
  refine Finset.sum_le_sum fun o _ => ?_
  let q (i : O) : ℂ := target i
  have h : centerAccepted q (fun i => ((Y i).re : ℂ)) o = ((centerAccepted q Y o).re : ℂ) := by
    change (↑(Y o).re - (∑ i, ((Y i).re : ℂ)) * (target o : ℂ)) =
      ((Y o - (∑ i, Y i) * (target o : ℂ)).re : ℂ)
    simp only [Complex.ofReal_sum,Complex.sub_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,Complex.ofReal_sub,Complex.ofReal_mul]
  change ‖centerAccepted q (fun i => ((Y i).re : ℂ)) o‖ ≤ ‖centerAccepted q Y o‖
  rw [h,Complex.norm_real]
  exact Complex.abs_re_le_norm _

/-- Take real output probabilities after all signed cross terms are summed.
This cannot enlarge the finite absolute error and preserves the exact total
needed by the string-level acceptance comparison. -/
theorem finiteNativeOutput_centered_le {O : Type*} [Fintype O] (encode : O ↪ Str)
    (target : O → ℝ) (Y : O → ℂ) :
    let Q := finiteNativeOutput encode target
    let Z := finiteNativeOutput encode (fun o => (Y o).re)
    (∑' s, |Z s - (∑' t, Z t) * Q s|) ≤ acceptedL1 (centerAccepted (fun o => (target o : ℂ)) Y) := by
  dsimp only
  let Q := finiteNativeOutput encode target
  let Z := finiteNativeOutput encode (fun o => (Y o).re)
  change (∑' s, |Z s - (∑' t, Z t) * Q s|) ≤ _
  rw [(finiteNativeOutput_hasSum encode _).tsum_eq]
  rw [tsum_eq_sum (s := Finset.univ.map encode)]
  · rw [Finset.sum_map]
    simp only [Q, Z, finiteNativeOutput_encode, acceptedL1]
    apply Finset.sum_le_sum
    intro o _
    have h : (centerAccepted (fun j => (target j : ℂ)) Y o).re =
        (Y o).re - (∑ j, (Y j).re) * target o := by
      change (Y o - (∑ j, Y j) * (target o : ℂ)).re = _
      simp [Complex.sub_re, Complex.mul_re, Complex.re_sum]
    rw [← h]
    exact Complex.abs_re_le_norm _
  · intro s hs
    change |finiteNativeOutput encode (fun o => (Y o).re) s -
      (∑ o, (Y o).re) * finiteNativeOutput encode target s| = 0
    rw [finiteNativeOutput_outside encode _ s hs, finiteNativeOutput_outside encode _ s hs, mul_zero,
      sub_zero, abs_zero]

/-- A finite factorizable signed output can be used directly in the final
accept-or-resample indistinguishability calculation. -/
theorem advantage_le_of_finite_native_output {O : Type*} [Fintype O] (encode : O ↪ Str)
    (D : QDistinguisher) (actual : Option Str → ℝ) (hActual : HasSum actual 1)
    (target : O → ℝ) (hTarget : ∀ o, 0 ≤ target o) (hNorm : ∑ o, target o = 1)
    (Y : O → ℂ) (εsrc εnat : ℝ)
    (hDirect : |acceptedExpectation D (fun s => actual (some s) - finiteNativeOutput encode (fun o => (Y o).re) s)| ≤ εsrc)
    (hFlag : |acceptedExpectation acceptedFlagDistinguisher
      (fun s => actual (some s) - finiteNativeOutput encode (fun o => (Y o).re) s)| ≤ εsrc)
    (hNative : acceptedL1 (centerAccepted (fun o => (target o : ℂ)) Y) ≤ εnat) :
    advantage D actual (sampleOrRejectLaw (finiteNativeOutput encode target) (actual none)) ≤ 2 * εsrc + εnat := by
  have hQ : HasSum (finiteNativeOutput encode target) 1 := hNorm ▸ finiteNativeOutput_hasSum encode target
  exact advantage_le_compiled_of_signed_output D actual hActual _ _ hQ
    (finiteNativeOutput_nonneg encode target hTarget) (finiteNativeOutput_hasSum encode _).summable
    εsrc εnat hDirect hFlag ((finiteNativeOutput_centered_le encode target Y).trans hNative)

end QSampVerif
