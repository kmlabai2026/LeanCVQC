import Theorems.Lem_QSampVerif_InteractionProbabilities

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity

/-- The acceptance expectation of a distinguisher on a signed measure over accepted outputs. -/
noncomputable def acceptedExpectation (D : QDistinguisher) (f : Str → ℝ) : ℝ :=
  ∑' s, f s * D.accept (some s)

private lemma abs_weighted_le {a d : ℝ} (h₀ : 0 ≤ d) (h₁ : d ≤ 1) :
    |a * d| ≤ |a| := by
  rw [abs_mul, abs_of_nonneg h₀]
  exact mul_le_of_le_one_right (abs_nonneg _) h₁

private lemma summable_weighted (D : QDistinguisher) {f : Str → ℝ} (hf : Summable f) :
    Summable (fun s => f s * D.accept (some s)) := by
  apply summable_abs_iff.mp
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun s => abs_weighted_le (D.accept_bounds (some s)).1 (D.accept_bounds (some s)).2)
    hf.abs

private lemma acceptedExpectation_sub (D : QDistinguisher) {f g : Str → ℝ}
    (hf : Summable f) (hg : Summable g) :
    acceptedExpectation D (fun s => f s - g s) =
      acceptedExpectation D f - acceptedExpectation D g := by
  simp only [acceptedExpectation, sub_mul]
  exact (summable_weighted D hf).tsum_sub (summable_weighted D hg)

private lemma acceptedExpectation_abs_le (D : QDistinguisher) {f : Str → ℝ} (hf : Summable f) :
    |acceptedExpectation D f| ≤ ∑' s, |f s| := by
  rw [acceptedExpectation, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded hf.abs.hasSum fun s => by
    rw [Real.norm_eq_abs]
    exact abs_weighted_le (D.accept_bounds (some s)).1 (D.accept_bounds (some s)).2

private lemma expectation_add_reject (D : QDistinguisher) {μ : Option Str → ℝ}
    (hμ : Summable μ) :
    ∑' z, μ z * D.accept z =
      acceptedExpectation D (fun s => μ (some s)) + μ none * D.accept none :=
  (hasSum_option_real (fun z => μ z * D.accept z)
    (summable_weighted D (hμ.comp_injective (Option.some_injective Str))).hasSum).tsum_eq

/-- The signed accepted-output telescope of Theorem 14.2. The source bounds control the
distinguisher applied directly and after resampling. The remaining error is bounded in L1. -/
theorem advantage_le_of_signed_output
    (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) (D : QDistinguisher)
    (Y : Str → ℝ) (hY : Summable Y) (εsrc εnat : ℝ)
    (hDirect : |acceptedExpectation D (fun s => outDist V P lam C (some s) - Y s)| ≤ εsrc)
    (hResampled : |acceptedExpectation D
      (fun s => (acceptProb V P lam C - ∑' t, Y t) * C.pushSome (some s))| ≤ εsrc)
    (hNative : ∑' s, |Y s - (∑' t, Y t) * C.pushSome (some s)| ≤ εnat) :
    advantage D (outDist V P lam C) (idealDist V P lam C) ≤ 2 * εsrc + εnat := by
  let R : Str → ℝ := fun s => outDist V P lam C (some s)
  let Q : Str → ℝ := fun s => C.pushSome (some s)
  let p := acceptProb V P lam C
  let t := ∑' s, Y s
  let E := acceptedExpectation D
  have hOut := (outDist_hasSum V P lam C).summable
  have hIdeal := (idealDist_hasSum V P lam C).summable
  have hR : Summable R := hOut.comp_injective (Option.some_injective Str)
  have hQ : Summable Q := C.pushSome_hasSum_some.summable
  have hAdv : advantage D (outDist V P lam C) (idealDist V P lam C) =
      |E R - E (fun s => p * Q s)| := by
    rw [advantage, expectation_add_reject D hOut, expectation_add_reject D hIdeal, idealDist_none]
    change |E R + _ - (E (fun s => p * Q s) + _)| = _
    congr 1
    ring
  have hResampleEq :
      E (fun s => (p - t) * Q s) = E (fun s => p * Q s) - E (fun s => t * Q s) := by
    simpa only [sub_mul] using acceptedExpectation_sub D (hQ.mul_left p) (hQ.mul_left t)
  have hTel :
      E R - E (fun s => p * Q s) =
        E (fun s => R s - Y s) + E (fun s => Y s - t * Q s) -
          E (fun s => (p - t) * Q s) := by
    dsimp only [E] at hResampleEq ⊢
    rw [acceptedExpectation_sub D hR hY, acceptedExpectation_sub D hY (hQ.mul_left t),
      hResampleEq]
    ring
  have hMiddle : |E (fun s => Y s - t * Q s)| ≤ εnat :=
    (acceptedExpectation_abs_le D (hY.sub (hQ.mul_left t))).trans hNative
  rw [hAdv, hTel, sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  calc
    _ ≤ εsrc + εnat + εsrc :=
      add_le_add ((abs_add_le _ _).trans (add_le_add hDirect hMiddle)) hResampled
    _ = _ := by ring

/-- For an honest accepted output with the exact target law, all total variation error comes
from the rejection atom. -/
theorem tvDist_eq_reject_of_accepted_samples
    (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (hAccepted : ∀ s : Str, outDist V P lam C (some s) = idealDist V P lam C (some s)) :
    tvDist (outDist V P lam C) C.pushSome = outDist V P lam C none := by
  let μ := outDist V P lam C
  let p := acceptProb V P lam C
  have hp : 0 ≤ 1 - p := sub_nonneg.mpr (acceptProb_bounds V P lam C).2
  have hSome (s : Str) : |μ (some s) - C.pushSome (some s)| = (1 - p) * C.pushSome (some s) := by
    rw [show μ (some s) = p * C.pushSome (some s) from hAccepted s]
    have hNonneg := C.pushSome_nonneg (some s)
    rw [abs_of_nonpos (by nlinarith)]
    ring
  have hNone : |μ none - C.pushSome none| = μ none := by
    simpa [TargetCircuit.pushSome] using abs_of_nonneg (outDist_nonneg V P lam C none)
  have hSum : HasSum (fun z => |μ z - C.pushSome z|) ((1 - p) * 1 + |μ none - C.pushSome none|) :=
    hasSum_option_real _ (by simpa only [hSome] using C.pushSome_hasSum_some.mul_left (1 - p))
  rw [tvDist, hSum.tsum_eq, hNone]
  linarith [acceptProb_add_reject V P lam C]

end QSampVerif
