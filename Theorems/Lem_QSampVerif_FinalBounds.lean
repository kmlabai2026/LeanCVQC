import Theorems.Lem_QSampVerif_InteractionProbabilities
import Theorems.Lem_QSampVerif_CompiledOutput

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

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

/-- A constant-size circuit that reads the option bit and tests only acceptance. -/
def acceptedFlagDistinguisher : QDistinguisher where
  n := 2
  inW := [0, 1]
  circ := []
  outWire := 1

theorem acceptedFlagDistinguisher_size : acceptedFlagDistinguisher.size = 5 := rfl

theorem acceptedFlagDistinguisher_valid : acceptedFlagDistinguisher.Valid := by
  refine ⟨by decide, ?_⟩
  intro l hl
  exact (List.not_mem_nil hl).elim

theorem acceptedFlagDistinguisher_accept (z : Option Str) :
    acceptedFlagDistinguisher.accept z = if z.isSome then 1 else 0 := by
  classical
  let w : List (Fin 2) := [0, 1]
  let m : Qubits 2 := xmask w (padEnc (encOpt z))
  have hx : ∀ x y : Bool, xor x y = false ↔ x = y := by decide
  have hMask (x : Qubits 2) : (fun i => xor (x i) (m i)) = (fun _ => false) ↔ x = m := by
    constructor
    · intro h
      exact funext fun i => (hx _ _).mp (congrFun h i)
    · intro h
      exact funext fun i => (hx _ _).mpr (congrFun h i)
  have hLoad : loadX w (padEnc (encOpt z)) (zeroState 2) =
      fun x => if x = m then (1 : ℂ) else 0 := by
    funext x
    change (if (fun i => xor (x i) (m i)) = (fun _ => false) then 1 else 0) = _
    by_cases h : x = m
    · rw [if_pos h, if_pos ((hMask x).mpr h)]
    · rw [if_neg h, if_neg (fun ht => h ((hMask x).mp ht))]
  have hFlag : m 1 = z.isSome := by
    cases z <;> rfl
  change (∑ x : Qubits 2, if x 1 then
    ‖loadX w (padEnc (encOpt z)) (zeroState 2) x‖ ^ 2 else 0) = _
  rw [hLoad, Finset.sum_eq_single m]
  · simp [hFlag]
  · intro x _ hn
    simp [hn]
  · simp

theorem acceptedExpectation_flag (f : Str → ℝ) :
    acceptedExpectation acceptedFlagDistinguisher f = ∑' s, f s := by
  simp [acceptedExpectation, acceptedFlagDistinguisher_accept]

/-- The signed-output argument for Section 14 with any verified compiled target law.
The second source comparison can use the constant-size acceptance test, since
resampling an accepted string depends only on that string's acceptance flag. -/
theorem advantage_le_compiled_of_signed_output
    (D : QDistinguisher) (μ : Option Str → ℝ) (hμ : HasSum μ 1)
    (target Y : Str → ℝ) (hTarget : HasSum target 1) (hTargetPos : ∀ y, 0 ≤ target y)
    (hY : Summable Y) (εsrc εnat : ℝ)
    (hDirect : |acceptedExpectation D (fun s => μ (some s) - Y s)| ≤ εsrc)
    (hFlag : |acceptedExpectation acceptedFlagDistinguisher (fun s => μ (some s) - Y s)| ≤ εsrc)
    (hNative : ∑' s, |Y s - (∑' t, Y t) * target s| ≤ εnat) :
    advantage D μ (sampleOrRejectLaw target (μ none)) ≤ 2 * εsrc + εnat := by
  let R (s : Str) := μ (some s)
  let p := 1 - μ none
  let y := ∑' t, Y t
  let E := acceptedExpectation D
  have hR : Summable R := hμ.summable.comp_injective (Option.some_injective Str)
  have hp : (∑' s, R s) = p := by
    have h := (hasSum_option_real μ hR.hasSum).unique hμ
    change (∑' s, R s) + μ none = 1 at h
    linarith
  have hMass : |p - y| ≤ εsrc := by
    change |acceptedExpectation acceptedFlagDistinguisher (fun s => R s - Y s)| ≤ εsrc at hFlag
    rw [acceptedExpectation_sub acceptedFlagDistinguisher hR hY, acceptedExpectation_flag,
      acceptedExpectation_flag, hp] at hFlag
    exact hFlag
  have hAdv : advantage D μ (sampleOrRejectLaw target (μ none)) =
      |E R - E (fun s => p * target s)| := by
    rw [advantage, expectation_add_reject D hμ.summable,
      expectation_add_reject D (sampleOrRejectLaw_hasSum target hTarget _).summable]
    change |E R + μ none * D.accept none - (E (fun s => p * target s) + μ none * D.accept none)| = _
    congr 1
    ring
  have hDifference : E R - E (fun s => p * target s) =
      E (fun s => R s - Y s) + E (fun s => Y s - y * target s) - E (fun s => (p - y) * target s) := by
    dsimp only [E]
    rw [show (fun s => (p - y) * target s) = fun s => p * target s - y * target s by
      funext s; rw [sub_mul]]
    rw [acceptedExpectation_sub D hR hY, acceptedExpectation_sub D hY (hTarget.summable.mul_left y),
      acceptedExpectation_sub D (hTarget.summable.mul_left p) (hTarget.summable.mul_left y)]
    ring
  have hMid := (acceptedExpectation_abs_le D (hY.sub (hTarget.summable.mul_left y))).trans hNative
  have hResample : |E (fun s => (p - y) * target s)| ≤ εsrc := by
    refine (acceptedExpectation_abs_le D (hTarget.summable.mul_left (p - y))).trans ?_
    simp only [abs_mul, abs_of_nonneg (hTargetPos _), tsum_mul_left, hTarget.tsum_eq, mul_one]
    exact hMass
  rw [hAdv, hDifference, sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith [(abs_add_le (E (fun s => R s - Y s)) (E (fun s => Y s - y * target s))).trans
    (add_le_add hDirect hMid)]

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
