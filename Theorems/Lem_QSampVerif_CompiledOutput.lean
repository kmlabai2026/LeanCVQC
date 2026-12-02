import Theorems.Lem_QSampVerif_SimulationError
import Theorems.Lem_QSampVerif_SecurityParameters

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity

/-- Add a rejection atom to a law on accepted strings. -/
def sampleOrRejectLaw (q : Str → ℝ) (reject : ℝ) : Option Str → ℝ
  | none => reject
  | some s => (1 - reject) * q s

theorem sampleOrRejectLaw_hasSum (q : Str → ℝ) (hq : HasSum q 1) (reject : ℝ) :
    HasSum (sampleOrRejectLaw q reject) 1 := by
  have h := hasSum_option_real (sampleOrRejectLaw q reject) (hq.mul_left (1 - reject))
  simpa only [sampleOrRejectLaw, mul_one, sub_add_cancel] using h

private theorem tvDist_sampleOrRejectLaw_change_reject (q : Str → ℝ) (hq : HasSum q 1)
    (hq₀ : ∀ s, 0 ≤ q s) (r t : ℝ) :
    tvDist (sampleOrRejectLaw q r) (sampleOrRejectLaw q t) = |r - t| := by
  let d (z : Option Str) := |sampleOrRejectLaw q r z - sampleOrRejectLaw q t z|
  have hPoint (s : Str) : d (some s) = |r - t| * q s := by
    simp only [d, sampleOrRejectLaw, ← sub_mul, show 1 - r - (1 - t) = -(r - t) by ring,
      abs_mul, abs_neg, abs_of_nonneg (hq₀ s)]
  have hSum : HasSum d (|r - t| + |r - t|) := by
    change HasSum d (|r - t| + d none)
    apply hasSum_option_real
    simpa only [hPoint, mul_one] using hq.mul_left |r - t|
  change (1 / 2 : ℝ) * (∑' z, d z) = _
  rw [hSum.tsum_eq]
  ring

private theorem tvDist_sampleOrRejectLaw_change_target (q p : Str → ℝ) (r : ℝ) :
    tvDist (sampleOrRejectLaw q r) (sampleOrRejectLaw p r) =
      |1 - r| * tvDist (sampleOrRejectLaw q 0) (sampleOrRejectLaw p 0) := by
  have hPoint (z : Option Str) : |sampleOrRejectLaw q r z - sampleOrRejectLaw p r z| =
      |1 - r| * |sampleOrRejectLaw q 0 z - sampleOrRejectLaw p 0 z| := by
    cases z <;> simp [sampleOrRejectLaw, ← mul_sub, abs_mul]
  unfold tvDist
  simp only [hPoint, tsum_mul_left]
  ring

private theorem tvDist_triangle_distributions {μ ν ξ : Option Str → ℝ}
    (hμ : Summable μ) (hν : Summable ν) (hξ : Summable ξ) :
    tvDist μ ξ ≤ tvDist μ ν + tvDist ν ξ := by
  have hLeft := (hμ.sub hν).abs
  have hRight := (hν.sub hξ).abs
  unfold tvDist
  rw [← mul_add, ← hLeft.tsum_add hRight]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (hμ.sub hξ).abs.tsum_le_tsum
    (fun z => abs_sub_le (μ z) (ν z) (ξ z)) (hLeft.add hRight)

/-- The native simulator may return a distribution supplied by a real circuit and
classical readout. This estimate transfers its soundness to the pinned target without
requiring a second circuit description for the compiled distribution. -/
theorem compiledOutput_soundness_le (D : QDistinguisher) (V : ClassicalVerifier) (P : Prover)
    (lam : ℕ) (C : TargetCircuit) (compiled : Str → ℝ) (hCompiled : HasSum compiled 1)
    (hCompiled₀ : ∀ s, 0 ≤ compiled s) (ν : Option Str → ℝ) (hν : HasSum ν 1) :
    advantage D (outDist V P lam C) (idealDist V P lam C) ≤
      advantage D ν (sampleOrRejectLaw compiled (ν none)) +
        2 * tvDist (outDist V P lam C) ν +
        tvDist (sampleOrRejectLaw compiled 0) C.pushSome := by
  let μ := outDist V P lam C
  let r := μ none
  let p := fun s => C.pushSome (some s)
  have hp : HasSum p 1 := C.pushSome_hasSum_some
  have hμ : HasSum μ 1 := outDist_hasSum V P lam C
  have hReject : r ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨outDist_nonneg V P lam C none, ?_⟩
    change outDist V P lam C none ≤ 1
    linarith [(acceptProb_bounds V P lam C).1, acceptProb_add_reject V P lam C]
  have hPure : sampleOrRejectLaw p 0 = C.pushSome := by
    funext z
    cases z <;> simp [sampleOrRejectLaw, TargetCircuit.pushSome, p]
  have hIdeal : sampleOrRejectLaw p r = idealDist V P lam C := by
    rw [idealDist_eq_resampledDist]
    rfl
  let distance (law : Option Str → ℝ) := ∑' z, law z * D.accept z
  have hReal : |distance μ - distance ν| ≤ tvDist μ ν := advantage_le_tvDist D hμ hν
  have hRes : |distance (sampleOrRejectLaw compiled (ν none)) - distance (sampleOrRejectLaw compiled r)| ≤
      tvDist μ ν := by
    refine (advantage_le_tvDist D (sampleOrRejectLaw_hasSum _ hCompiled _)
      (sampleOrRejectLaw_hasSum _ hCompiled _)).trans ?_
    rw [tvDist_sampleOrRejectLaw_change_reject compiled hCompiled hCompiled₀, abs_sub_comm]
    exact abs_reject_sub_le_tvDist hμ hν
  have hComp : |distance (sampleOrRejectLaw compiled r) - distance (sampleOrRejectLaw p r)| ≤
      tvDist (sampleOrRejectLaw compiled 0) C.pushSome := by
    refine (advantage_le_tvDist D (sampleOrRejectLaw_hasSum _ hCompiled _)
      (sampleOrRejectLaw_hasSum _ hp _)).trans ?_
    rw [tvDist_sampleOrRejectLaw_change_target, hPure, abs_of_nonneg (sub_nonneg.mpr hReject.2)]
    exact mul_le_of_le_one_left (by unfold tvDist; positivity) (by linarith [hReject.1])
  rw [← hIdeal]
  change |distance μ - distance (sampleOrRejectLaw p r)| ≤ _
  have hFirst := abs_sub_le (distance μ) (distance ν) (distance (sampleOrRejectLaw p r))
  have hMid := abs_sub_le (distance ν) (distance (sampleOrRejectLaw compiled (ν none)))
    (distance (sampleOrRejectLaw p r))
  have hEnd := abs_sub_le (distance (sampleOrRejectLaw compiled (ν none)))
    (distance (sampleOrRejectLaw compiled r)) (distance (sampleOrRejectLaw p r))
  change _ ≤ |distance ν - distance (sampleOrRejectLaw compiled (ν none))| + _ + _
  linarith

/-- Transfer honest rejection and output error from the native analysis to the implemented
protocol. The compiled sampling law is supplied independently of its encoding. -/
theorem compiledOutput_correctness_le (V : ClassicalVerifier) (P : Prover)
    (lam : ℕ) (C : TargetCircuit) (compiled : Str → ℝ) (hCompiled : HasSum compiled 1)
    (ν : Option Str → ℝ) (hν : HasSum ν 1) :
    let μ := outDist V P lam C
    μ none ≤ ν none + tvDist μ ν ∧
    tvDist μ C.pushSome ≤ tvDist μ ν + tvDist ν (sampleOrRejectLaw compiled 0) +
      tvDist (sampleOrRejectLaw compiled 0) C.pushSome := by
  dsimp only
  have hμ := outDist_hasSum V P lam C
  constructor
  · have h := abs_reject_sub_le_tvDist hμ hν
    linarith [le_abs_self (outDist V P lam C none - ν none)]
  · have hC := (sampleOrRejectLaw_hasSum compiled hCompiled 0).summable
    have hTarget := C.pushSome_hasSum.summable
    have h1 := tvDist_triangle_distributions hμ.summable hν.summable hTarget
    have h2 := tvDist_triangle_distributions hν.summable hC hTarget
    linarith

/-- Section 14's final error budget. A verified honest prover and verifier in the
published models can use any exact-coin comparison experiment and any compiled law
with the displayed error rates. The final exponent is common to correctness and to
all prover and distinguisher polynomials. -/
theorem finalProtocol_of_compiled_bounds
    (V : ClassicalVerifier) (Pstar : ℕ → TargetCircuit → Prover)
    (hV : V.IsPPT) (hP : IsQPTProver Pstar)
    (compiled : ℕ → TargetCircuit → Str → ℝ)
    (ν : Prover → ℕ → TargetCircuit → Option Str → ℝ)
    (hCompiled : ∀ lam C, C.Valid → HasSum (compiled lam C) 1 ∧ ∀ s, 0 ≤ compiled lam C s)
    (hNativeHonest : ∃ lam₀ : ℕ, ∀ lam C, lam₀ ≤ lam → C.Valid →
      let ε := Real.exp (-(protocolScale lam C.encode.length : ℝ))
      let experiment := ν (Pstar lam C) lam C
      HasSum experiment 1 ∧ experiment none ≤ ε ∧
        tvDist experiment (sampleOrRejectLaw (compiled lam C) 0) ≤ ε ∧
        tvDist (outDist V (Pstar lam C) lam C) experiment ≤ ε ∧
        tvDist (sampleOrRejectLaw (compiled lam C) 0) C.pushSome ≤ ε)
    (hNativeSound : ∀ q : Polynomial ℕ, ∃ lam₀ : ℕ, ∀ lam C, lam₀ ≤ lam → C.Valid →
      ∀ P : Prover, P.size ≤ q.eval (lam + C.encode.length) →
      ∀ D : QDistinguisher, D.size ≤ q.eval (lam + C.encode.length) →
        let ε := Real.exp (-(protocolScale lam C.encode.length : ℝ))
        let experiment := ν P lam C
        HasSum experiment 1 ∧
          advantage D experiment (sampleOrRejectLaw (compiled lam C) (experiment none)) ≤ ε ∧
          tvDist (outDist V P lam C) experiment ≤ ε ∧
          tvDist (sampleOrRejectLaw (compiled lam C) 0) C.pushSome ≤ ε) :
    ∃ (V' : ClassicalVerifier) (P' : ℕ → TargetCircuit → Prover) (c : ℝ),
      V'.IsPPT ∧ IsQPTProver P' ∧ 0 < c ∧
      (∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ ≤ lam → ∀ C : TargetCircuit, C.Valid →
        outDist V' (P' lam C) lam C none ≤ Real.exp (-(c * lam)) ∧
        tvDist (outDist V' (P' lam C) lam C) C.pushSome ≤ Real.exp (-(c * lam))) ∧
      (∀ q : Polynomial ℕ, ∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ ≤ lam → ∀ C : TargetCircuit, C.Valid →
        ∀ P : Prover, P.size ≤ q.eval (lam + C.encode.length) →
        ∀ D : QDistinguisher, D.size ≤ q.eval (lam + C.encode.length) →
          advantage D (outDist V' P lam C) (idealDist V' P lam C) ≤ Real.exp (-(c * lam))) := by
  have hRate (lam g : ℕ) (hLam : 8 ≤ lam) :
      4 * Real.exp (-(protocolScale lam g : ℝ)) ≤ Real.exp (-((1 / 2 : ℝ) * lam)) := by
    have h := sum_exp_protocolScale_le (I := Fin 4) (fun _ => Real.exp (-(protocolScale lam g : ℝ)))
      lam g (by simpa using hLam) (fun _ => le_rfl)
    simpa [Finset.sum_const] using h
  refine ⟨V, Pstar, 1 / 2, hV, hP, by norm_num, ?_, ?_⟩
  · obtain ⟨lam₀, hH⟩ := hNativeHonest
    refine ⟨max 8 lam₀, ?_⟩
    intro lam hLam C hC
    obtain ⟨hNorm, hR, hN, hI, hComp⟩ := hH lam C ((le_max_right 8 lam₀).trans hLam) hC
    have hTransfer := compiledOutput_correctness_le V (Pstar lam C) lam C (compiled lam C)
      (hCompiled lam C hC).1 (ν (Pstar lam C) lam C) hNorm
    have h := hRate lam C.encode.length ((le_max_left 8 lam₀).trans hLam)
    have hPos := Real.exp_pos (-(protocolScale lam C.encode.length : ℝ))
    exact ⟨by linarith [hTransfer.1], by linarith [hTransfer.2]⟩
  · intro q
    obtain ⟨lam₀, hS⟩ := hNativeSound q
    refine ⟨max 8 lam₀, ?_⟩
    intro lam hLam C hC P hSize D hSizeD
    obtain ⟨hNorm, hN, hI, hComp⟩ := hS lam C ((le_max_right 8 lam₀).trans hLam) hC P hSize D hSizeD
    have hTransfer := compiledOutput_soundness_le D V P lam C (compiled lam C) (hCompiled lam C hC).1
      (hCompiled lam C hC).2 (ν P lam C) hNorm
    have h := hRate lam C.encode.length ((le_max_left 8 lam₀).trans hLam)
    linarith

end QSampVerif
