import Theorems.Lem_QSampVerif_RSPIndependentForcedAxes
import Theorems.Lem_QSampVerif_SimulationError

set_option autoImplicit false
set_option maxRecDepth 4300
set_option maxHeartbeats 750000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- The law of a fresh fair field compiled by the eight-axis sampler. -/
noncomputable def forcedAxisFreshMass (bits : ℕ) (a : Fin 8 → Axis) : ℝ :=
  (Fintype.card {u : Qubits (tagSampleBits bits) // sampleRSPTagAxes bits u = a} : ℝ) /
    (2 ^ tagSampleBits bits : ℕ)

private theorem forcedAxisFreshMass_nonneg (bits : ℕ) (a : Fin 8 → Axis) : 0 ≤ forcedAxisFreshMass bits a := by
  unfold forcedAxisFreshMass
  positivity

private theorem forcedAxisFreshMass_sum (bits : ℕ) : ∑ a, forcedAxisFreshMass bits a = 1 := by
  classical
  let read := sampleRSPTagAxes bits
  let e := Equiv.sigmaFiberEquiv read
  have hCard : ∑ a : Fin 8 → Axis, Fintype.card {u : Qubits (tagSampleBits bits) // read u = a} =
      2 ^ tagSampleBits bits := by
    rw [← Fintype.card_sigma,Fintype.card_congr e]
    exact (Fintype.card_congr (bitsEquivFin _)).trans (Fintype.card_fin _)
  simp only [forcedAxisFreshMass,← Finset.sum_div]
  change (∑ a, (Fintype.card {u : Qubits (tagSampleBits bits) // read u = a} : ℝ)) / _ = _
  rw [← Nat.cast_sum,hCard]
  exact div_self (by positivity)

private theorem idealAxisMass_sum : (∑ _ : Fin 8 → Axis, (1 : ℝ) / Fintype.card (Fin 8 → Axis)) = 1 := by
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h : (Fintype.card (Fin 8 → Axis) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Fin 8 → Axis)).ne'
  exact mul_div_cancel₀ 1 h

/-- Once the original request and a forced family are fixed by the
history, any subsequent normalized physical outcome changes by at most
the fresh axis sampler's TV precision. -/
theorem independentForcedAxis_tv_after_kernel {Y : Type*} [Fintype Y] (bits : ℕ) (i : Fin 19)
    (K : SourceAxisRequest → Y → ℝ) (hK : ∀ U y, 0 ≤ K U y) (hNorm : ∀ U, ∑ y, K U y = 1) :
    let T (a : Fin 8 → Axis) := K (independentForcedAxes i a)
    finiteTvDist (applyFiniteKernel (forcedAxisFreshMass bits) T)
      (applyFiniteKernel (fun _ => 1 / Fintype.card (Fin 8 → Axis)) T) ≤ ((2 : ℝ)^bits)⁻¹ := by
  intro T
  refine (finiteTvDist_applyFiniteKernel_le _ _ T (fun a => hK (independentForcedAxes i a))
    (fun a => hNorm (independentForcedAxes i a))).trans ?_
  exact sampleRSPTagAxes_tv bits

/-- Adaptive physical runs with a fresh axis field per original attempt
accumulate at most one axis sampling precision per attempt. The
transition may ignore this field for tests and unforced families. -/
theorem independentForcedAxes_adaptive_tv {State : ℕ → Type*} [∀ i, Fintype (State i)]
    (μ : State 0 → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hμNorm : ∑ x, μ x = 1)
    (K : (i : ℕ) → State i → (Fin 8 → Axis) → State (i+1) → ℝ)
    (hK : ∀ i x a y, 0 ≤ K i x a y) (hNorm : ∀ i x a, ∑ y, K i x a y = 1) (bits rounds : ℕ) :
    let real (i : ℕ) (x : State i) := applyFiniteKernel (forcedAxisFreshMass bits) (K i x)
    let ideal (i : ℕ) (x : State i) := applyFiniteKernel (fun _ => 1 / Fintype.card (Fin 8 → Axis)) (K i x)
    finiteTvDist (runFiniteKernels μ real rounds) (runFiniteKernels μ ideal rounds) ≤
      (rounds : ℝ) * ((2 : ℝ)^bits)⁻¹ := by
  intro real ideal
  have hReal (i : ℕ) (x : State i) (y : State (i+1)) : 0 ≤ real i x y :=
    Finset.sum_nonneg fun a _ => mul_nonneg (forcedAxisFreshMass_nonneg bits a) (hK i x a y)
  have hIdeal (i : ℕ) (x : State i) (y : State (i+1)) : 0 ≤ ideal i x y :=
    Finset.sum_nonneg fun a _ => mul_nonneg (by positivity) (hK i x a y)
  have hSum (i : ℕ) (x : State i) (w : (Fin 8 → Axis) → ℝ) :
      (∑ y, applyFiniteKernel w (K i x) y) = ∑ a, w a := by
    unfold applyFiniteKernel
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hNorm,mul_one]
  have hRealNorm (i : ℕ) (x : State i) : ∑ y, real i x y = 1 :=
    (hSum i x _).trans (forcedAxisFreshMass_sum bits)
  have hIdealNorm (i : ℕ) (x : State i) : ∑ y, ideal i x y = 1 :=
    (hSum i x _).trans idealAxisMass_sum
  have hError (i : ℕ) (x : State i) : finiteTvDist (real i x) (ideal i x) ≤ ((2 : ℝ)^bits)⁻¹ :=
    (finiteTvDist_applyFiniteKernel_le _ _ (K i x) (hK i x) (hNorm i x)).trans (sampleRSPTagAxes_tv bits)
  refine (finiteTvDist_adaptive_run_le μ μ real ideal hμ hμNorm hReal hRealNorm hIdeal hIdealNorm
    (fun _ => ((2 : ℝ)^bits)⁻¹) hError rounds).trans_eq ?_
  simp [finiteTvDist,nsmul_eq_mul]

end QSampVerif.HNTest
