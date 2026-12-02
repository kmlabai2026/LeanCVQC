import Theorems.Lem_QSampVerif_SimulationError

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- The computational-basis Born laws of normalized amplitude vectors are within their
Euclidean distance in total variation. This bounds the output error from gate approximation
before discarding workspace and unused wires. -/
theorem finiteTvDist_born_le {ι : Type*} [Fintype ι] (ψ φ : ι → ℂ)
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (hφ : ∑ i, ‖φ i‖ ^ 2 = 1) :
    finiteTvDist (fun i => ‖ψ i‖ ^ 2) (fun i => ‖φ i‖ ^ 2) ≤
      Real.sqrt (∑ i, ‖ψ i - φ i‖ ^ 2) := by
  let d (i : ι) : ℝ := ‖ψ i - φ i‖
  let m (i : ι) : ℝ := ‖ψ i‖ + ‖φ i‖
  have hPoint (i : ι) : |‖ψ i‖ ^ 2 - ‖φ i‖ ^ 2| ≤ d i * m i := by
    rw [show ‖ψ i‖ ^ 2 - ‖φ i‖ ^ 2 = (‖ψ i‖ - ‖φ i‖) * m i by dsimp [m]; ring,
      abs_mul, abs_of_nonneg (by dsimp [m]; positivity : 0 ≤ m i)]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le (ψ i) (φ i))
      (by dsimp [m]; positivity)
  have hM : ∑ i, m i ^ 2 ≤ 4 := by
    calc
      _ ≤ ∑ i, (2 * ‖ψ i‖ ^ 2 + 2 * ‖φ i‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        dsimp [m]
        nlinarith [sq_nonneg (‖ψ i‖ - ‖φ i‖)]
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hψ, hφ]; norm_num
  unfold finiteTvDist
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ i, d i * m i :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hPoint i) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (Real.sqrt (∑ i, d i ^ 2) * Real.sqrt (∑ i, m i ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ d m) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (Real.sqrt (∑ i, d i ^ 2) * 2) := by
      gcongr
      rw [← show Real.sqrt 4 = 2 by norm_num]
      exact Real.sqrt_le_sqrt hM
    _ = _ := by dsimp [d]; ring

/-- Postprocessing a basis measurement by reading selected output bits preserves the same
Born error bound. The readout may also encode or discard information. -/
theorem tvDist_born_readout_le {ι : Type*} [Fintype ι] (ψ φ : ι → ℂ)
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (hφ : ∑ i, ‖φ i‖ ^ 2 = 1) (read : ι → Option Str) :
    tvDist (fun z => ∑ i, if read i = z then ‖ψ i‖ ^ 2 else 0)
      (fun z => ∑ i, if read i = z then ‖φ i‖ ^ 2 else 0) ≤
      Real.sqrt (∑ i, ‖ψ i - φ i‖ ^ 2) := by
  exact (tvDist_read_history_le read _ _).trans (finiteTvDist_born_le ψ φ hψ hφ)

/-- Approximating each gate by a contraction changes the final vector by at most the sum of
its gate errors in operator norm, plus any initial vector error. -/
theorem norm_gateSequence_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (gates : List ((E →L[ℝ] E) × (E →L[ℝ] E))) (ψ φ : E)
    (hφ : ‖φ‖ ≤ 1) (hA : ∀ p ∈ gates, ‖p.1‖ ≤ 1) (hB : ∀ p ∈ gates, ‖p.2‖ ≤ 1) :
    ‖gates.foldl (fun ψ p => p.1 ψ) ψ - gates.foldl (fun φ p => p.2 φ) φ‖ ≤
      ‖ψ - φ‖ + (gates.map fun p => ‖p.1 - p.2‖).sum := by
  induction gates generalizing ψ φ with
  | nil => simp
  | cons p tail ih =>
    have hpA := hA p List.mem_cons_self
    have hpB := hB p List.mem_cons_self
    have hφ' : ‖p.2 φ‖ ≤ 1 := by
      calc
        _ ≤ ‖p.2‖ * ‖φ‖ := p.2.le_opNorm φ
        _ ≤ 1 * 1 := by gcongr
        _ = _ := one_mul 1
    have hTail := ih (p.1 ψ) (p.2 φ) hφ'
      (fun q hq => hA q (List.mem_cons_of_mem p hq))
      (fun q hq => hB q (List.mem_cons_of_mem p hq))
    have hOp : ‖p.1 (ψ - φ)‖ ≤ ‖ψ - φ‖ :=
      (p.1.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hpA)
    have hErr : ‖(p.1 - p.2) φ‖ ≤ ‖p.1 - p.2‖ :=
      ((p.1 - p.2).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hφ)
    have hStep : ‖p.1 ψ - p.2 φ‖ ≤ ‖ψ - φ‖ + ‖p.1 - p.2‖ := by
      rw [show p.1 ψ - p.2 φ = p.1 (ψ - φ) + (p.1 - p.2) φ by
        rw [map_sub, sub_apply]
        abel]
      exact (norm_add_le _ _).trans (add_le_add hOp hErr)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    exact hTail.trans (by linarith only [hStep])

end QSampVerif
