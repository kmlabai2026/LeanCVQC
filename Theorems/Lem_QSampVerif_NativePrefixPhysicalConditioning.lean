import Theorems.Lem_QSampVerif_NativeIndependentPrefixes
import Theorems.Lem_QSampVerif_SourcePrefixIndependent

set_option autoImplicit false

namespace QSampVerif.NativeIndependentPrefixes

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Matrix

/-- Real expectation on the original conditional quantum payload. -/
noncomputable def conditionalEffect {k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (state : QState d) (M : Matrix (Qubits k) (Qubits k) ℂ) : ℝ :=
  (acceptedEffect payload event state M / (↑(eventProbability event state) : ℂ)).re

/-- Real expectation on the output of the complete native repetition circuit. -/
noncomputable def circuitEffect {k d : ℕ} (r : ℕ) (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) (program : Layered d) (M : Matrix (Qubits k) (Qubits k) ℂ) : ℝ :=
  let L := onBanks r payload event hSep
  let out := runLayered (circuit L program) (zeroState (width r k d))
  (∑ x, star (out x) * (embedOp M (fallbackWire L) *ᵥ out) x).re

theorem eventProbability_le_one {d : ℕ} (event : Fin d) (state : QState d) (hNorm : bornWeight state = 1) :
    eventProbability event state ≤ 1 := by
  rw [← hNorm]
  apply Finset.sum_le_sum
  intro x _
  split
  · exact le_rfl
  · positivity

/-- A common prefix event can be used as a physical conditional input. For
normalized effects the only error is the exponentially bounded failure
probability of the bounded repetition. -/
theorem circuit_effect_error {k d : ℕ} (r : ℕ) (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) (program : Layered d) (M : Matrix (Qubits k) (Qubits k) ℂ)
    (γ ζ : ℝ) (hγ : 0 < γ) (hζ : 0 < ζ)
    (hEvent : γ ≤ eventProbability event (runLayered program (zeroState d)))
    (hRepeats : Real.log (1 / ζ) / γ ≤ r)
    (hCond : 0 ≤ conditionalEffect payload event (runLayered program (zeroState d)) M ∧
      conditionalEffect payload event (runLayered program (zeroState d)) M ≤ 1)
    (hFallback : 0 ≤ (fallbackEffect M).re ∧ (fallbackEffect M).re ≤ 1) :
    |circuitEffect r payload event hSep program M -
      conditionalEffect payload event (runLayered program (zeroState d)) M| ≤ ζ := by
  let ψ := runLayered program (zeroState d)
  let p := eventProbability event ψ
  let u := (1 - p) ^ r
  let f := conditionalEffect payload event ψ M
  have hNorm : bornWeight ψ = 1 :=
    (runLayered_preserves_born_weight program _).trans (bornWeight_zeroState d)
  have hP : 0 < p := hγ.trans_le hEvent
  have hP₁ : p ≤ 1 := eventProbability_le_one event ψ hNorm
  have hu : 0 ≤ u := pow_nonneg (sub_nonneg.mpr hP₁) _
  have huζ : u ≤ ζ := source_repetition_failure p γ ζ r hγ hP₁ hEvent hζ hRepeats
  have hU : (↑u : ℂ) = (1 - (↑p : ℂ)) ^ r := by
    simp [u, Complex.ofReal_pow, Complex.ofReal_sub]
  have hMix := circuit_effect_mixture r payload event hSep program hP.ne' M
  change _ = (1 - (1 - (↑p : ℂ)) ^ r) * (acceptedEffect payload event ψ M / (↑p : ℂ)) +
    (1 - (↑p : ℂ)) ^ r * fallbackEffect M at hMix
  have hReal : circuitEffect r payload event hSep program M = (1 - u) * f + u * (fallbackEffect M).re := by
    have h := congrArg Complex.re hMix
    rw [← hU] at h
    simpa [circuitEffect, f, conditionalEffect, Complex.mul_re, Complex.sub_re, Complex.add_re] using h
  have hDiff : circuitEffect r payload event hSep program M - f = u * ((fallbackEffect M).re - f) := by
    rw [hReal]
    ring
  have hRange : |(fallbackEffect M).re - f| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hFallback.1, hCond.2], by linarith [hFallback.2, hCond.1]⟩
  change |circuitEffect r payload event hSep program M - f| ≤ ζ
  rw [hDiff, abs_mul, abs_of_nonneg hu]
  exact ((mul_le_mul_of_nonneg_left hRange hu).trans_eq (mul_one _)).trans huζ

end QSampVerif.NativeIndependentPrefixes
