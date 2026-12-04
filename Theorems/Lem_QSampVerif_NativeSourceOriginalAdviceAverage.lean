import Theorems.Lem_QSampVerif_NativeSourceSparseLocalAdvice

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2800000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity
open scoped Classical BigOperators

/-- Disintegrate the literal fair source tapes and the exact diagnostic
law into a fixed private setup and independent advice at the original
clock slots. The equality holds with any original history payoff. -/
theorem nativeSourceOriginalAdvice_average {rounds K bits : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (tape : RSPMarkedTape K) (F : NativeSourceHistoryInputs rounds K bits → ℝ) :
    (rspFairAverage fun original : Qubits (rounds*rspAttemptCoinWidth S κ L bits) =>
      ∑ rest : Fin rounds → Qubits 20, (∏ _ : Fin rounds, ((2 : ℝ)^20)⁻¹) *
        ∑ axes : Fin rounds → Fin 8 → Axis, (∏ i, sourceDiagnosticExactLaw (axes i)) *
          F (NativeSourceHistoryInputs.ofExactAxes (List.ofFn original) tape axes rest)) =
    (Fintype.card (Fin rounds → RSPAttemptSetupCoins bits) : ℝ)⁻¹ *
      ∑ setup : Fin rounds → RSPAttemptSetupCoins bits, ∑ a : Fin rounds → NativeSourceMarkedAdvice S κ L,
        (∏ i, nativeSourceMarkedAdviceWeight S κ L (a i)) * F (nativeSourceHistoryInputs_ofAdvice S κ L setup tape a) := by
  let e := rspCoinTapeSections S κ L bits rounds
  let mixed : (Fin rounds → RSPAttemptSetupCoins bits) → (Fin rounds → RSPAttemptCipherCoins S κ L) → ℝ :=
    fun setup cipher => ∑ rest : Fin rounds → Qubits 20, (∏ _ : Fin rounds, ((2 : ℝ)^20)⁻¹) *
      ∑ axes : Fin rounds → Fin 8 → Axis, (∏ i, sourceDiagnosticExactLaw (axes i)) *
        F (NativeSourceHistoryInputs.ofExactAxes (List.ofFn (e.symm (setup,cipher))) tape axes rest)
  have hLiteral : (rspFairAverage fun original : Qubits (rounds*rspAttemptCoinWidth S κ L bits) =>
      ∑ rest : Fin rounds → Qubits 20, (∏ _ : Fin rounds, ((2 : ℝ)^20)⁻¹) *
        ∑ axes : Fin rounds → Fin 8 → Axis, (∏ i, sourceDiagnosticExactLaw (axes i)) *
          F (NativeSourceHistoryInputs.ofExactAxes (List.ofFn original) tape axes rest)) =
      rspFairAverage (fun original => mixed (e original).1 (e original).2) := by
    apply congrArg (fun g : Qubits (rounds*rspAttemptCoinWidth S κ L bits) → ℝ => rspFairAverage g)
    funext original
    have he : e.symm ((e original).1,(e original).2) = original := e.symm_apply_apply original
    simp only [mixed,he]
  rw [hLiteral,sourceOriginalCipherSections_average S κ L bits rounds mixed]
  apply congrArg (fun v : ℝ => (Fintype.card (Fin rounds → RSPAttemptSetupCoins bits) : ℝ)⁻¹ * v)
  apply Finset.sum_congr rfl
  intro setup _
  let value (cipher : Fin rounds → RSPAttemptCipherCoins S κ L) (axes : Fin rounds → Fin 8 → Axis) (rest : Fin rounds → Qubits 20) :=
    F (NativeSourceHistoryInputs.ofExactAxes (List.ofFn (e.symm (setup,cipher))) tape axes rest)
  exact sourceMarkedAdviceArrays_average S κ L rounds value

/-- Exchange a finite sum of canonical tape terms with the original
setup average, keeping each term's own signed or absolute coefficient. -/
theorem nativeSourceOriginalAdvice_average_terms {rounds K bits : ℕ} {T : Type*} (S : QFHEScheme) (κ L : ℕ)
    (terms : Finset T) (tape : T → RSPMarkedTape K) (coefficient : T → ℝ)
    (F : T → NativeSourceHistoryInputs rounds K bits → ℝ) :
    (rspFairAverage fun original : Qubits (rounds*rspAttemptCoinWidth S κ L bits) =>
      ∑ t ∈ terms, coefficient t * (∑ rest : Fin rounds → Qubits 20, (∏ _ : Fin rounds, ((2 : ℝ)^20)⁻¹) *
        ∑ axes : Fin rounds → Fin 8 → Axis, (∏ i, sourceDiagnosticExactLaw (axes i)) *
          F t (NativeSourceHistoryInputs.ofExactAxes (List.ofFn original) (tape t) axes rest))) =
    (Fintype.card (Fin rounds → RSPAttemptSetupCoins bits) : ℝ)⁻¹ *
      ∑ setup : Fin rounds → RSPAttemptSetupCoins bits, ∑ t ∈ terms, coefficient t *
        ∑ a : Fin rounds → NativeSourceMarkedAdvice S κ L,
          (∏ i, nativeSourceMarkedAdviceWeight S κ L (a i)) * F t (nativeSourceHistoryInputs_ofAdvice S κ L setup (tape t) a) := by
  let W := rounds*rspAttemptCoinWidth S κ L bits
  let eval (t : T) (original : Qubits W) :=
    ∑ rest : Fin rounds → Qubits 20, (∏ _ : Fin rounds, ((2 : ℝ)^20)⁻¹) *
      ∑ axes : Fin rounds → Fin 8 → Axis, (∏ i, sourceDiagnosticExactLaw (axes i)) *
        F t (NativeSourceHistoryInputs.ofExactAxes (List.ofFn original) (tape t) axes rest)
  let setupMass := (Fintype.card (Fin rounds → RSPAttemptSetupCoins bits) : ℝ)⁻¹
  let mean (t : T) (setup : Fin rounds → RSPAttemptSetupCoins bits) :=
    ∑ a : Fin rounds → NativeSourceMarkedAdvice S κ L,
      (∏ i, nativeSourceMarkedAdviceWeight S κ L (a i)) * F t (nativeSourceHistoryInputs_ofAdvice S κ L setup (tape t) a)
  calc
    _ = ∑ t ∈ terms, coefficient t * rspFairAverage (eval t) := by
      change rspFairAverage (fun u => ∑ t ∈ terms, coefficient t * eval t u) = _
      unfold rspFairAverage
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.mul_sum]
      ring
    _ = ∑ t ∈ terms, coefficient t * (setupMass * ∑ setup, mean t setup) := by
      apply Finset.sum_congr rfl
      intro t _
      exact congrArg (fun y : ℝ => coefficient t * y) (nativeSourceOriginalAdvice_average S κ L (tape t) (F t))
    _ = _ := by
      change _ = setupMass * ∑ setup, ∑ t ∈ terms, coefficient t * mean t setup
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun setup _ => Finset.sum_congr rfl fun t _ => by ring

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
