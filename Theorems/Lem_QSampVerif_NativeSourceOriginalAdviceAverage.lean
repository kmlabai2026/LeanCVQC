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

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
