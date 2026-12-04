import Theorems.Lem_QSampVerif_NativeSourceOriginalAdviceAverage
import Theorems.Lem_QSampVerif_NativeSourceBelowSparseMoment

set_option autoImplicit false
set_option maxRecDepth 11700
set_option maxHeartbeats 4200000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical BigOperators

private theorem sum_belowStoppedMarkedTerm {K d : ℕ} {E : Type*} [AddCommMonoid E]
    (g : ℕ → (A : Finset (Fin K)) → (↥A → SourceDefectFamily) → E) :
    (∑ t : Σ j : Fin d, StoppedMarkedTerm K j.val, g t.1.val t.2.1.val t.2.2) =
      ∑ j ∈ Finset.range d, ∑ A ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥A → SourceDefectFamily, g j A f := by
  rw [Fintype.sum_sigma]
  have h (j : Fin d) : (∑ t : StoppedMarkedTerm K j.val, g j.val t.1.val t.2) =
      ∑ A ∈ (Finset.univ : Finset (Fin K)).powersetCard j.val, ∑ f : ↥A → SourceDefectFamily, g j.val A f :=
    sum_stoppedMarkedTerm (g j.val)
  simp only [h]
  exact Fin.sum_univ_eq_sum_range (fun j => ∑ A ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
    ∑ f : ↥A → SourceDefectFamily, g j A f) d

/-- The original private setup can be averaged outside all the disjoint
below-cutoff counts without losing their single common moment bound. -/
theorem nativeSourceBelowSetupMoment_le {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (s : ℝ) (hr : (d : ℝ)/(2*modes.length) ∈ Set.Icc 0 1) :
    let K := modes.length
    let r := (d : ℝ)/(2*K)
    let factor (j : ℕ) := r^j*(1-r)^(K-j)/(63 : ℝ)^j
    let pay (c : SourceCounters rounds K d) := if rspMarkedAccepted C₀ K d c.keeps.val c.tests.val c.wins.val c.aborted then
      Real.exp (s*c.failures.val) else 0
    let A := NativeSourceMarkedAdvice S κ L
    let setupMass := (Fintype.card (Fin rounds → RSPAttemptSetupCoins bits) : ℝ)⁻¹
    let mass (setup : Fin rounds → RSPAttemptSetupCoins bits) (T : Finset (Fin K)) (family : ↥T → SourceDefectFamily) :=
      ∑ a : Fin rounds → A, (∏ i, nativeSourceMarkedAdviceWeight S κ L (a i)) *
        nativeSourceSparseAcceptedMass S reference right P C₀ d κ L modes code clip anchor
          (nativeSourceHistoryInputs_ofAdvice S κ L setup (sourceStoppedCanonicalTape T family) a)
    setupMass * (∑ setup : Fin rounds → RSPAttemptSetupCoins bits,
      ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ family : ↥T → SourceDefectFamily,
        factor j * |∏ i : ↥T, sourceDefectCoefficient (family i)| * Real.exp (s*nativeMarkedFamilyFailures T family right) *
          mass setup T family) ≤
      sourceHistoryExactDiagnosticAverage (original := rounds*rspAttemptCoinWidth S κ L bits) d
        (nativeSourceHistoryCounterPayoff (bits := bits) S reference right P C₀ d κ L modes code clip anchor pay) := by
  intro K r factor pay A setupMass mass
  let T := Σ j : Fin d, StoppedMarkedTerm K j.val
  let tape (t : T) := sourceStoppedCanonicalTape t.2.1.val t.2.2
  let coeff (t : T) := factor t.1.val * |∏ i : ↥t.2.1.val, sourceDefectCoefficient (t.2.2 i)|
  let value (t : T) (x : NativeSourceHistoryInputs rounds K bits) := Real.exp (s*nativeMarkedFamilyFailures t.2.1.val t.2.2 right) *
    nativeSourceSparseAcceptedMass S reference right P C₀ d κ L modes code clip anchor x
  have hAvg := nativeSourceOriginalAdvice_average_terms S κ L (Finset.univ : Finset T) tape coeff value
  have hMoment := sourceBelowSparseHistoryMoment_le (original := rounds*rspAttemptCoinWidth S κ L bits) (bits := bits)
    S reference right P C₀ d κ L modes code clip anchor s hr
  refine le_of_eq_of_le ?_ hMoment
  let setupEval := setupMass * ∑ setup : Fin rounds → RSPAttemptSetupCoins bits,
    ∑ t : T, coeff t * ∑ a : Fin rounds → A,
      (∏ i, nativeSourceMarkedAdviceWeight S κ L (a i)) * value t (nativeSourceHistoryInputs_ofAdvice S κ L setup (tape t) a)
  let W := rounds*rspAttemptCoinWidth S κ L bits
  let originalEval := rspFairAverage fun u : Qubits W =>
    ∑ t : T, coeff t * (∑ rest : Fin rounds → Qubits 20, (∏ _ : Fin rounds, ((2 : ℝ)^20)⁻¹) *
      ∑ axes : Fin rounds → Fin 8 → Axis, (∏ i, sourceDiagnosticExactLaw (axes i)) *
        value t (NativeSourceHistoryInputs.ofExactAxes (List.ofFn u) (tape t) axes rest))
  calc
    _ = setupEval := by
      change setupMass * _ = setupMass * _
      apply congrArg (fun y : ℝ => setupMass * y)
      apply Finset.sum_congr rfl
      intro setup _
      let g (j : ℕ) (A : Finset (Fin K)) (f : ↥A → SourceDefectFamily) :=
        factor j * |∏ i : ↥A, sourceDefectCoefficient (f i)| * Real.exp (s*nativeMarkedFamilyFailures A f right) * mass setup A f
      have hTerms : (∑ t : T, g t.1.val t.2.1.val t.2.2) = _ := sum_belowStoppedMarkedTerm g
      rw [← hTerms]
      apply Finset.sum_congr rfl
      intro t _
      change coeff t * Real.exp (s*nativeMarkedFamilyFailures t.2.1.val t.2.2 right) * mass setup t.2.1.val t.2.2 = _
      unfold mass value
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    _ = originalEval := hAvg.symm
    _ = _ := by
      apply congrArg (fun g : Qubits W → ℝ => rspFairAverage g)
      funext u
      exact sum_belowStoppedMarkedTerm (fun j A f => factor j * |∏ i : ↥A, sourceDefectCoefficient (f i)| *
        (∑ rest : Fin rounds → Qubits 20, (∏ _ : Fin rounds, ((2 : ℝ)^20)⁻¹) *
          ∑ axes : Fin rounds → Fin 8 → Axis, (∏ i, sourceDiagnosticExactLaw (axes i)) *
            (Real.exp (s*nativeMarkedFamilyFailures A f right) * nativeSourceSparseAcceptedMass (bits := bits)
              S reference right P C₀ d κ L modes code clip anchor
              (NativeSourceHistoryInputs.ofExactAxes (List.ofFn u) (sourceStoppedCanonicalTape A f) axes rest))))

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
