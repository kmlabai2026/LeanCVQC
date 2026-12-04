import Theorems.Lem_QSampVerif_NativeSourceStoppedDiagnosticMass
import Theorems.Lem_QSampVerif_NativeSourceUnmarkedFamilyIrrel

set_option autoImplicit false
set_option maxRecDepth 11500
set_option maxHeartbeats 5200000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical BigOperators

/-- The accepted Born mass using exactly the original retained chart and
the original score and shortage tests on every chronologically measured
path. The abort flag also enforces the selected marked side. -/
noncomputable def nativeSourceSparseAcceptedMass {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (x : NativeSourceHistoryInputs rounds modes.length bits) : ℝ :=
  let trace := nativeArenaHistoryKet (x.sparseStep S reference right P C₀ d κ L modes code clip anchor
    (x.retain S C₀ κ L d modes)) (zeroState P.n) rounds
  ∑ h : NativeArenaHistory (ScheduledHistoryReport P) rounds,
    let c := x.counters S right (sourceFirstDecoder code) C₀ d κ L clip modes h
    if rspMarkedAccepted C₀ modes.length d c.keeps.val c.tests.val c.wins.val c.aborted then bornWeight (trace h) else 0

/-- The coefficient-weighted sum over all stopped marked positive sides
on the full original clock is bounded by the exact calibrated moment.
The contribution for a term uses its genuine selected-family count. -/
theorem sourceStoppedSparseHistoryMoment_le {original rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (s : ℝ) (hr : (d : ℝ)/(2*modes.length) ∈ Set.Icc 0 1) :
    let K := modes.length
    let r := (d : ℝ)/(2*K)
    let factor := r^d*(1-r)^(K-d)/(63 : ℝ)^d
    let pay (c : SourceCounters rounds K d) := if rspMarkedAccepted C₀ K d c.keeps.val c.tests.val c.wins.val c.aborted then
      Real.exp (s*c.failures.val) else 0
    let term (originalTape : Qubits original) (A : Finset (Fin K)) (f : ↥A → SourceDefectFamily) :=
      ∑ rest : Fin rounds → Qubits 20, (∏ _ : Fin rounds, ((2 : ℝ)^20)⁻¹) *
        ∑ axes : Fin rounds → Fin 8 → Axis, (∏ i, sourceDiagnosticExactLaw (axes i)) *
          (Real.exp (s*nativeMarkedFamilyFailures A f right) *
            nativeSourceSparseAcceptedMass (bits := bits) S reference right P C₀ d κ L modes code clip anchor
              (NativeSourceHistoryInputs.ofExactAxes (List.ofFn originalTape) (sourceStoppedCanonicalTape A f) axes rest))
    (rspFairAverage fun originalTape : Qubits original =>
      ∑ A ∈ (Finset.univ : Finset (Fin K)).powersetCard d, ∑ f : ↥A → SourceDefectFamily,
        factor * |∏ i : ↥A, sourceDefectCoefficient (f i)| * term originalTape A f) ≤
      sourceHistoryExactDiagnosticAverage (original := original) d
        (nativeSourceHistoryCounterPayoff (bits := bits) S reference right P C₀ d κ L modes code clip anchor pay) := by
  intro K r factor pay term
  let F : NativeSourceHistoryInputs rounds K bits → ℝ :=
    nativeSourceHistoryCounterPayoff S reference right P C₀ d κ L modes code clip anchor pay
  have hPay (c : SourceCounters rounds K d) : 0 ≤ pay c := by
    unfold pay
    split <;> positivity
  have hF (x : NativeSourceHistoryInputs rounds K bits) : 0 ≤ F x := by
    unfold F nativeSourceHistoryCounterPayoff
    exact Finset.sum_nonneg (fun p _ => mul_nonneg (hPay _) (by unfold bornWeight; positivity))
  have hCongr := nativeSourceHistoryCounterPayoff_unmarkedFamily_congr (bits := bits) S reference right P C₀ d κ L modes code clip anchor pay
  have h := sourceHistoryExactDiagnosticAverage_stopped_le (original := original) d hr F hF hCongr
  refine le_of_eq_of_le ?_ h
  apply congrArg (fun g : Qubits original → ℝ => rspFairAverage g)
  funext u
  apply Finset.sum_congr rfl
  intro A hA
  have hCard : A.card = d := (Finset.mem_powersetCard.mp hA).2
  apply Finset.sum_congr rfl
  intro family _
  let c : ℝ := factor * |∏ i, sourceDefectCoefficient (family i)|
  apply congrArg (fun z : ℝ => c*z)
  apply Finset.sum_congr rfl
  intro rest _
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro axes _
  apply congrArg (_ * ·)
  let x : NativeSourceHistoryInputs rounds K bits :=
    NativeSourceHistoryInputs.ofExactAxes (List.ofFn u) (sourceStoppedCanonicalTape A family) axes rest
  change Real.exp (s*nativeMarkedFamilyFailures A family right) *
    nativeSourceSparseAcceptedMass S reference right P C₀ d κ L modes code clip anchor x = F x
  have hm (i : Fin K) : x.tape.marks i = decide (i ∈ A) := sourceStoppedCanonicalTape_mark A family i
  have hf (i : ↥A) : x.tape.families i.val = some (family i) := sourceStoppedCanonicalTape_family A family i
  exact (x.stoppedPayoff_eq_sparse S reference right P C₀ d κ L modes code clip anchor A hCard family hm hf s).symm

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
