import Theorems.Lem_QSampVerif_NativeSourceBelowCutoffMoment
import Theorems.Lem_QSampVerif_NativeSourceStoppedSparseMoment

set_option autoImplicit false
set_option maxRecDepth 11600
set_option maxHeartbeats 4400000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval SourceMarkNativeTicket
open scoped Classical BigOperators

/-- The same original exact diagnostic moment pays for the total
coefficient-weighted positive mass over all below-cutoff mark counts. -/
theorem sourceBelowSparseHistoryMoment_le {original rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (s : ℝ) (hr : (d : ℝ)/(2*modes.length) ∈ Set.Icc 0 1) :
    let K := modes.length
    let r := (d : ℝ)/(2*K)
    let pay (c : SourceCounters rounds K d) := if rspMarkedAccepted C₀ K d c.keeps.val c.tests.val c.wins.val c.aborted then
      Real.exp (s*c.failures.val) else 0
    let term (originalTape : Qubits original) (A : Finset (Fin K)) (f : ↥A → SourceDefectFamily) :=
      ∑ rest : Fin rounds → Qubits 20, (∏ _ : Fin rounds, ((2 : ℝ)^20)⁻¹) *
        ∑ axes : Fin rounds → Fin 8 → Axis, (∏ i, sourceDiagnosticExactLaw (axes i)) *
          (Real.exp (s*nativeMarkedFamilyFailures A f right) *
            nativeSourceSparseAcceptedMass (bits := bits) S reference right P C₀ d κ L modes code clip anchor
              (NativeSourceHistoryInputs.ofExactAxes (List.ofFn originalTape) (sourceStoppedCanonicalTape A f) axes rest))
    (rspFairAverage fun originalTape : Qubits original =>
      ∑ j ∈ Finset.range d, ∑ A ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ f : ↥A → SourceDefectFamily,
        (r^j*(1-r)^(K-j)/(63 : ℝ)^j) * |∏ i : ↥A, sourceDefectCoefficient (f i)| * term originalTape A f) ≤
      sourceHistoryExactDiagnosticAverage (original := original) d
        (nativeSourceHistoryCounterPayoff (bits := bits) S reference right P C₀ d κ L modes code clip anchor pay) := by
  intro K r pay term
  let F : NativeSourceHistoryInputs rounds K bits → ℝ :=
    nativeSourceHistoryCounterPayoff S reference right P C₀ d κ L modes code clip anchor pay
  have hPay (c : SourceCounters rounds K d) : 0 ≤ pay c := by unfold pay; split <;> positivity
  have hF (x : NativeSourceHistoryInputs rounds K bits) : 0 ≤ F x := by
    unfold F nativeSourceHistoryCounterPayoff
    exact Finset.sum_nonneg (fun p _ => mul_nonneg (hPay _) (by unfold bornWeight; positivity))
  have hCongr := nativeSourceHistoryCounterPayoff_unmarkedFamily_congr (bits := bits) S reference right P C₀ d κ L modes code clip anchor pay
  have h := sourceHistoryExactDiagnosticAverage_below_le (original := original) d hr F hF hCongr
  refine le_of_eq_of_le ?_ h
  apply congrArg (fun g : Qubits original → ℝ => rspFairAverage g)
  funext u
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro A hA
  have hCard : A.card < d := (Finset.mem_powersetCard.mp hA).2.trans_lt (Finset.mem_range.mp hj)
  apply Finset.sum_congr rfl
  intro family _
  apply congrArg (fun z : ℝ => (r^j*(1-r)^(K-j)/(63 : ℝ)^j) * |∏ i : ↥A, sourceDefectCoefficient (family i)| * z)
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
  have hSlot (i : Fin K) : (match x.tape.substitution d i.val with
      | .paired f => (expectedBadSide right (some f)).toNat
      | _ => 0) = if hm : i ∈ A then (expectedBadSide right (some (family ⟨i,hm⟩))).toNat else 0 := by
    have hSub : x.tape.substitution d i.val = if hm : i ∈ A then .paired (family ⟨i,hm⟩) else .ideal :=
      nativeSourceBelowCutoffTape_substitution A hCard family i
    rw [hSub]
    by_cases hi : i ∈ A
    · rw [dif_pos hi,dif_pos hi]
    · rw [dif_neg hi,dif_neg hi]
  exact (x.familyPayoff_eq_sparse S reference right P C₀ d κ L modes code clip anchor A family hSlot s).symm

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
