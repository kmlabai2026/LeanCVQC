import Theorems.Lem_QSampVerif_NativeQPIPAcceptedOutput
import Theorems.Lem_QSampVerif_TerminalDecoupling

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix ComplexOrder

/-- The same original grouped native continuation reads the clean
resource density and the residual positive inflow. Its private target
weights are independent of the outer source and resource histories. -/
theorem nativeGroupedPositiveOutput_decompose {I K O : Type*}
    [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]
    (P : Prover) (weight : I → ℝ) (secretWeight : K → ℝ)
    (hWeight : ∀ i, 0 ≤ weight i) (hSecret : ∀ k, 0 ≤ secretWeight k)
    (next : I → K → Transcript → Str) (decision : I → K → Transcript → Option O)
    (start count : ℕ) (history : I → K → Transcript)
    (resource bad : I → K → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hResource : ∀ i k, (resource i k).PosSemidef) (hBad : ∀ i k, (bad i k).PosSemidef)
    (target : O → ℝ) (hTarget : ∀ o, 0 ≤ target o) (hNorm : ∑ o, target o = 1)
    (authBudget : I → ℝ) (prepBudget totalAuth : ℝ)
    (hAuth : ∑ i, weight i * authBudget i ≤ totalAuth)
    (hPrep : ∑ i, weight i * ∑ k, secretWeight k * (bad i k).trace.re ≤ prepBudget) :
    let read (i : I) (k : K) := nativeAcceptedOutput P (next i k) (decision i k) start count (history i k)
    let clean (i : I) (o : O) := ∑ k, secretWeight k * (read i k (resource i k) o).re
    let Y (o : O) := ∑ i, (weight i : ℂ) * ∑ k, (secretWeight k : ℂ) * read i k (resource i k + bad i k) o
    (∀ i, ∃ q : ℝ, 0 ≤ q ∧ ∃ auth : O → ℝ, (∀ o, 0 ≤ auth o ∧ clean i o = q*target o+auth o) ∧
      (∑ o, auth o) ≤ authBudget i) →
    (∃ q : ℝ, 0 ≤ q ∧ ∃ prep auth : O → ℝ,
      (∀ o, 0 ≤ prep o ∧ 0 ≤ auth o ∧ Y o = ((q*target o+prep o+auth o : ℝ) : ℂ)) ∧
      (∑ o, prep o) ≤ prepBudget ∧ (∑ o, auth o) ≤ totalAuth) ∧
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) Y) ≤ 2 * (prepBudget+totalAuth) := by
  intro read clean Y hClean
  choose coeff hCoeff auth hLaw hMass using hClean
  let prep (i : I) (o : O) := ∑ k, secretWeight k * (read i k (bad i k) o).re
  let q := ∑ i, weight i * coeff i
  let badLaw (o : O) := ∑ i, weight i * prep i o
  let authLaw (o : O) := ∑ i, weight i * auth i o
  have hPrepPos (o : O) : 0 ≤ badLaw o := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hWeight i) (Finset.sum_nonneg fun k _ =>
      mul_nonneg (hSecret k) (nativeAcceptedOutput_nonneg P (next i k) (decision i k) start count (history i k) _ (hBad i k) o))
  have hAuthPos (o : O) : 0 ≤ authLaw o :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hWeight i) (hLaw i o).1
  have hAuthTotal : (∑ o, authLaw o) ≤ totalAuth := by
    unfold authLaw
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hMass i) (hWeight i)).trans hAuth
  have hPrepTotal : (∑ o, badLaw o) ≤ prepBudget := by
    unfold badLaw
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hWeight i)).trans hPrep
    unfold prep
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (nativeAcceptedOutput_total_le P (next i k) (decision i k) start count (history i k) _ (hBad i k)) (hSecret k)
  have hRow (i : I) (k : K) (o : O) : read i k (resource i k + bad i k) o =
      (((read i k (resource i k) o).re+(read i k (bad i k) o).re : ℝ) : ℂ) := by
    rw [map_add,Pi.add_apply,Complex.ofReal_add]
    exact congrArg₂ (· + ·)
      (nativeAcceptedOutput_positive_real P (next i k) (decision i k) start count (history i k) _ (hResource i k) o)
      (nativeAcceptedOutput_positive_real P (next i k) (decision i k) start count (history i k) _ (hBad i k) o)
  have hReal (o : O) : Y o = ((q*target o+badLaw o+authLaw o : ℝ) : ℂ) := by
    unfold Y
    simp_rw [hRow,← Complex.ofReal_mul,← Complex.ofReal_sum]
    simp only [← Complex.ofReal_mul,← Complex.ofReal_sum]
    apply congrArg Complex.ofReal
    simp only [mul_add,Finset.sum_add_distrib]
    change (∑ i, weight i * clean i o) + (∑ i, weight i * prep i o) = _
    simp only [(hLaw _ o).2,mul_add,Finset.sum_add_distrib]
    unfold q badLaw authLaw
    simp only [← mul_assoc,← Finset.sum_mul]
    ring
  refine ⟨⟨q,Finset.sum_nonneg (fun i _ => mul_nonneg (hWeight i) (hCoeff i)),badLaw,authLaw,
    fun o => ⟨hPrepPos o,hAuthPos o,hReal o⟩,hPrepTotal,hAuthTotal⟩,?_⟩
  rw [funext hReal]
  have hRealSum : (fun o => ((q*target o+badLaw o+authLaw o : ℝ) : ℂ)) =
      fun o => ((q*target o+(badLaw o+authLaw o) : ℝ) : ℂ) := by
    funext o
    rw [add_assoc]
  rw [hRealSum]
  apply (centeredAccepted_le_bad_mass target (fun o => badLaw o+authLaw o) q hTarget hNorm
    (fun o => add_nonneg (hPrepPos o) (hAuthPos o))).trans
  rw [Finset.sum_add_distrib]
  gcongr

end QSampVerif.NativeFixedTranscript
