import Theorems.Lem_QSampVerif_NativeSourceDiagnosticAverage
import Theorems.Lem_QSampVerif_NativeSourceStoppedTapePayoff

set_option autoImplicit false
set_option maxRecDepth 10300
set_option maxHeartbeats 3900000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Classical

/-- A stopped expansion term specifies its selected ranks and exactly
one family at each selected rank. -/
noncomputable def sourceStoppedCanonicalTape {K : ℕ} (A : Finset (Fin K)) (family : ↥A → SourceDefectFamily) : RSPMarkedTape K :=
  ⟨fun i => decide (i ∈ A),fun i => if h : i ∈ A then some (family ⟨i,h⟩) else none⟩

@[simp] theorem sourceStoppedCanonicalTape_mark {K : ℕ} (A : Finset (Fin K)) (family : ↥A → SourceDefectFamily) (i : Fin K) :
    (sourceStoppedCanonicalTape A family).marks i = decide (i ∈ A) := rfl

@[simp] theorem sourceStoppedCanonicalTape_family {K : ℕ} (A : Finset (Fin K)) (family : ↥A → SourceDefectFamily) (i : ↥A) :
    (sourceStoppedCanonicalTape A family).families i.val = some (family i) := by
  simp only [sourceStoppedCanonicalTape,dif_pos i.property]

private theorem sourceStoppedTapePayoff_le {K : ℕ} (d : ℕ) (r : ℝ) (hr : r ∈ Set.Icc 0 1)
    (F : RSPMarkedTape K → ℝ) (hF : ∀ t, 0 ≤ F t)
    (hCongr : ∀ a b : RSPMarkedTape K, a.marks = b.marks →
      (∀ i, a.marks i = true → a.families i = b.families i) → F a = F b) :
    (∑ A ∈ (Finset.univ : Finset (Fin K)).powersetCard d, ∑ f : ↥A → SourceDefectFamily,
        (r^d*(1-r)^(K-d)/(63 : ℝ)^d) * |∏ i : ↥A, sourceDefectCoefficient (f i)| * F (sourceStoppedCanonicalTape A f)) ≤
      ∑ z : Fin K → Bool × Option SourceDefectFamily,
        (∏ i, sourceMarkCoin r (z i).1 * sourceDefectFamilyLaw (z i).2) * F (sourceTapeOfEntries z) := by
  let payoff (A : Finset (Fin K)) (f : ↥A → SourceDefectFamily) := F (sourceStoppedCanonicalTape A f)
  rw [← nativeStoppedTapePayoff_exact_expectation d r payoff]
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _
    (Finset.prod_nonneg (fun i _ => mul_nonneg (sourceMarkCoin_nonneg r hr.1 hr.2 _) (sourceDefectFamilyLaw_nonneg _)))
  let A := Finset.univ.filter (fun i : Fin K => (z i).1 = true)
  by_cases hA : A.card = d
  · by_cases hFams : ∀ i : ↥A, (z i.val).2.isSome = true
    · let family (i : ↥A) := (z i.val).2.get (hFams i)
      have hMarks : (sourceTapeOfEntries z).marks = (sourceStoppedCanonicalTape A family).marks := by
        funext i
        change (z i).1 = decide (i ∈ A)
        cases h : (z i).1 <;> simp [A,h]
      have hFamily (i : Fin K) (hi : (sourceTapeOfEntries z).marks i = true) :
          (sourceTapeOfEntries z).families i = (sourceStoppedCanonicalTape A family).families i := by
        have hj : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
        let j : ↥A := ⟨i,hj⟩
        change (z j.val).2 = (sourceStoppedCanonicalTape A family).families j.val
        rw [sourceStoppedCanonicalTape_family]
        exact (Option.some_get (hFams j)).symm
      change (if A.card = d then (if h : ∀ i : ↥A, (z i.val).2.isSome = true then
        payoff A (fun i => (z i.val).2.get (h i)) else 0) else 0) ≤ _
      rw [if_pos hA,dif_pos hFams]
      exact (hCongr _ _ hMarks hFamily).symm.le
    · change (if A.card = d then (if h : ∀ i : ↥A, (z i.val).2.isSome = true then
        payoff A (fun i => (z i.val).2.get (h i)) else 0) else 0) ≤ _
      rw [if_pos hA,dif_neg hFams]
      exact hF _
  · change (if A.card = d then (if h : ∀ i : ↥A, (z i.val).2.isSome = true then
      payoff A (fun i => (z i.val).2.get (h i)) else 0) else 0) ≤ _
    rw [if_neg hA]
    exact hF _

/-- Marginalize the exact private mark and family draws into the
absolute stopped expansion coefficients while keeping the same original
source, auxiliary twirl, phase and diagnosis choices. -/
theorem sourceHistoryExactDiagnosticAverage_stopped_le {original rounds K bits : ℕ} (d : ℕ)
    (hr : (d : ℝ)/(2*K) ∈ Set.Icc 0 1) (F : NativeSourceHistoryInputs rounds K bits → ℝ)
    (hF : ∀ x, 0 ≤ F x) (hCongr : ∀ x tape, x.tape.marks = tape.marks →
      (∀ i, x.tape.marks i = true → x.tape.families i = tape.families i) → F x = F {x with tape := tape}) :
    let r := (d : ℝ)/(2*K)
    let factor := r^d*(1-r)^(K-d)/(63 : ℝ)^d
    (rspFairAverage fun originalTape : Qubits original =>
      ∑ A ∈ (Finset.univ : Finset (Fin K)).powersetCard d, ∑ f : ↥A → SourceDefectFamily,
        factor * |∏ i : ↥A, sourceDefectCoefficient (f i)| *
          ∑ rest : Fin rounds → Qubits 20, (∏ _ : Fin rounds, ((2 : ℝ)^20)⁻¹) *
            ∑ axes : Fin rounds → Fin 8 → Axis, (∏ i, sourceDiagnosticExactLaw (axes i)) *
              F (NativeSourceHistoryInputs.ofExactAxes (List.ofFn originalTape) (sourceStoppedCanonicalTape A f) axes rest)) ≤
      sourceHistoryExactDiagnosticAverage (original := original) d F := by
  intro r factor
  let eval (u : Qubits original) (tape : RSPMarkedTape K) :=
    ∑ rest : Fin rounds → Qubits 20, (∏ _ : Fin rounds, ((2 : ℝ)^20)⁻¹) *
      ∑ axes : Fin rounds → Fin 8 → Axis, (∏ i, sourceDiagnosticExactLaw (axes i)) *
        F (NativeSourceHistoryInputs.ofExactAxes (List.ofFn u) tape axes rest)
  have hW (a : Fin rounds → Fin 8 → Axis) : 0 ≤ ∏ i, sourceDiagnosticExactLaw (a i) := by
    exact Finset.prod_nonneg (fun i _ => by unfold sourceDiagnosticExactLaw; positivity)
  have hEval (u : Qubits original) (tape : RSPMarkedTape K) : 0 ≤ eval u tape := by
    unfold eval
    apply Finset.sum_nonneg
    intro rest _
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun a _ => mul_nonneg (hW a) (hF _)))
  have hEvalCongr (u : Qubits original) (a b : RSPMarkedTape K) (hMarks : a.marks = b.marks)
      (hFamily : ∀ i, a.marks i = true → a.families i = b.families i) : eval u a = eval u b := by
    unfold eval
    apply Finset.sum_congr rfl
    intro rest _
    apply congrArg (_ * ·)
    apply Finset.sum_congr rfl
    intro axes _
    apply congrArg (_ * ·)
    exact hCongr (NativeSourceHistoryInputs.ofExactAxes (List.ofFn u) a axes rest) b hMarks hFamily
  unfold sourceHistoryExactDiagnosticAverage rspFairAverage
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum (fun u _ => sourceStoppedTapePayoff_le d r hr (eval u) (hEval u) (hEvalCongr u))

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
