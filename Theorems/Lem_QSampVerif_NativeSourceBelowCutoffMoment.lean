import Theorems.Lem_QSampVerif_NativeSourceBelowCutoffTape

set_option autoImplicit false
set_option maxRecDepth 10300
set_option maxHeartbeats 3700000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity
open scoped Classical BigOperators

private theorem sourceBelowTapePayoff_le {K : ℕ} (d : ℕ) (r : ℝ) (hr : r ∈ Set.Icc 0 1)
    (F : RSPMarkedTape K → ℝ) (hF : ∀ t, 0 ≤ F t)
    (hCongr : ∀ a b : RSPMarkedTape K, a.marks = b.marks →
      (∀ i, a.marks i = true → a.families i = b.families i) → F a = F b) :
    (∑ j ∈ Finset.range d, ∑ A ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥A → SourceDefectFamily,
        (r^j*(1-r)^(K-j)/(63 : ℝ)^j) * |∏ i : ↥A, sourceDefectCoefficient (f i)| * F (sourceStoppedCanonicalTape A f)) ≤
      ∑ z : Fin K → Bool × Option SourceDefectFamily,
        (∏ i, sourceMarkCoin r (z i).1 * sourceDefectFamilyLaw (z i).2) * F (sourceTapeOfEntries z) := by
  let payoff (A : Finset (Fin K)) (f : ↥A → SourceDefectFamily) := F (sourceStoppedCanonicalTape A f)
  let weight (z : Fin K → Bool × Option SourceDefectFamily) :=
    ∏ i, sourceMarkCoin r (z i).1 * sourceDefectFamilyLaw (z i).2
  have hReindex := Finset.sum_congr (rfl : Finset.range d = Finset.range d)
    (fun j _ => (nativeStoppedTapePayoff_exact_expectation j r payoff).symm)
  change (∑ j ∈ Finset.range d, ∑ A ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥A → SourceDefectFamily,
        (r^j*(1-r)^(K-j)/(63 : ℝ)^j) * |∏ i : ↥A, sourceDefectCoefficient (f i)| * payoff A f) ≤ _
  rw [hReindex]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _
    (Finset.prod_nonneg (fun i _ => mul_nonneg (sourceMarkCoin_nonneg r hr.1 hr.2 _) (sourceDefectFamilyLaw_nonneg _)))
  let A := Finset.univ.filter (fun i : Fin K => (z i).1 = true)
  have hUnique : (∑ j ∈ Finset.range d, nativeStoppedTapePayoff j payoff z) =
      if A.card < d then nativeStoppedTapePayoff A.card payoff z else 0 := by
    by_cases h : A.card < d
    · rw [if_pos h,Finset.sum_eq_single A.card]
      · intro j _ hNe
        exact if_neg (Ne.symm hNe)
      · exact fun hOut => (hOut (Finset.mem_range.mpr h)).elim
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro j hj
      have hNe : A.card ≠ j := by intro he; exact h (he ▸ Finset.mem_range.mp hj)
      exact if_neg hNe
  rw [hUnique]
  by_cases hA : A.card < d
  · rw [if_pos hA]
    change (if A.card = A.card then (if h : ∀ i : ↥A, (z i.val).2.isSome = true then
      payoff A (fun i => (z i.val).2.get (h i)) else 0) else 0) ≤ _
    rw [if_pos rfl]
    by_cases hFamilies : ∀ i : ↥A, (z i.val).2.isSome = true
    · rw [dif_pos hFamilies]
      let family (i : ↥A) := (z i.val).2.get (hFamilies i)
      have hMarks : (sourceTapeOfEntries z).marks = (sourceStoppedCanonicalTape A family).marks := by
        funext i
        change (z i).1 = decide (i ∈ A)
        cases h : (z i).1 <;> simp [A,h]
      have hFamily (i : Fin K) (hi : (sourceTapeOfEntries z).marks i = true) :
          (sourceTapeOfEntries z).families i = (sourceStoppedCanonicalTape A family).families i := by
        let j : ↥A := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
        change (z j.val).2 = (sourceStoppedCanonicalTape A family).families j.val
        rw [sourceStoppedCanonicalTape_family]
        exact (Option.some_get (hFamilies j)).symm
      exact (hCongr _ _ hMarks hFamily).symm.le
    · rw [dif_neg hFamilies]
      exact hF _
  · rw [if_neg hA]
    exact hF _

/-- All mark counts below the cutoff share the same calibrated moment.
Their disjoint tape events charge each actual private tape at most once. -/
theorem sourceHistoryExactDiagnosticAverage_below_le {original rounds K bits : ℕ} (d : ℕ)
    (hr : (d : ℝ)/(2*K) ∈ Set.Icc 0 1) (F : NativeSourceHistoryInputs rounds K bits → ℝ)
    (hF : ∀ x, 0 ≤ F x) (hCongr : ∀ x tape, x.tape.marks = tape.marks →
      (∀ i, x.tape.marks i = true → x.tape.families i = tape.families i) → F x = F {x with tape := tape}) :
    let r := (d : ℝ)/(2*K)
    (rspFairAverage fun originalTape : Qubits original =>
      ∑ j ∈ Finset.range d, ∑ A ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ f : ↥A → SourceDefectFamily,
        (r^j*(1-r)^(K-j)/(63 : ℝ)^j) * |∏ i : ↥A, sourceDefectCoefficient (f i)| *
          ∑ rest : Fin rounds → Qubits 20, (∏ _ : Fin rounds, ((2 : ℝ)^20)⁻¹) *
            ∑ axes : Fin rounds → Fin 8 → Axis, (∏ i, sourceDiagnosticExactLaw (axes i)) *
              F (NativeSourceHistoryInputs.ofExactAxes (List.ofFn originalTape) (sourceStoppedCanonicalTape A f) axes rest)) ≤
      sourceHistoryExactDiagnosticAverage (original := original) d F := by
  intro r
  let eval (u : Qubits original) (tape : RSPMarkedTape K) :=
    ∑ rest : Fin rounds → Qubits 20, (∏ _ : Fin rounds, ((2 : ℝ)^20)⁻¹) *
      ∑ axes : Fin rounds → Fin 8 → Axis, (∏ i, sourceDiagnosticExactLaw (axes i)) *
        F (NativeSourceHistoryInputs.ofExactAxes (List.ofFn u) tape axes rest)
  have hEval (u : Qubits original) (tape : RSPMarkedTape K) : 0 ≤ eval u tape := by
    unfold eval
    apply Finset.sum_nonneg
    intro rest _
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => mul_nonneg ?_ (hF _))
    exact Finset.prod_nonneg (fun i _ => by unfold sourceDiagnosticExactLaw; positivity)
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
  exact Finset.sum_le_sum (fun u _ => sourceBelowTapePayoff_le d r hr (eval u) (hEval u) (hEvalCongr u))

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
