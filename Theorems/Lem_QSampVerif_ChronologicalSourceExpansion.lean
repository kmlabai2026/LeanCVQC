import Theorems.Lem_QSampVerif_StoppedDefect
import Theorems.Lem_QSampVerif_SourceMarkedTerminal

set_option autoImplicit false

namespace QSampVerif

open scoped BigOperators

section Chronology

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The chronological evaluation of a fixed physical history. The final
linear operation can retain chosen records, reject, or trace out a register. -/
noncomputable def chronologicalSourceOutput {k : ℕ} (initial : V) (finish : V →ₗ[ℝ] W) :
    MultilinearMap ℝ (fun _ : Fin k => Module.End ℝ V) W :=
  (finish.comp (LinearMap.applyₗ initial)).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin ℝ k (Module.End ℝ V)).domDomCongr Fin.revPerm)

theorem chronologicalSourceOutput_apply {k : ℕ} (initial : V) (finish : V →ₗ[ℝ] W)
    (call : Fin k → Module.End ℝ V) :
    chronologicalSourceOutput initial finish call = finish ((List.ofFn fun j => call j.rev).prod initial) := rfl

/-- An accepted transcript sum. For a fixed transcript the interleaved
physical operations are linear in each separately supplied retained call. -/
noncomputable def sourceHistoryOutput {H : Type*} [Fintype H] {k : ℕ} (initial : V)
    (interleave : H → Fin k → Module.End ℝ V →ₗ[ℝ] Module.End ℝ V)
    (accept : H → Bool) (finish : H → V →ₗ[ℝ] W) :
    MultilinearMap ℝ (fun _ : Fin k => Module.End ℝ V) W :=
  ∑ h, if accept h then (chronologicalSourceOutput initial (finish h)).compLinearMap (interleave h) else 0

theorem sourceHistoryOutput_apply {H : Type*} [Fintype H] {k : ℕ} (initial : V)
    (interleave : H → Fin k → Module.End ℝ V →ₗ[ℝ] Module.End ℝ V)
    (accept : H → Bool) (finish : H → V →ₗ[ℝ] W) (call : Fin k → Module.End ℝ V) :
    sourceHistoryOutput initial interleave accept finish call =
      ∑ h, if accept h then finish h ((List.ofFn fun j => interleave h j.rev (call j.rev)).prod initial) else 0 := by
  classical
  simp only [sourceHistoryOutput, sum_apply]
  apply Finset.sum_congr rfl
  intro h _
  cases accept h <;> simp [chronologicalSourceOutput_apply]

/-- The native chronology with fixed interleaved transcript operations admits
exactly the low-defect plus stopped high-defect expansion of the paper. -/
theorem sourceHistoryOutput_low_add_high {H : Type*} [Fintype H] {k : ℕ} (initial : V)
    (interleave : H → Fin k → Module.End ℝ V →ₗ[ℝ] Module.End ℝ V)
    (accept : H → Bool) (finish : H → V →ₗ[ℝ] W) (budget : ℕ)
    (real ideal defect : Fin k → Module.End ℝ V) (hDefect : ∀ i, real i = ideal i + defect i) :
    let F := sourceHistoryOutput initial interleave accept finish
    F real = (∑ S ∈ Finset.univ.powerset.filter (fun S => S.card < budget),
      F (S.piecewise defect ideal)) +
      ∑ S ∈ Finset.univ.powersetCard budget, F (stoppedDefectInput Finset.univ S budget real ideal defect) := by
  dsimp only
  have h := multilinear_low_add_stopped_high (sourceHistoryOutput initial interleave accept finish)
    Finset.univ budget real ideal defect (fun i _ => hDefect i)
  simpa only [Finset.piecewise_univ] using h

end Chronology

private theorem tapeCount_marks {k : ℕ} (S : Finset (Fin k)) (i : Fin k) :
    SourceCounters.tapeCount (fun j => decide (j ∈ S)) i.val = (S.filter (· < i)).card := by
  classical
  simp only [SourceCounters.tapeCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  let vote (j : Fin k) : ℕ := if j < i then 1 else 0
  calc
    _ = ∑ j : Fin k, if j ∈ S then vote j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j.val < i.val <;> by_cases hj : j ∈ S <;>
        simp only [vote, Fin.lt_def, h, hj, if_true, if_false, decide_true, decide_false,
          Bool.toNat_true, Bool.toNat_false]
    _ = ∑ j ∈ S, vote j := by
      rw [← Finset.sum_filter]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- In the two physical marked experiments, a given tape selects the same
substitution at every retained position as the stopped multilinear expansion. -/
theorem sourceSubstitution_eq_stopped {k d : ℕ} {F : Type*} (S : Finset (Fin k))
    (hCard : S.card ≤ d) (family : Fin k → F) (i : Fin k) :
    sourceSubstitution (SourceCounters.tapeCount (fun j => decide (j ∈ S)) i.val)
      d (decide (i ∈ S)) (some (family i)) =
      if i ∈ S then SourceSubstitution.paired (family i)
      else if S.card < d ∨ ∃ j ∈ S, i < j then SourceSubstitution.ideal else SourceSubstitution.real := by
  classical
  rw [tapeCount_marks]
  by_cases hi : i ∈ S
  · have hProper : S.filter (· < i) ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun he => ?_⟩
      have hh : i ∈ S.filter (· < i) := he.symm ▸ hi
      exact (lt_irrefl i) (Finset.mem_filter.mp hh).2
    rw [if_pos hi]
    simp only [sourceSubstitution, if_pos (lt_of_lt_of_le (Finset.card_lt_card hProper) hCard),
      decide_eq_true hi, if_true]
  · have hBefore : (S.filter (· < i)).card < d ↔ S.card < d ∨ ∃ j ∈ S, i < j := by
      constructor
      · intro h
        by_cases hLess : S.card < d
        · exact Or.inl hLess
        right
        by_contra! hn
        have hFull : S.filter (· < i) = S := Finset.filter_eq_self.mpr fun j hj =>
          lt_of_le_of_ne (hn j hj) (fun he => hi (he ▸ hj))
        exact hLess (hFull ▸ h)
      · rintro (hLess | ⟨j, hj, hji⟩)
        · exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ _)) hLess
        · have hProper : S.filter (· < i) ⊂ S := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun he => ?_⟩
            have hh : j ∈ S.filter (· < i) := he.symm ▸ hj
            exact (not_lt_of_gt hji) (Finset.mem_filter.mp hh).2
          exact lt_of_lt_of_le (Finset.card_lt_card hProper) hCard
    simp only [sourceSubstitution, decide_eq_false hi, Bool.false_eq_true, if_false, if_neg hi, hBefore]

end QSampVerif
