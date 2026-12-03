import Theorems.Lem_QSampVerif_MBQCRealPauliIdealOutput

set_option autoImplicit false

namespace QSampVerif.MBQCRealTrajectory

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

/-- The measured-Pauli refinement has labels only at the consumed
vertices. Arbitrary values at the terminal column leave every private
decoded branch and every output amplitude unchanged. -/
theorem realPauliCopyRecord_congr_consumed {rows last : ℕ} (hr : 2 ≤ rows) (angle : ℕ → ℕ → ZMod 8)
    (flip flip' sign : Fin rows → Fin (last+1) → Bool)
    (h : ∀ (r : Fin rows) (c : Fin last), flip r c.castSucc = flip' r c.castSucc) (u : QState rows) :
    realPauliCopyRecord hr angle flip sign u = realPauliCopyRecord hr angle flip' sign u := by
  funext p
  unfold realPauliCopyRecord
  have hColumn (d : Fin rows → Fin (last+1) → Bool) :
      (fun (v : QState rows) c => pauliRecordedColumn hr angle flip sign d c v) =
        (fun (v : QState rows) c => pauliRecordedColumn hr angle flip' sign d c v) := by
    funext v c
    unfold pauliRecordedColumn
    by_cases hc : c.val+1 < last+1
    · simp only [hc,if_true]
      have hEq : ∀ r, flip r c = flip' r c := by
        intro r
        have hv : (⟨c.val,by omega⟩ : Fin last).castSucc = c := Fin.ext rfl
        simpa only [hv] using h r ⟨c.val,by omega⟩
      simp only [hEq]
    · simp [hc]
  rw [hColumn]

/-- Outside the fixed detectable history support, the selected real-copy
preparation is the exact compiled resource, after discarding its record. -/
theorem realPauliGood_fixedSlot_consumed_marginal {n : ℕ} (gates : List (Option (Instr n))) (u : QState (n+2)) :
    let p := fixedGateSlotCopyPlan gates none
    let last := p.shape.columns-1
    ∀ flip sign : Fin (n+2) → Fin (last+1) → Bool,
      (¬ ∃ (r : Fin (n+2)) (c : Fin last), flip r c.castSucc = true) →
      let angle := fun r c => p.angles.getD (c*(n+2)+r) 0
      let branch := realPauliCopyRecord (last := last) (show 2 ≤ n+2 by omega) angle flip sign u
      let target := runLayered (brickworkPaddedCircuit (gates.map Option.toList)) u
      traceExtracted (Matrix.vecMulVec branch (star branch)) = Matrix.vecMulVec target (star target) := by
  intro p last flip sign h angle branch target
  have hSafe (r : Fin (n+2)) (c : Fin last) : flip r c.castSucc = false :=
    Bool.eq_false_of_not_eq_true (fun he => h ⟨r,c,he⟩)
  have hSign : ∃ f : Fin (n+2) → ℕ → Bool, ∀ r c, f r c.val = sign r c := by
    refine ⟨fun r c => if h : c < last+1 then sign r ⟨c,h⟩ else false,?_⟩
    intro r c
    simp [c.isLt]
  obtain ⟨f,hf⟩ := hSign
  have hBranch : branch = realPauliCopyRecord (show 2 ≤ n+2 by omega) angle (fun _ _ => false)
      (fun r c => f r c.val) u := by
    simp_rw [hf]
    exact realPauliCopyRecord_congr_consumed _ _ _ _ _ hSafe _
  rw [hBranch]
  exact realPauliGood_fixedSlot_marginal gates f u

end

end QSampVerif.MBQCRealTrajectory
