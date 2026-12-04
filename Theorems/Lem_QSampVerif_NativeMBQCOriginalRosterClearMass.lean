import Theorems.Lem_QSampVerif_NativeMBQCOriginalClearMass
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterChronology
import Theorems.Lem_QSampVerif_NativeMBQCFramedHistories

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 9900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection Distillation
open scoped Classical Matrix

noncomputable section

/-- For each original Pauli letter, sums over accepted private reads
can only decrease the norm on the complete live joint roster. -/
theorem mbqcOriginalRosterCutAt_clear_mass_le {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n)
    (ψ : MBQCOriginalRosterBasis plans S k → ℂ) :
    let D := mbqcOriginalRosterCutAt plans S hk cap mode s
    ∀ q : NativeMeasuredWord D.width × NativeMeasuredWord D.width,
      (∑ d ∈ D.accept, bornWeight (D.clear ψ q d)) ≤ bornWeight ψ := by
  intro D q
  let i := mbqcOriginalEdgeCopy plans hk
  let r := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
  let E := mbqcOriginalRosterEdgeBefore plans S hk
  let F := mbqcOriginalRosterEdgeAfter plans S hk
  let R := MBQCOriginalRosterRest plans S k i
  let _ : Fintype R := Fintype.ofFinite _
  have hTerm (d : NativeMeasuredWord D.width) :
      bornWeight (D.clear ψ q d) = bornWeight (mbqcOriginalCopyPlainAdvance plans[i].shape.rows
        plans[i].shape.columns R (mode i) r (ψ ∘ E.symm) q d) := mbqcBornWeight_reindex F _
  simp only [hTerm]
  have hBound := mbqcOriginalCopyPlainAdvance_mass_le (mbqcOriginalEdgeCopy_at plans hk) (mode i) (ψ ∘ E.symm) q
  rw [mbqcBornWeight_reindex E.symm] at hBound
  exact hBound

private theorem framedClearMass_le {A : ℕ → Type*} [∀ k, Fintype (A k)] {m : ℕ → ℕ}
    (accept : ∀ k, Finset (NativeMeasuredWord (m k)))
    (clear : ∀ k, (A k → ℂ) → (NativeMeasuredWord (m k) × NativeMeasuredWord (m k)) →
      NativeMeasuredWord (m k) → A (k+1) → ℂ)
    (k h : ℕ) (hStep : ∀ j, k ≤ j → j < k+h → ∀ ψ q,
      (∑ d ∈ accept j, bornWeight (clear j ψ q d)) ≤ bornWeight ψ)
    (q : FutureUseMasks m k h) (ψ : A k → ℂ) :
    (∑ d : NativeFramedOutcomes m accept k h, bornWeight (nativeFramedClearPath accept clear k h q d ψ)) ≤ bornWeight ψ := by
  induction h generalizing k with
  | zero =>
    change (∑ _ : Unit, bornWeight ψ) ≤ bornWeight ψ
    simp
  | succ h ih =>
    obtain ⟨q,qs⟩ := q
    let D := NativeFramedOutcomes m accept (k+1) h
    let tail (d : ↥(accept k)) (t : D) := bornWeight (nativeFramedClearPath accept clear (k+1) h qs t (clear k ψ q d.val))
    change (∑ z : ↥(accept k) × D, tail z.1 z.2) ≤ _
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ d : ↥(accept k), bornWeight (clear k ψ q d.val) := by
        apply Finset.sum_le_sum
        intro d _
        exact ih (k+1) (fun j hj hJ => hStep j (by omega) (by omega)) qs (clear k ψ q d.val)
      _ ≤ _ := by
        rw [Finset.sum_coe_sort (accept k) (fun d => bornWeight (clear k ψ q d))]
        exact hStep k le_rfl (by omega) ψ q

/-- The complete original physical graph's private decoded histories
have total Born weight at most the input, for each fixed full public
Pauli tape. This contractivity includes trap rejection. -/
theorem mbqcOriginalRosterFramedClearPath_mass_le {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (k h : ℕ) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (ψ : MBQCOriginalRosterBasis plans S k → ℂ) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    ∀ q : FutureUseMasks m k h,
      (∑ d : NativeFramedOutcomes m accept k h,
        bornWeight (nativeFramedClearPath accept (fun j => (D j).clear) k h q d ψ)) ≤ bornWeight ψ := by
  intro D m accept q
  have hStep (j : ℕ) (hJ : j < mbqcPlanEdgeRounds plans) :
      ∀ (ψ : MBQCOriginalRosterBasis plans S j → ℂ) (q : NativeMeasuredWord (D j).width × NativeMeasuredWord (D j).width),
        (∑ d ∈ (D j).accept, bornWeight ((D j).clear ψ q d)) ≤ bornWeight ψ := by
    unfold D mbqcOriginalRosterCuts
    rw [dif_pos hJ]
    intro ψ q
    exact mbqcOriginalRosterCutAt_clear_mass_le plans hJ cap mode (step j) ψ q
  exact framedClearMass_le accept (fun j => (D j).clear) k h (fun j _ hJ => hStep j (hJ.trans_le hTime)) q ψ

end

end QSampVerif
