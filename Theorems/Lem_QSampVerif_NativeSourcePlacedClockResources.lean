import Theorems.Lem_QSampVerif_NativeSourceClockChallengeExperiment

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- A common resource bound for all allocated local tapes and the
actual terminal. There is one tape slice per original attempt. -/
noncomputable def nativeSourcePlacedClockBudget : Polynomial ℕ :=
  Polynomial.X^2+2*Polynomial.X+2

theorem nativeSourcePlacedClockBudget_eval (M : ℕ) :
    nativeSourcePlacedClockBudget.eval M = M^2+2*M+2 := by
  simp [nativeSourcePlacedClockBudget]

theorem nativeSourcePlacedClockResources {N : ℕ}
    (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (width i))
    {endWidth : ℕ} (terminal : Layered endWidth) (checks : List (Fin endWidth × Bool))
    (m M : ℕ) (hN : N ≤ M) (hm : m ≤ M) (hEnd : endWidth ≤ M) (hTerm : numInstr terminal ≤ M)
    (hChecks : checks.length ≤ 2) (hTape : ∀ i, width i ≤ M) (hLocal : ∀ i, (T i).tests.length ≤ 2) :
    let tape := Fintype.card (NativeSourceTapeCells width)
    let bound := nativeSourcePlacedClockBudget.eval M
    M ≤ bound ∧ m+endWidth+tape ≤ bound ∧ (∑ i, (T i).tests.length)+checks.length ≤ bound ∧
      tape+numInstr terminal ≤ bound := by
  intro tape bound
  have hCount : tape ≤ N*M := by
    unfold tape
    rw [nativeSourceTapeSlices_width]
    calc
      _ ≤ ∑ _ : Fin N, M := Finset.sum_le_sum fun i _ => hTape i
      _ = _ := by simp
  have hSquare : N*M ≤ M^2 := by rw [pow_two]; exact Nat.mul_le_mul_right M hN
  have hFlags : (∑ i, (T i).tests.length) ≤ N*2 := by
    calc
      _ ≤ ∑ _ : Fin N, 2 := Finset.sum_le_sum fun i _ => hLocal i
      _ = _ := by simp
  unfold bound
  rw [nativeSourcePlacedClockBudget_eval]
  omega

end QSampVerif.HNTest.NativeLabel
