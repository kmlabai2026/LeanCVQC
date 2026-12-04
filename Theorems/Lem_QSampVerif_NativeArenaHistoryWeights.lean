import Theorems.Lem_QSampVerif_NativeSpectatorAmplitude
import Theorems.Lem_QSampVerif_NativeSourceTapePathSum
import Theorems.Lem_QSampVerif_RSPNativeMarkedCounterEvent

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1150000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout MarkedRuntimeAttempt
open scoped BigOperators Classical

/-- An event depending on the recorded basis wires has exactly the
sum of the unnormalized live weights on its distinct physical histories.
Each history may carry a different live chart. -/
theorem spectatorHistory_weighted {I Key : Type*} [Fintype I] {m : ℕ}
    (k : I → ℕ) (live : ∀ i, Fin (k i) ↪ Fin m) (log : I → Qubits m) (φ : ∀ i, QState (k i))
    (read : Qubits m → Key) (key : I → Key) (hKey : Function.Injective key) (weight : Qubits m → ℝ)
    (hTrace : ∀ i y, (∀ j, j ∉ Set.range (live i) → y j = log i j) → read y = key i)
    (hWeight : ∀ i y, (∀ j, j ∉ Set.range (live i) → y j = log i j) → weight y = weight (log i)) :
    (∑ y, weight y * ‖(∑ i, Steane.spectatorAmplitude (live i) (log i) (φ i)) y‖^2) =
      ∑ i, weight (log i) * bornWeight (φ i) := by
  let amp (i : I) := Steane.spectatorAmplitude (live i) (log i) (φ i)
  have hSupport (i : I) (y : Qubits m) (h : read y ≠ key i) : amp i y = 0 := by
    by_contra hy
    exact h (hTrace i y (Steane.spectatorAmplitude_support (live i) (log i) (φ i) y hy))
  calc
    _ = ∑ y, ∑ i, weight y * ‖amp i y‖^2 := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_apply, NativeSourceRecordedStage.norm_sum_of_distinct_fibers read key amp hKey hSupport, Finset.mul_sum]
    _ = ∑ i, ∑ y, weight y * ‖amp i y‖^2 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun i _ => Steane.spectatorAmplitude_weighted (live i) (log i) (φ i) weight (hWeight i))

/-- Finite replay uses the actual circuit prefix. Its report enumeration
is only used in the proof of the Born mass, and imposes no circuit cost. -/
theorem runPrefix_eq_historySum {n rounds extra : ℕ} (A : Fin rounds → MarkedRuntimeAttempt n rounds extra)
    (start : QState (arenaWidth n rounds extra)) (R : ℕ → Type*) [∀ j, Fintype (R j)]
    (Path : ℕ → Type*) [∀ j, Fintype (Path j)]
    (split : ∀ j, Path (j+1) ≃ Path j × R j)
    (state : ∀ j, Path j → QState (arenaWidth n rounds extra))
    (hStart : start = ∑ p, state 0 p)
    (hStep : ∀ (i : Fin rounds) (p : Path i.val), runLayered ((A i).circuit i) (state i.val p) =
      ∑ r : R i.val, state (i.val+1) ((split i.val).symm (p,r))) :
    ∀ j ≤ rounds, runLayered (prefixCircuit A [] j) start = ∑ p, state j p := by
  intro j
  induction j with
  | zero =>
    intro _
    exact hStart
  | succ j ih =>
    intro hj
    let i : Fin rounds := ⟨j,hj⟩
    have hLen : j < (List.finRange rounds).length := by rw [List.length_finRange]; exact hj
    have hRun : runLayered (prefixCircuit A [] (j+1)) start =
        runLayered ((A i).circuit i) (runLayered (prefixCircuit A [] j) start) := by
      rw [prefixCircuit_run_from,prefixCircuit_run_from]
      rw [List.take_succ_eq_append_getElem hLen,List.foldl_append,List.getElem_finRange]
      rfl
    have hSum : runLayered ((A i).circuit i) (∑ p, state j p) =
        ∑ p, runLayered ((A i).circuit i) (state j p) := by
      simpa only [nativeCircuitLinear_apply] using map_sum (nativeCircuitLinear ((A i).circuit i)) (state j) Finset.univ
    rw [hRun,ih (Nat.le_of_succ_le hj),hSum]
    calc
      _ = ∑ p : Path j, ∑ r : R j, state (j+1) ((split j).symm (p,r)) :=
        Finset.sum_congr rfl (fun p _ => hStep i p)
      _ = ∑ u : Path j × R j, state (j+1) ((split j).symm u) :=
        (Fintype.sum_prod_type (fun u : Path j × R j => state (j+1) ((split j).symm u))).symm
      _ = _ := Fintype.sum_equiv (split j).symm _ _ (fun _ => rfl)

end QSampVerif.HNTest.NativeLabel
