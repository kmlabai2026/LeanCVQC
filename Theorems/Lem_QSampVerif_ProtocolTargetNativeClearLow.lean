import Theorems.Lem_QSampVerif_ProtocolTargetHistoryOperator
import Theorems.Lem_QSampVerif_ProtocolTargetClearLowMass

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Label (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k) × NativeMeasuredWord (m k)

private theorem targetNativeLabel_reindex {m : ℕ → ℕ} (q : ∀ k, Label m k) {a b : ℕ} (e : a = b) :
    (Equiv.cast (congrArg (Label m) e)) (q a) = q b := by
  cases e
  rfl

/-- A low-weight original adaptive reference history carries the
compiled sample with one nonnegative accepted weight. Its strict H
and CCZ records are fixed while summing terminal output words. -/
theorem targetChronologicalClearHistoryWeight_lowCoefficient {n v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n)
    (H : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length)
    (b : TargetPadRefinement lam C) (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v)))
    (ξ : targetGatePastBasis v lam C R 0 → ℂ) (hLow : targetNativeHistoryFirstHigh v lam C step H = none) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ output : Qubits C.outW.length,
      targetChronologicalClearHistoryWeight R hOut π split tracks cap step H b output (targetClearInitialCore ξ) =
        a * compiledTargetLaw lam C (some (List.ofFn output)) := by
  let m := targetReadPadWidth v lam C
  let count := (targetReadRounds lam C).length
  let label := targetNativeHistoryLabel step H
  let table (j : Fin count) := label (0+j.val)
  let q := futureUseMasksEquiv m 0 count table
  let atCut := nativePacketAbsoluteWords (D := Label m) ((futureUseMasksEquiv m 0 count).symm q)
  have hLabel : (fun j : Fin count => atCut j.val) = nativePacketHistoryLabelAt m step count H := by
    funext j
    simp only [atCut,nativePacketAbsoluteWords,dif_pos j.isLt]
    change (Equiv.cast (congrArg (Label m) (Nat.zero_add j.val))) (((futureUseMasksEquiv m 0 count).symm q) j) = _
    rw [show (futureUseMasksEquiv m 0 count).symm q = table from (futureUseMasksEquiv m 0 count).symm_apply_apply table]
    exact (targetNativeLabel_reindex label (Nat.zero_add j.val)).trans (targetNativeHistoryLabel_at step H j)
  have hFirst : (targetEarliestHighPacket v lam C (fun j => atCut j)).map Prod.snd = none := by
    rw [hLabel]
    exact hLow
  have hNone : targetEarliestHighPacket v lam C (fun j => atCut j) = none := by
    cases h : targetEarliestHighPacket v lam C (fun j => atCut j) with
    | none => rfl
    | some p => simp only [h,Option.map_some,reduceCtorEq] at hFirst
  let orders (j : ℕ) := if h : j < Last lam C then b.order ⟨j,h⟩ else fun _ => false
  let raw (j : ℕ) := (nativePacketHistoryCut m step H j).1
  obtain ⟨a,ha,h⟩ := targetChronologicalClearMass_lowCoefficient R hOut π split tracks cap b step (fun _ => []) raw
    orders (fun j => dif_pos j.isLt) aux ξ q hNone
  refine ⟨a,ha,?_⟩
  intro output
  unfold targetChronologicalClearHistoryWeight
  simp only [targetClearInitialCore_loaded]
  exact h output

end QSampVerif
