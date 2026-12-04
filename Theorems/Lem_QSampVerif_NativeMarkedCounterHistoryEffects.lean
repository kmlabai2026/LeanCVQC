import Theorems.Lem_QSampVerif_NativeArenaFairHistory
import Theorems.Lem_QSampVerif_NativeMarkedCounterRates

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1250000

namespace QSampVerif.HNTest.NativeMarkedCounterTrajectory

open QAlgorithms QAlgorithms.Complexity NativeLabel
open scoped BigOperators Classical Matrix

/-- The physically compiled common-counter event has the corresponding
weighted original-core effect on each saved logical prefix history. -/
theorem counterEffect_eq_recordedHistory {I Key : Type*} [Fintype I] {n m k K d : ℕ}
    (X : NativeMarkedCounterTrajectory m K d) (t : ℕ) (c : SourceCounters t K d)
    (live : Fin k ↪ Fin m) (core : Fin n ↪ Fin k) (payload : Fin n ↪ Fin m) (hCore : core.trans live = payload)
    (log : I → Qubits m) (φ : I → QState k) (a : ℂ) (read : Qubits m → Key) (key : I → Key) (hKey : Function.Injective key)
    (hTrace : ∀ p y, (∀ j, j ∉ Set.range live → y j = log p j) → read y = key p)
    (counts : I → SourceCounters t K d)
    (hCount : ∀ p y, (∀ j, j ∉ Set.range live → y j = log p j) → X.counts t y = counts p)
    (hState : X.state t = ∑ p, Steane.spectatorAmplitude live (log p) (a • φ p)) (E : Matrix (Qubits n) (Qubits n) ℂ) :
    (X.counterEffect t c payload E).re = ‖a‖^2 * ∑ p, if counts p = c then sourceEffectValue (embedOp E core) (φ p) else 0 := by
  let event (y : Qubits m) := X.counts t y = c
  have hRead (p : I) (y : Qubits m) (h : ∀ j, j ∉ Set.range live → y j = log p j) : event y ↔ event (log p) :=
    Iff.of_eq (congrArg (fun r => r = c) ((hCount p y h).trans (hCount p (log p) (fun _ _ => rfl)).symm))
  unfold counterEffect
  rw [hState,← hCore]
  refine (arenaFairHistory_effect live core log φ a read key hKey hTrace event hRead E).trans ?_
  apply congrArg (fun z : ℝ => ‖a‖^2 * z)
  exact Finset.sum_congr rfl (fun p _ => if_congr (Iff.of_eq (congrArg (fun r => r = c) (hCount p (log p) (fun _ _ => rfl)))) rfl rfl)

/-- The observed current test or keep tag is the exact Born mass of the
recorded history update, on the same earlier counter event. -/
theorem tagMass_eq_recordedHistory {I Key : Type*} [Fintype I] {m k K d : ℕ}
    (X : NativeMarkedCounterTrajectory m K d) (t : ℕ) (c : SourceCounters t K d) (tag : SourceAttempt)
    (live : Fin k ↪ Fin m) (log : I → Qubits m) (φ : I → QState k) (a : ℂ)
    (read : Qubits m → Key) (key : I → Key) (hKey : Function.Injective key)
    (hTrace : ∀ p y, (∀ j, j ∉ Set.range live → y j = log p j) → read y = key p)
    (counts : I → SourceCounters t K d) (step : I → SourceAttempt)
    (hRead : ∀ p y, (∀ j, j ∉ Set.range live → y j = log p j) → X.prior t y = counts p ∧ X.attempt t y = step p)
    (hState : X.state (t+1) = ∑ p, Steane.spectatorAmplitude live (log p) (a • φ p)) :
    X.tagMass t c tag = ‖a‖^2 * ∑ p, if counts p = c ∧ step p = tag then bornWeight (φ p) else 0 := by
  let event (y : Qubits m) := X.prior t y = c ∧ X.attempt t y = tag
  have hEvent (p : I) (y : Qubits m) (h : ∀ j, j ∉ Set.range live → y j = log p j) : event y ↔ event (log p) := by
    have h0 := hRead p y h
    have h1 := hRead p (log p) (fun _ _ => rfl)
    simp only [event,h0.1,h0.2,h1.1,h1.2]
  rw [tagMass_eq,hState]
  refine (arenaFairHistory_event live log φ a read key hKey hTrace event hEvent).trans ?_
  apply congrArg (fun z : ℝ => ‖a‖^2 * z)
  apply Finset.sum_congr rfl
  intro p _
  have h := hRead p (log p) (fun _ _ => rfl)
  simp only [event,h.1,h.2]

end QSampVerif.HNTest.NativeMarkedCounterTrajectory
