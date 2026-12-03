import Theorems.Lem_QSampVerif_NativeMarkedCounterReadout
import Theorems.Lem_QSampVerif_NativeMarkedCounterTrajectory

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeLabel NativeMarkedKeepLayout
open scoped BigOperators Classical

namespace NativeLabel.MarkedRuntimeAttempt

/-- The first `i` physical attempts of the same coherent marked circuit. -/
noncomputable def prefixState {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra)
    (prepass : Layered (arenaWidth n N extra)) (i : ℕ) : QState (arenaWidth n N extra) :=
  ((List.finRange N).take i).foldl (fun ψ j => runLayered ((A j).circuit j) ψ)
    (runLayered prepass (zeroState (arenaWidth n N extra)))

theorem prefixState_succ {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra)
    (prepass : Layered (arenaWidth n N extra)) (i : ℕ) (hi : i < N) :
    prefixState A prepass (i + 1) = runLayered ((A ⟨i, hi⟩).circuit ⟨i, hi⟩) (prefixState A prepass i) := by
  unfold prefixState
  rw [List.take_succ_eq_append_getElem (by simpa using hi), List.foldl_append, List.getElem_finRange]
  rfl

theorem prefixState_full {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra)
    (prepass : Layered (arenaWidth n N extra)) :
    prefixState A prepass N = runLayered (runCircuit A prepass) (zeroState (arenaWidth n N extra)) := by
  rw [prefixState, runCircuit_run, List.take_of_length_le (by simp)]

theorem prefixState_norm_zero {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra)
    (prepass : Layered (arenaWidth n N extra)) : bornWeight (prefixState A prepass 0) = 1 := by
  exact (runLayered_preserves_born_weight prepass _).trans (bornWeight_zeroState _)

/-- Read the original protected raw response wires. Clipping here only
changes the classical decoder input, not the coherent history. -/
def rawReply {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra)
    (clip : ℕ) (x : Qubits (arenaWidth n N extra)) (i : ℕ) : Str × Str :=
  if hi : i < N then
    let round := A ⟨i, hi⟩
    ((List.ofFn (fun j => x (arenaTail n N extra (round.firstPorts.report j)))).take clip,
      (List.ofFn (fun j => x (arenaTail n N extra (round.secondPorts.report j)))).take clip)
  else ([], [])

/-- The protected G/B and side-selection record is at its allocated
address in the corresponding attempted call. -/
def outcomeRead {n N extra : ℕ} (x : Qubits (arenaWidth n N extra))
    (wire : NativeMarkedOutcome.Wire) (i : ℕ) : Bool :=
  if hi : i < N then x (attemptPlacement n N extra ⟨i, hi⟩ (outcome n wire)) else false

/-- The G/B read remains available after reconstruction reuses the
measurement wire inside the extractor chart. -/
def goodHistoryRead {n N extra : ℕ} (x : Qubits (arenaWidth n N extra)) (i : ℕ) : Bool :=
  if hi : i < N then x (attemptPlacement n N extra ⟨i, hi⟩ (kept n).history) else false

end NativeLabel.MarkedRuntimeAttempt

open NativeLabel.MarkedRuntimeAttempt

/-- Read the six classical counters directly from the original private
seed, the original raw reply ports, and the marked outcome bank. -/
noncomputable def nativeMarkedRunCounters {S : QFHEScheme} {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (decode : RSPFirstDecoder)
    (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (tape : Qubits (arenaWidth n N extra) → RSPMarkedTape modes.length)
    (i : ℕ) (x : Qubits (arenaWidth n N extra)) : SourceCounters i modes.length d :=
  rspIndexedMarkedCounters decode C₀ d modes
    (fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ arenaTail n N extra ∘ seed)))
    (rawReply A clip x) (tape x) (fun j => !goodHistoryRead x j) (outcomeRead x .expectedBad) i

/-- The transition tag uses the observed G/B side and the fresh
public attempt type from the original private coins. -/
noncomputable def nativeMarkedRunAttempt {S : QFHEScheme} {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (decode : RSPFirstDecoder)
    (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (tape : Qubits (arenaWidth n N extra) → RSPMarkedTape modes.length)
    (i : ℕ) (x : Qubits (arenaWidth n N extra)) : SourceAttempt :=
  let C := nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape i x
  (rspIndexedMarkedCounterReport decode C₀ d modes
    (fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ arenaTail n N extra ∘ seed)))
    (rawReply A clip x) (tape x) (fun j => !goodHistoryRead x j) (outcomeRead x .expectedBad) i C.keeps.val).attempt C

noncomputable def nativeMarkedRunTrajectory {S : QFHEScheme} {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (prepass : Layered (arenaWidth n N extra)) (decode : RSPFirstDecoder)
    (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (tape : Qubits (arenaWidth n N extra) → RSPMarkedTape modes.length) :
    NativeMarkedCounterTrajectory (arenaWidth n N extra) modes.length d where
  state := prefixState A prepass
  counts := nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape
  prior := nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape
  attempt := nativeMarkedRunAttempt (S := S) A decode C₀ d κ L bits clip modes seed tape

theorem nativeMarkedRunTrajectory_initial {S : QFHEScheme} {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (prepass : Layered (arenaWidth n N extra)) (decode : RSPFirstDecoder)
    (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (tape : Qubits (arenaWidth n N extra) → RSPMarkedTape modes.length) :
    let X := nativeMarkedRunTrajectory (S := S) A prepass decode C₀ d κ L bits clip modes seed tape
    bornWeight (X.state 0) = 1 ∧ ∀ x, (X.counts 0 x).failures.val = 0 := by
  exact ⟨prefixState_norm_zero A prepass, fun _ => rfl⟩

theorem nativeMarkedRunTrajectory_lawful {S : QFHEScheme} {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (prepass : Layered (arenaWidth n N extra)) (decode : RSPFirstDecoder)
    (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (tape : Qubits (arenaWidth n N extra) → RSPMarkedTape modes.length) (i : ℕ) (x : Qubits (arenaWidth n N extra)) :
    let X := nativeMarkedRunTrajectory (S := S) A prepass decode C₀ d κ L bits clip modes seed tape
    (X.prior i x).Lawful (X.attempt i x) (X.counts (i+1) x) := by
  exact rspIndexedMarkedCounters_lawful decode C₀ d modes _ _ (tape x) _ _ i

/-- The concrete chronological counters agree with the original terminal
shortage and score checks after the prescribed unpadded number of attempts. -/
theorem nativeMarkedRunCounters_accept {S : QFHEScheme} {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (decode : RSPFirstDecoder)
    (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (tape : Qubits (arenaWidth n N extra) → RSPMarkedTape modes.length) (i : ℕ) (x : Qubits (arenaWidth n N extra)) :
    let randomness := List.ofFn (x ∘ arenaTail n N extra ∘ seed)
    let log := rspIndexedLog decode C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j randomness) (rawReply A clip x) i
    let C := nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape i x
    rspMarkedAccepted C₀ modes.length d C.keeps.val C.tests.val C.wins.val C.aborted =
      (!C.aborted && rspAttemptChecks C₀ d modes.length log) := by
  exact rspIndexedMarkedCounters_accept decode C₀ d modes _ _ (tape x) _ _ i

/-- The Section 12 weighted comparison on the literal marked attempt circuit
and its original score verifier, once the physical next-attempt rates have
been bounded on the occupied counter events. -/
theorem nativeMarkedRun_weightedAcceptedMoment {S : QFHEScheme} {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (prepass : Layered (arenaWidth n N extra)) (decode : RSPFirstDecoder)
    (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (tape : Qubits (arenaWidth n N extra) → RSPMarkedTape modes.length)
    (hN : N = rspAttemptCount C₀ modes.length d) (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ modes.length)
    (w p : (i : ℕ) → SourceCounters i modes.length d → ℝ)
    (q r drift slack gamma L₀ s v : ℝ) (hq : q ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1)
    (hDrift : 0 ≤ drift) (hSlack : 0 ≤ slack) (hGamma : 0 ≤ gamma)
    (hw : ∀ i < N, ∀ x, w i x ∈ Set.Icc 0 1) (hp : ∀ i < N, ∀ x, p i x ∈ Set.Icc 0 1)
    (hRate : let X := nativeMarkedRunTrajectory (S := S) A prepass decode C₀ d κ L bits clip modes seed tape
      ∀ i < N, ∀ x a, (∑ y, X.joint i x a y) = X.mass i x * counterAttemptRate q (w i x) (p i x) a)
    (hZero : let X := nativeMarkedRunTrajectory (S := S) A prepass decode C₀ d κ L bits clip modes seed tape
      ∀ i < N, ∀ x, X.mass i x = 0 → w i x = 0 ∧ p i x = 0)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hvLog : v ≤ Real.log 2)
    (hCost : r * drift * (Real.exp s - 1) ≤ L₀) (hBalance : (1 - q) * v = 2 * q * L₀)
    (hApprox : let X := nativeMarkedRunTrajectory (S := S) A prepass decode C₀ d κ L bits clip modes seed tape
      ∀ i < N, ∀ x, gamma ≤ X.mass i x →
        w i x ≤ (22 + Real.sqrt 2) / 24 + slack ∧
          p i x ≤ r * drift * ((22 + Real.sqrt 2) / 24 - w i x) + r * slack) :
    let X := nativeMarkedRunTrajectory (S := S) A prepass decode C₀ d κ L bits clip modes seed tape
    let δ := rspScoreTolerance C₀ modes.length d
    let ψ := runLayered (runCircuit A prepass) (zeroState (arenaWidth n N extra))
    (∑ x : Qubits (arenaWidth n N extra),
      let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ arenaTail n N extra ∘ seed))
      let log := rspIndexedLog decode C₀ d modes coins (rawReply A clip x) N
      if !(X.counts N x).aborted && rspAttemptChecks C₀ d modes.length log then
        ‖ψ x‖ ^ 2 * Real.exp (s * (X.counts N x).failures.val) else 0) ≤
      Real.exp (v * δ * N + N * v ^ 2 / 8) +
        Real.exp (s * d) * (((2 * (N + 1)^7 : ℕ) : ℝ) * gamma + 2 * N * slack) := by
  subst N
  let K := modes.length
  let N := rspAttemptCount C₀ K d
  let X := nativeMarkedRunTrajectory (S := S) A prepass decode C₀ d κ L bits clip modes seed tape
  have hK : K ≤ N := by
    have hMargins := (rspAttemptCount_honest_margins C₀ K d hC hd hdK).1
    change 4 * (K : ℝ) ≤ (N : ℝ) * rspKeepProbability C₀ K d at hMargins
    have hProb : rspKeepProbability C₀ K d ≤ 1 := by
      have hDen : (0 : ℝ) < rspKeepDenominator C₀ K d := by
        exact_mod_cast pow_pos (rspCalibrationNumerator_pos C₀ K d hC hd hdK) 2
      exact (div_le_one hDen).2 (by exact_mod_cast rspKeepNumerator_le_denominator C₀ K d hC hdK)
    have hAll : (K : ℝ) ≤ (N : ℝ) := by
      have hBound := hMargins.trans (mul_le_of_le_one_right (by positivity : 0 ≤ (N : ℝ)) hProb)
      linarith only [hBound, Nat.cast_nonneg (α := ℝ) K]
    exact_mod_cast hAll
  obtain ⟨hNorm, hInit⟩ := nativeMarkedRunTrajectory_initial (S := S) A prepass decode C₀ d κ L bits clip modes seed tape
  have hLegal (i : ℕ) (_hi : i < N) (x : Qubits (arenaWidth n N extra)) (_hx : X.state (i+1) x ≠ 0) :=
    nativeMarkedRunTrajectory_lawful (S := S) A prepass decode C₀ d κ L bits clip modes seed tape i x
  have hBound := nativeMarkedWeightedAcceptedMoment X C₀ (rspCalibrationNumerator_pos C₀ K d hC hd hdK) w p
    q r drift slack gamma L₀ s v hq hr hDrift hSlack hGamma hNorm (fun x _ => hInit x) hLegal hw hp hRate hZero
    hs hv hvLog hCost hBalance hK (hdK.trans hK) hApprox
  refine le_trans (le_of_eq ?_) hBound
  apply Finset.sum_congr rfl
  intro x _
  let C := nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape N x
  let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ arenaTail n N extra ∘ seed))
  let log := rspIndexedLog decode C₀ d modes coins (rawReply A clip x) N
  let ψ := runLayered (runCircuit A prepass) (zeroState (arenaWidth n N extra))
  change (if !C.aborted && rspAttemptChecks C₀ d K log then ‖ψ x‖ ^ 2 * Real.exp (s * C.failures.val) else 0) =
    if rspMarkedAccepted C₀ K d C.keeps.val C.tests.val C.wins.val C.aborted then
      ‖X.state N x‖ ^ 2 * Real.exp (s * C.failures.val) else 0
  have hAccept : rspMarkedAccepted C₀ K d C.keeps.val C.tests.val C.wins.val C.aborted =
      (!C.aborted && rspAttemptChecks C₀ d K log) :=
    nativeMarkedRunCounters_accept (S := S) A decode C₀ d κ L bits clip modes seed tape N x
  rw [hAccept, show X.state N = ψ from prefixState_full A prepass]

end QSampVerif.HNTest
