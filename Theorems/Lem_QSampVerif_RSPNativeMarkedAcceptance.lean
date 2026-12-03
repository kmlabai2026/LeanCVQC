import Theorems.Lem_QSampVerif_RSPNativeMarkedCounter
import Theorems.Lem_QSampVerif_RSPScoreComplexity
import Theorems.Lem_QSampVerif_RSPNativeMarkedRun

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic NativeTapeTemplate NativeLabel NativeMarkedKeepLayout

/-- Score and shortage are the original verifier checks. A stopped marked
run also records whether its selected physical side survived. -/
def rspMarkedAccepted (C₀ K d kept tests wins : ℕ) (aborted : Bool) : Bool :=
  !aborted && decide (K ≤ kept) && rspScoreAccepted C₀ K d tests wins

theorem rspMarkedAccepted_eq_original (C₀ K d : ℕ) (log : RSPAttemptLog) (aborted : Bool) :
    rspMarkedAccepted C₀ K d log.retained.length log.tests log.wins aborted = (!aborted && rspAttemptChecks C₀ d K log) := by
  simp only [rspMarkedAccepted, rspAttemptChecks, Bool.and_assoc]

private theorem acceptProgram (C₀ K d : ℕ) : HasProgram (fun a : Fin 4 → ℕ =>
    (rspMarkedAccepted C₀ K d (a 0) (a 1) (a 2) (decide (0 < a 3))).toNat) := by
  obtain ⟨score, hScore, hs⟩ := rspScoreDecisionOfCounts_polytime
  have raw : HasProgram (fun a : Fin 5 → ℕ => (rspScoreDecisionOfCounts (a 0) (a 1) (a 2) (a 3) (a 4)).toNat) :=
    ⟨score, hScore, fun a => hs (a 0) (a 1) (a 2) (a 3) (a 4)⟩
  let args : Fin 5 → (Fin 4 → ℕ) → ℕ := ![fun _ => rspCalibrationNumerator C₀ K d,
    fun _ => rspAttemptCount C₀ K d, fun _ => d, fun a => a 1, fun a => a 2]
  have hArgs (i : Fin 5) : HasProgram (args i) := by
    fin_cases i
    · exact constant _
    · exact constant _
    · exact constant _
    · exact argument 1
    · exact argument 2
  have scoreProgram : HasProgram (fun a : Fin 4 → ℕ => (rspScoreAccepted C₀ K d (a 1) (a 2)).toNat) :=
    reindex raw args hArgs
  have height := ifLt (argument (0 : Fin 4)) (constant K) (constant 0) scoreProgram
  have total := ifLt (argument (3 : Fin 4)) (constant 1) height (constant 0)
  convert total using 1
  funext a
  by_cases hAbort : a 3 < 1
  · have hZero : a 3 = 0 := by omega
    by_cases hKeep : a 0 < K
    · simp [rspMarkedAccepted, hZero, hKeep, Nat.not_le_of_gt hKeep]
    · simp [rspMarkedAccepted, hZero, hKeep, Nat.le_of_not_gt hKeep]
  · have hPos : 0 < a 3 := by omega
    simp [rspMarkedAccepted, hAbort, hPos]

/-- Compute the exact accepted bit from the six physically recorded
counters. Marks and failures remain available to separate observables. -/
theorem rspMarkedAcceptedCounter_polytime (C₀ K d : ℕ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (kept tests wins marks failures : ℕ) (aborted : Bool),
      f (rspMarkedCounterWord kept tests wins marks failures aborted) =
        unary (rspMarkedAccepted C₀ K d kept tests wins aborted).toNat := by
  obtain ⟨eval, hEval, he⟩ := acceptProgram C₀ K d
  obtain ⟨flag, hFlag, hb⟩ := FiniteStateReadout.bounded_polytime 1 (fun w => unary (w.getD 0 false).toNat)
  choose outer hOuter ho using (fun i : Fin 4 => tupField_polytime i)
  choose counter hCounter hc using (fun i : Fin 3 => tupField_polytime i)
  let base (i : Fin 3) := counter i ∘ outer 0
  let abort := flag ∘ outer 3
  let args (w : Str) := tup [base 0 w, base 1 w, base 2 w, abort w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [base 0, base 1, base 2, abort]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact (hCounter 0).comp (hOuter 0)
    · exact (hCounter 1).comp (hOuter 0)
    · exact (hCounter 2).comp (hOuter 0)
    · exact hFlag.comp (hOuter 3)
  refine ⟨eval ∘ args, hEval.comp hArgs, ?_⟩
  intro kept tests wins marks failures aborted
  let w := rspMarkedCounterWord kept tests wins marks failures aborted
  let counts : Fin 3 → Str := ![unary kept, unary tests, unary wins]
  have hBase (i : Fin 3) : base i w = counts i := by
    change counter i (outer 0 w) = _
    rw [show outer 0 w = tup (List.ofFn counts) from ho 0
      ![rspCounterWord kept tests wins, unary marks, unary failures, [aborted]]]
    exact hc i counts
  have hAbort : abort w = unary aborted.toNat := by
    change flag (outer 3 w) = _
    rw [show outer 3 w = [aborted] from ho 3 ![rspCounterWord kept tests wins, unary marks, unary failures, [aborted]],
      hb [aborted] (Nat.le_refl 1)]
    rfl
  change eval (args w) = _
  simp only [args, hBase, hAbort]
  cases aborted
  · exact he (![kept, tests, wins, 0] : Fin 4 → ℕ)
  · exact he (![kept, tests, wins, 1] : Fin 4 → ℕ)

/-- Apply the score and survival predicate directly to the concrete
protected source transcript and marked outcome wires. -/
theorem rspMarkedTerminalProgram_polytime {S : QFHEScheme} (hS : S.Efficient) (C₀ K d : ℕ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {width size : ℕ} (source : Fin size ↪ Fin width) (rows : List (List (Fin width)))
        (marks failures : List (Fin width)) (aborted : Fin width)
        (clip κ L bits n : ℕ) (modes : List RSPComputationMode) (code input : Str) (x : Qubits width)
        (V : ClassicalVerifier) (_hClip : V.msgBound input = clip),
        modes.length = K → 2 * n = rows.length → 1 ≤ C₀ → 0 < d → d ≤ K →
        let original := rspCounterTemplate source rows clip C₀ d κ L bits n modes code input
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) (List.ofFn (x ∘ source))
          (rows.map fun row => (row.map x).take clip)
        f (instantiate x (rspMarkedCounterTemplate original marks failures aborted)) =
          unary (rspMarkedAccepted C₀ K d log.retained.length log.tests log.wins (x aborted)).toNat := by
  obtain ⟨counts, hCounts, hc⟩ := rspMarkedCounterTemplate_polytime hS
  obtain ⟨accept, hAccept, ha⟩ := rspMarkedAcceptedCounter_polytime C₀ K d
  refine ⟨accept ∘ counts, hAccept.comp hCounts, ?_⟩
  intro width size source rows marks failures aborted clip κ L bits n modes code input x V hClip hK hRows hC hd hdK
  dsimp only [Function.comp_apply]
  rw [hc source rows marks failures aborted clip C₀ d κ L bits n modes code input x V hClip hRows hC hd (hK.symm ▸ hdK)]
  exact ha _ _ _ _ _ _

section

open Turing BoundedStackExecution E261Clock
open scoped Classical Matrix
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The compiled physical acceptance bit multiplies any local continuation
observable by the exact stopped source acceptance predicate. -/
theorem rspMarkedAcceptedFlag_effect {f : Str → Str} {m tape k : ℕ}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (cap t C₀ K d : ℕ) (hOne : 1 ≤ cap) (w : Template tape)
    (counts : Qubits tape → ℕ × ℕ × ℕ) (aborted : Qubits tape → Bool)
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (F : NativeLiteralMatch.Layout m) (payload : Fin k ↪ Fin tape)
    (hPayload : ∀ a z, instantiate (Steane.replaceBits payload a z) w = instantiate a w)
    (hPattern : F.pattern = List.ofFn (fun i =>
      (P.work (Padded.outputWire M.toTM2ComputableAux cap t i), paddedBank cap [true] i)))
    (hZeroOff : F.zero ∉ Set.range P.work) (hFlagsOff : ∀ j, F.flags j ∉ Set.range P.work)
    (hTargetOff : F.target ∉ Set.range P.work)
    (hZeroSource : F.zero ∉ Set.range P.source) (hFlagsSource : ∀ j, F.flags j ∉ Set.range P.source)
    (hTargetSource : F.target ∉ Set.range P.source)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length + t * pushMax M.tm.m ≤ cap)
    (hOutput : ∀ a, f (instantiate a w) =
      unary (rspMarkedAccepted C₀ K d (counts a).1 (counts a).2.1 (counts a).2.2 (aborted a)).toNat)
    (ψ : QState tape) (effect : Matrix (Qubits k) (Qubits k) ℂ) :
    let out := runLayered (programFlagCircuit M cap t P F w) (Steane.onRegister P.source ψ)
    (∑ x : Qubits m, if x F.target then star (out x) * (embedOp effect (payload.trans P.source) *ᵥ out) x else 0) =
      ∑ a : Qubits tape, if rspMarkedAccepted C₀ K d (counts a).1 (counts a).2.1 (counts a).2.2 (aborted a) then
        star (ψ a) * (embedOp effect payload *ᵥ ψ) a else 0 := by
  dsimp only
  rw [programFlagCircuit_effect M cap t P F w [true] payload hPayload hPattern hZeroOff hFlagsOff hTargetOff
    hZeroSource hFlagsSource hTargetSource hTime hCap ψ effect]
  apply Finset.sum_congr rfl
  intro a _
  rw [hOutput a]
  let pass := rspMarkedAccepted C₀ K d (counts a).1 (counts a).2.1 (counts a).2.2 (aborted a)
  change (if paddedBank cap (unary pass.toNat) = paddedBank cap [true] then _ else _) = (if pass then _ else _)
  cases h : pass
  · have hDistinct : paddedBank cap (unary false.toNat) ≠ paddedBank cap [true] := by
      intro hEq
      have hRead := congrArg unpadBank hEq
      rw [unpadBank_paddedBank, unpadBank_paddedBank, List.take_of_length_le (by simp [unary]),
        List.take_of_length_le (show [true].length ≤ cap from hOne)] at hRead
      change ([] : Str) = [true] at hRead
      cases hRead
    simp only [hDistinct, if_false, Bool.false_eq_true]
  · have hEq : paddedBank cap (unary true.toNat) = paddedBank cap [true] := rfl
    simp only [hEq, if_true]

/-- Compose the coherent attempt schedule and its terminal physical
readout. The score selector acts on the protected chronological log. -/
noncomputable def rspMarkedRunAcceptedCircuit {f : Str → Str} {n rounds extra m : ℕ}
    (A : Fin rounds → MarkedRuntimeAttempt n rounds extra) (prepass : Layered (arenaWidth n rounds extra))
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (cap t : ℕ) (P : ProgramLayout m (arenaWidth n rounds extra) (Padded.width M.toTM2ComputableAux cap t))
    (F : NativeLiteralMatch.Layout m) (w : Template (arenaWidth n rounds extra)) : Layered m :=
  singletonLayers (Steane.embedCircuit P.source (MarkedRuntimeAttempt.runCircuit A prepass) ++ programFlagCircuit M cap t P F w)

theorem rspMarkedRunAcceptedCircuit_valid {f : Str → Str} {n rounds extra m : ℕ}
    (A : Fin rounds → MarkedRuntimeAttempt n rounds extra) (prepass : Layered (arenaWidth n rounds extra))
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (cap t : ℕ) (P : ProgramLayout m (arenaWidth n rounds extra) (Padded.width M.toTM2ComputableAux cap t))
    (F : NativeLiteralMatch.Layout m) (w : Template (arenaWidth n rounds extra)) :
    ∀ l ∈ rspMarkedRunAcceptedCircuit A prepass M cap t P F w, LayerOk l := singletonLayers_layerOk _

/-- In the actual compiled chronological run, the accepted component of any
payload observable is the same conditional observable on the full marked
state before the terminal selector. No intermediate normalization occurs. -/
theorem rspMarkedRunAcceptedCircuit_effect {f : Str → Str} {n rounds extra m k : ℕ}
    (A : Fin rounds → MarkedRuntimeAttempt n rounds extra) (prepass : Layered (arenaWidth n rounds extra))
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (cap t C₀ K d : ℕ) (hOne : 1 ≤ cap) (w : Template (arenaWidth n rounds extra))
    (counts : Qubits (arenaWidth n rounds extra) → ℕ × ℕ × ℕ) (aborted : Qubits (arenaWidth n rounds extra) → Bool)
    (P : ProgramLayout m (arenaWidth n rounds extra) (Padded.width M.toTM2ComputableAux cap t))
    (F : NativeLiteralMatch.Layout m) (payload : Fin k ↪ Fin (arenaWidth n rounds extra))
    (hPayload : ∀ a z, instantiate (Steane.replaceBits payload a z) w = instantiate a w)
    (hPattern : F.pattern = List.ofFn (fun i =>
      (P.work (Padded.outputWire M.toTM2ComputableAux cap t i), paddedBank cap [true] i)))
    (hZeroOff : F.zero ∉ Set.range P.work) (hFlagsOff : ∀ j, F.flags j ∉ Set.range P.work)
    (hTargetOff : F.target ∉ Set.range P.work)
    (hZeroSource : F.zero ∉ Set.range P.source) (hFlagsSource : ∀ j, F.flags j ∉ Set.range P.source)
    (hTargetSource : F.target ∉ Set.range P.source)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length + t * pushMax M.tm.m ≤ cap)
    (hOutput : ∀ a, f (instantiate a w) =
      unary (rspMarkedAccepted C₀ K d (counts a).1 (counts a).2.1 (counts a).2.2 (aborted a)).toNat)
    (effect : Matrix (Qubits k) (Qubits k) ℂ) :
    let ψ := runLayered (MarkedRuntimeAttempt.runCircuit A prepass) (zeroState (arenaWidth n rounds extra))
    let out := runLayered (rspMarkedRunAcceptedCircuit A prepass M cap t P F w) (zeroState m)
    (∑ x : Qubits m, if x F.target then star (out x) * (embedOp effect (payload.trans P.source) *ᵥ out) x else 0) =
      ∑ a : Qubits (arenaWidth n rounds extra),
        if rspMarkedAccepted C₀ K d (counts a).1 (counts a).2.1 (counts a).2.2 (aborted a) then
          star (ψ a) * (embedOp effect payload *ᵥ ψ) a else 0 := by
  let ψ := runLayered (MarkedRuntimeAttempt.runCircuit A prepass) (zeroState (arenaWidth n rounds extra))
  let finish := programFlagCircuit M cap t P F w
  have hState : runLayered (rspMarkedRunAcceptedCircuit A prepass M cap t P F w) (zeroState m) =
      runLayered finish (Steane.onRegister P.source ψ) := by
    unfold rspMarkedRunAcceptedCircuit
    rw [singletonLayers_run, show ∀ a b : Layered m, runLayered (a ++ b) (zeroState m) =
      runLayered b (runLayered a (zeroState m)) from fun _ _ => List.foldl_append ..]
    rw [← Steane.onRegister_zero P.source, Steane.run_onRegister]
  dsimp only
  rw [hState]
  exact rspMarkedAcceptedFlag_effect M cap t C₀ K d hOne w counts aborted P F payload hPayload hPattern
    hZeroOff hFlagsOff hTargetOff hZeroSource hFlagsSource hTargetSource hTime hCap hOutput ψ effect

/-- Restrict a coherent amplitude to one immutable classical history. -/
noncomputable def markedHistoryFiber {m : ℕ} {H : Type*} [DecidableEq H]
    (read : Qubits m → H) (h : H) (ψ : QState m) : QState m :=
  fun x => if read x = h then ψ x else 0

/-- A weighted accepted observable on the live coherent state is exactly
its classical history sum. Both sides of a bilinear term share the same
history even when the two incoming amplitudes differ. -/
theorem markedHistory_effect_sum {m k : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (read : Qubits m → H) (payload : Fin k ↪ Fin m)
    (hRead : ∀ x y, read (Steane.replaceBits payload x y) = read x)
    (effect : Matrix (Qubits k) (Qubits k) ℂ) (weight : H → ℂ)
    (left right : QState m) :
    (∑ h, weight h * (∑ x : Qubits m,
      star (markedHistoryFiber read h right x) * (embedOp effect payload *ᵥ markedHistoryFiber read h left) x)) =
      ∑ x : Qubits m, weight (read x) * (star (right x) * (embedOp effect payload *ᵥ left) x) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have hOp (h : H) : (embedOp effect payload *ᵥ markedHistoryFiber read h left) x =
      if read x = h then (embedOp effect payload *ᵥ left) x else 0 := by
    rw [NativeFirstSuccess.embedOp_mulVec_fiber, NativeFirstSuccess.embedOp_mulVec_fiber]
    simp only [markedHistoryFiber, hRead]
    by_cases hh : read x = h
    · simp only [if_pos hh]
    · simp only [if_neg hh, mul_zero, Finset.sum_const_zero]
  simp only [hOp, markedHistoryFiber]
  rw [Finset.sum_eq_single (read x)]
  · simp only [if_true]
  · intro h _ hh
    simp only [if_neg hh.symm, star_zero, mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

end

end QSampVerif.HNTest
