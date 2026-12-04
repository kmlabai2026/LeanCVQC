import Theorems.Lem_QSampVerif_RSPNativeMarkedCounterEvent

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout

private def previousAttempt {N : ℕ} (i : Fin N) (hi : 0 < i.val) : Fin N :=
  ⟨i.val - 1, by have h := i.isLt; omega⟩

def priorAbortPort (n N extra : ℕ) (i : Fin N) : Fin (arenaWidth n N extra) :=
  attemptPlacement n N extra i (outcome n .priorAbort)

private def abortPort (n N extra : ℕ) (i : Fin N) : Fin (arenaWidth n N extra) :=
  attemptPlacement n N extra i (outcome n .abortNext)

private theorem outcome_off_prover (n : ℕ) (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) :
    outcome n w ∉ Set.range (proverCore n) := by
  rintro ⟨j, h⟩
  apply (kept n).outcomeOff w hw
  exact ⟨regularTagInputWire n j, h⟩

private theorem abort_ne_prior (n N extra : ℕ) (i j : Fin N) (hij : i ≠ j) :
    abortPort n N extra i ≠ priorAbortPort n N extra j :=
  attemptPlacement_disjoint_ancillas n N extra i j hij _ _
    (outcome_off_prover n .abortNext (by decide)) (outcome_off_prover n .priorAbort (by decide))

/-- Carry the old private abort record into the current attempt. The first
attempt uses the already blank record. Later attempts copy a single bit
and retain the entire preceding history. -/
def priorAbortLoad (n N extra : ℕ) (i : Fin N) : Layered (arenaWidth n N extra) :=
  if hi : 0 < i.val then
    [[.cnot (abortPort n N extra (previousAttempt i hi)) (priorAbortPort n N extra i)
      (abort_ne_prior n N extra (previousAttempt i hi) i (fun e => by
        have he : i.val - 1 = i.val := congrArg Fin.val e
        omega))]]
  else []

def priorAbortRead {n N extra : ℕ} (i : Fin N) (x : Qubits (arenaWidth n N extra)) : Bool :=
  if hi : 0 < i.val then x (abortPort n N extra (previousAttempt i hi)) else false

theorem priorAbortRead_agree {n N extra : ℕ} (i : Fin N) (x y : Qubits (arenaWidth n N extra))
    (h : ∀ j : Fin N, j < i → x (attemptPlacement n N extra j (outcome n .abortNext)) =
      y (attemptPlacement n N extra j (outcome n .abortNext))) :
    priorAbortRead i x = priorAbortRead i y := by
  by_cases hi : 0 < i.val
  · simp only [priorAbortRead,dif_pos hi]
    exact h (previousAttempt i hi) (Nat.sub_lt hi (by decide))
  · simp only [priorAbortRead,dif_neg hi]

theorem priorAbortRead_eq_outcomeRead {n N extra : ℕ} (i : Fin N) (x : Qubits (arenaWidth n N extra)) :
    priorAbortRead i x = if 0 < i.val then MarkedRuntimeAttempt.outcomeRead x .abortNext (i.val-1) else false := by
  by_cases hi : 0 < i.val
  · have hRound : i.val - 1 < N := (previousAttempt i hi).isLt
    simp only [priorAbortRead,dif_pos hi,if_pos hi,MarkedRuntimeAttempt.outcomeRead,dif_pos hRound]
    rfl
  · simp only [priorAbortRead,dif_neg hi,if_neg hi]

theorem priorAbortLoad_numInstr (n N extra : ℕ) (i : Fin N) : numInstr (priorAbortLoad n N extra i) ≤ 1 := by
  unfold priorAbortLoad
  split <;> simp [numInstr]

/-- The abort carrier reads the preceding record without changing any
coordinate other than the fresh current carrier. -/
theorem priorAbortLoad_apply {n N extra : ℕ} (i : Fin N) (ψ : QState (arenaWidth n N extra)) (x : Qubits (arenaWidth n N extra)) :
    runLayered (priorAbortLoad n N extra i) ψ x =
      ψ (Function.update x (priorAbortPort n N extra i) (xor (x (priorAbortPort n N extra i)) (priorAbortRead i x))) := by
  unfold priorAbortLoad priorAbortRead
  by_cases hi : 0 < i.val
  · rw [dif_pos hi, dif_pos hi]
    rfl
  · rw [dif_neg hi, dif_neg hi, Bool.xor_false, Function.update_eq_self]
    rfl

/-- On every occupied output of the installed carrier, its value is exactly
the last recorded abort bit, or false at the first attempt. -/
theorem priorAbortLoad_occupied {n N extra : ℕ} (i : Fin N) (ψ : QState (arenaWidth n N extra))
    (hBlank : ∀ x, x (priorAbortPort n N extra i) = true → ψ x = 0)
    (x : Qubits (arenaWidth n N extra)) (hx : runLayered (priorAbortLoad n N extra i) ψ x ≠ 0) :
    x (priorAbortPort n N extra i) = priorAbortRead i x := by
  rw [priorAbortLoad_apply] at hx
  have hXor : xor (x (priorAbortPort n N extra i)) (priorAbortRead i x) = false := by
    by_contra ht
    exact hx (hBlank _ (by simp only [Function.update_self]; exact Bool.eq_true_of_not_eq_false ht))
  cases hx₁ : x (priorAbortPort n N extra i) <;> cases hx₂ : priorAbortRead i x <;> simp_all

/-- The occupied predecessor of a loaded carrier has the same older
abort bit and every other coordinate has the same value. -/
theorem priorAbortLoad_predecessor {n N extra : ℕ} (i : Fin N) (ψ : QState (arenaWidth n N extra))
    (hBlank : ∀ x, x (priorAbortPort n N extra i) = true → ψ x = 0)
    (x : Qubits (arenaWidth n N extra)) (hx : runLayered (priorAbortLoad n N extra i) ψ x ≠ 0) :
    ∃ y, ψ y ≠ 0 ∧ (∀ j, j ≠ priorAbortPort n N extra i → x j = y j) ∧
      x (priorAbortPort n N extra i) = priorAbortRead i y := by
  have hBit := priorAbortLoad_occupied i ψ hBlank x hx
  rw [priorAbortLoad_apply] at hx
  let y := Function.update x (priorAbortPort n N extra i) (xor (x (priorAbortPort n N extra i)) (priorAbortRead i x))
  refine ⟨y,hx,fun j hj => (Function.update_of_ne hj _ _).symm,?_⟩
  rw [hBit]
  unfold priorAbortRead
  split
  · rename_i hi
    have hOff := abort_ne_prior n N extra (previousAttempt i hi) i (fun h => by
      have he : i.val - 1 = i.val := congrArg Fin.val h
      omega)
    exact (Function.update_of_ne hOff _ _).symm
  · rfl

/-- Both the second response and the subsequent original packet leave the
prior abort bit outside the live shared prover register. -/
theorem priorAbortPort_ne_core (n N extra : ℕ) (i : Fin N) (j : Fin n) :
    priorAbortPort n N extra i ≠ arenaCore n N extra j := by
  rw [← attemptPlacement_core n N extra i j]
  intro h
  exact outcome_off_prover n .priorAbort (by decide) ⟨j, (attemptPlacement n N extra i).injective h.symm⟩

/-- The abort word for an event at the given clock comes from the last
completed attempt. Clock zero reads a protected blank wire. -/
def prefixAbortWire (n N extra : ℕ) (zero : Fin extra) : ℕ → Fin (arenaWidth n N extra)
  | 0 => arenaTail n N extra zero
  | i+1 => if hi : i < N then abortPort n N extra ⟨i, hi⟩ else arenaTail n N extra zero

open MarkedRuntimeAttempt in
/-- Once each attempted call has placed its native abort output, the
counter program reads the exact absorbing abort at its requested clock. -/
theorem prefixAbortWire_read {S : QFHEScheme} {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (zero : Fin extra) (i : ℕ) (hi : i ≤ N)
    (decode : RSPFirstDecoder) (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode)
    (seed : Fin seedWidth ↪ Fin extra) (tape : RSPMarkedTape modes.length) (x : Qubits (arenaWidth n N extra))
    (hZero : x (arenaTail n N extra zero) = false)
    (hEach : ∀ j < i, outcomeRead x .abortNext j =
      (nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed (fun _ => tape) (j+1) x).aborted) :
    x (prefixAbortWire n N extra zero i) =
      (nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed (fun _ => tape) i x).aborted := by
  cases i with
  | zero => exact hZero
  | succ j =>
    have hj : j < N := by omega
    change x (if h : j < N then abortPort n N extra ⟨j, h⟩ else arenaTail n N extra zero) = _
    rw [dif_pos hj]
    simpa only [outcomeRead, dif_pos hj, abortPort] using hEach j (Nat.lt_succ_self j)

/-- Insert the abort carrier between the actual first reply and the
private formatting stage, before the marked operation consumes it. -/
def MarkedRuntimeAttempt.withAbortLoad {n N extra : ℕ} (A : MarkedRuntimeAttempt n N extra)
    (i : Fin N) : MarkedRuntimeAttempt n N extra :=
  { A with formatRecord := priorAbortLoad n N extra i ++ A.formatRecord }

theorem MarkedRuntimeAttempt.circuit_run_withAbortLoad {n N extra : ℕ} (A : MarkedRuntimeAttempt n N extra)
    (i : Fin N) (ψ : QState (arenaWidth n N extra)) :
    runLayered ((A.withAbortLoad i).circuit i) ψ =
      runLayered (A.secondPorts.circuit N) (runLayered (placedCircuit (extra := extra) i A.second A.anchor)
        (runLayered A.formatRecord (runLayered (priorAbortLoad n N extra i) (runLayered (A.firstPorts.circuit N) ψ)))) := by
  rw [MarkedRuntimeAttempt.circuit_run]
  simp only [MarkedRuntimeAttempt.withAbortLoad, runLayered, List.foldl_append]

end QSampVerif.HNTest.NativeLabel
