import Theorems.Lem_QSampVerif_NativeGateEncoding
import Theorems.Lem_QSampVerif_RealCircuitCompiler

set_option autoImplicit false

namespace QSampVerif.RealCompilerLayout

open QAlgorithms QAlgorithms.Complexity

/-- A description of the compiled H/CCZ circuit in the published prover instruction model. -/
def compiledTargetCircuit (lam : ℕ) (C : TargetCircuit) : TargetCircuit where
  n := ambientWidth C.n (targetTicketBits lam C)
  circ := nativeLayeredWord (compiledTargetWord lam C)
  outW := C.outW.map (ambientData C.n (targetTicketBits lam C))

theorem compiledTargetCircuit_valid (lam : ℕ) (C : TargetCircuit) (hC : C.Valid) :
    (compiledTargetCircuit lam C).Valid := by
  refine ⟨?_, nativeLayeredWord_valid _⟩
  exact hC.1.map (ambientData C.n (targetTicketBits lam C)).injective

theorem compiledTargetCircuit_gate_bound (lam : ℕ) (C : TargetCircuit) :
    numInstr (compiledTargetCircuit lam C).circ ≤
      35 * C.circ.flatten.length * (9000 * (targetTicketBits lam C + 1) + 5000) := by
  change numInstr (nativeLayeredWord (compiledTargetWord lam C)) ≤ _
  refine (nativeLayeredWord_numInstr _).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (compiledTargetWord_length lam C)

private theorem list_readout_map {α β : Type*} (ls : List α) (f : α → β) :
    (List.ofFn fun j : Fin ls.length => f (ls.get j)) = ls.map f := by
  change List.ofFn (f ∘ ls.get) = _
  rw [← List.map_ofFn]
  simp

private theorem pushSome_eq_sum_map (C : TargetCircuit) (z : Option Str) :
    C.pushSome z = ∑ x : Qubits C.n, if some (C.outW.map x) = z then
      ‖runLayered C.circ (zeroState C.n) x‖ ^ 2 else 0 := by
  cases z with
  | none => simp [TargetCircuit.pushSome]
  | some s =>
    simp only [TargetCircuit.pushSome, Option.some.injEq]
    by_cases hs : ∃ y : Qubits C.outW.length, List.ofFn y = s
    · obtain ⟨y, rfl⟩ := hs
      simp only [List.ofFn_inj, Fintype.sum_ite_eq', TargetCircuit.outputDist]
      congr 1
      funext x
      rw [← list_readout_map]
      simp only [List.ofFn_inj, funext_iff]
    · push Not at hs
      simp only [if_neg (hs _), Finset.sum_const_zero]
      symm
      exact Finset.sum_eq_zero fun x _ => by rw [← list_readout_map, if_neg (hs _)]

/-- The Clifford+T serialization preserves the real circuit's Born distribution exactly. -/
theorem compiledTargetCircuit_pushSome (lam : ℕ) (C : TargetCircuit) :
    (compiledTargetCircuit lam C).pushSome = compiledTargetLaw lam C := by
  let bits := targetTicketBits lam C
  let word := compiledTargetWord lam C
  let ψ : Qubits (ambientWidth C.n bits) → ℝ := fun x => if x = (fun _ => false) then 1 else 0
  have hInit : zeroState (ambientWidth C.n bits) = fun x => (ψ x : ℂ) := by
    funext x
    by_cases h : x = fun _ => false <;> simp [zeroState, ψ, h]
  have hState : runLayered (nativeLayeredWord word) (zeroState (ambientWidth C.n bits)) =
      fun x => (RealInstr.run word (fun _ => false) x : ℂ) := by
    rw [hInit]
    exact runLayered_nativeLayeredWord word (compiledTargetWord_distinct lam C) ψ
  have hRead (x : Qubits (ambientWidth C.n bits)) :
      some ((C.outW.map (ambientData C.n bits)).map x) = ambientReadout bits C x := by
    rw [List.map_map]
    unfold ambientReadout
    exact congrArg some (list_readout_map C.outW (x ∘ ambientData C.n bits)).symm
  funext z
  rw [pushSome_eq_sum_map]
  change (∑ x : Qubits (ambientWidth C.n bits),
    if some ((C.outW.map (ambientData C.n bits)).map x) = z then
      ‖runLayered (nativeLayeredWord word) (zeroState (ambientWidth C.n bits)) x‖ ^ 2 else 0) = _
  rw [hState]
  simp only [hRead, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rfl

/-- Restatement of the compiler's error in the same target distribution interface
that is used by the resampling compiler. -/
theorem compiledTargetCircuit_tv_le (lam : ℕ) (C : TargetCircuit) :
    tvDist (compiledTargetCircuit lam C).pushSome C.pushSome ≤
      Real.exp (-(protocolScale lam C.encode.length : ℝ)) := by
  rw [compiledTargetCircuit_pushSome]
  exact compiledTargetLaw_tv_le lam C

end QSampVerif.RealCompilerLayout
