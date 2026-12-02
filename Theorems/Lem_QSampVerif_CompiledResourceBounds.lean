import Theorems.Lem_QSampVerif_RealCompilerNativeEncoding
import Theorems.Lem_QSampVerif_QFHEEncodingBounds

set_option autoImplicit false

namespace QSampVerif.RealCompilerLayout

open QAlgorithms QAlgorithms.Complexity

private theorem targetResources_le_code (C : TargetCircuit) :
    C.n + numInstr C.circ + C.outW.length ≤ C.encode.length :=
  (EvalCircuit.mk C.n C.circ C.outW).size_le_encode_length

private theorem numInstr_flatten_length {n : ℕ} (c : Layered n) :
    c.flatten.length = numInstr c := by
  simp [numInstr, List.length_flatten]

private theorem clog_two_le_length (k : ℕ) : Nat.clog 2 k ≤ k := by
  apply Nat.clog_le_of_le_pow
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    have h : 1 ≤ (2 : ℕ) ^ k := Nat.pow_pos (by decide)
    omega

/-- The ticket precision remains linear in the input size, including targets with
empty layer lists or no output wires. -/
theorem targetTicketBits_le_inputLength (lam : ℕ) (C : TargetCircuit) :
    targetTicketBits lam C ≤ 6 * (lam + C.encode.length + 4) := by
  have hCircuit := targetResources_le_code C
  have h1 := clog_two_le_length (C.encode.length + 2)
  have h2 := clog_two_le_length (C.circ.flatten.length + 1)
  rw [numInstr_flatten_length] at h2
  unfold targetTicketBits realCompilerTicketBits protocolScale
  rw [numInstr_flatten_length]
  omega

/-- A polynomial bound that dominates the widths and instruction counts of the compiled
native circuit. This controls the use of the compiled circuit in the resampling hybrid. -/
noncomputable def nativeCircuitResourcePolynomial : Polynomial ℕ :=
  let m := Polynomial.X
  let c := Polynomial.C (R := ℕ)
  c 20 * (m + c 5) + c 35 * m * (c 9000 * (c 6 * (m + c 4) + c 1) + c 5000) + m

theorem compiledTargetCircuit_resource_le (lam : ℕ) (C : TargetCircuit) :
    let A := compiledTargetCircuit lam C
    A.n + numInstr A.circ + A.outW.length ≤ nativeCircuitResourcePolynomial.eval (lam + C.encode.length) := by
  let m := lam + C.encode.length
  have hInput := targetResources_le_code C
  have hBits : targetTicketBits lam C ≤ 6 * (m + 4) := targetTicketBits_le_inputLength lam C
  have hWidth : (compiledTargetCircuit lam C).n ≤ 20 * (m + 5) := by
    change ambientWidth C.n (targetTicketBits lam C) ≤ _
    unfold ambientWidth m
    omega
  have hGates := compiledTargetCircuit_gate_bound lam C
  have hGates' : numInstr (compiledTargetCircuit lam C).circ ≤
      35 * m * (9000 * (6 * (m + 4) + 1) + 5000) := by
    refine hGates.trans (Nat.mul_le_mul ?_ ?_)
    · exact Nat.mul_le_mul_left _ (by rw [numInstr_flatten_length]; unfold m; omega)
    · omega
  have hOutput : (compiledTargetCircuit lam C).outW.length ≤ m := by
    have hEq : (compiledTargetCircuit lam C).outW.length = C.outW.length :=
      List.length_map (ambientData C.n (targetTicketBits lam C))
    rw [hEq]
    change C.outW.length ≤ lam + C.encode.length
    omega
  simpa only [nativeCircuitResourcePolynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] using Nat.add_le_add (Nat.add_le_add hWidth hGates') hOutput

private theorem encInstr_length_le {n : ℕ} (g : Instr n) : (encInstr g).length ≤ 2 * n + 7 := by
  cases g <;> simp [encInstr, encNat] <;> omega

private theorem singletonCircuit_code_le {n : ℕ} (gs : List (Instr n)) :
    (encCirc (gs.map fun i => [i])).length ≤ 1 + (2 * n + 10) * gs.length := by
  have hBody : ((gs.map fun i => encLayer [i]).flatten).length ≤ (2 * n + 9) * gs.length := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      have h := encInstr_length_le g
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
      have hG : (encLayer [g]).length = 2 + (encInstr g).length := by
        simp [encLayer, encStr, encNat]
        omega
      rw [hG, Nat.mul_succ]
      omega
  unfold encCirc encStr encNat
  rw [List.length_append, List.map_map, List.length_append, List.length_replicate,
    List.length_singleton, List.length_map]
  change gs.length + 1 + ((gs.map fun i => encLayer [i]).flatten).length ≤ _
  calc
    _ ≤ gs.length + 1 + (2 * n + 9) * gs.length := Nat.add_le_add_left hBody _
    _ = _ := by ring

private theorem wireList_code_le {n : ℕ} (w : List (Fin n)) :
    (wireList w).length ≤ (2 * n + 1) * w.length := by
  induction w with
  | nil => simp [wireList, tup]
  | cons i w ih =>
    change (selfDelim (unary i.val) ++ wireList w).length ≤ _
    simp only [List.length_append, selfDelim_length, unary, List.length_replicate, List.length_cons, Nat.mul_succ]
    omega

/-- The native compiled description, with the actual singleton encoding and unary wire
indices, also has polynomial length in the common input. -/
theorem compiledTargetCircuit_encode_length_polynomial :
    ∃ p : Polynomial ℕ, ∀ lam C, (compiledTargetCircuit lam C).encode.length ≤ p.eval (lam + C.encode.length) := by
  let B := nativeCircuitResourcePolynomial
  refine ⟨2 * (B + 1 + (2 * B + 10) * B + (2 * B + 1) * B) + 3, fun lam C => ?_⟩
  let A := compiledTargetCircuit lam C
  let b := B.eval (lam + C.encode.length)
  let gs := (compiledTargetWord lam C).flatMap nativeGateWord
  have hGS : numInstr A.circ = gs.length := by
    change numInstr (nativeLayeredWord (compiledTargetWord lam C)) = _
    rw [nativeLayeredWord, singletonLayers_numInstr]
    rfl
  have hRes : A.n + numInstr A.circ + A.outW.length ≤ b := compiledTargetCircuit_resource_le lam C
  have hG : gs.length ≤ b := by rw [← hGS]; omega
  have hWidth : ambientWidth C.n (targetTicketBits lam C) ≤ b := by
    change A.n ≤ b
    omega
  have hCirc : (encCirc A.circ).length ≤ 1 + (2 * b + 10) * b := by
    change (encCirc (nativeLayeredWord (compiledTargetWord lam C))).length ≤ _
    rw [nativeLayeredWord, singletonLayers]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact (singletonCircuit_code_le gs).trans (Nat.add_le_add_left (Nat.mul_le_mul (by omega) hG) _)
  have hOut : (wireList A.outW).length ≤ (2 * b + 1) * b :=
    (wireList_code_le A.outW).trans (Nat.mul_le_mul (by omega) (by omega))
  change A.encode.length ≤ _
  rw [TargetCircuit.encode, tup_triple_length]
  simp only [unary, List.length_replicate, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  change 2 * (A.n + (encCirc A.circ).length + (wireList A.outW).length) + 3 ≤
    2 * (b + 1 + (2 * b + 10) * b + (2 * b + 1) * b) + 3
  omega

end QSampVerif.RealCompilerLayout
