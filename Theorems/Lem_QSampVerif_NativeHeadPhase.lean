import Theorems.Lem_QSampVerif_NativeFiniteChoice
import Theorems.Lem_QSampVerif_ExtendedPauliTagCodec

set_option autoImplicit false

namespace QSampVerif.NativeFiniteChoice

open QAlgorithms QAlgorithms.Complexity NativePacket ExtendedPauli

/-- The two leading selector wires, even when more selector and data
wires are carried in the spectator register. -/
def headPhaseWires (n : ℕ) : Fin 2 ↪ Fin (width n 2) :=
  Fin.castLEEmb (by change 2 ≤ n + 1 + 1 + 1 + 1; omega)

private def headPhaseData {n : ℕ} (x : Qubits (width n 2)) : Qubits n :=
  fun i => x ⟨i.val + 2, by change _ < n + 1 + 1 + 1 + 1; omega⟩

private abbrev headPhaseClean {n : ℕ} (x : Qubits (width n 2)) : Prop :=
  x ⟨n + 3, by change _ < n + 1 + 1 + 1 + 1; omega⟩ = false ∧
    x ⟨n + 2, by change _ < n + 1 + 1 + 1 + 1; omega⟩ = false

private theorem state_two_apply {n : ℕ} (v : Qubits 2 → QState n)
    (x : Qubits (width n 2)) :
    state 2 v x = if headPhaseClean x then v (x ∘ headPhaseWires n) (headPhaseData x) else 0 := by
  classical
  have hLabel : controlCons (x (headPhaseWires n 0))
      (controlCons (x (headPhaseWires n 1)) (fun i : Fin 0 => i.elim0)) = x ∘ headPhaseWires n := by
    funext i
    fin_cases i <;> rfl
  have hOut : x ∘ packetWire (width n 1 + 1) 1 = (fun _ => false) ↔
      x ⟨n+3, by change _ < n+1+1+1+1; omega⟩ = false := by
    rw [funext_iff, Fin.forall_fin_one]
    rfl
  have hIn : Fin.tail (x ∘ coreWire (width n 1 + 1) 1) ∘ packetWire (width n 0 + 1) 1 =
      (fun _ => false) ↔ x ⟨n+2, by change _ < n+1+1+1+1; omega⟩ = false := by
    rw [funext_iff, Fin.forall_fin_one]
    rfl
  have hData : Fin.tail (Fin.tail (x ∘ coreWire (width n 1 + 1) 1) ∘ coreWire (width n 0 + 1) 1)
      = headPhaseData x := by
    funext i
    apply congrArg x
    apply Fin.ext
    change i.val + 1 + 1 = i.val + 2
    omega
  simp only [state, choiceFresh, withPacket]
  by_cases hO : x ∘ packetWire (width n 1 + 1) 1 = (fun _ => false)
  · by_cases hI : Fin.tail (x ∘ coreWire (width n 1 + 1) 1) ∘
        packetWire (width n 0 + 1) 1 = (fun _ => false)
    · have hClean : headPhaseClean x := ⟨hOut.mp hO, hIn.mp hI⟩
      refine (if_pos hO).trans ((if_pos hI).trans (?_ : _ = _))
      refine Eq.trans ?_ (if_pos hClean).symm
      have hAtShape := congrArg (fun label => v label
        (Fin.tail (Fin.tail (x ∘ coreWire (width n 1 + 1) 1) ∘ coreWire (width n 0 + 1) 1))) hLabel
      exact hAtShape.trans (congrArg (v (x ∘ headPhaseWires n)) hData)
    · exact (if_pos hO).trans ((if_neg hI).trans
        (if_neg (fun h : headPhaseClean x => hI (hIn.mpr h.2))).symm)
  · exact (if_neg hO).trans (if_neg (fun h : headPhaseClean x => hO (hOut.mpr h.1))).symm

private theorem headPhaseFiber {n : ℕ} (v : Qubits 2 → QState n)
    (x : Qubits (width n 2)) (b : Qubits 2) :
    state 2 v (Steane.replaceBits (headPhaseWires n) x b) =
      if headPhaseClean x then v b (headPhaseData x) else 0 := by
  classical
  have houtside (j : Fin (width n 2)) (hj : 2 ≤ j.val) :
      Steane.replaceBits (headPhaseWires n) x b j = x j := by
    apply Steane.replaceBits_outside
    rintro ⟨i, hi⟩
    have he := congrArg Fin.val hi
    change i.val = j.val at he
    omega
  have hLabel : Steane.replaceBits (headPhaseWires n) x b ∘ headPhaseWires n = b :=
    funext (Steane.replaceBits_inside _ _ _)
  have hData : headPhaseData (Steane.replaceBits (headPhaseWires n) x b) = headPhaseData x := by
    funext i
    exact houtside _ (by change 2 ≤ i.val + 2; omega)
  have hClean : headPhaseClean (Steane.replaceBits (headPhaseWires n) x b) = headPhaseClean x := by
    unfold headPhaseClean
    rw [houtside _ (by change 2 ≤ n + 3; omega), houtside _ (by change 2 ≤ n + 2; omega)]
  simp only [state_two_apply, hClean, hLabel, hData]

/-- A native gate word on the central bits acts on each coherent spectator
slice and leaves both selector scratch wires fresh. -/
theorem run_headPhaseWires {n : ℕ} (c : Layered 2) (v : Qubits 2 → QState n) :
    runLayered (Steane.embedCircuit (headPhaseWires n) c) (state 2 v) =
      state 2 (fun b x => runLayered c (fun b' => v b' x) b) := by
  classical
  funext x
  rw [Steane.runEmbedded_apply, state_two_apply]
  simp only [headPhaseFiber]
  by_cases h : headPhaseClean x
  · simp only [if_pos h]
  · simp only [if_neg h, Steane.runLayered_zero]

/-- Isolate the leading two labels in a longer coherent selector. -/
theorem state_headPhase {n : ℕ} (k : ℕ) (v : Qubits (k + 2) → QState n) :
    state (k + 2) v = state 2 (fun b =>
      state k (fun rest => v (controlCons (b 0) (controlCons (b 1) rest)))) := rfl

/-- Convert the central order-four phase into its measurable flag. -/
def headPhaseBasis : Layered 2 := [[.h 1], [.s 0], [.h 0]]

private theorem hScale_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
  have hr : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast hr
  rw [inv_pow, hc, one_div]

/-- In the physical Pauli sector the high bit is fixed to one, and the low
bit labels the +i and -i eigenvalues of the native central translation. -/
theorem run_headPhaseBasis (u : QState 2)
    (hu : ∀ b : Bool, u ![b, true] = -u ![b, false]) (lo hi : Bool) :
    runLayered headPhaseBasis u ![lo, hi] =
      if hi then u ![false, false] + (if lo then -Complex.I else Complex.I) * u ![true, false] else 0 := by
  have hUpdateLow (a b c : Bool) : Function.update (![a, b] : Qubits 2) 0 c = ![c, b] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have hUpdateHigh (a b c : Bool) : Function.update (![a, b] : Qubits 2) 1 c = ![a, c] := by
    funext i
    fin_cases i <;> simp [Function.update]
  cases lo <;> cases hi
  all_goals
    simp only [headPhaseBasis, runLayered, runLayer, List.foldl_cons, List.foldl_nil, Instr.apply,
      apply1, Fintype.sum_bool, Matrix.of_apply, hMat, sMat, hUpdateLow, hUpdateHigh,
      Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, zero_mul, one_mul,
      hu, Complex.ofReal_inv]
  all_goals
    ring_nf
  all_goals (rw [hScale_sq]; ring)

/-- Rotate the amplitudes by native left translation of the central generator. -/
def phaseRotation (u : QState 2) : QState 2 :=
  fun b => u ![!(b 0), xor (b 1) (!(b 0))]

theorem phaseRotation_preserves_minus (u : QState 2)
    (hu : ∀ b : Bool, u ![b, true] = -u ![b, false]) :
    ∀ b : Bool, phaseRotation u ![b, true] = -phaseRotation u ![b, false] := by
  intro b
  cases b <;> simp [phaseRotation, hu]

/-- The equivariant basis change packs the normalized central generator as
the Pauli Z on the first physical selector bit. -/
theorem run_headPhaseBasis_rotation (u : QState 2)
    (hu : ∀ b : Bool, u ![b, true] = -u ![b, false]) (lo hi : Bool) :
    runLayered headPhaseBasis (phaseRotation u) ![lo, hi] =
      (if lo then -Complex.I else Complex.I) * runLayered headPhaseBasis u ![lo, hi] := by
  rw [run_headPhaseBasis _ (phaseRotation_preserves_minus u hu), run_headPhaseBasis _ hu]
  cases hi <;> cases lo <;> simp [phaseRotation, hu]
  · linear_combination -(u ![true, false]) * Complex.I_sq
  · linear_combination -(u ![true, false]) * Complex.I_sq

/-- The conjugation flag phase requires two physical S gates. -/
def headPhaseZ : Layered 2 := [[.s 0], [.s 0]]

theorem run_headPhaseZ (u : QState 2) (b : Qubits 2) :
    runLayered headPhaseZ u b = (if b 0 then (-1 : ℂ) else 1) * u b := by
  have hh : Function.update b 0 (b 0) = b := Function.update_eq_self _ _
  cases hb : b 0
  all_goals
    rw [hb] at hh
    simp [headPhaseZ, runLayered, runLayer, Instr.apply, apply1, sMat, hb, hh,
      ← mul_assoc]

end QSampVerif.NativeFiniteChoice
