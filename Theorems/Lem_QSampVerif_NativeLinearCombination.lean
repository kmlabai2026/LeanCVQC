import Theorems.Lem_QSampVerif_NativeGroupDilation

set_option autoImplicit false

namespace QSampVerif.NativeFiniteChoice

open QAlgorithms QAlgorithms.Complexity NativePacket

theorem state_add {n : ℕ} (k : ℕ) (u v : Qubits k → QState n) :
    state k (fun x => u x + v x) = state k u + state k v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change choiceFresh (fun z => state k (fun t => u (controlCons (z 0) t) + v (controlCons (z 0) t)) (Fin.tail z)) =
      choiceFresh (fun z => state k (fun t => u (controlCons (z 0) t)) (Fin.tail z)) +
        choiceFresh (fun z => state k (fun t => v (controlCons (z 0) t)) (Fin.tail z))
    simp only [ih, Pi.add_apply]
    funext x
    simp only [choiceFresh, withPacket, Pi.add_apply]
    split <;> simp

/-- The Hadamard transform on the coherent selector labels. Each label
still carries the entire data vector, with arbitrary quantum spectators. -/
noncomputable def mixLabels {n : ℕ} : (k : ℕ) → (Qubits k → QState n) → Qubits k → QState n
  | 0, v, x => v x
  | k + 1, v, x => ∑ b : Bool, hadamard (x 0) b • mixLabels k (fun t => v (controlCons b t)) (Fin.tail x)

theorem prepareUniform_mix_run {n : ℕ} (k : ℕ) (v : Qubits k → QState n) :
    runLayered (prepareUniform n k) (state k v) = state k (mixLabels k v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let s := width n k
    let f (x : Qubits (s + 1)) := state k (fun y => v (controlCons (x 0) y)) (Fin.tail x)
    let d := Steane.embedCircuit (afterControl s) (prepareUniform n k)
    let H : Layered (s + 1) := [[.h 0]]
    change runLayered (Steane.embedCircuit (coreWire (s + 1) 1) (d ++ H)) (choiceFresh f) =
      choiceFresh (fun x => state k (fun y => mixLabels (k + 1) v (controlCons (x 0) y)) (Fin.tail x))
    rw [show runLayered (Steane.embedCircuit (coreWire (s + 1) 1) (d ++ H)) (choiceFresh f) =
      choiceFresh (runLayered (d ++ H) f) from withPacket_embed _ _ _]
    apply congrArg choiceFresh
    rw [show runLayered (d ++ H) f = runLayered H (runLayered d f) from List.foldl_append]
    have hd (b : Bool) (x : Qubits s) : runLayered d f (controlCons b x) =
        state k (mixLabels k (fun y => v (controlCons b y))) x := by
      have hf (y : Qubits s) : f (controlCons b y) = state k (fun z => v (controlCons b z)) y := rfl
      have h := congrFun (embedAfterControl_fiber (prepareUniform n k) f b) x
      change runLayered d f (controlCons b x) = _ at h
      rw [h, funext hf, ih]
    have hh (b : Bool) (x : Qubits s) :
        runLayered H (runLayered d f) (controlCons b x) =
          state k (fun y => mixLabels (k + 1) v (controlCons b y)) x := by
      rw [show runLayered H (runLayered d f) (controlCons b x) =
        ∑ t : Bool, hadamard b t * runLayered d f (controlCons t x) from controlHadamard_run _ _ _]
      simp only [hd, Fintype.sum_bool]
      have h (y : Qubits k) : mixLabels (k + 1) v (controlCons b y) =
          hadamard b false • mixLabels k (fun t => v (controlCons false t)) y +
            hadamard b true • mixLabels k (fun t => v (controlCons true t)) y := by
        change (∑ c : Bool, hadamard b c • mixLabels k (fun t => v (controlCons c t)) y) = _
        rw [Fintype.sum_bool]
        exact add_comm _ _
      simp only [h, state_add, state_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_comm _ _
    funext x
    nth_rw 1 [← Fin.cons_self_tail x]
    exact hh (x 0) (Fin.tail x)

theorem mixLabels_zero {n : ℕ} (k : ℕ) (v : Qubits k → QState n) :
    mixLabels k v (fun _ => false) = selectorScale ^ k • (∑ x, v x) := by
  induction k with
  | zero =>
    have h (x : Qubits 0) : x = fun i => i.elim0 := Subsingleton.elim _ _
    simp only [mixLabels, pow_zero, one_smul, h, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_zero]
  | succ k ih =>
    change (∑ b : Bool, hadamard false b • mixLabels k (fun t => v (controlCons b t)) (fun _ => false)) = _
    have hRow (b : Bool) : hadamard false b = selectorScale := by cases b <;> simp [hadamard, selectorScale]
    simp only [hRow, ih, smul_smul, ← pow_succ', ← Finset.smul_sum]
    congr 1
    calc
      _ = ∑ p : Bool × Qubits k, v (controlCons p.1 p.2) :=
        (Fintype.sum_prod_type (fun p : Bool × Qubits k => v (controlCons p.1 p.2))).symm
      _ = _ := ((controlSplit k).sum_comp (fun p => v (controlCons p.1 p.2))).symm.trans
        (Finset.sum_congr rfl fun x _ => congrArg v (Fin.cons_self_tail x))

def linearCombination {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) : Layered (width n k) :=
  uniformDilation k c ++ prepareUniform n k

theorem linearCombination_run {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) (ψ : QState n) :
    runLayered (linearCombination k c) (state k (blankLabels k ψ)) =
      state k (mixLabels k (fun x => selectorScale ^ k • runLayered (c x) ψ)) := by
  rw [linearCombination, show runLayered (uniformDilation k c ++ prepareUniform n k) (state k (blankLabels k ψ)) =
    runLayered (prepareUniform n k) (runLayered (uniformDilation k c) (state k (blankLabels k ψ))) from List.foldl_append,
    uniformDilation_run, prepareUniform_mix_run]

theorem linearCombination_zero_label {n : ℕ} (k : ℕ) (c : Qubits k → Layered n) (ψ : QState n) :
    mixLabels k (fun x => selectorScale ^ k • runLayered (c x) ψ) (fun _ => false) =
      (((2 : ℝ) ^ k)⁻¹ : ℂ) • (∑ x, runLayered (c x) ψ) := by
  rw [mixLabels_zero, ← Finset.smul_sum, smul_smul, ← pow_add, ← two_mul, selectorScale_pow_twice]

theorem linearCombination_numInstr_le {n : ℕ} (k : ℕ) (c : Qubits k → Layered n)
    (m : ℕ) (h : ∀ x, numInstr (c x) ≤ m) :
    numInstr (linearCombination k c) ≤ 2 * k + 152 ^ k * (m + 1) := by
  have hSel := uniformDilation_numInstr_le k c m h
  have hApp (u v : Layered (width n k)) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  rw [linearCombination, hApp, prepareUniform_numInstr]
  omega

end QSampVerif.NativeFiniteChoice
