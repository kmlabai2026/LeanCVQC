import Theorems.Lem_QSampVerif_ProverNormalization
import Theorems.Lem_QSampVerif_PadDowngrade
import Definitions.QSampVerif_SteaneEncoder

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private theorem apply1_comp {n : ℕ} (A B : Matrix Bool Bool ℂ) (i : Fin n) (ψ : QState n) :
    apply1 A i (apply1 B i ψ) = apply1 (A * B) i ψ := by
  funext x
  simp only [apply1, Function.update_self, Function.update_idem, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem apply1_identity {n : ℕ} (i : Fin n) (ψ : QState n) : apply1 1 i ψ = ψ := by
  funext x
  simp [apply1, Matrix.one_apply]

private theorem runLayer_append {n : ℕ} (u v : List (Instr n)) (ψ : QState n) :
    runLayer (u ++ v) ψ = runLayer v (runLayer u ψ) := List.foldl_append

theorem repeatedOneWire {n : ℕ} (g : Instr n) (M : Matrix Bool Bool ℂ)
    (i : Fin n) (h : g.apply = apply1 M i) (k : ℕ) (ψ : QState n) :
    runLayer (List.replicate k g) ψ = apply1 (M ^ k) i ψ := by
  induction k generalizing ψ with
  | zero => simp [runLayer, apply1_identity]
  | succ k ih =>
    simp only [List.replicate_succ, runLayer, List.foldl_cons, h]
    rw [show List.foldl (fun st g' => Instr.apply g' st) (apply1 M i ψ) (List.replicate k g) =
      runLayer (List.replicate k g) (apply1 M i ψ) from rfl, ih, apply1_comp, pow_succ]

/-- An exact inverse word in the published Clifford+T gate set. Each inverse uses
at most seven ordinary instructions. -/
def inverseInstruction {n : ℕ} : Instr n → List (Instr n)
  | .h i => [.h i]
  | .s i => List.replicate 3 (.s i)
  | .t i => List.replicate 7 (.t i)
  | .x i => [.x i]
  | .cnot i j h => [.cnot i j h]

private theorem hMat_sq : hMat ^ 2 = 1 := by
  rw [show hMat = hadamard by
    ext a b
    cases a <;> cases b <;> simp [hMat, hadamard, Complex.ofReal_inv], pow_two]
  exact hadamard_mul_self

private theorem xMat_sq : xMat ^ 2 = 1 := by
  rw [pow_two]
  ext a b
  cases a <;> cases b <;> simp [xMat, Matrix.mul_apply]

private theorem sMat_four : sMat ^ 4 = 1 := by
  have h : sMat = Matrix.diagonal fun b : Bool => if b then Complex.I else 1 := by
    ext a b
    cases a <;> cases b <;> simp [sMat]
  have hI : Complex.I ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, Complex.I_sq]
    norm_num
  rw [h, Matrix.diagonal_pow]
  ext a b
  cases a <;> cases b <;> simp [hI]

private theorem tMat_eight : tMat ^ 8 = 1 := by
  have h : tMat = Matrix.diagonal fun b : Bool => if b then eighthRoot else 1 := by
    ext a b
    cases a <;> cases b <;> simp [tMat, eighthRoot]
  have hT : eighthRoot ^ 8 = 1 := by
    rw [show 8 = 4 * 2 by decide, pow_mul, eighthRoot_four]
    norm_num
  rw [h, Matrix.diagonal_pow]
  ext a b
  cases a <;> cases b <;> simp [hT]

theorem inverseInstruction_run {n : ℕ} (g : Instr n) (ψ : QState n) :
    runLayer (inverseInstruction g) (g.apply ψ) = ψ := by
  have hOne (g' : Instr n) (M : Matrix Bool Bool ℂ) (i : Fin n)
      (hg : g'.apply = apply1 M i) (k : ℕ) (hM : M ^ (k + 1) = 1) :
      runLayer (List.replicate k g') (g'.apply ψ) = ψ := by
    rw [hg, repeatedOneWire g' M i hg, apply1_comp, ← pow_succ, hM, apply1_identity]
  cases g with
  | h i => exact hOne (.h i) hMat i rfl 1 hMat_sq
  | s i => exact hOne (.s i) sMat i rfl 3 sMat_four
  | t i => exact hOne (.t i) tMat i rfl 7 tMat_eight
  | x i => exact hOne (.x i) xMat i rfl 1 xMat_sq
  | cnot i j h =>
    change cnotState i j h (cnotState i j h ψ) = ψ
    let flip (x : Qubits n) := Function.update x j (xor (x j) (x i))
    funext x
    change ψ (flip (flip x)) = ψ x
    apply congrArg ψ
    funext k
    by_cases hk : k = j
    · subst k
      simp only [flip, Function.update_self, Function.update_of_ne h]
      cases x j <;> cases x i <;> rfl
    · simp [flip, Function.update_of_ne hk]

/-- Reverse the original instruction order and serialize every inverse into singleton
layers, even if the original instructions were packaged in overlapping layers. -/
def inverseNativeCircuit {n : ℕ} (c : Layered n) : Layered n :=
  singletonLayers [(c.flatten.reverse.flatMap inverseInstruction)]

theorem native_embedCircuit_append {n m : ℕ} (e : Fin n ↪ Fin m) (c d : Layered n) :
    Steane.embedCircuit e (c++d) = Steane.embedCircuit e c ++ Steane.embedCircuit e d :=
  List.map_append ..

theorem native_embedCircuit_trans {n m k : ℕ} (e : Fin n ↪ Fin m) (f : Fin m ↪ Fin k) (c : Layered n) :
    Steane.embedCircuit f (Steane.embedCircuit e c) = Steane.embedCircuit (e.trans f) c := by
  have h : (Steane.embedInstr f ∘ Steane.embedInstr e) = Steane.embedInstr (e.trans f) := by
    funext g
    cases g <;> rfl
  simp only [Steane.embedCircuit,List.map_map]
  apply congrArg (fun g => c.map g)
  funext l
  change (l.map (Steane.embedInstr e)).map (Steane.embedInstr f) = _
  rw [List.map_map,h]

theorem native_embedCircuit_singletonLayers {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    Steane.embedCircuit e (singletonLayers c) = singletonLayers (Steane.embedCircuit e c) := by
  have h : (Steane.embedCircuit e c).flatten = c.flatten.map (Steane.embedInstr e) := by
    simp only [Steane.embedCircuit,← List.map_flatten]
  simp only [singletonLayers,Steane.embedCircuit,List.map_map,
    show (c.map (List.map (Steane.embedInstr e))).flatten = _ from h]
  rfl

/-- Reversing a native circuit preserves the placement of every
original instruction, including its inverse phase powers. -/
theorem inverseNativeCircuit_embed {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    inverseNativeCircuit (Steane.embedCircuit e c) = Steane.embedCircuit e (inverseNativeCircuit c) := by
  have hInstr (g : Instr n) :
      inverseInstruction (Steane.embedInstr e g) = (inverseInstruction g).map (Steane.embedInstr e) := by
    cases g <;> simp [inverseInstruction,Steane.embedInstr]
  have hWord (w : List (Instr n)) :
      (w.map (Steane.embedInstr e)).flatMap inverseInstruction = (w.flatMap inverseInstruction).map (Steane.embedInstr e) := by
    induction w with
    | nil => rfl
    | cons g w ih => simp only [List.map_cons,List.flatMap_cons,List.map_append,hInstr,ih]
  rw [inverseNativeCircuit,inverseNativeCircuit,native_embedCircuit_singletonLayers]
  congr 2
  change ((c.map (List.map (Steane.embedInstr e))).flatten.reverse.flatMap inverseInstruction) =
    (c.flatten.reverse.flatMap inverseInstruction).map (Steane.embedInstr e)
  rw [← List.map_flatten,← List.map_reverse,hWord]

private theorem inverseWord_run {n : ℕ} (w : List (Instr n)) (ψ : QState n) :
    runLayer (w.reverse.flatMap inverseInstruction) (runLayer w ψ) = ψ := by
  induction w generalizing ψ with
  | nil => rfl
  | cons g w ih =>
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, runLayer_append]
    change runLayer (inverseInstruction g)
      (runLayer (w.reverse.flatMap inverseInstruction) (runLayer w (g.apply ψ))) = ψ
    rw [ih, inverseInstruction_run]

theorem inverseNativeCircuit_run {n : ℕ} (c : Layered n) (ψ : QState n) :
    runLayered (inverseNativeCircuit c) (runLayered c ψ) = ψ := by
  rw [inverseNativeCircuit, singletonLayers_run, runLayered_eq_runLayer_flatten c]
  exact inverseWord_run c.flatten ψ

theorem inverseNativeCircuit_layerOk {n : ℕ} (c : Layered n) :
    ∀ l ∈ inverseNativeCircuit c, LayerOk l := singletonLayers_layerOk _

theorem inverseNativeCircuit_numInstr_le {n : ℕ} (c : Layered n) :
    numInstr (inverseNativeCircuit c) ≤ 7 * numInstr c := by
  have h (w : List (Instr n)) : (w.flatMap inverseInstruction).length ≤ 7 * w.length := by
    induction w with
    | nil => simp
    | cons g w ih =>
      have hg : (inverseInstruction g).length ≤ 7 := by cases g <;> norm_num [inverseInstruction]
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  rw [inverseNativeCircuit, singletonLayers_numInstr]
  change (c.flatten.reverse.flatMap inverseInstruction).length ≤ 7 * (c.map List.length).sum
  simpa only [List.length_reverse, List.length_flatten] using h c.flatten.reverse

end QSampVerif
