import Theorems.Lem_QSampVerif_NativeCircuitAdjoint

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

noncomputable section

private theorem apply1_conj {n : ℕ} (U : Matrix Bool Bool ℂ) (i : Fin n) (ψ : QState n) :
    apply1 (U.map star) i (fun y => star (ψ y)) = fun x => star (apply1 U i ψ x) := by
  funext x
  simp [apply1, star_mul]
  ring

private theorem tMat_conj : tMat ^ 7 = tMat.map star := by
  have hDiag : tMat = Matrix.diagonal fun b : Bool => if b then eighthRoot else 1 := by
    ext a b
    cases a <;> cases b <;> simp [tMat, eighthRoot]
  have hRoot : eighthRoot ^ 7 = star eighthRoot := by
    have hCycle : eighthRoot ^ 8 = 1 := by
      rw [show 8 = 4 * 2 by decide, pow_mul, eighthRoot_four]
      norm_num
    have hNorm : eighthRoot * star eighthRoot = 1 := by
      rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, eighthRoot_norm]
      norm_num
    calc
      _ = eighthRoot ^ 7 * (eighthRoot * star eighthRoot) := by rw [hNorm, mul_one]
      _ = (eighthRoot ^ 7 * eighthRoot) * star eighthRoot := by rw [mul_assoc]
      _ = _ := by rw [← pow_succ, hCycle, one_mul]
  rw [hDiag, Matrix.diagonal_pow]
  ext a b
  cases a <;> cases b <;> simp [hRoot]

private theorem sMat_conj : sMat ^ 3 = sMat.map star := by
  have hDiag : sMat = Matrix.diagonal fun b : Bool => if b then Complex.I else 1 := by
    ext a b
    cases a <;> cases b <;> simp [sMat]
  have hI : Complex.I ^ 3 = star Complex.I := by
    rw [show 3 = 2 + 1 by decide, pow_succ, Complex.I_sq]
    simp
  rw [hDiag, Matrix.diagonal_pow]
  ext a b
  cases a <;> cases b <;> simp [hI]

private theorem hMat_conj : hMat.map star = hMat := by
  ext a b
  cases a <;> cases b <;> simp [hMat, Complex.conj_ofReal, ← Complex.ofReal_inv]

private theorem xMat_conj : xMat.map star = xMat := by
  ext a b
  cases a <;> cases b <;> simp [xMat]

/-- Each generator is symmetric, so the native inverse of a single gate is
also its computational-basis complex conjugate. -/
theorem inverseInstruction_conj {n : ℕ} (g : Instr n) (ψ : QState n) :
    runLayer (inverseInstruction g) (fun y => star (ψ y)) = fun x => star (g.apply ψ x) := by
  cases g with
  | h i =>
    change apply1 hMat i (fun y => star (ψ y)) = _
    exact hMat_conj ▸ apply1_conj hMat i ψ
  | s i =>
    change runLayer (List.replicate 3 (.s i)) (fun y => star (ψ y)) = _
    rw [repeatedOneWire (.s i) sMat i rfl, sMat_conj]
    exact apply1_conj sMat i ψ
  | t i =>
    change runLayer (List.replicate 7 (.t i)) (fun y => star (ψ y)) = _
    rw [repeatedOneWire (.t i) tMat i rfl, tMat_conj]
    exact apply1_conj tMat i ψ
  | x i =>
    change apply1 xMat i (fun y => star (ψ y)) = _
    exact xMat_conj ▸ apply1_conj xMat i ψ
  | cnot i j _ => rfl

/-- Keep the original instruction order while conjugating every entry.
Applying this to the honest Bob rotations gives Alice's transposed effects. -/
def conjugateNativeCircuit {n : ℕ} (c : Layered n) : Layered n :=
  singletonLayers [c.flatten.flatMap inverseInstruction]

theorem conjugateNativeCircuit_run {n : ℕ} (c : Layered n) (ψ : QState n) :
    runLayered (conjugateNativeCircuit c) (fun y => star (ψ y)) =
      fun x => star (runLayered c ψ x) := by
  rw [conjugateNativeCircuit, singletonLayers_run, runLayered_eq_runLayer_flatten c]
  change runLayer (c.flatten.flatMap inverseInstruction) (fun y => star (ψ y)) =
    fun x => star (runLayer c.flatten ψ x)
  induction c.flatten generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    have hApp : runLayer ((g :: gs).flatMap inverseInstruction) (fun y => star (ψ y)) =
        runLayer (gs.flatMap inverseInstruction) (runLayer (inverseInstruction g) (fun y => star (ψ y))) :=
      List.foldl_append ..
    rw [hApp, inverseInstruction_conj, ih]
    rfl

theorem conjugateNativeCircuit_valid {n : ℕ} (c : Layered n) :
    ∀ l ∈ conjugateNativeCircuit c, LayerOk l := singletonLayers_layerOk _

end

end QSampVerif
