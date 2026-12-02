import Definitions.Def_QSampVerif_TargetCircuit

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- The phase wire stores the real part in its zero slice and the imaginary part in its one slice. -/
def realifyState {α : Type*} (ψ : α → ℂ) (x : α × Bool) : ℝ :=
  if x.2 then (ψ x.1).im else (ψ x.1).re

/-- Real block matrix `[[Re U, -Im U], [Im U, Re U]]`, with the added bit as the block index. -/
def realifyMatrix {α β : Type*} (U : Matrix α β ℂ) : Matrix (α × Bool) (β × Bool) ℝ :=
  Matrix.of fun x y =>
    if x.2 then (if y.2 then (U x.1 y.1).re else (U x.1 y.1).im)
    else (if y.2 then -(U x.1 y.1).im else (U x.1 y.1).re)

/-- Realification adds the phase wire to an acted-on register and leaves every spectator
wire untouched. -/
theorem realifyMatrix_spectator {α β γ : Type*} [DecidableEq γ] (U : Matrix α β ℂ)
    (i : α) (j : β) (g h : γ) (a b : Bool) :
    realifyMatrix (Matrix.of fun (x : α × γ) (y : β × γ) =>
      if x.2 = y.2 then U x.1 y.1 else 0) ((i, g), a) ((j, h), b) =
      if g = h then realifyMatrix U (i, a) (j, b) else 0 := by
  by_cases he : g = h <;> cases a <;> cases b <;> simp [realifyMatrix, he]

/-- The real block matrix performs the original complex gate on the realified state. -/
theorem realifyMatrix_mulVec {α β : Type*} [Fintype β]
    (U : Matrix α β ℂ) (ψ : β → ℂ) :
    realifyMatrix U *ᵥ realifyState ψ = realifyState (U *ᵥ ψ) := by
  funext x
  obtain ⟨i, b⟩ := x
  cases b <;>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
      realifyMatrix, realifyState, Matrix.of_apply, Bool.false_eq_true, if_false, if_true,
      Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im]
  all_goals
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem realifyMatrix_mul {α β γ : Type*} [Fintype β]
    (U : Matrix α β ℂ) (V : Matrix β γ ℂ) :
    realifyMatrix (U * V) = realifyMatrix U * realifyMatrix V := by
  ext x z
  obtain ⟨i, a⟩ := x
  obtain ⟨k, b⟩ := z
  cases a <;> cases b <;>
    simp only [realifyMatrix, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
      Fintype.sum_bool, Bool.false_eq_true, if_false, if_true, Complex.re_sum,
      Complex.im_sum, Complex.mul_re, Complex.mul_im, ← Finset.sum_neg_distrib] <;>
    apply Finset.sum_congr rfl <;>
    intro j _ <;> ring

theorem realifyMatrix_conjTranspose {α β : Type*} (U : Matrix α β ℂ) :
    realifyMatrix Uᴴ = (realifyMatrix U)ᵀ := by
  ext x y
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  cases a <;> cases b <;>
    simp [realifyMatrix, Matrix.conjTranspose_apply]

theorem realifyMatrix_one {α : Type*} [DecidableEq α] :
    realifyMatrix (1 : Matrix α α ℂ) = 1 := by
  ext x y
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  by_cases h : i = j
  · subst j
    cases a <;> cases b <;> simp [realifyMatrix, Matrix.one_apply]
  · cases a <;> cases b <;> simp [realifyMatrix, Matrix.one_apply, h]

/-- Unitary gates realify to orthogonal gates on the register with its phase wire. -/
theorem realifyMatrix_orthogonal {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : Uᴴ * U = 1) :
    (realifyMatrix U)ᵀ * realifyMatrix U = 1 := by
  rw [← realifyMatrix_conjTranspose, ← realifyMatrix_mul, hU, realifyMatrix_one]

private def phaseBlockEquiv (α : Type*) : α ⊕ α ≃ α × Bool where
  toFun
    | .inl i => (i, false)
    | .inr i => (i, true)
  invFun x := if x.2 then .inr x.1 else .inl x.1
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨i, b⟩; cases b <;> rfl

/-- The real block determinant is the squared modulus of the complex determinant. -/
theorem realifyMatrix_det {α : Type*} [Fintype α] [DecidableEq α] (U : Matrix α α ℂ) :
    (realifyMatrix U).det = Complex.normSq U.det := by
  let A := U.map fun z => ((z.re : ℝ) : ℂ)
  let B := U.map fun z => ((z.im : ℝ) : ℂ)
  let iI : Matrix α α ℂ := Complex.I • (1 : Matrix α α ℂ)
  let changeBasis := Matrix.fromBlocks (1 : Matrix α α ℂ) iI 1 (-iI)
  let realBlock := Matrix.fromBlocks A (-B) B A
  let complexBlock := Matrix.fromBlocks U 0 0 (U.map (starRingEnd ℂ))
  have hBlock : realBlock = ((realifyMatrix U).map Complex.ofRealHom).submatrix
      (phaseBlockEquiv α) (phaseBlockEquiv α) := by
    ext (i | i) (j | j) <;>
      simp [realBlock, A, B, phaseBlockEquiv, realifyMatrix, Matrix.submatrix_apply]
  have hIntertwine : changeBasis * realBlock = complexBlock * changeBasis := by
    simp only [changeBasis, realBlock, complexBlock, Matrix.fromBlocks_multiply, iI,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.neg_mul, Matrix.mul_neg, zero_add, add_zero]
    apply Matrix.fromBlocks_inj.mpr
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      ext i j <;>
      apply Complex.ext <;>
      simp [A, B, Matrix.map_apply, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
  have hNonzero : changeBasis.det ≠ 0 := by
    simp only [changeBasis, Matrix.det_fromBlocks_one₁₁, Matrix.one_mul, iI]
    have hScale : -(Complex.I • (1 : Matrix α α ℂ)) - Complex.I • (1 : Matrix α α ℂ) =
        (-(2 : ℂ) * Complex.I) • (1 : Matrix α α ℂ) := by
      module
    rw [hScale, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hDet := congrArg Matrix.det hIntertwine
  simp only [Matrix.det_mul] at hDet
  have hDiag : complexBlock.det = U.det * star U.det := by
    simp [complexBlock, Matrix.det_fromBlocks_zero₂₁, RingHom.map_det]
  have hSame : realBlock.det = complexBlock.det :=
    mul_left_cancel₀ hNonzero (hDet.trans (mul_comm _ _))
  rw [hBlock, Matrix.det_submatrix_equiv_self, hDiag] at hSame
  change (Complex.ofRealHom.mapMatrix (realifyMatrix U)).det = U.det * star U.det at hSame
  rw [← RingHom.map_det] at hSame
  exact Complex.ofReal_injective (hSame.trans (Complex.mul_conj _))

/-- The realification of a unitary has determinant one, so local realified target gates
lie in the special orthogonal group. -/
theorem realifyMatrix_det_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : Uᴴ * U = 1) :
    (realifyMatrix U).det = 1 := by
  have h := congrArg Matrix.det hU
  simp only [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h
  change (starRingEnd ℂ) U.det * U.det = 1 at h
  rw [mul_comm, Complex.mul_conj] at h
  rw [realifyMatrix_det]
  exact_mod_cast h

/-- The total Born weight at a data basis configuration, summing over the phase wire. -/
theorem realifyState_marginal {α : Type*} (ψ : α → ℂ) (x : α) :
    ∑ b, (realifyState ψ (x, b)) ^ 2 = ‖ψ x‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [realifyState, pow_two, add_comm]

private def oneWireMatrix {n : ℕ} (U : Matrix Bool Bool ℂ) (i : Fin n) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.of fun x y => if y = Function.update x i (y i) then U (x i) (y i) else 0

private theorem oneWireMatrix_mulVec {n : ℕ} (U : Matrix Bool Bool ℂ) (i : Fin n) (ψ : QState n) :
    oneWireMatrix U i *ᵥ ψ = apply1 U i ψ := by
  funext x
  simp only [Matrix.mulVec, dotProduct, oneWireMatrix, Matrix.of_apply, apply1, ite_mul, zero_mul]
  calc
    _ = ∑ y : Qubits n, ∑ b : Bool,
        if y = Function.update x i b then U (x i) b * ψ y else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_eq_single (y i)]
      · intro b _ hb
        apply if_neg
        intro h
        apply hb
        simpa using (congrFun h i).symm
      · simp
    _ = _ := by rw [Finset.sum_comm]; simp

/-- Matrix semantics of an instruction in the repository's Clifford+T target language. -/
noncomputable def instrMatrix {n : ℕ} (g : Instr n) : Matrix (Qubits n) (Qubits n) ℂ :=
  match g with
  | .h i => oneWireMatrix hMat i
  | .s i => oneWireMatrix sMat i
  | .t i => oneWireMatrix tMat i
  | .x i => oneWireMatrix xMat i
  | .cnot i j _ => Matrix.of fun x y =>
      if y = Function.update x j (xor (x j) (x i)) then 1 else 0

theorem instrMatrix_mulVec {n : ℕ} (g : Instr n) (ψ : QState n) :
    instrMatrix g *ᵥ ψ = g.apply ψ := by
  cases g with
  | h i => exact oneWireMatrix_mulVec hMat i ψ
  | s i => exact oneWireMatrix_mulVec sMat i ψ
  | t i => exact oneWireMatrix_mulVec tMat i ψ
  | x i => exact oneWireMatrix_mulVec xMat i ψ
  | cnot i j h =>
    funext x
    simp only [instrMatrix, Instr.apply, cnotState, Matrix.mulVec, dotProduct, Matrix.of_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private noncomputable def runRealifiedLayer {n : ℕ} (l : List (Instr n))
    (ψ : Qubits n × Bool → ℝ) : Qubits n × Bool → ℝ :=
  l.foldl (fun v g => realifyMatrix (instrMatrix g) *ᵥ v) ψ

/-- Evaluate the real block matrices of the target instructions with one shared phase wire. -/
noncomputable def runRealified {n : ℕ} (c : Layered n) (ψ : Qubits n × Bool → ℝ) :
    Qubits n × Bool → ℝ :=
  c.foldl (fun v l => runRealifiedLayer l v) ψ

private theorem runRealifiedLayer_eq {n : ℕ} (l : List (Instr n)) (ψ : QState n) :
    runRealifiedLayer l (realifyState ψ) = realifyState (runLayer l ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih =>
    change runRealifiedLayer l (realifyMatrix (instrMatrix g) *ᵥ realifyState ψ) =
      realifyState (runLayer l (g.apply ψ))
    rw [realifyMatrix_mulVec, instrMatrix_mulVec, ih]

/-- The whole realified target gives exactly the real and imaginary slices of the original. -/
theorem runRealified_eq {n : ℕ} (c : Layered n) (ψ : QState n) :
    runRealified c (realifyState ψ) = realifyState (runLayered c ψ) := by
  induction c generalizing ψ with
  | nil => rfl
  | cons l c ih =>
    change runRealified c (runRealifiedLayer l (realifyState ψ)) =
      realifyState (runLayered c (runLayer l ψ))
    rw [runRealifiedLayer_eq, ih]

/-- All data and phase bits start at zero when realifying the target's initial state. -/
theorem realifyState_zeroState (n : ℕ) :
    realifyState (zeroState n) =
      fun x => if x.1 = (fun _ => false) ∧ x.2 = false then 1 else 0 := by
  funext x
  obtain ⟨w, b⟩ := x
  cases b <;> simp [realifyState, zeroState, apply_ite]

/-- Realification preserves every target output probability after the phase wire is discarded. -/
theorem TargetCircuit.realified_outputDist (C : TargetCircuit) (y : Qubits C.outW.length) :
    (∑ x : Qubits C.n × Bool, if (∀ j : Fin C.outW.length, x.1 (C.outW.get j) = y j) then
      (runRealified C.circ (realifyState (zeroState C.n)) x) ^ 2 else 0) = C.outputDist y := by
  rw [runRealified_eq, Fintype.sum_prod_type]
  unfold TargetCircuit.outputDist
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ∀ j : Fin C.outW.length, x (C.outW.get j) = y j
  · simp only [if_pos h, realifyState_marginal]
  · simp only [if_neg h, Finset.sum_const_zero]

end QSampVerif
