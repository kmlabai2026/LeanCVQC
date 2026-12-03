import Theorems.Lem_QSampVerif_InteractionProbabilities
import Theorems.Lem_QSampVerif_FactorizableInputMass

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix ComplexConjugate

private noncomputable def oneWireLinear {n : ℕ} (U : Matrix Bool Bool ℂ) (i : Fin n) :
    QState n →ₗ[ℂ] QState n where
  toFun := apply1 U i
  map_add' f g := by
    funext x
    simp only [apply1, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    funext x
    simp only [apply1, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring

private noncomputable def instructionLinear {n : ℕ} : Instr n → (QState n →ₗ[ℂ] QState n)
  | .h i => oneWireLinear hMat i
  | .s i => oneWireLinear sMat i
  | .t i => oneWireLinear tMat i
  | .x i => oneWireLinear xMat i
  | .cnot i j h =>
    { toFun := cnotState i j h, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private theorem instructionLinear_apply {n : ℕ} (g : Instr n) (ψ : QState n) :
    instructionLinear g ψ = g.apply ψ := by cases g <;> rfl

private noncomputable def layerLinear {n : ℕ} (layer : List (Instr n)) : QState n →ₗ[ℂ] QState n :=
  layer.foldr (fun first rest => rest.comp (instructionLinear first)) LinearMap.id

private theorem layerLinear_apply {n : ℕ} (layer : List (Instr n)) (ψ : QState n) :
    layerLinear layer ψ = runLayer layer ψ := by
  induction layer generalizing ψ with
  | nil => rfl
  | cons first rest ih =>
    simp only [layerLinear, List.foldr_cons, LinearMap.comp_apply, instructionLinear_apply,
      runLayer, List.foldl_cons]
    exact ih _

private noncomputable def loadLinear {n : ℕ} (w : List (Fin n)) (m : Str) : QState n →ₗ[ℂ] QState n :=
  { toFun := loadX w m, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private noncomputable def RoundStep.responseLinear {n : ℕ} (s : RoundStep n) (m : Str) :
    QState n →ₗ[ℂ] QState n :=
  (s.circ.foldr (fun first rest => rest.comp (layerLinear first)) LinearMap.id).comp
    (loadLinear s.inW (padEnc m))

private theorem RoundStep.responseLinear_apply {n : ℕ} (s : RoundStep n) (m : Str) (ψ : QState n) :
    s.responseLinear m ψ = runLayered s.circ (loadX s.inW (padEnc m) ψ) := by
  change (s.circ.foldr (fun first rest => rest.comp (layerLinear first)) LinearMap.id)
    (loadX s.inW (padEnc m) ψ) = _
  generalize s.circ = circ
  generalize loadX s.inW (padEnc m) ψ = φ
  induction circ generalizing φ with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.foldr_cons, LinearMap.comp_apply, layerLinear_apply, runLayered, List.foldl_cons]
    exact ih _

/-- The linear action of a native gate sequence without classical input. -/
noncomputable def nativeCircuitLinear {n : ℕ} (c : Layered n) : QState n →ₗ[ℂ] QState n :=
  (⟨[], c, []⟩ : RoundStep n).responseLinear []

theorem nativeCircuitLinear_apply {n : ℕ} (c : Layered n) (ψ : QState n) :
    nativeCircuitLinear c ψ = runLayered c ψ := by
  unfold nativeCircuitLinear
  rw [RoundStep.responseLinear_apply]
  have h : loadX [] (padEnc []) ψ = ψ := by
    unfold loadX
    have hMask (i : Fin n) : xmask [] (padEnc []) i = false := rfl
    simp only [hMask, Bool.xor_false]
  exact congrArg (runLayered c) h

/-- The literal response operation before the prover measures its report wires. -/
noncomputable def RoundStep.responseMatrix {n : ℕ} (s : RoundStep n) (m : Str) :
    Matrix (Qubits n) (Qubits n) ℂ := LinearMap.toMatrix' (s.responseLinear m)

theorem RoundStep.responseMatrix_mulVec {n : ℕ} (s : RoundStep n) (m : Str) (ψ : QState n) :
    s.responseMatrix m *ᵥ ψ = runLayered s.circ (loadX s.inW (padEnc m) ψ) := by
  change Matrix.toLin' (LinearMap.toMatrix' (s.responseLinear m)) ψ = _
  rw [Matrix.toLin'_toMatrix', RoundStep.responseLinear_apply]

theorem RoundStep.responseMatrix_unitary {n : ℕ} (s : RoundStep n) (m : Str) :
    (s.responseMatrix m)ᴴ * s.responseMatrix m = 1 := by
  let e := (EuclideanSpace.equiv (Qubits n) ℂ).toLinearEquiv
  let L := (e.symm.toLinearMap.comp (s.responseLinear m)).comp e.toLinearMap
  have hNorm (φ : EuclideanSpace ℂ (Qubits n)) : ‖L φ‖ = ‖φ‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    change bornWeight (s.responseLinear m φ.ofLp) = bornWeight φ.ofLp
    rw [RoundStep.responseLinear_apply, show bornWeight (runLayered s.circ (loadX s.inW (padEnc m) φ.ofLp)) =
      bornWeight (loadX s.inW (padEnc m) φ.ofLp) from runLayered_preserves_born_weight _ _, bornWeight_loadX]
  let U : EuclideanSpace ℂ (Qubits n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Qubits n) := ⟨L, hNorm⟩
  ext x y
  have h := U.inner_map_map (WithLp.toLp 2 (Pi.single x (1 : ℂ))) (WithLp.toLp 2 (Pi.single y (1 : ℂ)))
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at h
  change dotProduct (s.responseLinear m (Pi.single y 1)) (star (s.responseLinear m (Pi.single x 1))) =
    dotProduct (Pi.single y 1) (star (Pi.single x 1)) at h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RoundStep.responseMatrix, LinearMap.toMatrix'_apply]
  change dotProduct (star (s.responseLinear m (Pi.single x 1))) (s.responseLinear m (Pi.single y 1)) = _
  rw [dotProduct_comm, h, dotProduct_comm]
  rw [dotProduct_single, mul_one]
  by_cases hxy : x = y <;> simp [hxy, Matrix.one_apply, Pi.single, eq_comm]

/-- Pull a Boolean postprocessing of the actual report back to the round input.
The predicate may check an arbitrary subset of report strings. -/
noncomputable def RoundStep.responseEffect {n : ℕ} (s : RoundStep n) (m : Str)
    (accepts : Str → Bool) : Matrix (Qubits n) (Qubits n) ℂ :=
  let D := Matrix.diagonal fun x : Qubits n => if accepts (List.ofFn fun j => x (s.outW.get j)) then 1 else 0
  (s.responseMatrix m)ᴴ * D * s.responseMatrix m

theorem RoundStep.responseEffect_hermitian {n : ℕ} (s : RoundStep n) (m : Str) (accepts : Str → Bool) :
    (s.responseEffect m accepts)ᴴ = s.responseEffect m accepts := by
  unfold RoundStep.responseEffect
  have h (x : Qubits n) : star (if accepts (List.ofFn fun j => x (s.outW.get j)) then (1 : ℂ) else 0) =
      if accepts (List.ofFn fun j => x (s.outW.get j)) then 1 else 0 := by
    split <;> simp
  have hs : (star fun x : Qubits n => if accepts (List.ofFn fun j => x (s.outW.get j)) then (1 : ℂ) else 0) =
      fun x => if accepts (List.ofFn fun j => x (s.outW.get j)) then 1 else 0 := funext h
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose,
    hs, Matrix.mul_assoc]

theorem RoundStep.responseEffect_idempotent {n : ℕ} (s : RoundStep n) (m : Str) (accepts : Str → Bool) :
    s.responseEffect m accepts * s.responseEffect m accepts = s.responseEffect m accepts := by
  let U := s.responseMatrix m
  let D : Matrix (Qubits n) (Qubits n) ℂ :=
    Matrix.diagonal fun x : Qubits n => if accepts (List.ofFn fun j => x (s.outW.get j)) then 1 else 0
  have hD : D * D = D := by
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    split <;> simp
  have hU : U * Uᴴ = 1 := mul_eq_one_comm.mp (s.responseMatrix_unitary m)
  change (Uᴴ * D * U) * (Uᴴ * D * U) = Uᴴ * D * U
  calc
    _ = Uᴴ * (D * (U * Uᴴ) * D) * U := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, hD]

theorem RoundStep.responseEffect_compl {n : ℕ} (s : RoundStep n) (m : Str) (accepts : Str → Bool) :
    s.responseEffect m (fun r => !accepts r) = 1 - s.responseEffect m accepts := by
  let U := s.responseMatrix m
  let read (x : Qubits n) := List.ofFn fun j => x (s.outW.get j)
  let D : Matrix (Qubits n) (Qubits n) ℂ := Matrix.diagonal fun x => if accepts (read x) then 1 else 0
  have hDiag : (Matrix.diagonal fun x => if !accepts (read x) then (1 : ℂ) else 0) = 1 - D := by
    ext x y
    by_cases h : x = y
    · subst y
      cases ha : accepts (read x) <;> simp [D, ha]
    · simp [Matrix.one_apply_ne h, D, h]
  change Uᴴ * (Matrix.diagonal fun x => if !accepts (read x) then (1 : ℂ) else 0) * U = 1 - Uᴴ * D * U
  rw [hDiag, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, s.responseMatrix_unitary]

/-- The two reported signs define an actual Hermitian reflection, even for repeated
report wires or malformed strings sent to the decoder. -/
noncomputable def RoundStep.responseSign {n : ℕ} (s : RoundStep n) (m : Str)
    (negative : Str → Bool) : Matrix (Qubits n) (Qubits n) ℂ :=
  1 - (2 : ℝ) • s.responseEffect m negative

theorem RoundStep.responseSign_as_diagonal {n : ℕ} (s : RoundStep n) (m : Str) (negative : Str → Bool) :
    let U := s.responseMatrix m
    let r (x : Qubits n) := List.ofFn fun j => x (s.outW.get j)
    s.responseSign m negative = Uᴴ * Matrix.diagonal (fun x => if negative (r x) then (-1 : ℂ) else 1) * U := by
  let U := s.responseMatrix m
  let r (x : Qubits n) := List.ofFn fun j => x (s.outW.get j)
  let D : Matrix (Qubits n) (Qubits n) ℂ := Matrix.diagonal fun x => if negative (r x) then 1 else 0
  have hD : (Matrix.diagonal fun x : Qubits n => if negative (r x) then (-1 : ℂ) else 1) = 1 - (2 : ℝ) • D := by
    ext x y
    by_cases h : x = y
    · subst y
      cases hBit : negative (r x) <;> norm_num [D, hBit, Complex.real_smul]
    · simp [D, Matrix.one_apply_ne h, h]
  change 1 - (2 : ℝ) • (Uᴴ * D * U) = Uᴴ * Matrix.diagonal _ * U
  rw [hD, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, s.responseMatrix_unitary]

/-- Two response signs from the same physical measurement multiply exactly
as the XOR of their Boolean predicates. -/
theorem RoundStep.responseSign_mul_xor {n : ℕ} (s : RoundStep n) (m : Str) (p q : Str → Bool) :
    s.responseSign m p * s.responseSign m q = s.responseSign m (fun r => xor (p r) (q r)) := by
  let U := s.responseMatrix m
  let r (x : Qubits n) := List.ofFn fun j => x (s.outW.get j)
  let D (f : Str → Bool) := Matrix.diagonal (fun x => if f (r x) then (-1 : ℂ) else 1)
  have hU : U * Uᴴ = 1 := mul_eq_one_comm.mp (s.responseMatrix_unitary m)
  have hD : D p * D q = D (fun r => xor (p r) (q r)) := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    cases hp : p (r i) <;> cases hq : q (r i) <;> norm_num [hp, hq]
  simp only [s.responseSign_as_diagonal]
  change (Uᴴ * D p * U) * (Uᴴ * D q * U) = Uᴴ * D (fun r => xor (p r) (q r)) * U
  calc
    _ = Uᴴ * D p * (U * Uᴴ) * D q * U := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc Uᴴ, hD]

theorem RoundStep.responseSign_hermitian {n : ℕ} (s : RoundStep n) (m : Str) (negative : Str → Bool) :
    (s.responseSign m negative)ᴴ = s.responseSign m negative := by
  simp only [RoundStep.responseSign, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, star_trivial, s.responseEffect_hermitian]

theorem RoundStep.responseSign_square {n : ℕ} (s : RoundStep n) (m : Str) (negative : Str → Bool) :
    s.responseSign m negative * s.responseSign m negative = 1 := by
  simp only [RoundStep.responseSign, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, s.responseEffect_idempotent]
  module

/-- The matrix effect's trace on a pure input equals the Born weights of precisely
the reports selected in the interaction semantics. -/
theorem RoundStep.responseEffect_trace {n : ℕ} (s : RoundStep n) (m : Str)
    (accepts : Str → Bool) (ψ : QState n) :
    ((s.responseEffect m accepts * Matrix.vecMulVec ψ (star ψ)).trace).re =
      ∑ a : Qubits s.outW.length,
        if accepts (List.ofFn a) then bornWeight (project s.outW a
          (runLayered s.circ (loadX s.inW (padEnc m) ψ))) else 0 := by
  let U := s.responseMatrix m
  let r (x : Qubits n) : Qubits s.outW.length := fun j => x (s.outW.get j)
  let d (x : Qubits n) : ℂ := if accepts (List.ofFn (r x)) then 1 else 0
  let D := Matrix.diagonal d
  let ρ := Matrix.vecMulVec ψ (star ψ)
  have hD : Dᴴ * D = D := by
    simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    simp only [Pi.star_apply, d]
    split <;> simp
  have hSquare : (D * U)ᴴ * (D * U) = Uᴴ * D * U := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ, hD]
  have hTrace : ((Uᴴ * D * U) * ρ).trace.re = refMass ρ (D * U) := by
    rw [refMass, Matrix.trace_mul_comm ((D * U) * ρ), ← Matrix.mul_assoc, hSquare]
  change ((Uᴴ * D * U) * ρ).trace.re = _
  rw [hTrace, refMass_ket, ← Matrix.mulVec_mulVec, s.responseMatrix_mulVec]
  let φ := runLayered s.circ (loadX s.inW (padEnc m) ψ)
  change (∑ x, ‖(D *ᵥ φ) x‖ ^ 2) = ∑ a : Qubits s.outW.length,
    if accepts (List.ofFn a) then bornWeight (project s.outW a φ) else 0
  simp only [D, Matrix.mulVec_diagonal, d, ite_mul, one_mul, zero_mul, apply_ite,
    norm_zero, bornWeight, project, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (r x)]
  · simp [r]
  · intro a _ ha
    have h : ¬ ∀ j : Fin s.outW.length, x (s.outW.get j) = a j := fun he => ha (funext he).symm
    simp
    exact fun _ ht => (h ht).elim
  · simp

/-- The consistency-test loss on a physical response branch is the squared norm
of the component outside the projector for the required report. -/
theorem RoundStep.responseConsistency_sq {n : ℕ} (s : RoundStep n) (m : Str)
    (correct : Str → Bool) (ψ : QState n) :
    bornWeight ((1 - s.responseEffect m correct) *ᵥ ψ) =
      ∑ a : Qubits s.outW.length, if !correct (List.ofFn a) then bornWeight (project s.outW a
        (runLayered s.circ (loadX s.inW (padEnc m) ψ))) else 0 := by
  let P := s.responseEffect m (fun r => !correct r)
  let ρ := Matrix.vecMulVec ψ (star ψ)
  have hP : Pᴴ * P = P := by
    rw [s.responseEffect_hermitian, s.responseEffect_idempotent]
  rw [← s.responseEffect_compl m correct]
  change (∑ x, ‖(P *ᵥ ψ) x‖ ^ 2) = _
  rw [← refMass_ket, refMass, Matrix.trace_mul_comm (P * ρ), ← Matrix.mul_assoc, hP]
  exact s.responseEffect_trace m (fun r => !correct r) ψ

end QSampVerif
