import Theorems.Lem_QSampVerif_HNMeasurementAxes
import Theorems.Lem_QSampVerif_HNTestLeaves
import Theorems.Lem_QSampVerif_NativeWireGather

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Alice's one-site basis rotation, used before the encrypted computational
readout. The order gives the transposed projector on her EPR half. -/
def aliceAxisWord {n : ℕ} (i : Fin n) (w : Axis) : List (Instr n) :=
  if w = Z then [] else List.replicate (sourceAxisExponent w) (.t i) ++ [.h i]

private theorem apply1_mul {n : ℕ} (U V : Matrix Bool Bool ℂ) (i : Fin n) (ψ : QState n) :
    apply1 U i (apply1 V i ψ) = apply1 (U * V) i ψ := by
  funext x
  simp only [apply1, Function.update_self, Function.update_idem, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem hMat_eq : hMat = hadamard := by
  ext a b
  cases a <;> cases b <;> simp [hMat, hadamard, Complex.ofReal_inv]

private theorem tMat_eq : tMat = gateT := by
  ext a b
  cases a <;> cases b <;> simp [tMat, gateT]

private theorem run_t_power {n : ℕ} (i : Fin n) (power : ℕ) (ψ : QState n) :
    runLayer (List.replicate power (.t i)) ψ = apply1 (gateT ^ power) i ψ := by
  induction power generalizing ψ with
  | zero =>
    funext x
    simp [runLayer, apply1, Matrix.one_apply]
  | succ power ih =>
    rw [List.replicate_succ]
    change runLayer (List.replicate power (.t i)) (apply1 tMat i ψ) = _
    rw [ih, tMat_eq, apply1_mul, pow_succ]

theorem aliceAxisWord_run {n : ℕ} (i : Fin n) (w : Axis) (ψ : QState n) :
    runLayer (aliceAxisWord i w) ψ = apply1 (sourceLocalMeasurement w) i ψ := by
  by_cases h : w = Z
  · subst w
    change ψ = apply1 1 i ψ
    funext x
    simp [apply1, Matrix.one_apply]
  · have h' : w ≠ (2 : Fin 5) := h
    rw [aliceAxisWord, if_neg h, sourceLocalMeasurement, if_neg h']
    have hAppend (a b : List (Instr n)) : runLayer (a ++ b) ψ = runLayer b (runLayer a ψ) := List.foldl_append ..
    rw [hAppend, run_t_power]
    change apply1 hMat i (apply1 (gateT ^ sourceAxisExponent w) i ψ) = _
    rw [hMat_eq, apply1_mul]

private def reflectedAxis (w : Axis) : Axis := (conjugateSourceTagLabel (w, false)).1

private def reflectedSign (w : Axis) : Bool := (conjugateSourceTagLabel (w, false)).2

/-- Bob rotates into the conjugate of Alice's measured basis. Its projector
has the same outcome label as the intended untransposed source observable. -/
def bobAxisWord {n : ℕ} (i : Fin n) (w : Axis) : List (Instr n) :=
  aliceAxisWord i (reflectedAxis w) ++ (if reflectedSign w then [.x i] else [])

noncomputable def bobLocalMeasurement (w : Axis) : Matrix Bool Bool ℂ :=
  Matrix.of fun a => sourceLocalMeasurement (reflectedAxis w) (xor a (reflectedSign w))

private theorem reflectedLabel (w : Axis) (b : Bool) :
    (reflectedAxis w, xor b (reflectedSign w)) = sourceTagConjugation (w, b) := by
  fin_cases w <;> cases b <;> rfl

theorem bobAxisWord_run {n : ℕ} (i : Fin n) (w : Axis) (ψ : QState n) :
    runLayer (bobAxisWord i w) ψ = apply1 (bobLocalMeasurement w) i ψ := by
  have hAppend (a b : List (Instr n)) : runLayer (a ++ b) ψ = runLayer b (runLayer a ψ) := List.foldl_append ..
  rw [bobAxisWord, hAppend, aliceAxisWord_run]
  cases h : reflectedSign w
  · simp [h, runLayer, bobLocalMeasurement]
    rfl
  · simp only [if_true]
    change (Instr.x i).apply (apply1 (sourceLocalMeasurement (reflectedAxis w)) i ψ) =
      apply1 (bobLocalMeasurement w) i ψ
    have hX (φ : QState n) (y : Qubits n) : (Instr.x i).apply φ y = φ (Function.update y i (!(y i))) := by
      cases hY : y i <;> simp [Instr.apply, apply1, xMat, hY]
    funext x
    rw [hX]
    simp only [apply1, Function.update_self, Function.update_idem, bobLocalMeasurement, Matrix.of_apply, h, Bool.xor_true]

/-- The native measured row gives the correct single-qubit Bob effect in all
five bases, including the phase-sensitive F, G and Y axes. -/
theorem bobLocalMeasurement_dyad (w : Axis) (b : Bool) :
    Matrix.vecMulVec (star (bobLocalMeasurement w b)) (bobLocalMeasurement w b) =
      sourceTagState (w, b) := by
  have hStar (v : Bool → ℂ) : Matrix.vecMulVec (star v) v = (Matrix.vecMulVec v (star v)).map star := by
    ext i j
    simp [Matrix.vecMulVec_apply]
  rw [hStar]
  change (Matrix.vecMulVec (sourceLocalMeasurement (reflectedAxis w) (xor b (reflectedSign w)))
    (star (sourceLocalMeasurement (reflectedAxis w) (xor b (reflectedSign w))))).map star = _
  rw [sourceLocalMeasurement_dyad, reflectedLabel, sourceTagState_conj]
  exact congrArg sourceTagState (conjugateSourceTagLabel_involutive (w, b))

/-- The nine data qubits can be located anywhere on the persistent prover
core. The fixed response occupies a separate fresh nine-qubit bank. -/
structure BasisLayout (m : ℕ) where
  data : Fin 9 ↪ Fin m
  report : Fin 9 ↪ Fin m
  disjoint : ∀ i j, data i ≠ report j

def axes (b : Basis 9) : Fin 9 → Axis :=
  match b with
  | .pure w => fun _ => w
  | .mixed w => w

private def gather {m : ℕ} (L : BasisLayout m) : NativeWireGather.Layout m 9 9 where
  input := L.data
  output := L.report
  route := some
  disjoint := L.disjoint

def basisRotations {m : ℕ} (L : BasisLayout m) (b : Basis 9) : Layered m :=
  singletonLayers [((List.finRange 9).flatMap fun i => bobAxisWord (L.data i) (axes b i))]

noncomputable def rotatedBasis {m : ℕ} (L : BasisLayout m) (b : Basis 9) (ψ : QState m) :
    QState m := (List.finRange 9).foldl (fun φ i => apply1 (bobLocalMeasurement (axes b i)) (L.data i) φ) ψ

theorem basisRotations_run {m : ℕ} (L : BasisLayout m) (b : Basis 9) (ψ : QState m) :
    runLayered (basisRotations L b) ψ = rotatedBasis L b ψ := by
  rw [basisRotations, singletonLayers_run]
  unfold rotatedBasis
  change runLayer ((List.finRange 9).flatMap fun i => bobAxisWord (L.data i) (axes b i)) ψ = _
  generalize List.finRange 9 = entries
  induction entries generalizing ψ with
  | nil => rfl
  | cons i rest ih =>
    have h : runLayer ((i :: rest).flatMap fun i => bobAxisWord (L.data i) (axes b i)) ψ =
        runLayer (rest.flatMap fun i => bobAxisWord (L.data i) (axes b i))
          (runLayer (bobAxisWord (L.data i) (axes b i)) ψ) := List.foldl_append ..
    rw [h, bobAxisWord_run, ih]
    rfl

theorem rotatedBasis_clean {m : ℕ} (L : BasisLayout m) (b : Basis 9) (ψ : QState m)
    (hClean : ∀ x j, x (L.report j) = true → ψ x = 0) :
    ∀ x j, x (L.report j) = true → rotatedBasis L b ψ x = 0 := by
  unfold rotatedBasis
  generalize List.finRange 9 = entries
  induction entries generalizing ψ with
  | nil => exact hClean
  | cons i rest ih =>
    apply ih
    intro x j hx
    unfold apply1
    apply Finset.sum_eq_zero
    intro bit _
    rw [hClean _ j, mul_zero]
    exact (Function.update_of_ne (L.disjoint i j).symm bit x).trans hx

/-- The native full-basis response writes exactly the nine outcomes into the
fixed physical report bank. -/
def basisCircuit {m : ℕ} (L : BasisLayout m) (b : Basis 9) : Layered m :=
  basisRotations L b ++ NativeWireGather.circuit (gather L)

theorem basisCircuit_valid {m : ℕ} (L : BasisLayout m) (b : Basis 9) :
    ∀ l ∈ basisCircuit L b, LayerOk l := by
  intro l h
  rcases List.mem_append.mp h with h | h
  · exact singletonLayers_layerOk _ _ h
  · exact NativeWireGather.circuit_valid _ _ h

/-- Load a clean report register with the ordered observed values by a
reversible gather, preserving the underlying projected amplitudes. -/
theorem gatherFresh_run {m n r : ℕ} (G : NativeWireGather.Layout m n r) (ψ : QState m)
    (hClean : ∀ x j, x (G.output j) = true → ψ x = 0) (x : Qubits m) :
    runLayered (NativeWireGather.circuit G) ψ x =
      if x ∘ G.output = NativeWireGather.gathered G x then
        ψ (Steane.replaceBits G.output x (fun _ => false))
      else 0 := by
  classical
  let y := NativeWireGather.gatherBasis G x
  rw [NativeWireGather.run_circuit]
  change ψ y = _
  have hBit (i : Fin r) : y (G.output i) = xor (x (G.output i)) (NativeWireGather.gathered G x i) :=
    NativeWireGather.gatherBasis_output G x i
  by_cases he : x ∘ G.output = NativeWireGather.gathered G x
  · rw [if_pos he]
    congr 1
    funext j
    by_cases hj : ∃ i, G.output i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hBit, Steane.replaceBits_inside]
      have hi := congrFun he i
      change x (G.output i) = NativeWireGather.gathered G x i at hi
      rw [hi]
      cases NativeWireGather.gathered G x i <;> rfl
    · exact (NativeWireGather.gatherBasis_outside G x j hj).trans
        (Steane.replaceBits_outside _ _ _ _ hj).symm
  · rw [if_neg he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    apply hClean y i
    rw [hBit]
    change x (G.output i) ≠ NativeWireGather.gathered G x i at hi
    cases hr : x (G.output i) <;> cases hd : NativeWireGather.gathered G x i <;> simp_all

theorem basisCircuit_run {m : ℕ} (L : BasisLayout m) (b : Basis 9) (ψ : QState m)
    (hClean : ∀ x j, x (L.report j) = true → ψ x = 0) (x : Qubits m) :
    runLayered (basisCircuit L b) ψ x =
      if x ∘ L.report = x ∘ L.data then
        rotatedBasis L b ψ (Steane.replaceBits L.report x (fun _ => false)) else 0 := by
  have hAppend (a b : Layered m) : runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..
  rw [basisCircuit, hAppend, basisRotations_run]
  exact gatherFresh_run (gather L) (rotatedBasis L b ψ) (rotatedBasis_clean L b ψ hClean) x

end QSampVerif.HNTest.NativeMeasurement
