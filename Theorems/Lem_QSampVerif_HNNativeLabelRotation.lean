import Theorems.Lem_QSampVerif_HNNativeBasisMeasurement
import Theorems.Lem_QSampVerif_HNControlledCombination
import Theorems.Lem_QSampVerif_NativeControlledWord
import Theorems.Lem_QSampVerif_NativePauliTagChart

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeControlledGates NativePauliTag NativeMeasurement
open scoped Matrix

/-- The orientation and clean scratch are distinct from the data. The
same scratch is reused for every controlled operation. -/
abbrev RotationLayout (m : ℕ) := ControlledWordLayout 9 m

/-- Rotate in Bob's basis on flag zero and Alice's basis on flag one.
The flag is restored before copying the observed bit. -/
def conditionalRotation {m : ℕ} (L : RotationLayout m)
    (wordFalse wordTrue : List (Instr 9)) : Layered m :=
  ((bitFlipWord L.control ++ L.circuit wordFalse) ++ bitFlipWord L.control) ++ L.circuit wordTrue

private theorem run_append {m : ℕ} (a b : Layered m) (ψ : QState m) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append

private theorem flipAt_ne {m : ℕ} {i j : Fin m} (h : j ≠ i) (x : Qubits m) :
    flipAt i x j = x j := Function.update_of_ne h _ _

private theorem flipAt_self {m : ℕ} (i : Fin m) (x : Qubits m) :
    flipAt i x i = !(x i) := Function.update_self i _ _

private theorem flipAt_twice {m : ℕ} (i : Fin m) (x : Qubits m) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    rw [flipAt_self, flipAt_self, Bool.not_not]
  · rw [flipAt_ne h, flipAt_ne h]

def siteRotation {m : ℕ} (L : RotationLayout m) (i : Fin 9) (w : Axis) : Layered m :=
  conditionalRotation L (bobAxisWord i w) (aliceAxisWord i w)

theorem siteRotation_valid {m : ℕ} (L : RotationLayout m) (i : Fin 9) (w : Axis) :
    ∀ l ∈ siteRotation L i w, LayerOk l := by
  intro l hl
  simp only [siteRotation, conditionalRotation, List.mem_append] at hl
  rcases hl with ((hl | hl) | hl) | hl
  · exact singletonLayers_layerOk [[.x L.control]] l hl
  · exact L.circuit_valid _ _ hl
  · exact singletonLayers_layerOk [[.x L.control]] l hl
  · exact L.circuit_valid _ _ hl

theorem siteRotation_size_le {m : ℕ} (L : RotationLayout m) (i : Fin 9) (w : Axis) :
    numInstr (siteRotation L i w) ≤ 677 := by
  have hAlice (a : Axis) : (aliceAxisWord i a).length ≤ 4 := by
    have h : sourceAxisExponent a ≤ 3 := by fin_cases a <;> decide
    unfold aliceAxisWord
    split
    · simp
    · simpa using Nat.succ_le_succ h
  have hExtra (a : Axis) (flip : Bool) :
      (aliceAxisWord i a ++ if flip then [Instr.x i] else []).length ≤ 5 := by
    have h := hAlice a
    cases flip <;> simp <;> omega
  have hBob : (bobAxisWord i w).length ≤ 5 := hExtra _ _
  have h₀ := (L.circuit_numInstr_le (bobAxisWord i w)).trans (Nat.mul_le_mul_left 75 hBob)
  have h₁ := (L.circuit_numInstr_le (aliceAxisWord i w)).trans (Nat.mul_le_mul_left 75 (hAlice w))
  have hFlip : numInstr (bitFlipWord L.control) = 1 := rfl
  have hApp (a b : Layered m) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  simp only [siteRotation, conditionalRotation, hApp, hFlip]
  omega

noncomputable def siteBasisMatrix (w : Axis) (b : Bool) : Matrix Bool Bool ℂ :=
  if b then sourceLocalMeasurement w else bobLocalMeasurement w

noncomputable def siteMix {m : ℕ} (L : RotationLayout m) (i : Fin 9)
    (U : Bool → Matrix Bool Bool ℂ) (ψ : QState m) : QState m :=
  fun x => apply1 (U (x L.control)) (L.data i) ψ x

private theorem embedAliceWord {m : ℕ} (L : RotationLayout m) (i : Fin 9) (w : Axis) :
    (aliceAxisWord i w).map (Steane.embedInstr L.data) = aliceAxisWord (L.data i) w := by
  unfold aliceAxisWord
  split <;> simp [Steane.embedInstr]

private theorem embedBobWord {m : ℕ} (L : RotationLayout m) (i : Fin 9) (w : Axis) :
    (bobAxisWord i w).map (Steane.embedInstr L.data) = bobAxisWord (L.data i) w := by
  simp only [bobAxisWord, List.map_append, embedAliceWord]
  split <;> simp [Steane.embedInstr]

private theorem run_flip_split {m : ℕ} (i : Fin m) (ψ : QState m) (x : Qubits m) :
    runLayered (bitFlipWord i) ψ x = ψ (flipAt i x) := by
  rw [run_bitFlipWord]
  rfl

private theorem rotation_prefix_run {m : ℕ} (L : RotationLayout m) (i : Fin 9) (w : Axis)
    (ψ : QState m) (x : Qubits m) (hZero : x L.scratch = false) :
    runLayered ((bitFlipWord L.control ++ L.circuit (bobAxisWord i w)) ++ bitFlipWord L.control) ψ x =
      if x L.control then ψ x else apply1 (bobLocalMeasurement w) (L.data i) ψ x := by
  rw [run_append, run_flip_split, run_append,
    ControlledWordLayout.run _ _ _ _ ((flipAt_ne L.distinct.symm x).trans hZero),
    flipAt_self, embedBobWord, bobAxisWord_run]
  have h := apply1_bitFlip_offWire (bobLocalMeasurement w) L.control (L.data i)
    (L.controlOffData i) ψ
  have hEval := congrFun h (flipAt L.control x)
  change apply1 (bobLocalMeasurement w) (L.data i) (bitFlip L.control ψ)
    (flipAt L.control x) =
    apply1 (bobLocalMeasurement w) (L.data i) ψ (flipAt L.control (flipAt L.control x)) at hEval
  rw [flipAt_twice] at hEval
  rw [run_bitFlipWord]
  cases x L.control
  · exact hEval
  · change ψ (flipAt L.control (flipAt L.control x)) = ψ x
    rw [flipAt_twice]

/-- Pointwise action of the literal controlled rotation, uniform over every
computational-basis slice of the flag and all spectator registers. -/
theorem siteRotation_run {m : ℕ} (L : RotationLayout m) (i : Fin 9) (w : Axis)
    (ψ : QState m) (x : Qubits m) (hZero : x L.scratch = false) :
    runLayered (siteRotation L i w) ψ x = siteMix L i (siteBasisMatrix w) ψ x := by
  have hPrefix (y : Qubits m) (hy : y L.scratch = false) :
      runLayered (bitFlipWord L.control ++ (L.circuit (bobAxisWord i w) ++ bitFlipWord L.control)) ψ y =
        if y L.control then ψ y else apply1 (bobLocalMeasurement w) (L.data i) ψ y := by
    simpa only [List.append_assoc] using rotation_prefix_run L i w ψ y hy
  unfold siteRotation conditionalRotation
  rw [run_append, ControlledWordLayout.run _ _ _ _ hZero, embedAliceWord, aliceAxisWord_run]
  cases hb : x L.control
  · simp [hb, siteBasisMatrix, siteMix, hPrefix _ hZero]
  · simp only [hb, if_true, siteMix, siteBasisMatrix]
    unfold apply1
    apply Finset.sum_congr rfl
    intro z _
    have hc : (Function.update x (L.data i) z) L.control = true :=
      (Function.update_of_ne (L.controlOffData i) z x).trans hb
    have hs : (Function.update x (L.data i) z) L.scratch = false :=
      (Function.update_of_ne (L.scratchOffData i) z x).trans hZero
    rw [rotation_prefix_run _ _ _ _ _ hs, hc]
    simp

private theorem siteMix_clean {m : ℕ} (L : RotationLayout m) (i : Fin 9)
    (U : Bool → Matrix Bool Bool ℂ) (ψ : QState m) (j : Fin m) (hj : j ≠ L.data i)
    (hClean : ∀ x, x j = true → ψ x = 0) (x : Qubits m) (hx : x j = true) :
    siteMix L i U ψ x = 0 := by
  unfold siteMix apply1
  apply Finset.sum_eq_zero
  intro b _
  rw [hClean _ ((Function.update_of_ne hj b x).trans hx), mul_zero]

theorem siteRotation_scratch_clean {m : ℕ} (L : RotationLayout m) (i : Fin 9) (w : Axis)
    (ψ : QState m) (hClean : ∀ x, x L.scratch = true → ψ x = 0)
    (x : Qubits m) (hx : x L.scratch = true) :
    runLayered (siteRotation L i w) ψ x = 0 := by
  have hFlip (φ : QState m) (hφ : ∀ y, y L.scratch = true → φ y = 0) :
      ∀ y, y L.scratch = true → runLayered (bitFlipWord L.control) φ y = 0 := by
    intro y hy
    rw [run_flip_split]
    exact hφ _ ((flipAt_ne L.distinct.symm y).trans hy)
  unfold siteRotation conditionalRotation
  simp only [run_append]
  exact ControlledWordLayout.clean _ _ _ (hFlip _ (ControlledWordLayout.clean _ _ _ (hFlip _ hClean))) x hx

theorem siteRotation_eq_mix {m : ℕ} (L : RotationLayout m) (i : Fin 9) (w : Axis)
    (ψ : QState m) (hClean : ∀ x, x L.scratch = true → ψ x = 0) :
    runLayered (siteRotation L i w) ψ = siteMix L i (siteBasisMatrix w) ψ := by
  funext x
  cases hx : x L.scratch
  · exact siteRotation_run L i w ψ x hx
  · rw [siteRotation_scratch_clean L i w ψ hClean x hx,
      siteMix_clean L i _ ψ _ (L.scratchOffData i) hClean x hx]

private theorem siteMix_mul {m : ℕ} (L : RotationLayout m) (i : Fin 9)
    (U V : Bool → Matrix Bool Bool ℂ) (ψ : QState m) :
    siteMix L i U (siteMix L i V ψ) = siteMix L i (fun b => U b * V b) ψ := by
  funext x
  simp only [siteMix, apply1, Function.update_of_ne (L.controlOffData i), Function.update_self,
    Function.update_idem, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem siteMix_identity {m : ℕ} (L : RotationLayout m) (i : Fin 9) (ψ : QState m) :
    siteMix L i (fun _ => 1) ψ = ψ := by
  funext x
  simp [siteMix, apply1, Matrix.one_apply]

noncomputable def siteEffect (w : Axis) (b v : Bool) : Matrix Bool Bool ℂ :=
  if b then (sourceTagState (w, v)).map star else sourceTagState (w, v)

theorem siteBasisMatrix_dyad (w : Axis) (b v : Bool) :
    Matrix.vecMulVec (star (siteBasisMatrix w b v)) (siteBasisMatrix w b v) = siteEffect w b v := by
  cases b
  · exact bobLocalMeasurement_dyad w v
  · rw [show siteEffect w true v = (sourceTagState (w, v)).map star from rfl,
      ← sourceLocalMeasurement_dyad]
    ext x y
    simp [siteBasisMatrix, Matrix.vecMulVec_apply]

private theorem siteEffect_sum (w : Axis) (b : Bool) :
    siteEffect w b false + siteEffect w b true = 1 := by
  have h : sourceTagState (w, false) + sourceTagState (w, true) = 1 := by
    rw [sourceTagState_formula, sourceTagState_formula]
    simp
    module
  cases b
  · exact h
  · ext x y
    have he := congrArg (fun a : Matrix Bool Bool ℂ => star (a x y)) h
    simpa [siteEffect, Matrix.one_apply, apply_ite] using he

private theorem siteBasis_unitary (w : Axis) (b : Bool) :
    (siteBasisMatrix w b)ᴴ * siteBasisMatrix w b = 1 := by
  rw [← siteEffect_sum w b, ← siteBasisMatrix_dyad, ← siteBasisMatrix_dyad]
  ext x y
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, add_comm]

/-- The actual inverse word implements the conjugate-transposed
single-site rotation and returns the common scratch clean. -/
theorem siteRotation_inverse {m : ℕ} (L : RotationLayout m) (i : Fin 9) (w : Axis)
    (ψ : QState m) (hClean : ∀ x, x L.scratch = true → ψ x = 0) :
    runLayered (inverseNativeCircuit (siteRotation L i w)) ψ =
      siteMix L i (fun b => (siteBasisMatrix w b)ᴴ) ψ := by
  let φ := siteMix L i (fun b => (siteBasisMatrix w b)ᴴ) ψ
  have hφ : ∀ x, x L.scratch = true → φ x = 0 :=
    siteMix_clean L i _ ψ _ (L.scratchOffData i) hClean
  have hF : runLayered (siteRotation L i w) φ = ψ := by
    rw [siteRotation_eq_mix L i w φ hφ]
    unfold φ
    rw [siteMix_mul]
    have hU : (fun b => siteBasisMatrix w b * (siteBasisMatrix w b)ᴴ) = fun _ => 1 := by
      funext b
      exact mul_eq_one_comm.mp (siteBasis_unitary w b)
    rw [hU, siteMix_identity]
  nth_rewrite 1 [← hF]
  exact inverseNativeCircuit_run _ _

end QSampVerif.HNTest.NativeLabel
