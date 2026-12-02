import Theorems.Lem_QSampVerif_RealExactGadgets

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- Embed a complex state in real amplitudes with a phase wire and specified zero workspace. -/
def rebitWithWorkspace {n m : ℕ} (w : Fin n ↪ Fin m) (phase : Fin m) (blank : Finset (Fin m))
    (ψ : QState n) (x : Qubits m) : ℝ :=
  if ∀ j ∈ blank, x j = false then realifyState ψ (x ∘ w, x phase) else 0

private theorem restrict_wire_update {n m : ℕ} (w : Fin n ↪ Fin m) (i : Fin n)
    (x : Qubits m) (b : Bool) : Function.update x (w i) b ∘ w = Function.update (x ∘ w) i b := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h, Function.update_of_ne (w.injective.ne h)]

private theorem rebitWithWorkspace_update_data {n m : ℕ} (w : Fin n ↪ Fin m) (phase : Fin m)
    (blank : Finset (Fin m)) (i : Fin n) (hPhase : w i ≠ phase) (hBlank : w i ∉ blank)
    (ψ : QState n) (x : Qubits m) (b : Bool) :
    rebitWithWorkspace w phase blank ψ (Function.update x (w i) b) =
      if ∀ j ∈ blank, x j = false then realifyState ψ (Function.update (x ∘ w) i b, x phase) else 0 := by
  have hClean : (∀ j ∈ blank, Function.update x (w i) b j = false) ↔ ∀ j ∈ blank, x j = false := by
    apply forall_congr'
    intro j
    by_cases hj : j ∈ blank
    · have hNe : j ≠ w i := fun h => hBlank (h ▸ hj)
      simp [hj, Function.update_of_ne hNe]
    · simp [hj]
  have hComp := restrict_wire_update w i x b
  simp only [rebitWithWorkspace, hClean, hComp, Function.update_of_ne hPhase.symm]

private theorem rebitWithWorkspace_update_phase {n m : ℕ} (w : Fin n ↪ Fin m) (phase : Fin m)
    (blank : Finset (Fin m)) (hWire : ∀ i, w i ≠ phase) (hBlank : phase ∉ blank)
    (ψ : QState n) (x : Qubits m) (b : Bool) :
    rebitWithWorkspace w phase blank ψ (Function.update x phase b) =
      if ∀ j ∈ blank, x j = false then realifyState ψ (x ∘ w, b) else 0 := by
  have hClean : (∀ j ∈ blank, Function.update x phase b j = false) ↔ ∀ j ∈ blank, x j = false := by
    apply forall_congr'
    intro j
    by_cases hj : j ∈ blank
    · have hNe : j ≠ phase := fun h => hBlank (h ▸ hj)
      simp [hj, Function.update_of_ne hNe]
    · simp [hj]
  have hComp : Function.update x phase b ∘ w = x ∘ w := by
    funext j
    exact Function.update_of_ne (hWire j) b x
  simp only [rebitWithWorkspace, hClean, hComp, Function.update_self]

/-- A target Hadamard becomes the same Hadamard on its real data wire. -/
theorem rebitWithWorkspace_h {n m : ℕ} (w : Fin n ↪ Fin m) (phase : Fin m)
    (blank : Finset (Fin m)) (i : Fin n) (hPhase : w i ≠ phase) (hBlank : w i ∉ blank)
    (ψ : QState n) :
    (RealInstr.h (w i)).apply (rebitWithWorkspace w phase blank ψ) =
      rebitWithWorkspace w phase blank ((Instr.h i).apply ψ) := by
  funext x
  simp only [RealInstr.apply, rebitWithWorkspace_update_data w phase blank i hPhase hBlank]
  rw [rebitWithWorkspace]
  by_cases h : ∀ j ∈ blank, x j = false
  · simp only [if_pos h]
    have hInv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
      have hPos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      field_simp
      nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    change _ = realifyState (apply1 hMat i ψ) (x ∘ w, x phase)
    cases hData : x (w i) <;> cases x phase <;>
      simp [hData, realifyState, apply1, hMat, Complex.mul_re, Complex.mul_im, hInv, Function.comp_def]
    all_goals ring
  · simp [h]

/-- The exact real CNOT gadget implements the target CNOT, preserving the phase wire. -/
theorem rebitWithWorkspace_cnot {n m : ℕ} (w : Fin n ↪ Fin m) (phase spare : Fin m)
    (blank : Finset (Fin m)) (i j : Fin n) (hij : i ≠ j) (hPhase : w j ≠ phase)
    (hBlank : w j ∉ blank) (hi : w i ≠ spare) (hj : w j ≠ spare) (ψ : QState n) :
    RealInstr.evalWord (RealInstr.cxWord (w i) (w j) spare) (rebitWithWorkspace w phase blank ψ) =
      rebitWithWorkspace w phase blank ((Instr.cnot i j hij).apply ψ) := by
  rw [RealInstr.cxWord_apply _ _ _ (w.injective.ne hij) hi hj]
  funext x
  rw [rebitWithWorkspace_update_data w phase blank j hPhase hBlank, rebitWithWorkspace]
  rfl

/-- The exact real X gadget implements the target bit flip using the zero workspace. -/
theorem rebitWithWorkspace_x {n m : ℕ} (w : Fin n ↪ Fin m) (phase zero spare : Fin m)
    (blank : Finset (Fin m)) (i : Fin n) (hPhase : w i ≠ phase) (hBlank : w i ∉ blank)
    (hZero : zero ∈ blank) (hi : w i ≠ spare) (hza : zero ≠ spare) (ψ : QState n) :
    RealInstr.evalWord (RealInstr.xWord (w i) zero spare) (rebitWithWorkspace w phase blank ψ) =
      rebitWithWorkspace w phase blank ((Instr.x i).apply ψ) := by
  have hSupports (x : Qubits m) (hx : x zero = true) : rebitWithWorkspace w phase blank ψ x = 0 := by
    have hNo : ¬ ∀ j ∈ blank, x j = false :=
      fun h => (by decide : true ≠ false) (hx.symm.trans (h zero hZero))
    simp only [rebitWithWorkspace, if_neg hNo]
  have hIz : w i ≠ zero := fun h => hBlank (h ▸ hZero)
  rw [RealInstr.xWord_apply_clean _ _ _ hIz hi hza _ hSupports]
  funext x
  rw [rebitWithWorkspace_update_data w phase blank i hPhase hBlank, rebitWithWorkspace]
  congr 1
  cases hData : x (w i) <;>
    simp [Instr.apply, apply1, xMat, realifyState, hData]

private theorem apply_sMat_point {n : ℕ} (i : Fin n) (ψ : QState n) (x : Bits n) :
    apply1 sMat i ψ x = if x i then Complex.I * ψ x else ψ x := by
  unfold apply1
  rw [Finset.sum_eq_single (x i)]
  · simp [sMat, Function.update_eq_self]
  · intro b _ hb
    simp [sMat, Ne.symm hb]
  · simp

/-- Multiplying the complex amplitude by i becomes a controlled signed swap of the
phase wire. The data wire supplies the control of the S gate. -/
theorem rebitWithWorkspace_s {n m : ℕ} (w : Fin n ↪ Fin m) (phase spare : Fin m)
    (blank : Finset (Fin m)) (i : Fin n) (hWire : ∀ j, w j ≠ phase) (hBlank : phase ∉ blank)
    (hi : w i ≠ spare) (hp : phase ≠ spare) (ψ : QState n) :
    RealInstr.evalWord (RealInstr.czWord (w i) phase spare ++ RealInstr.cxWord (w i) phase spare)
      (rebitWithWorkspace w phase blank ψ) = rebitWithWorkspace w phase blank ((Instr.s i).apply ψ) := by
  simp only [RealInstr.evalWord_append, RealInstr.cxWord_apply _ _ _ (hWire i) hi hp,
    RealInstr.czWord_apply _ _ _ hi hp]
  funext x
  simp only [Function.update_self, Function.update_of_ne (hWire i),
    rebitWithWorkspace_update_phase w phase blank hWire hBlank]
  rw [rebitWithWorkspace]
  by_cases h : ∀ j ∈ blank, x j = false
  · simp only [if_pos h]
    change _ = realifyState (apply1 sMat i ψ) (x ∘ w, x phase)
    cases hData : x (w i) <;> cases x phase <;>
      simp [hData, apply_sMat_point, realifyState, Complex.mul_re, Complex.mul_im, Function.comp_def]
  · simp [h]

end QSampVerif
