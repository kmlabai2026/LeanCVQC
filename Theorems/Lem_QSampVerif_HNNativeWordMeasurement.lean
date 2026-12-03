import Theorems.Lem_QSampVerif_NativeControlledWord
import Theorems.Lem_QSampVerif_CompiledSwitching
import Theorems.Lem_QSampVerif_NativeRoutedLookupBasis
import Definitions.QSampVerif_SteaneEncoderCorrectness

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeControlledGates

noncomputable section

private abbrev scale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private theorem scale_sq : scale * scale = 1 / 2 := by
  rw [← pow_two, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem hadamard_at {m : ℕ} (i : Fin m) (ψ : QState m) (x : Qubits m) :
    (Instr.h i).apply ψ x = scale * ψ (Function.update x i false) +
      answerSign (x i) * scale * ψ (Function.update x i true) := by
  cases h : x i <;> simp [Instr.apply, apply1, hMat, answerSign, h] <;> ring

/-- Read one native observable with a Hadamard probe. The reported control
and shared scratch must start in computational zero. -/
def wordMeasurement {n m : ℕ} (L : ControlledWordLayout n m) (word : List (Instr n)) : Layered m :=
  [[Instr.h L.control]] ++ L.circuit word ++ [[Instr.h L.control]]

theorem wordMeasurement_valid {n m : ℕ} (L : ControlledWordLayout n m) (word : List (Instr n)) :
    ∀ l ∈ wordMeasurement L word, LayerOk l := by
  intro l h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain rfl := List.mem_singleton.mp h
      exact List.pairwise_singleton _ _
    · exact L.circuit_valid word l h
  · obtain rfl := List.mem_singleton.mp h
    exact List.pairwise_singleton _ _

theorem embedRun_update {n m : ℕ} (e : Fin n ↪ Fin m) (w : List (Instr n)) (j : Fin m)
    (hOff : ∀ i, j ≠ e i) (ψ : QState m) (x : Qubits m) (bit : Bool) :
    runLayer (w.map (Steane.embedInstr e)) ψ (Function.update x j bit) =
      runLayer (w.map (Steane.embedInstr e)) (fun y => ψ (Function.update y j bit)) x := by
  let v : Layered n := [w]
  change runLayered (Steane.embedCircuit e v) ψ (Function.update x j bit) =
    runLayered (Steane.embedCircuit e v) (fun y => ψ (Function.update y j bit)) x
  rw [Steane.runEmbedded_apply, Steane.runEmbedded_apply]
  have hRestrict : Function.update x j bit ∘ e = x ∘ e := by
    funext i
    exact Function.update_of_ne (hOff i).symm bit x
  rw [hRestrict]
  congr 2
  funext y
  congr 1
  funext i
  by_cases h : ∃ k, e k = i
  · obtain ⟨k, rfl⟩ := h
    rw [Steane.replaceBits_inside, Function.update_of_ne (hOff k).symm, Steane.replaceBits_inside]
  · rw [Steane.replaceBits_outside _ _ _ _ h]
    by_cases hi : i = j
    · subst i
      simp
    · rw [Function.update_of_ne hi, Function.update_of_ne hi, Steane.replaceBits_outside _ _ _ _ h]

private theorem embedRun_smul {n m : ℕ} (e : Fin n ↪ Fin m) (w : List (Instr n))
    (c : ℂ) (ψ : QState m) (x : Qubits m) :
    runLayer (w.map (Steane.embedInstr e)) (fun y => c * ψ y) x =
      c * runLayer (w.map (Steane.embedInstr e)) ψ x := by
  have h := Steane.runLayered_smul (Steane.embedCircuit e [w]) c ψ
  exact congrFun h x

/-- The recorded branch is exactly the sum/difference of the original vector
and the observable applied to it, divided by two. All other wires remain in
the corresponding spectator sector. -/
theorem wordMeasurement_run {n m : ℕ} (L : ControlledWordLayout n m) (word : List (Instr n))
    (ψ : QState m) (hControl : ∀ x, x L.control = true → ψ x = 0)
    (x : Qubits m) (hScratch : x L.scratch = false) :
    let y := Function.update x L.control false
    let reset := fun z => ψ (Function.update z L.control false)
    runLayered (wordMeasurement L word) ψ x =
      (ψ y + answerSign (x L.control) * runLayer (word.map (Steane.embedInstr L.data)) reset x) / 2 := by
  dsimp only
  let Hψ := (Instr.h L.control).apply ψ
  let C := L.circuit word
  let y₀ := Function.update x L.control false
  let y₁ := Function.update x L.control true
  let reset := fun z => ψ (Function.update z L.control false)
  have hH (y : Qubits m) : Hψ y = scale * reset y := by
    rw [show Hψ y = _ from hadamard_at _ _ _]
    have hz := hControl (Function.update y L.control true) (by simp)
    rw [hz, mul_zero, add_zero]
  have h0 : runLayered C Hψ y₀ = scale * ψ y₀ := by
    have h := L.run word Hψ y₀ (by
      change Function.update x L.control false L.scratch = false
      rw [Function.update_of_ne L.distinct.symm, hScratch])
    change runLayered C Hψ y₀ = _ at h
    rw [h, show y₀ L.control = false from Function.update_self .., if_neg Bool.false_ne_true, hH]
    change scale * ψ (Function.update y₀ L.control false) = _
    rw [show Function.update y₀ L.control false = y₀ from Function.update_idem ..]
  have h1 : runLayered C Hψ y₁ = scale * runLayer (word.map (Steane.embedInstr L.data)) reset x := by
    have h := L.run word Hψ y₁ (by
      change Function.update x L.control true L.scratch = false
      rw [Function.update_of_ne L.distinct.symm, hScratch])
    change runLayered C Hψ y₁ = _ at h
    rw [h, show y₁ L.control = true from Function.update_self .., if_pos rfl, funext hH,
      embedRun_smul, embedRun_update L.data word L.control L.controlOffData]
    have hReset : (fun z => reset (Function.update z L.control true)) = reset := by
      funext z
      unfold reset
      rw [Function.update_idem]
    rw [hReset]
  have hApp (u v : Layered m) (φ : QState m) : runLayered (u ++ v) φ = runLayered v (runLayered u φ) :=
    List.foldl_append ..
  rw [wordMeasurement, hApp, hApp]
  change (Instr.h L.control).apply (runLayered C Hψ) x = _
  rw [hadamard_at]
  change scale * runLayered C Hψ y₀ + answerSign (x L.control) * scale * runLayered C Hψ y₁ = _
  rw [h0, h1]
  linear_combination
    (ψ y₀ + answerSign (x L.control) * runLayer (word.map (Steane.embedInstr L.data)) reset x) * scale_sq

private theorem hadamard_clean_bit {m : ℕ} (u j : Fin m) (h : j ≠ u) (ψ : QState m)
    (hClean : ∀ x, x j = true → ψ x = 0) (x : Qubits m) (hx : x j = true) :
    (Instr.h u).apply ψ x = 0 := by
  rw [hadamard_at, hClean, hClean]
  · ring
  · rwa [Function.update_of_ne h]
  · rwa [Function.update_of_ne h]

theorem wordMeasurement_clean {n m : ℕ} (L : ControlledWordLayout n m) (word : List (Instr n))
    (ψ : QState m) (hScratch : ∀ x, x L.scratch = true → ψ x = 0)
    (x : Qubits m) (hx : x L.scratch = true) : runLayered (wordMeasurement L word) ψ x = 0 := by
  have hApp (u v : Layered m) (φ : QState m) : runLayered (u ++ v) φ = runLayered v (runLayered u φ) :=
    List.foldl_append ..
  rw [wordMeasurement, hApp, hApp]
  change (Instr.h L.control).apply (runLayered (L.circuit word) ((Instr.h L.control).apply ψ)) x = 0
  apply hadamard_clean_bit L.control L.scratch L.distinct.symm _ _ x hx
  intro y hy
  exact L.clean word _ (hadamard_clean_bit L.control L.scratch L.distinct.symm ψ hScratch) y hy

/-- Every unused report bit remains clean through an earlier word readout. -/
theorem wordMeasurement_clean_other {n m : ℕ} (L : ControlledWordLayout n m) (word : List (Instr n))
    (j : Fin m) (hControl : j ≠ L.control) (hOff : ∀ i, j ≠ L.data i) (ψ : QState m)
    (hScratch : ∀ x, x L.scratch = true → ψ x = 0)
    (hReport : ∀ x, x L.control = true → ψ x = 0) (hClean : ∀ x, x j = true → ψ x = 0)
    (x : Qubits m) (hx : x j = true) : runLayered (wordMeasurement L word) ψ x = 0 := by
  by_cases hs : x L.scratch = false
  · rw [wordMeasurement_run L word ψ hReport x hs]
    have hZero : ψ (Function.update x L.control false) = 0 := hClean _ (by rwa [Function.update_of_ne hControl])
    let reset := fun z => ψ (Function.update z L.control false)
    have hLayer : runLayer (word.map (Steane.embedInstr L.data)) reset x = 0 := by
      change runLayered (Steane.embedCircuit L.data [word]) reset x = 0
      rw [Steane.runEmbedded_apply]
      have hFiber : (fun y => reset (Steane.replaceBits L.data x y)) = fun _ => 0 := by
        funext y
        apply hClean
        rw [Function.update_of_ne hControl, Steane.replaceBits_outside _ _ _ _ (fun ⟨i, hi⟩ => hOff i hi.symm)]
        exact hx
      rw [hFiber, Steane.runLayered_zero]
    rw [hZero, hLayer]
    simp
  · exact wordMeasurement_clean L word ψ hScratch x (Bool.eq_true_of_not_eq_false hs)

end

end QSampVerif.HNTest.NativeMeasurement
