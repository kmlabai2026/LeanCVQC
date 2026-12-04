import Theorems.Lem_QSampVerif_NativeSourceChronologyHermitian
import Theorems.Lem_QSampVerif_NativeSourcePhaseWindowSwitch

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- The norm required by the physical phase switch equals the absolute
value of the real original-history score for the same exact selected
residual. The retained calls other than the challenge may be real,
ideal, or any native polarized family. -/
theorem nativeSourceWindows_physicalResidual_norm_eq_abs
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hρ : ρ.IsHermitian) (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hEffect : ∀ log, (effect log).IsHermitian)
    (A : Finset (Fin windows.before.length)) (i : Fin windows.before.length)
    (realOutside : Fin windows.before.length → Bool) (mode : ↥(A.erase i) → SourcePhysicalPhaseMode) :
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor axes
    let R (j : Fin windows.before.length) :=
      nativeSourcePublicTransformComplex S κ L first next (fun k h => {choose k h with ideal := false}) j.val
    let I (j : Fin windows.before.length) :=
      nativeSourcePublicTransformComplex S κ L first next (fun k h => {choose k h with ideal := true}) j.val
    let phase (j : Fin windows.before.length) := nativeSourcePolarizedTransformComplex S κ L first next choose j.val
    let outside (j : Fin windows.before.length) := if realOutside j then R j else I j
    let fixed (j : Fin windows.before.length) := if h : j ∈ A.erase i then
      sourceHybridPhaseTerm (R j) (I j) (phase j) (mode ⟨j,h⟩) else outside j
    let residual := nativeSourceResidualTransformComplex S κ L first next choose i.val
    let T := fun j => if h : j ∈ A.erase i then
      sourceHybridPhaseTerm (R j) (I j) (phase j) (mode ⟨j,h⟩) else Function.update outside i residual j
    let Tr := Function.update (fun j => (fixed j).restrictScalars ℝ) i
      (nativeSourceResidualTransform S κ L first next choose i.val)
    ‖nativeSourceHistoryObservableComplex P.n windows.before.length effect
      (nativeSourceOriginalWindowsComplex P S κ L ρ windows anchor decode request T)‖ =
    |nativeSourceHistoryObservable P.n windows.before.length effect
      (nativeSourceOriginalWindows P S κ L ρ windows anchor decode request Tr)| := by
  intro first next choose R I phase outside fixed residual T Tr
  let N := windows.before.length
  have hR (j : Fin N) (x : NativeSourcePublicState P.n j.val) (hx : ∀ u, (x u).IsHermitian) :
      ∀ u, (R j x u).IsHermitian := nativeSourcePublicTransformComplex_isHermitian S κ L first next _ j.val x hx
  have hI (j : Fin N) (x : NativeSourcePublicState P.n j.val) (hx : ∀ u, (x u).IsHermitian) :
      ∀ u, (I j x u).IsHermitian := nativeSourcePublicTransformComplex_isHermitian S κ L first next _ j.val x hx
  have hTr : (fun j => (T j).restrictScalars ℝ) = Tr := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [T, Tr, Finset.notMem_erase, dite_false, Function.update_self]
      rfl
    · by_cases h : j ∈ A.erase i <;> simp only [T, Tr, fixed, h, dite_true, dite_false, Function.update_of_ne hj]
  have hChron := nativeSourceOriginalWindowsComplex_eq_real P S κ L ρ windows anchor decode request T
  rw [hTr] at hChron
  rw [hChron, nativeSourceHistoryObservableComplex_isReal _ _ _ hEffect, Complex.norm_real, Real.norm_eq_abs]
  apply nativeSourceOriginalWindows_isHermitian _ _ _ _ _ hρ
  intro j x hx
  by_cases hj : j = i
  · subst j
    simp only [Tr, Function.update_self]
    exact nativeSourceResidualTransform_isHermitian S κ L first next choose i.val x hx
  · simp only [Tr, Function.update_of_ne hj]
    change ∀ u, (fixed j x u).IsHermitian
    unfold fixed
    split
    · next h =>
        rcases mode ⟨j,h⟩ with b | ⟨f,z⟩
        · cases b
          · exact hI j x hx
          · exact hR j x hx
        · exact nativeSourcePolarizedTransformComplex_isHermitian S κ L first next choose j.val f z x hx
    · unfold outside
      split
      · exact hR j x hx
      · exact hI j x hx

end QSampVerif.HNTest.NativeLabel
