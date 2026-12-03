import Theorems.Lem_QSampVerif_SourceSwitchCoefficients

set_option autoImplicit false
set_option maxRecDepth 5800
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- The finite switched-window budget uses the physical bound once per
chosen site and the absolute family coefficients at the remaining sites. -/
theorem nativeSourceWindows_familySwitch_uniform_abs_le
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (subsets : Finset (Finset (Fin windows.before.length)))
    (realOutside : Finset (Fin windows.before.length) → Fin windows.before.length → Bool)
    (finish : Finset (Fin windows.before.length) → NativeSourcePublicState P.n windows.before.length →ₗ[ℝ] ℝ)
    (bound : ℝ) (hBound : 0 ≤ bound) :
    let F A := (finish A).compMultilinearMap (nativeSourceOriginalWindows P S κ L ρ windows anchor decode request)
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor axes
    let R (i : Fin windows.before.length) :=
      nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := false}) i.val
    let I (i : Fin windows.before.length) :=
      nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) i.val
    let family (i : Fin windows.before.length) := nativeSourceFamilyTransform S κ L first next choose i.val
    let residual (i : Fin windows.before.length) := nativeSourceResidualTransform S κ L first next choose i.val
    let outside A (i : Fin windows.before.length) := if realOutside A i then R i else I i
    (∀ A ∈ subsets, ∀ i ∈ A, ∀ mode : ↥(A.erase i) → Bool ⊕ SourceDefectFamily,
      |F A (fun j => if h : j ∈ A.erase i then Sum.elim (fun b => if b then R j else I j) (family j) (mode ⟨j,h⟩)
        else Function.update (outside A) i (residual i) j)| ≤ bound) →
    |(∑ A ∈ subsets, F A (A.piecewise (fun i => R i - I i) (outside A))) -
      ∑ A ∈ subsets, ∑ mode : (↥A → SourceDefectFamily), (∏ i : ↥A, sourceDefectCoefficient (mode i)) •
        F A (fun i => if h : i ∈ A then family i (mode ⟨i,h⟩) else outside A i)| ≤
      ∑ A ∈ subsets, ∑ _ ∈ A, (63 : ℝ)^(A.card-1) * bound := by
  intro F first next choose R I family residual outside hTerm
  let cost (A : Finset (Fin windows.before.length)) (_ : Fin windows.before.length) := (63 : ℝ)^(A.card-1) * bound
  exact nativeSourceWindows_familySwitch_abs_le P S κ L ρ windows anchor decode request reference axes
    subsets realOutside finish cost fun A hA i hi =>
      sourceSelectedResidual_abs_le (F A) A i hi R I (outside A) family (residual i) bound hBound (hTerm A hA i hi)

end QSampVerif.HNTest.NativeLabel
