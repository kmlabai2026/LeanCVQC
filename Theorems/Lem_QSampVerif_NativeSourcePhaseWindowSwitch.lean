import Theorems.Lem_QSampVerif_SourceComplexHybridPhase

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 9500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- The stopped native window switch takes exact physical comparisons
with one selected residual and local phases at other signed calls.
Their cost is counted by selected locations, with the same original
history-dependent observable on both sides. -/
theorem nativeSourceWindows_familySwitch_phased_abs_le
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (subsets : Finset (Finset (Fin windows.before.length)))
    (realOutside : Finset (Fin windows.before.length) → Fin windows.before.length → Bool)
    (effect : Finset (Fin windows.before.length) → List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (bound : ℝ) (hBound : 0 ≤ bound) :
    let F A := (nativeSourceHistoryObservable P.n windows.before.length (effect A)).compMultilinearMap
      (nativeSourceOriginalWindows P S κ L ρ windows anchor decode request)
    let FC A := (nativeSourceHistoryObservableComplex P.n windows.before.length (effect A)).compMultilinearMap
      (nativeSourceOriginalWindowsComplex P S κ L ρ windows anchor decode request)
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor axes
    let R (i : Fin windows.before.length) :=
      nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := false}) i.val
    let I (i : Fin windows.before.length) :=
      nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) i.val
    let RC (i : Fin windows.before.length) :=
      nativeSourcePublicTransformComplex S κ L first next (fun j h => {choose j h with ideal := false}) i.val
    let IC (i : Fin windows.before.length) :=
      nativeSourcePublicTransformComplex S κ L first next (fun j h => {choose j h with ideal := true}) i.val
    let family (i : Fin windows.before.length) := nativeSourceFamilyTransform S κ L first next choose i.val
    let phase (i : Fin windows.before.length) := nativeSourcePolarizedTransformComplex S κ L first next choose i.val
    let residual (i : Fin windows.before.length) := nativeSourceResidualTransformComplex S κ L first next choose i.val
    let outside A (i : Fin windows.before.length) := if realOutside A i then R i else I i
    let outsideC A (i : Fin windows.before.length) := if realOutside A i then RC i else IC i
    (∀ A ∈ subsets, ∀ i ∈ A, ∀ mode : ↥(A.erase i) → SourcePhysicalPhaseMode,
      ‖FC A (fun j => if h : j ∈ A.erase i then sourceHybridPhaseTerm (RC j) (IC j) (phase j) (mode ⟨j,h⟩)
        else Function.update (outsideC A) i (residual i) j)‖ ≤ bound) →
    |(∑ A ∈ subsets, F A (A.piecewise (fun i => R i - I i) (outside A))) -
      ∑ A ∈ subsets, ∑ mode : (↥A → SourceDefectFamily), (∏ i : ↥A, sourceDefectCoefficient (mode i)) •
        F A (fun i => if h : i ∈ A then family i (mode ⟨i,h⟩) else outside A i)| ≤
      ∑ A ∈ subsets, ∑ _ ∈ A, (252 : ℝ)^(A.card-1) * bound := by
  intro F FC first next choose R I RC IC family phase residual outside outsideC hTest
  let N := windows.before.length
  let X (i : Fin N) := NativeSourcePublicState P.n i.val →ₗ[ℂ] NativeSourcePublicState P.n (i.val+1)
  let Xr (i : Fin N) := NativeSourcePublicState P.n i.val →ₗ[ℝ] NativeSourcePublicState P.n (i.val+1)
  let switchedC (j : Fin N) := ∑ f : SourceDefectFamily, (sourceDefectCoefficient f : ℂ) • ∑ z : Fin 4, zPhase z • phase j f z
  let switchedR (j : Fin N) := nativeSourceSwitchedTransform S κ L first next choose j.val
  have hSwitch (j : Fin N) : (switchedC j).restrictScalars ℝ = switchedR j := by
    let T (f : SourceDefectFamily) := nativeSourceFamilyTransformComplex S κ L first next choose j.val f
    have hC : ∀ f, (∑ z : Fin 4, zPhase z • phase j f z) = T f :=
      fun f => (nativeSourceFamilyTransform_localPhases (n := P.n) S κ L first next choose j.val f).symm
    simp only [switchedC,hC]
    apply LinearMap.ext
    intro x
    change (∑ f : SourceDefectFamily, (sourceDefectCoefficient f : ℂ) • T f) x = _
    simp only [switchedR,nativeSourceSwitchedTransform,LinearMap.sum_apply,LinearMap.smul_apply]
    rfl
  have hOut (A : Finset (Fin N)) (j : Fin N) : (outsideC A j).restrictScalars ℝ = outside A j := by
    unfold outsideC outside
    split <;> rfl
  have hExact (j : Fin N) : (RC j - IC j).restrictScalars ℝ = R j - I j := rfl
  have hValue (A : Finset (Fin N)) (m : ∀ i : Fin N, X i) :
      (FC A m).re = F A (fun i => (m i).restrictScalars ℝ) := by
    change (nativeSourceHistoryObservableComplex P.n N (effect A)
      (nativeSourceOriginalWindowsComplex P S κ L ρ windows anchor decode request m)).re = _
    rw [nativeSourceHistoryObservableComplex_re,nativeSourceOriginalWindowsComplex_eq_real]
    rfl
  let cost (A : Finset (Fin N)) (_ : Fin N) := (252 : ℝ)^(A.card-1)*bound
  apply nativeSourceWindows_familySwitch_abs_le P S κ L ρ windows anchor decode request reference axes subsets realOutside
    (fun A => nativeSourceHistoryObservable P.n N (effect A)) cost
  intro A hA i hi
  let dc (j : Fin N) := RC j-IC j
  let dr (j : Fin N) := R j-I j
  let Z := Function.update (sourceSwitchPrefix (A.piecewise dc (outsideC A)) (A.piecewise switchedC (outsideC A)) i.val) i (residual i)
  let Zr := Function.update (sourceSwitchPrefix (A.piecewise dr (outside A)) (A.piecewise switchedR (outside A)) i.val) i
    (nativeSourceResidualTransform S κ L first next choose i.val)
  have hZ : (fun j => (Z j).restrictScalars ℝ) = Zr := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Z,Zr,Function.update_self]
      rfl
    · simp only [Z,Zr,Function.update_of_ne hj]
      by_cases hM : j ∈ A
      · simp only [sourceSwitchPrefix,Finset.piecewise_eq_of_mem _ _ _ hM]
        split
        · exact hExact j
        · exact hSwitch j
      · simp only [sourceSwitchPrefix,Finset.piecewise_eq_of_notMem _ _ _ hM]
        split <;> exact hOut A j
  have hComplex := sourceSelectedResidual_localPhases_norm_le (FC A) A i hi RC IC (outsideC A) phase (residual i)
    bound hBound (hTest A hA i hi)
  change |F A Zr| ≤ cost A i
  rw [← hZ,← hValue A Z]
  exact (Complex.abs_re_le_norm _).trans hComplex

end QSampVerif.HNTest.NativeLabel
