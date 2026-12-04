import Theorems.Lem_QSampVerif_NativeSourceSelectedWordPaths

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8900

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix ComplexOrder

/-- Every nonchallenged retained choice has its original raw path
refinement. The choice selects the real, ideal, or physical phase
preparation at the same live location. -/
noncomputable def nativeSourcePhysicalModeKet {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k))
    (choose : List NativeSourcePublicRecord → NativeSourceChoice) (mode : SourcePhysicalPhaseMode) :
    NativeSourceKetHistory n k →ₗ[ℝ] NativeSourceKetHistory n (k+1) :=
  sourceHybridPhaseTerm
    (nativeSourcePreparationKetStep k S κ L first next (fun h => {choose h with ideal := false}))
    (nativeSourcePreparationKetStep k S κ L first next (fun h => {choose h with ideal := true}))
    (nativeSourcePhaseKetStep k S κ L first next choose) mode

theorem nativeSourceKetDensity_physicalMode {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (mode : SourcePhysicalPhaseMode)
    (x : NativeSourceKetHistory n k) :
    nativeSourceKetDensity n (k+1) (nativeSourcePhysicalModeKet k S κ L (first k) (next k) (choose k) mode x) =
      sourceHybridPhaseTerm
        (nativeSourcePublicTransformComplex S κ L first next (fun i h => {choose i h with ideal := false}) k)
        (nativeSourcePublicTransformComplex S κ L first next (fun i h => {choose i h with ideal := true}) k)
        (nativeSourcePolarizedTransformComplex S κ L first next choose k) mode
        (nativeSourceKetDensity n k x) := by
  rcases mode with b | ⟨f,z⟩
  · cases b
    · exact nativeSourceKetDensity_preparation k S κ L first next (fun i h => {choose i h with ideal := true}) x
    · exact nativeSourceKetDensity_preparation k S κ L first next (fun i h => {choose i h with ideal := false}) x
  · exact nativeSourceKetDensity_phase k S κ L first next choose f z x

/-- The signed score reads this complete chronological branch for
each physical word and each selected encrypted question. -/
noncomputable def nativeSourceWindowPhysicalWordValue
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ψ : QState P.n)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (reference : Question 9) (axes : ℕ → SourceAxisRequest)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (i : Fin windows.before.length) (mode : Fin windows.before.length → SourcePhysicalPhaseMode)
    (word : PublicSourceResidualWord) (q : Question 9) : ℝ :=
  let first := nativeOriginalRetainedStep P windows false
  let next := nativeOriginalRetainedStep P windows true
  let choose := nativeWindowChoice reference decode anchor (fun k _ => axes k)
  let paths (j : Fin windows.before.length) := nativeSourcePhysicalModeKet j.val S κ L (first j.val) (next j.val) (choose j.val) (mode j)
  let test := nativeSourceWordKetStep i.val S κ L (first i.val) (next i.val) (anchor i.val) (axes i.val) word q
  nativeSourceHistoryObservable P.n windows.before.length effect
    (nativeSourceKetDensity P.n windows.before.length
      (nativeSourceWindowKetPaths P S κ L windows anchor decode request ψ (Function.update paths i test)))

/-- The exact selected complex experiment used in the stopped switch
has one signed physical word score evaluated against complete
unnormalized original ket histories with their actual chronology. -/
theorem nativeSourceWindows_physicalResidual_norm_eq_ketScore
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ψ : QState P.n)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (reference : Question 9) (axes : ℕ → SourceAxisRequest)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hEffect : ∀ log, (effect log).IsHermitian)
    (A : Finset (Fin windows.before.length)) (i : Fin windows.before.length)
    (realOutside : Fin windows.before.length → Bool) (mode : ↥(A.erase i) → SourcePhysicalPhaseMode) :
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor (fun k _ => axes k)
    let R (j : Fin windows.before.length) :=
      nativeSourcePublicTransformComplex S κ L first next (fun k h => {choose k h with ideal := false}) j.val
    let I (j : Fin windows.before.length) :=
      nativeSourcePublicTransformComplex S κ L first next (fun k h => {choose k h with ideal := true}) j.val
    let phase (j : Fin windows.before.length) := nativeSourcePolarizedTransformComplex S κ L first next choose j.val
    let outside (j : Fin windows.before.length) := if realOutside j then R j else I j
    let residual := nativeSourceResidualTransformComplex S κ L first next choose i.val
    let T := fun j => if h : j ∈ A.erase i then
      sourceHybridPhaseTerm (R j) (I j) (phase j) (mode ⟨j,h⟩) else Function.update outside i residual j
    let fixedMode (j : Fin windows.before.length) : SourcePhysicalPhaseMode :=
      if h : j ∈ A.erase i then mode ⟨j,h⟩ else .inl (realOutside j)
    let paths (j : Fin windows.before.length) :=
      nativeSourcePhysicalModeKet j.val S κ L (first j.val) (next j.val) (choose j.val) (fixedMode j)
    let test (word : PublicSourceResidualWord) (q : Question 9) :=
      nativeSourceWordKetStep i.val S κ L (first i.val) (next i.val) (anchor i.val) (axes i.val) word q
    let Y (word : PublicSourceResidualWord) (q : Question 9) :=
      nativeSourceHistoryObservable P.n windows.before.length effect
        (nativeSourceKetDensity P.n windows.before.length
          (nativeSourceWindowKetPaths P S κ L windows anchor decode request ψ (Function.update paths i (test word q))))
    ‖nativeSourceHistoryObservableComplex P.n windows.before.length effect
      (nativeSourceOriginalWindowsComplex P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request T)‖ =
      |publicSourceResidualScore Y (axes i.val) reference| := by
  intro first next choose R I phase outside residual T fixedMode paths test Y
  let N := windows.before.length
  let ρ := Matrix.vecMulVec ψ (star ψ)
  let finish := nativeSourceHistoryObservable P.n N effect
  let K (j : Fin N) :=
    if h : j ∈ A.erase i then sourceHybridPhaseTerm (R j) (I j) (phase j) (mode ⟨j,h⟩) else outside j
  have hHermitian : ρ.IsHermitian := (Matrix.posSemidef_vecMulVec_self_star ψ).isHermitian
  have hScore := nativeSourceWindows_physicalResidual_norm_eq_abs P S κ L ρ hHermitian
    windows anchor decode request reference (fun k _ => axes k) effect hEffect A i realOutside mode
  change ‖nativeSourceHistoryObservableComplex P.n N effect
    (nativeSourceOriginalWindowsComplex P S κ L ρ windows anchor decode request T)‖ =
      |finish (nativeSourceOriginalWindows P S κ L ρ windows anchor decode request
        (Function.update (fun j => (K j).restrictScalars ℝ) i (nativeSourceResidualTransform S κ L first next choose i.val)))| at hScore
  rw [hScore]
  have hPaths (j : Fin N) (x : NativeSourceKetHistory P.n j.val) :
      nativeSourceKetDensity P.n (j.val+1) (paths j x) =
        (K j).restrictScalars ℝ (nativeSourceKetDensity P.n j.val x) := by
    have h := nativeSourceKetDensity_physicalMode j.val S κ L first next choose (fixedMode j) x
    have hMode : sourceHybridPhaseTerm (R j) (I j) (phase j) (fixedMode j) = K j := by
      unfold K fixedMode
      split
      · rfl
      · rfl
    rw [hMode] at h
    exact h
  exact congrArg abs (nativeSourceOriginalWindows_selected_wordPaths P S κ L ψ windows anchor decode request
    (fun j => (K j).restrictScalars ℝ) paths hPaths axes reference i finish)

end QSampVerif.HNTest.NativeLabel
