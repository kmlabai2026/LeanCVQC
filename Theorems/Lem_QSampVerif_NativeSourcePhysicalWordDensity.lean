import Theorems.Lem_QSampVerif_NativeSourcePhysicalPhasePaths
import Theorems.Lem_QSampVerif_NativeSourceFixedDensityAdvice

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 5000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- The definite local mode (real, ideal, or polarized) at a
nonchallenged retained position gives one linear density transform
before the original reserved second response. -/
noncomputable def nativeSourcePhysicalModeDensity {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (k : ℕ) → RoundStep (nativeSourceWidth n k))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (k : ℕ) (mode : SourcePhysicalPhaseMode) :
    NativeSourcePublicState n k →ₗ[ℝ] NativeSourcePublicState n (k+1) :=
  sourceHybridPhaseTerm
    (nativeSourcePublicTransform S κ L first next (fun k h => {choose k h with ideal := false}) k)
    (nativeSourcePublicTransform S κ L first next (fun k h => {choose k h with ideal := true}) k)
    (fun f z => (nativeSourcePolarizedTransformComplex S κ L first next choose k f z).restrictScalars ℝ) mode

theorem nativeSourceKetDensity_physicalModeDensity {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (k : ℕ) → RoundStep (nativeSourceWidth n k))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (k : ℕ) (mode : SourcePhysicalPhaseMode)
    (x : NativeSourceKetHistory n k) :
    nativeSourceKetDensity n (k+1) (nativeSourcePhysicalModeKet k S κ L (first k) (next k) (choose k) mode x) =
      nativeSourcePhysicalModeDensity S κ L first next choose k mode (nativeSourceKetDensity n k x) := by
  rcases mode with b | ⟨f,z⟩
  · cases b
    · exact nativeSourceKetDensity_preparation k S κ L first next (fun i h => {choose i h with ideal := true}) x
    · exact nativeSourceKetDensity_preparation k S κ L first next (fun i h => {choose i h with ideal := false}) x
  · exact nativeSourceKetDensity_phase k S κ L first next choose f z x

/-- The complete word value is the original adaptive source observable
with the physical selected word at its literal cut. This separates the
verified selected cutoff from the independently sampled preceding and
following native modes. -/
theorem nativeSourceWindowPhysicalWordValue_density
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ψ : QState P.n)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (reference : Question 9) (axes : ℕ → SourceAxisRequest)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (i : Fin windows.before.length) (mode : Fin windows.before.length → SourcePhysicalPhaseMode)
    (word : PublicSourceResidualWord) (q : Question 9) :
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor (fun k _ => axes k)
    let D (j : Fin windows.before.length) := nativeSourcePhysicalModeDensity S κ L first next choose j.val (mode j)
    let test := nativeSourceWordPublicTransform i.val S κ L (first i.val) (next i.val) (anchor i.val) (axes i.val) word q
    nativeSourceWindowPhysicalWordValue P S κ L ψ windows anchor decode request reference axes effect i mode word q =
      nativeSourceHistoryObservable P.n windows.before.length effect
        (nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request (Function.update D i test)) := by
  intro first next choose D test
  let K (j : Fin windows.before.length) := nativeSourcePhysicalModeKet j.val S κ L (first j.val) (next j.val)
    (choose j.val) (mode j)
  let selected := nativeSourceWordKetStep i.val S κ L (first i.val) (next i.val) (anchor i.val) (axes i.val) word q
  let K' := Function.update K i selected
  let D' := Function.update D i test
  change nativeSourceHistoryObservable P.n windows.before.length effect
    (nativeSourceKetDensity P.n windows.before.length (nativeSourceWindowKetPaths P S κ L windows anchor decode request ψ K')) = _
  have hRefine (j : Fin windows.before.length) (x : NativeSourceKetHistory P.n j.val) :
      nativeSourceKetDensity P.n (j.val+1) (K' j x) = D' j (nativeSourceKetDensity P.n j.val x) := by
    by_cases h : j = i
    · subst j
      simp only [K',D',Function.update_self]
      exact nativeSourceKetDensity_word i.val S κ L (first i.val) (next i.val) (anchor i.val) (axes i.val) word q x
    · simp only [K',D',Function.update_of_ne h]
      exact nativeSourceKetDensity_physicalModeDensity S κ L first next choose j.val (mode j) x
  rw [nativeSourceWindowKetPaths_density P S κ L windows anchor decode request ψ K' D' hRefine]

end QSampVerif.HNTest.NativeLabel
