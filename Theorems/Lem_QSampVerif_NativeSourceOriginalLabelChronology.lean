import Theorems.Lem_QSampVerif_NativeSourcePhysicalPhasePaths
import Theorems.Lem_QSampVerif_NativeSourceLabelChronology

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- The actual stopped-word observable reads precisely the grouped
source label sectors used by the guarded native terminal circuit. -/
theorem nativeSourceWindowPhysicalWordValue_labels (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ψ : QState P.n)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (reference : Question 9)
    (axes : ℕ → SourceAxisRequest) (effect : List (Qubits 9) → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (i : Fin windows.before.length) (mode : Fin windows.before.length → SourcePhysicalPhaseMode)
    (word : PublicSourceResidualWord) (q : Question 9) :
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor (fun k _ => axes k)
    let paths (j : Fin windows.before.length) := nativeSourcePhysicalModeKet j.val S κ L (first j.val) (next j.val) (choose j.val) (mode j)
    let test := nativeSourceWordKetStep i.val S κ L (first i.val) (next i.val) (anchor i.val) (axes i.val) word q
    let full := nativeSourceWindowKetPaths P S κ L windows anchor decode request ψ (Function.update paths i test)
    nativeSourceWindowPhysicalWordValue P S κ L ψ windows anchor decode request reference axes
        (effect ∘ nativeSourceLabels) i mode word q =
      nativeSourceLabelObservable P.n windows.before.length effect (nativeSourceLabelKetDensity P.n windows.before.length full) := by
  intro first next choose paths test full
  let N := windows.before.length
  let O := nativeSourceLabelObservable P.n N effect
  let X := nativeSourceKetDensity P.n N full
  change nativeSourceHistoryObservable P.n N (effect ∘ nativeSourceLabels) X =
    O (nativeSourceLabelKetDensity P.n N full)
  exact (nativeSourceLabelObservable_transport P.n N effect X).trans
    (congrArg O (nativeSourceLabelKetDensity_eq P.n N full).symm)

end QSampVerif.HNTest.NativeLabel
