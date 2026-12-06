import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalSelectedReference

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation MBQCPadWord
open scoped Matrix Classical Kronecker

noncomputable section

private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev Basis (I S : Type*) := (I → Bool) × S

/-- The physical terminal ciphertext with its source Fourier phase
absorbed, before the discarded terminal rows are refined. -/
def graphTerminalChargedMatrix {I S O : Type*} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (τ : I → ZMod 4) (G : Matrix O (Basis I S) ℂ) (f : I → MBQCOriginalKeyCharacter) : Matrix O (Basis I S) ℂ :=
  let U := mbqcOriginalTerminalCharacterGauge (S := S) f
  let c := ∏ i, equatorCharacter (f i).1 (-(τ i).val)
  c • (G * U)

/-- The physical discarded-row refinement uses the same rectangular
terminal operator for each selected pad and private decoded record. -/
theorem mbqcOriginalTerminalSelectedOperator_slice {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (e : A ↪ I) (τ : I → ZMod 4) (G : Matrix O (Basis I S) ℂ)
    (f : I → MBQCOriginalKeyCharacter) (z : Drop e → Bool) :
    let _ : Fintype (Drop e) := Fintype.ofFinite _
    let _ : DecidableEq (Drop e) := Classical.decEq _
    let _ : DecidableEq (Drop e → Bool) := Classical.decEq _
    let _ : DecidableEq (Basis A S) := Classical.decEq _
    let E := mbqcOriginalTerminalSelectionBasis e S
    mbqcOriginalTerminalSelectedOperator e τ G f z =
      discardedResourceResidual ((graphTerminalChargedMatrix τ G f).submatrix id E.symm) z := rfl


end

end QSampVerif
