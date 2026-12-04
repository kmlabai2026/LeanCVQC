import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalChart

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Classical

/-- With the original pad matrix expressed on the retained row
chart, the joint terminal change of keys preserves every cross term. -/
theorem mbqcOriginalTerminalCross_of_pad {A I S O : Type*} [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (E : A ≃ (I → Bool) × S) (key : I → Key) (aux : Matrix S S ℂ) (old : Matrix A A ℂ)
    (hPad : old = (mbqcOriginalPadBank key aux).submatrix E E)
    (G H : Matrix O A ℂ) (ρ : Matrix A A ℂ) :
    let p := fun i => ((key i).1,downgradePhase (key i).1 (key i).2)
    let τ := fun i => downgradeCommand (key i).1 (key i).2
    let new := mbqcOriginalTerminalBankUndo τ * mbqcOriginalTerminalBankPauli p aux
    (G * old) * ρ * (H * old)ᴴ =
      (G.submatrix id E.symm * new) * (ρ.submatrix E.symm E.symm) * (H.submatrix id E.symm * new)ᴴ := by
  have hF (M : Matrix O A ℂ) : (M * old).submatrix id E.symm =
      M.submatrix id E.symm * mbqcOriginalPadBank key aux := by
    rw [hPad,mbqcPad_mul_reindex]
  rw [← mbqcCross_reindex E (G * old) (H * old) ρ,hF G,hF H]
  exact mbqcOriginalTerminalBank_cross key aux (G.submatrix id E.symm) (H.submatrix id E.symm) (ρ.submatrix E.symm E.symm)

end QSampVerif
