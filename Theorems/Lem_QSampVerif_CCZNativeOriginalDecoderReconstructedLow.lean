import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderReconstructedRows
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderCompleteDensity

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript Distillation
open scoped Classical Matrix

private abbrev Word (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))

/-- For one fixed complete original decoder Pauli history, its actual
clear reconstructed rows yield the original authenticated magic
column exactly when the effective history passes the trap checks. -/
theorem originalDecoderReconstructedRows_lowWeight_magic {v ambient : ℕ} {R O : Type*}
    [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (q : OriginalDecoderPauliTape v) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (o : OriginalDecoderOutsidePads v) (η : R → ℂ) (G : Matrix O (OriginalDecoderPadReference v R) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (hLow : effectiveDecoderLowWeight v bad syn (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape q))) :
    let raw (j : Fin 11) := originalDecoderClippedBell v cap (F.raw j.val)
    let pads := originalDecoderHistoryPads (originalDecoderAbsolutePauliTape q)
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).2
    let T := originalDecoderRetainedPad π o (1 : Matrix R R ℂ)
    let U := originalDecoderRetainedPauli (Ref := R) (originalDecoderReconstructedOutsidePauli bad syn)
    (Fintype.card (Fin 11 → Word v) : ℂ) • originalDecoderLiteralClearDensity π cap F decoded
        (originalDecoderAbsolutePauliTape q) (originalDecoderReconstructedRows π bad syn η) (G*T) =
      if bellPairHistoryPasses v 11 π e f then
        (↑(originalDecoderCleanWeight π o decoded raw) : ℂ) •
          amplitudeDensity ((G*U) *ᵥ originalDecoderMagicColumn π o decoded η)
      else 0 := by
  intro raw pads e f T U
  rw [originalDecoderReconstructedRows_formula]
  exact originalDecoderLiteralClearDensity_oneBad_lowWeight_magic π cap F decoded
    (originalDecoderAbsolutePauliTape q) bad syn o η G hWidth hLow

end QSampVerif.TriorthogonalCCZ
