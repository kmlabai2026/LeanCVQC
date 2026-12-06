import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderReconstructedLow

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Tape (v : ℕ) := ∀ k : Fin (14*10),
  (Fin ((nativeUseLayerGroup k).width v) → ZMod 2) ×
    (Fin ((nativeUseLayerGroup k).width v) → ZMod 2)

/-- A hit on either checked trap of an original effective Bell cut
annihilates the literal accepted reconstructed row, with arbitrary
coherent passive amplitudes and any ciphertext continuation. -/
theorem originalDecoderReconstructedRows_trapZero {v ambient : ℕ} {R O : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (bad : Fin 14) (u : Tape v) (syn : SyndromeRegisters (Pad (Positions v)))
    (η : R → ℂ) (G : Matrix O (OriginalDecoderPadReference v R) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (j : Fin 11 × Fin 2)
    (hTrap : ¬ (oneBadReadSupport v split bad u syn
        (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) (.inr j)).map π.symm.toEmbedding ⊆
      (oneBadReadBasis (split := split) (bad := bad) (.inr j)).unchecked) :
    originalDecoderLiteralClearDensity π cap F decoded (originalDecoderAbsolutePauliTape d)
      (originalDecoderReconstructedRows π bad syn η) G = 0 := by
  rw [originalDecoderReconstructedRows_formula,originalDecoderLiteralClearDensity_refMatrix]
  exact originalDecoderLiteralClearDensity_oneBad_trapZero π cap F decoded (originalDecoderAbsolutePauliTape d)
    split bad u syn (originalDecoderEncodedLogicalInput (decodedPhaseInput η)) _ hWidth j hTrap

end QSampVerif.TriorthogonalCCZ
