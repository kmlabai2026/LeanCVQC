import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderGoodEnsemble
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderReconstructedLow

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 1800
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Word (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))
private abbrev InactiveKeys (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev InactiveReports (v : ℕ) := OriginalDecoderInactiveSlot → Report v

/-- The older keys on the original decoder output when the common final
live key is held fixed and all retired packet keys vary. -/
private noncomputable def old {v : ℕ} (π : Equiv.Perm (Positions v)) (b : Fin 11 → BellLabel)
    (k : RegisterKeys v 3) (r : InactiveKeys v) : OriginalDecoderOutsidePads v :=
  (originalDecoderFinalActivePadTape π b).symm (r,k)

private theorem originalDecoderWeightedInactiveAverage {v : ℕ} {R : Type} {O : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v)) (b : Fin 11 → BellLabel)
    (k : RegisterKeys v 3) (η : R → ℂ) (G : Matrix O (OriginalDecoderPadReference v R) ℂ)
    (raw : Fin 11 → BellRecord v) (o : OriginalDecoderOutsidePads v) :
    let E := originalDecoderActiveBasis v R
    let H (a : InactiveReports v) := discardedResourceResidual (G.submatrix id E.symm) a
    (Fintype.card (InactiveKeys v) : ℂ)⁻¹ • ∑ r : InactiveKeys v,
      (↑(originalDecoderCleanWeight π (old π b k r) b raw) : ℂ) •
        amplitudeDensity (G *ᵥ originalDecoderMagicColumn π (old π b k r) b η) =
      (↑(originalDecoderCleanWeight π o b raw) : ℂ) •
        ∑ a : InactiveReports v, H a * amplitudeDensity (originalDecoderLiveMagicColumn π k η) * (H a)ᴴ := by
  intro E H
  have h (r : InactiveKeys v) : originalDecoderCleanWeight π (old π b k r) b raw =
      originalDecoderCleanWeight π o b raw := originalDecoderCleanWeight_outside π _ _ b raw
  simp only [h,syndromeDecoderDensity_mulVec,← Finset.smul_sum]
  rw [smul_comm]
  exact congrArg ((↑(originalDecoderCleanWeight π o b raw) : ℂ) • ·)
    (originalDecoderMagicColumn_inactiveAverage π b k η G)

/-- A low-weight all-good decoder component leaves the exact original
live padded magic triple under the same common ciphertext continuation. -/
theorem originalDecoderLiteralClearDensity_lowWeight_retire {v ambient : ℕ} {R : Type} {O : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (q : ℕ → Word v × Word v) (k : RegisterKeys v 3) (η : R → ℂ)
    (G : Matrix O (OriginalDecoderPadReference v R) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (he : ∀ j, (MeasurementBasis.x.flipSupport (originalDecoderHistoryPads q j).1).card < 3^v)
    (hf : ∀ j, (MeasurementBasis.z.flipSupport (originalDecoderHistoryPads q j).2).card < 3^v) :
    let raw (j : Fin 11) := originalDecoderClippedBell v cap (F.raw j.val)
    let e j := (originalDecoderHistoryPads q j).1
    let f j := (originalDecoderHistoryPads q j).2
    let P (r : InactiveKeys v) := originalDecoderRetainedPad π (old π decoded k r) (1 : Matrix R R ℂ)
    let ψ := originalDecoderEncodedLogicalInput (v := v) (decodedPhaseInput η)
    let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ψ
    let E := originalDecoderActiveBasis v R
    let H (a : InactiveReports v) := discardedResourceResidual (G.submatrix id E.symm) a
    let o : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩)
    (Fintype.card (InactiveKeys v) : ℂ)⁻¹ • ∑ r : InactiveKeys v,
      (Fintype.card (Fin 11 → Word v) : ℂ) • originalDecoderLiteralClearDensity π cap F decoded q φ (G*P r) =
      if bellPairHistoryPasses v 11 π e f then
        (↑(originalDecoderCleanWeight π o decoded raw) : ℂ) •
          ∑ a : InactiveReports v, H a * amplitudeDensity (originalDecoderLiveMagicColumn π k η) * (H a)ᴴ
      else 0 := by
  intro raw e f P ψ φ E H o
  have hLowRet (r : InactiveKeys v) := originalDecoderLiteralClearDensity_lowWeight_magic π cap F decoded q
    (old π decoded k r) η G hWidth he hf
  dsimp only at hLowRet
  simp only [P,φ,ψ,hLowRet]
  by_cases hb : bellPairHistoryPasses v 11 π e f
  · simp only [e,f,hb,if_true] at *
    exact originalDecoderWeightedInactiveAverage π decoded k η G raw o
  · simp only [e,f,hb,if_false,Finset.sum_const_zero,smul_zero] at *

/-- Every effective-low one-bad decoder component has exactly the
same accepted physical magic triple after averaging the retired keys.
Its raw-dependent outer Pauli remains on the actual ciphertext side. -/
theorem originalDecoderReconstructedRows_lowWeight_retire {v ambient : ℕ} {R : Type} {O : Type*}
    [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (q : OriginalDecoderPauliTape v) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (k : RegisterKeys v 3) (η : R → ℂ) (G : Matrix O (OriginalDecoderPadReference v R) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (hLow : effectiveDecoderLowWeight v bad syn (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape q))) :
    let raw (j : Fin 11) := originalDecoderClippedBell v cap (F.raw j.val)
    let pads := originalDecoderHistoryPads (originalDecoderAbsolutePauliTape q)
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).2
    let P (r : InactiveKeys v) := originalDecoderRetainedPad π (old π decoded k r) (1 : Matrix R R ℂ)
    let U := originalDecoderRetainedPauli (Ref := R) (originalDecoderReconstructedOutsidePauli bad syn)
    let E := originalDecoderActiveBasis v R
    let H (a : InactiveReports v) := discardedResourceResidual ((G*U).submatrix id E.symm) a
    let o : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩)
    (Fintype.card (InactiveKeys v) : ℂ)⁻¹ • ∑ r : InactiveKeys v,
      (Fintype.card (Fin 11 → Word v) : ℂ) • originalDecoderLiteralClearDensity π cap F decoded
        (originalDecoderAbsolutePauliTape q) (originalDecoderReconstructedRows π bad syn η) (G*P r) =
      if bellPairHistoryPasses v 11 π e f then
        (↑(originalDecoderCleanWeight π o decoded raw) : ℂ) •
          ∑ a : InactiveReports v, H a * amplitudeDensity (originalDecoderLiveMagicColumn π k η) * (H a)ᴴ
      else 0 := by
  intro raw pads e f P U E H o
  have hLowRet (r : InactiveKeys v) := originalDecoderReconstructedRows_lowWeight_magic π cap F decoded q bad syn
    (old π decoded k r) η G hWidth hLow
  dsimp only at hLowRet
  simp only [P,hLowRet]
  by_cases hb : bellPairHistoryPasses v 11 π e f
  · simp only [e,f,pads,hb,if_true] at *
    exact originalDecoderWeightedInactiveAverage π decoded k η (G*U) raw o
  · simp only [e,f,pads,hb,if_false,Finset.sum_const_zero,smul_zero] at *

end QSampVerif.TriorthogonalCCZ
