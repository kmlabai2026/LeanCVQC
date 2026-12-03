import Theorems.Lem_QSampVerif_CCZNativeBoundaryPadMatrices
import Theorems.Lem_QSampVerif_CCZNativeOutputFrameTransport

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode
open scoped Matrix Kronecker Classical

/-- The surviving raw working pad immediately after the measured packets
were removed and before the branch's decoded frames are absorbed. -/
noncomputable def nativeUseRoutedWorkingKeys {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord) (s : Fin 10) :
    RegisterKeys v (nativeUseWorkingCount s.succ) :=
  fun i => nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p)
    (nativeUseLayerGroup s) (nativeUseWorkingRoutedSlot tr s i)

/-- The just retired lower pads and all earlier ones are carried through
the raw matrix before applying the newly decoded corrections. -/
noncomputable def nativeUseRoutedLowerKeys {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord) (s : Fin 10) :
    RegisterKeys v (nativeUseLowerCount s.succ) :=
  fun i => nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p)
    (nativeUseLayerGroup s) (nativeUseLowerSlot tr i)

/-- The native cut's full surviving pad prior to its decoded clear
correction, retaining unopened resources and all private memory. -/
noncomputable def nativeUseRawOutputPadMatrix {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord) (s : Fin 10)
    (Y : Matrix Ref Ref ℂ) :
    Matrix (NativeUseRegister v split tr s.succ Ref) (NativeUseRegister v split tr s.succ Ref) ℂ :=
  packetBankPadMatrix π (nativeUseRoutedWorkingKeys split tr π p b s) ⊗ₖ
    (nativeUseResourceTailPadMatrix v split tr π p s.succ (10-(s.succ : ℕ)) ⊗ₖ
      (packetBankPadMatrix π (nativeUseRoutedLowerKeys split tr π p b s) ⊗ₖ Y))

set_option maxHeartbeats 300000 in
/-- The actual original key table after each native group absorbs the fixed
clear correction on both banks, up to one global sign. -/
theorem nativeUseRawOutputPadMatrix_absorb {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord) (s : Fin 10)
    (Y : Matrix Ref Ref ℂ) :
    let P₀ := nativeUseRawOutputPadMatrix (Ref := Ref) v split tr π p b s Y
    let P₁ := nativeUseBoundaryPadMatrix (Ref := Ref) v split tr π p b s.succ Y
    let F := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s
    ∃ phase : ZMod 2, P₀ = PauliBinary.sign phase • (P₁ * Fᴴ) := by
  let work := nativeUseRoutedWorkingKeys split tr π p b s
  let lower := nativeUseRoutedLowerKeys split tr π p b s
  let f := nativeUseWorkingFrame split tr b s
  let g := nativeUseLowerFrame split tr b s
  let X := nativeUseResourceTailPadMatrix v split tr π p s.succ (10-(s.succ : ℕ))
  let sp := ∑ i, (work i).z ⬝ᵥ logicalPhysicalMask π (f i).1
  let sq := ∑ j, (lower j).z ⬝ᵥ logicalPhysicalMask π (g j).1
  have hw : (fun i => absorbLogicalFrame π (work i) (f i).1 (f i).2) =
      nativeUseBoundaryWorkingKeys split tr π p b s.succ := by
    funext i
    unfold nativeUseBoundaryWorkingKeys
    rw [nativeUseBoundaryKeys_after_report]
    exact (nativeUseWorkingFrame_at_key split tr π b s _ i).symm
  have hl : (fun j => absorbLogicalFrame π (lower j) (g j).1 (g j).2) =
      nativeUseBoundaryLowerKeys split tr π p b s.succ := by
    funext j
    unfold nativeUseBoundaryLowerKeys
    rw [nativeUseBoundaryKeys_after_report]
    exact (nativeUseLowerFrame_at_key split tr π b s _ j).symm
  refine ⟨sp+sq,?_⟩
  have h := packetBanks_absorbLogicalFrames
    (A := NativeUseResourceTail v split tr s.succ (10-(s.succ : ℕ))) (B := Ref)
    (I := Fin (nativeUseWorkingCount s.succ)) (J := Fin (nativeUseLowerCount s.succ)) (v := v)
    π work lower f g X Y
  dsimp only at h
  rw [hw, hl] at h
  exact h

end QSampVerif.CCZInjection
