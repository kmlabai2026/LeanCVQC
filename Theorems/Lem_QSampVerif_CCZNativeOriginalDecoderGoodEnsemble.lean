import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderGoodOutput
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderOuterEnsemble
import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeDecoderDensity

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 1100
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev InactiveKeys (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev InactiveReports (v : ℕ) := OriginalDecoderInactiveSlot → Report v

/-- The original clean coefficient depends on the consumed data and
first gadget pads. Both retained pad banks leave its weight unchanged. -/
theorem originalDecoderCleanWeight_outside {v : ℕ} (π : Equiv.Perm (Positions v))
    (o t : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel) (raw : Fin 11 → BellRecord v) :
    originalDecoderCleanWeight π o b raw = originalDecoderCleanWeight π t b raw := by
  unfold originalDecoderCleanWeight
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with hp
  · simp only [decoderFramePrefix_weight_product,originalDecoderRestoreDataKeys_selected]
    apply Finset.prod_congr rfl
    intro j _
    exact authenticatedHadamardScale_receiver_weight v π (p j).1 (p j).2 (o.2 j) (t.2 j) (raw j)
  · rfl

private theorem originalDecoderLiveMagicColumn_pad {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 3) (η : R → ℂ) :
    (packetBankPadMatrix π k ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ
      originalDecoderLiveMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩) η =
        originalDecoderLiveMagicColumn π k η := by
  let ψ (b : Qubits 3) (r : R) := (CCZInjection.magicState (b 0,b 1,b 2) : ℂ) * η r
  have hEncode (p : Equiv.Perm (Positions v)) (t : RegisterKeys v 3) (a : RegisterBasis v 3) (r : R) :
      originalDecoderLiveMagicColumn p t η (a,r) = encodeRegister v 3 p t ψ a r := by
    unfold originalDecoderLiveMagicColumn authenticatedMagicColumn encodeRegister
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    exact mul_assoc _ _ _
  funext ⟨a,r⟩
  rw [matrixTensorIdentity_mulVec,packetBankPadMatrix_mulVec,hEncode]
  have h : (fun x (_ : Unit) => originalDecoderLiveMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩) η (x,r)) =
      fun x (_ : Unit) => encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ x r :=
    funext fun x => funext fun _ => hEncode _ _ x r
  rw [h]
  exact applyRegisterPads_encodeRegister π k (fun b (_ : Unit) => ψ b r) a ()

attribute [local irreducible] originalDecoderActiveBasis originalDecoderRetainedPad
  originalDecoderActivePadTape originalDecoderFinalActivePadTape originalDecoderFinalOutsidePads
  originalDecoderMagicColumn originalDecoderPlainMagicColumn originalDecoderLiveMagicColumn

/-- Average the retired original decoder keys at fixed live keys. The
ciphertext outer operator is the same, and each of its discarded-report
coefficients acts on the ideal retained triple and unchanged reference. -/
theorem originalDecoderMagicColumn_inactiveAverage {v : ℕ} {R : Type} {O : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v)) (b : Fin 11 → BellLabel)
    (k : RegisterKeys v 3) (η : R → ℂ) (G : Matrix O (OriginalDecoderPadReference v R) ℂ) :
    let E := originalDecoderActiveBasis v R
    let H (a : InactiveReports v) := discardedResourceResidual (G.submatrix id E.symm) a
    let ξ (r : InactiveKeys v) := originalDecoderMagicColumn π ((originalDecoderFinalActivePadTape π b).symm (r,k)) b η
    (Fintype.card (InactiveKeys v) : ℂ)⁻¹ • ∑ r : InactiveKeys v, G * amplitudeDensity (ξ r) * Gᴴ =
      ∑ a : InactiveReports v, H a * amplitudeDensity (originalDecoderLiveMagicColumn π k η) * (H a)ᴴ := by
  intro E H ξ
  let ρ := amplitudeDensity (originalDecoderPlainMagicColumn (v := v) η)
  let U (r : InactiveKeys v) := originalDecoderRetainedPad π ((originalDecoderActivePadTape v).symm (r,k))
    (1 : Matrix R R ℂ)
  let P := packetBankPadMatrix π k ⊗ₖ (1 : Matrix R R ℂ)
  have hξ (r : InactiveKeys v) : amplitudeDensity (ξ r) = U r * ρ * (U r)ᴴ := by
    let old := (originalDecoderFinalActivePadTape π b).symm (r,k)
    have hFinal : originalDecoderActivePadTape v (originalDecoderFinalOutsidePads π old b) = (r,k) :=
      (originalDecoderActivePadTape_final π old b).trans (Equiv.apply_symm_apply _ _)
    have hO : originalDecoderFinalOutsidePads π old b = (originalDecoderActivePadTape v).symm (r,k) :=
      (originalDecoderActivePadTape v).injective (hFinal.trans (Equiv.apply_symm_apply _ _).symm)
    have h := originalDecoderMagicColumn_finalPad π old b η
    rw [hO] at h
    change ξ r = U r *ᵥ originalDecoderPlainMagicColumn η at h
    rw [h,syndromeDecoderDensity_mulVec]
  have hTrace : traceExtracted (ρ.submatrix E.symm E.symm) =
      amplitudeDensity (originalDecoderLiveMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩) η) := by
    dsimp only [ρ]
    unfold originalDecoderPlainMagicColumn
    exact originalDecoderDecodedColumn_traceInactive (v := v) (Equiv.refl _) (fun _ => ⟨0,0⟩) η
  have hLive : P * traceExtracted (ρ.submatrix E.symm E.symm) * Pᴴ =
      amplitudeDensity (originalDecoderLiveMagicColumn π k η) := by
    rw [hTrace,← syndromeDecoderDensity_mulVec]
    exact congrArg amplitudeDensity (originalDecoderLiveMagicColumn_pad π k η)
  have h := originalDecoderInactivePads_outerEnsemble π k ρ G
  dsimp only at h
  simp only [hξ]
  change (Fintype.card (InactiveKeys v) : ℂ)⁻¹ • ∑ r : InactiveKeys v, G * (U r * ρ * (U r)ᴴ) * Gᴴ = _
  change _ = ∑ a : InactiveReports v, H a * (P * traceExtracted (ρ.submatrix E.symm E.symm) * Pᴴ) * (H a)ᴴ at h
  rwa [hLive] at h

end QSampVerif.TriorthogonalCCZ
