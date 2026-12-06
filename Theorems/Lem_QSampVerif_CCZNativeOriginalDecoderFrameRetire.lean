import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderOuterEnsemble
import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeDecoderDensity

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 1600
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode Distillation NativeFixedTranscript PauliBinary
open scoped Classical Matrix Kronecker

/-- The decoded Bell frame in the clear original receiver coordinates.
The other data packets and the external reference are unchanged. -/
noncomputable def originalDecoderReceiverFrame {v : ℕ} {R : Type*} [DecidableEq R]
    (b : Fin 11 → BellLabel) : Matrix (OriginalDecoderPadReference v R) (OriginalDecoderPadReference v R) ℂ :=
  originalDecoderRetainedPad (Equiv.refl _) (fun _ => ⟨0,0⟩,fun j => ⟨dataMask (b j).1,dataMask (b j).2⟩) 1

private def receiverLabel (b : Fin 11 → BellLabel) (j : OriginalDecoderRetainedPacket) : BellLabel :=
  match j with
  | .inl _ => (false,false)
  | .inr i => b i

/-- For arbitrary retained decoder data, updating the original receiver
pad leaves precisely the inverse clear frame on that same receiver bank.
The remaining factor is a global physical Pauli sign. -/
theorem originalDecoderRetainedPad_frame {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (o : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel) :
    ∃ c : ZMod 2,
      originalDecoderRetainedPad π o (1 : Matrix R R ℂ) = sign c •
        (originalDecoderRetainedPad π (originalDecoderFinalOutsidePads π o b) (1 : Matrix R R ℂ) *
          (originalDecoderReceiverFrame (R := R) b)ᴴ) := by
  let K := originalDecoderRetainedKeyEquiv v o
  let f := receiverLabel b
  let A := originalDecoderRetainedReportEquiv v R
  let C := packetBankPadMatrix (v := v) (Equiv.refl _) (fun j => ⟨dataMask (f j).1,dataMask (f j).2⟩)
  let K' := fun j => absorbLogicalFrame π (K j) (f j).1 (f j).2
  let c : ZMod 2 := ∑ j, (K j).z ⬝ᵥ logicalPhysicalMask π (f j).1
  have hZero : dataMask false = (0 : Report v) := by
    funext x
    simp [dataMask]
  have hZeroRotated : dataMask false ∘ π.symm = (0 : Report v) := by
    rw [hZero]
    rfl
  have hK : originalDecoderRetainedKeyEquiv v (originalDecoderFinalOutsidePads π o b) = K' := by
    funext j
    cases j with
    | inl j =>
      change o.1 j = absorbLogicalFrame π (o.1 j) false false
      simp only [absorbLogicalFrame,logicalPhysicalMask,hZeroRotated,add_zero]
    | inr j => rfl
  have hC : originalDecoderReceiverFrame (R := R) b = (C ⊗ₖ (1 : Matrix R R ℂ)).submatrix A A := by
    have hFrameKeys : originalDecoderRetainedKeyEquiv v
        (fun _ => ⟨0,0⟩,fun j => ⟨dataMask (b j).1,dataMask (b j).2⟩) =
          fun j => ⟨dataMask (f j).1,dataMask (f j).2⟩ := by
      funext j
      cases j with
      | inl j =>
        change (⟨0,0⟩ : Pad (Positions v)) = ⟨dataMask false,dataMask false⟩
        rw [hZero]
      | inr j => rfl
    unfold originalDecoderReceiverFrame
    rw [originalDecoderRetainedPad_packetBank,hFrameKeys]
  refine ⟨c,?_⟩
  rw [hC,originalDecoderRetainedPad_packetBank,originalDecoderRetainedPad_packetBank,hK]
  change (packetBankPadMatrix π K ⊗ₖ (1 : Matrix R R ℂ)).submatrix A A = sign c •
    ((packetBankPadMatrix π K' ⊗ₖ (1 : Matrix R R ℂ)).submatrix A A *
      ((C ⊗ₖ (1 : Matrix R R ℂ)).submatrix A A)ᴴ)
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.mul_one]
  have h := packetBankPadMatrix_absorbLogicalFrame π K f
  change packetBankPadMatrix π K = sign c • (packetBankPadMatrix π K' * Cᴴ) at h
  rw [h]
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]

attribute [local irreducible] originalDecoderRetainedPad originalDecoderReceiverFrame
  originalDecoderFinalOutsidePads originalDecoderFinalActivePadTape originalDecoderActivePadTape originalDecoderActiveBasis

/-- The original retired receiver keys may be averaged for an arbitrary
coherent clear decoder component. The clear branch includes the inverse
Bell frame and the original ciphertext Kraus operator is unchanged. -/
theorem originalDecoderArbitraryColumn_inactiveAverage {v : ℕ} {R : Type} {O : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v)) (b : Fin 11 → BellLabel)
    (k : RegisterKeys v 3) (ψ : OriginalDecoderPadReference v R → ℂ)
    (G : Matrix O (OriginalDecoderPadReference v R) ℂ) :
    let M := OriginalDecoderInactiveSlot → Pad (Positions v)
    let A := originalDecoderActiveBasis v R
    let F := originalDecoderReceiverFrame (R := R) b
    let P := packetBankPadMatrix π k ⊗ₖ (1 : Matrix R R ℂ)
    let U (r : M) := originalDecoderRetainedPad π ((originalDecoderFinalActivePadTape π b).symm (r,k))
      (1 : Matrix R R ℂ)
    let ρ := amplitudeDensity (Fᴴ *ᵥ ψ)
    let σ := P * traceExtracted (ρ.submatrix A.symm A.symm) * Pᴴ
    let H (a : OriginalDecoderInactiveSlot → Report v) := discardedResourceResidual (G.submatrix id A.symm) a
    (Fintype.card M : ℂ)⁻¹ • ∑ r : M, amplitudeDensity ((G*U r) *ᵥ ψ) =
      ∑ a : OriginalDecoderInactiveSlot → Report v, H a * σ * (H a)ᴴ := by
  intro M A F P U ρ σ H
  let Q (r : M) := originalDecoderRetainedPad π ((originalDecoderActivePadTape v).symm (r,k)) (1 : Matrix R R ℂ)
  have h (r : M) : amplitudeDensity ((G*U r) *ᵥ ψ) = G * (Q r * ρ * (Q r)ᴴ) * Gᴴ := by
    let o := (originalDecoderFinalActivePadTape π b).symm (r,k)
    obtain ⟨c,hFrame⟩ := originalDecoderRetainedPad_frame (R := R) π o b
    have hFinal : originalDecoderActivePadTape v (originalDecoderFinalOutsidePads π o b) = (r,k) :=
      (originalDecoderActivePadTape_final π o b).trans (Equiv.apply_symm_apply _ _)
    have hO : originalDecoderFinalOutsidePads π o b = (originalDecoderActivePadTape v).symm (r,k) :=
      (originalDecoderActivePadTape v).injective (hFinal.trans (Equiv.apply_symm_apply _ _).symm)
    rw [hO] at hFrame
    change U r = sign c • (Q r * Fᴴ) at hFrame
    rw [hFrame,Matrix.mul_smul,Matrix.smul_mulVec,amplitudeDensity_sign]
    simp only [← Matrix.mulVec_mulVec,syndromeDecoderDensity_mulVec,ρ]
  simp only [h]
  exact originalDecoderInactivePads_outerEnsemble π k ρ G

end QSampVerif.TriorthogonalCCZ
