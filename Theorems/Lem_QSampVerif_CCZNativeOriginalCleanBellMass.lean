import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderInputMass
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderRefinementBudget
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderGoodOutput

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Word (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))
private abbrev Basis (v : ℕ) := OriginalDecoderPadReference v Unit

private theorem decoderRow_trace {B : Type*} [Fintype B] (ψ : B → ℂ) :
    (amplitudeDensity ψ).trace.re = nativePlainMass ψ := by
  simp only [nativePlainMass,amplitudeDensity,Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

private theorem originalDecoderRetainedPad_adjoint {v : ℕ} (π : Equiv.Perm (Positions v))
    (o : OriginalDecoderOutsidePads v) :
    let M := originalDecoderRetainedPad π o (1 : Matrix Unit Unit ℂ)
    M * Mᴴ = 1 := by
  intro M
  let E := originalDecoderRetainedReportEquiv v Unit
  let K := packetBankPadMatrix π (originalDecoderRetainedKeyEquiv v o)
  have hM : M = (K ⊗ₖ (1 : Matrix Unit Unit ℂ)).submatrix E E := originalDecoderRetainedPad_packetBank π o 1
  have hK : K * Kᴴ = 1 := packetBankPadMatrix_mul_conjTranspose _ _
  rw [hM,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,hK,Matrix.one_mul,Matrix.one_kronecker_one]
  ext a b
  simp only [Matrix.submatrix_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq]

private theorem traceExtracted_reindex_re {A B R : Type*} [Fintype A] [Fintype B] [Fintype R]
    (E : A ≃ B × R) (ρ : Matrix A A ℂ) :
    (traceExtracted (ρ.submatrix E.symm E.symm)).trace.re = ρ.trace.re := by
  rw [traceExtracted_trace]
  exact congrArg Complex.re (Equiv.sum_comp E.symm (fun a => ρ a a))

/-- The ideal complete parent and decoder residue form a unit column
on the exact physical original retained decoder carrier. -/
theorem originalDecoderMagicColumn_weight {v : ℕ} (π : Equiv.Perm (Positions v))
    (o : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel) :
    nativePlainMass (originalDecoderMagicColumn π o b (fun _ : Unit => 1)) = 1 := by
  let η := fun _ : Unit => (1 : ℂ)
  let E := originalDecoderActiveBasis v Unit
  let k := originalDecoderFinalKeys π o b
  let φ := originalDecoderMagicColumn π o b η
  let ψ := originalDecoderLiveMagicColumn π (k ∘ firstCandidateAddress) η
  have hDensity : traceExtracted ((amplitudeDensity φ).submatrix E.symm E.symm) = amplitudeDensity ψ :=
    originalDecoderDecodedColumn_traceInactive π k η
  have hTrace : nativePlainMass φ = nativePlainMass ψ := by
    have h := congrArg (fun M => M.trace.re) hDensity
    rwa [traceExtracted_reindex_re,decoderRow_trace,decoderRow_trace] at h
  rw [hTrace]
  unfold nativePlainMass ψ originalDecoderLiveMagicColumn
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique,η,mul_one]
  exact authenticatedMagicColumn_weight _ _

private noncomputable def originalDecoderUnitClearBellInput (v : ℕ) :
    (Fin 11 → BellRecord v) → Basis v → ℂ :=
  encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
    (originalDecoderEncodedLogicalInput (v := v) (decodedPhaseInput (fun _ : Unit => 1)))

/-- The scalar of one clean decoded Bell label is exactly the measured
word dimension times its original compatible clear-row probability. -/
theorem originalDecoderCleanWeight_rowMass {v n : ℕ} (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields n) (o : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length) :
    let raw (j : Fin 11) := originalDecoderClippedBell v cap (F.raw j.val)
    (Fintype.card (Fin 11 → Word v) : ℝ) * (∑ y : OriginalDecoderLabelOutcomes π cap F b,
      nativePlainMass (originalDecoderLiteralClearRow π cap F b (fun _ => (0,0)) (originalDecoderUnitClearBellInput v) y)) =
      originalDecoderCleanWeight π o b raw := by
  intro raw
  let η := fun _ : Unit => (1 : ℂ)
  let P := originalDecoderRetainedPad π o (1 : Matrix Unit Unit ℂ)
  let φ := originalDecoderUnitClearBellInput v
  let w (b : Fin 11 → BellLabel) := (originalDecoderLiteralClearDensity π cap F b (fun _ => (0,0)) φ (1 : Matrix (Basis v) _ ℂ)).trace.re
  let c := (Fintype.card (Fin 11 → Word v) : ℝ)
  have hP : P*Pᴴ = 1 := originalDecoderRetainedPad_adjoint π o
  have hP' : Pᴴ*P = 1 := mul_eq_one_comm.mp hP
  have hInv : (Pᴴ)ᴴ*Pᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose,hP]
  have hWeight (b : Fin 11 → BellLabel) : c * w b = originalDecoderCleanWeight π o b raw := by
    have h := originalDecoderLiteralClearDensity_magic π cap F b o η (Pᴴ : Matrix (Basis v) (Basis v) ℂ) hWidth
    dsimp only at h
    have h' := congrArg (fun M => M.trace.re) h
    change ((Fintype.card (Fin 11 → Word v) : ℂ) • originalDecoderLiteralClearDensity π cap F b
      (fun _ => (0,0)) φ (Pᴴ*P)).trace.re =
        ((↑(originalDecoderCleanWeight π o b raw) : ℂ) • amplitudeDensity (Pᴴ *ᵥ originalDecoderMagicColumn π o b η)).trace.re at h'
    rw [hP'] at h'
    simp only [Matrix.trace_smul,smul_eq_mul,← Complex.ofReal_natCast,Complex.re_ofReal_mul,decoderRow_trace] at h'
    rw [nativePlainMass_isometry Pᴴ hInv,originalDecoderMagicColumn_weight π o b,mul_one] at h'
    exact h'
  have hRows (b : Fin 11 → BellLabel) : w b =
      ∑ y : OriginalDecoderLabelOutcomes π cap F b,
        nativePlainMass (originalDecoderLiteralClearRow π cap F b (fun _ => (0,0)) φ y) := by
    unfold w
    rw [originalDecoderLiteralClearDensity_rows]
    simp only [Matrix.one_mulVec,Matrix.trace_sum,Complex.re_sum,decoderRow_trace]
  rw [← hRows b]
  exact hWeight b

private theorem normalizedSum_le {B : Type*} [Fintype B] (c : ℝ) (f w : B → ℝ)
    (hc : c ≠ 0) (hWeight : ∀ b, c * f b = w b) (hSum : (∑ b, f b) ≤ 1) :
    c⁻¹ * (∑ b, w b) ≤ 1 := by
  simp only [← hWeight,← Finset.mul_sum,← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  exact hSum

private theorem originalDecoderUnitClearBellInput_weight (v : ℕ) :
    (∑ x : (Fin 11 → BellRecord v) × Basis v, ‖originalDecoderUnitClearBellInput v x.1 x.2‖ ^ 2) = 1 := by
  have h := originalDecoderCleanBellInput_weight (v := v) (fun _ : Unit => 1)
  simpa only [originalDecoderUnitClearBellInput,originalDecoderCleanBellInput,Fintype.sum_unique,norm_one,one_pow] using h

attribute [local irreducible] originalDecoderUnitClearBellInput originalDecoderCleanWeight originalDecoderLiteralClearRow

private noncomputable def originalDecoderUnitRowMass {v n : ℕ} (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields n) (b : Fin 11 → BellLabel) : ℝ :=
  ∑ y : OriginalDecoderLabelOutcomes π cap F b,
    nativePlainMass (originalDecoderLiteralClearRow π cap F b (fun _ => (0,0)) (originalDecoderUnitClearBellInput v) y)

private theorem originalDecoderUnitRowMass_sum_le {v n : ℕ} (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields n) : (∑ b, originalDecoderUnitRowMass π cap F b) ≤ 1 := by
  unfold originalDecoderUnitRowMass
  exact (originalDecoderLiteralClearRows_totalMass_le (R := Unit) π cap F (fun _ => (0,0))
    (originalDecoderUnitClearBellInput v)).trans_eq (originalDecoderUnitClearBellInput_weight v)

private theorem originalDecoderBellWordCard_ne_zero (v : ℕ) :
    (Fintype.card (Fin 11 → Word v) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- The original low clean decoder's scalar after division by the
complete measured-word dimension is a subprobability across all
strict decoded Bell labels. -/
theorem originalDecoderCleanWeight_normalized_sum_le {v n : ℕ} (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields n) (o : OriginalDecoderOutsidePads v)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length) :
    let raw (j : Fin 11) := originalDecoderClippedBell v cap (F.raw j.val)
    (Fintype.card (Fin 11 → Word v) : ℝ)⁻¹ * (∑ b : Fin 11 → BellLabel, originalDecoderCleanWeight π o b raw) ≤ 1 := by
  intro raw
  have hEach (b : Fin 11 → BellLabel) : (Fintype.card (Fin 11 → Word v) : ℝ) *
      originalDecoderUnitRowMass π cap F b =
      originalDecoderCleanWeight π o b raw := originalDecoderCleanWeight_rowMass π cap F o b hWidth
  exact normalizedSum_le (B := Fin 11 → BellLabel) _ (originalDecoderUnitRowMass π cap F)
    (fun b => originalDecoderCleanWeight π o b raw) (originalDecoderBellWordCard_ne_zero v) hEach
    (originalDecoderUnitRowMass_sum_le π cap F)

end QSampVerif.TriorthogonalCCZ
