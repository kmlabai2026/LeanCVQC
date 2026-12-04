import Theorems.Lem_QSampVerif_NativeMBQCMeasuredCharacterGauge
import Theorems.Lem_QSampVerif_NativeMBQCOriginalClearRows

set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 9700

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms MBQCPadWord Distillation
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := Fin 1 → ZMod 2

/-- The surviving original next-row pad before the copied decoded
feedback. The whole unaddressed register shares the original pad. -/
def mbqcMeasuredRowPriorPad {R : Type*} [DecidableEq R]
    (mode : MBQCHorizontalMode) (key : Key) (rest : Matrix R R ℂ) (d : W) :
    Matrix (Bool × R) (Bool × R) ℂ :=
  (match mode with
    | .real _ => survivingPadBeforeFeedback key.1 (d 0) key.2
    | .trap _ => padXT key.1 key.2) ⊗ₖ rest

/-- One actual decoded original MBQC row after the physical local basis
change. Only the currently measured copy's feedback is used. -/
def mbqcMeasuredRowClear {R : Type*}
    (mode : MBQCHorizontalMode) (ψ : W × (Bool × R) → ℂ) (q : W × W) (d : W) : Bool × R → ℂ :=
  match mode with
  | .real _ => teleportCopyBranch q ψ d
  | .trap _ => TrapCopy.trapDecodedPauliBranch q ψ d

private theorem nativeMBQCMeasuredRow_cross {R B : Type*} [Fintype R] [DecidableEq R]
    [Fintype B] [DecidableEq B]
    (M N : Matrix (W × B) (W × (Bool × R)) ℂ) (ψ φ : W × (Bool × R) → ℂ)
    (mode : MBQCHorizontalMode) (key : Key) (rest : Matrix R R ℂ) (d : W) :
    let prior := (1 : Matrix W W ℂ) ⊗ₖ mbqcMeasuredRowPriorPad mode key rest d
    let new := padXT key.1 key.2 ⊗ₖ rest
    let raw (L : Matrix (W × B) (W × (Bool × R)) ℂ) (p : W × W) := retainedPaddedBranch L d p * prior
    let framed (L : Matrix (W × B) (W × (Bool × R)) ℂ) (u : W × (Bool × R) → ℂ) (q : W × W) :=
      measuredPauliCoeff L q *ᵥ (new *ᵥ mbqcMeasuredRowClear mode u q d)
    (Fintype.card (W × W) : ℂ)⁻¹ • (∑ p : W × W,
      Matrix.vecMulVec (raw M p *ᵥ ψ) (star (raw N p *ᵥ φ))) =
      ∑ q : W × W, Matrix.vecMulVec (framed M ψ q) (star (framed N φ q)) := by
  intro prior new raw framed
  let pass := fun w : W => decide (w = d)
  cases hMode : mode with
  | real γ =>
    have h := teleportation_retainedReport_copyRecord_cross M N ψ φ key.1 key.2 rest pass
    simp only [traceExtracted_decodedCopyVector_cross,
      Finset.sum_filter,pass,decide_eq_true_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true] at h
    simpa only [raw,framed,prior,new,mbqcMeasuredRowPriorPad,mbqcMeasuredRowClear,hMode,
      Matrix.mulVec_mulVec] using h
  | trap checked =>
    have h := TrapCopy.trap_retainedReport_copyRecord_cross M N new ψ φ pass
    simp only [traceExtracted_decodedCopyVector_cross,
      Finset.sum_filter,pass,decide_eq_true_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec] at h
    simpa only [raw,framed,prior,new,mbqcMeasuredRowPriorPad,mbqcMeasuredRowClear,hMode,
      Matrix.mulVec_mulVec] using h

/-- The copied original decoded row admits separate Fourier characters
on its ket and bra while retaining a common measured Pauli label. Each
character changes only the measured word on its own two matrix sides. -/
theorem nativeMBQCMeasuredRow_characterCross {R B : Type*} [Fintype R] [DecidableEq R]
    [Fintype B] [DecidableEq B]
    (M N : Matrix (W × B) (W × (Bool × R)) ℂ) (ψ φ : W × (Bool × R) → ℂ)
    (mode : MBQCHorizontalMode) (key : Key) (rest : Matrix R R ℂ) (d : W) (u v : W × W) :
    let prior := (1 : Matrix W W ℂ) ⊗ₖ mbqcMeasuredRowPriorPad mode key rest d
    let new := padXT key.1 key.2 ⊗ₖ rest
    let raw (L : Matrix (W × B) (W × (Bool × R)) ℂ) (p : W × W) := retainedPaddedBranch L d p * prior
    let framed (L : Matrix (W × B) (W × (Bool × R)) ℂ) (b : W × (Bool × R) → ℂ) (c q : W × W) :=
      let Q := mbqcMeasuredCharacterGauge c
      measuredPauliCoeff (L * Q) q *ᵥ (new *ᵥ mbqcMeasuredRowClear mode (Qᴴ *ᵥ b) q d)
    (Fintype.card (W × W) : ℂ)⁻¹ • (∑ p : W × W,
      Matrix.vecMulVec (padCharacter u p • (raw M p *ᵥ ψ))
        (star (padCharacter v p • (raw N p *ᵥ φ)))) =
      ∑ q : W × W, Matrix.vecMulVec (framed M ψ u q) (star (framed N φ v q)) := by
  intro prior new raw framed
  have hMove (L : Matrix (W × B) (W × (Bool × R)) ℂ) (ξ : W × (Bool × R) → ℂ) (p c : W × W) :
      let Q := mbqcMeasuredCharacterGauge c
      padCharacter c p • (raw L p *ᵥ ξ) = raw (L*Q) p *ᵥ (Qᴴ *ᵥ ξ) := by
    intro Q
    have h := retainedPaddedBranch_absorbCharacter L d p c (mbqcMeasuredRowPriorPad mode key rest d)
    change padCharacter c p • raw L p = raw (L*Q) p * Qᴴ at h
    rw [← Matrix.smul_mulVec,h,Matrix.mulVec_mulVec]
  simp only [hMove]
  exact nativeMBQCMeasuredRow_cross (M * mbqcMeasuredCharacterGauge u) (N * mbqcMeasuredCharacterGauge v)
    ((mbqcMeasuredCharacterGauge u)ᴴ *ᵥ ψ) ((mbqcMeasuredCharacterGauge v)ᴴ *ᵥ φ) mode key rest d

end

end QSampVerif.NativeFixedTranscript
