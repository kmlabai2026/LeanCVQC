import Theorems.Lem_QSampVerif_NativeSourceCoherentPathOperators
import Theorems.Lem_QSampVerif_NativeSourceLowFixedPath

set_option autoImplicit false
set_option maxHeartbeats 6700000
set_option maxRecDepth 11700

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement MarkedSourcePrepass
open scoped Matrix Classical

noncomputable section

/-- A proposed retained answer only gates the original operator at
that exact raw path. Both arms use the same recorded original answer. -/
def nativeSourceAnswerProposal {R Q A B : Type*} (record : R → Q) (guess : Q)
    (K : R → Matrix B A ℂ) : R → Matrix B A ℂ :=
  fun raw => if record raw = guess then K raw else 0

/-- Proposing answers uniformly preserves the exact paired original
source response with its outcome weights kept inside the matrices.
The outside factor is the cardinality of the proposed answer tape. -/
theorem nativeSourceAnswerProposal_reconstruction {R Q A B : Type*} [Fintype R] [Fintype Q] [Fintype A]
    [Nonempty Q] (record : R → Q) (K L : R → Matrix B A ℂ) (ρ : Matrix A A ℂ) :
    nativeSourceCrossLinear K L ρ =
      (Fintype.card Q : ℂ) • ((Fintype.card Q : ℂ)⁻¹ • ∑ guess : Q,
        nativeSourceCrossLinear (nativeSourceAnswerProposal record guess K) (nativeSourceAnswerProposal record guess L) ρ) := by
  rw [smul_smul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_smul]
  simp only [nativeSourceCrossLinear_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro raw _
  symm
  rw [Finset.sum_eq_single (record raw)]
  · simp only [nativeSourceAnswerProposal,if_true]
  · intro guess _ h
    simp only [nativeSourceAnswerProposal,if_neg (Ne.symm h),Matrix.zero_mul]
  · simp only [Finset.mem_univ,not_true_eq_false,false_implies]

/-- The actual proposed marked answer of one original low-order source
history is read from the retained native windows, in their original
rank order, including all eight tag bits. -/
def NativeSourceLowFixedPath.markedAnswers
    {P : Prover} {S : QFHEScheme} {κ L : ℕ} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ L windows family) (marks : Finset (Fin windows.before.length)) :
    ↥marks → Qubits 9 :=
  fun i => nativeSourceLowActiveKeptLabel (family i.val) (p.raw i.val).2

/-- Applied to the literal retained answers, the uniform proposed
original source tape contributes exactly one factor 512 per marked
site and no factor from the unmarked source positions. -/
theorem nativeSourceMarkedAnswerProposal_reconstruction
    {P : Prover} {S : QFHEScheme} {κ L : ℕ} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (marks : Finset (Fin windows.before.length)) {R A B : Type*} [Fintype R] [Fintype A]
    (read : R → NativeSourceLowFixedPath P S κ L windows family)
    (K L : R → Matrix B A ℂ) (ρ : Matrix A A ℂ) :
    let record (raw : R) := (read raw).markedAnswers marks
    nativeSourceCrossLinear K L ρ =
      (512 : ℂ)^marks.card • (((512 : ℂ)^marks.card)⁻¹ • ∑ guess : ↥marks → Qubits 9,
        nativeSourceCrossLinear (nativeSourceAnswerProposal record guess K) (nativeSourceAnswerProposal record guess L) ρ) := by
  intro record
  have hCard : (Fintype.card (↥marks → Qubits 9) : ℂ) = (512 : ℂ)^marks.card := by
    rw [Fintype.card_fun,Fintype.card_coe,show Fintype.card (Qubits 9) = 512 by decide,Nat.cast_pow]
    norm_num
  rw [← hCard]
  exact nativeSourceAnswerProposal_reconstruction record K L ρ

end

end QSampVerif.HNTest.NativeLabel
