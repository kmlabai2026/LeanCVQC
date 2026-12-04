import Theorems.Lem_QSampVerif_NativeMBQCDirectHorizontal
import Theorems.Lem_QSampVerif_NativeMBQCReferenceInterleave

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 8000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker Classical

private abbrev W := Fin 1 → ZMod 2

namespace NativeMBQCReferenceLayout

variable {A B : Type*}

/-- The complete raw response and (when consumed) the selected bit's
private Pauli refinement on the unrestricted native prover workspace. -/
noncomputable def directBranch {n : ℕ} [Fintype A]
    (L : NativeMBQCReferenceLayout A B) (s : RoundStep n) (cap : ℕ) (msg : Str)
    (K : Matrix (Qubits n) A ℂ) (undo : Matrix A A ℂ)
    (q : L.Label) (a : Qubits s.outW.length) : Matrix (Qubits n) B ℂ :=
  match L with
  | .raw e => answerOperator s msg a * (K * undo).submatrix id e
  | .measured e => nativePacketResponsePauli s (nativeMBQCDirectClippedWord cap) msg ((K * undo).submatrix id e) a q

/-- The exact reference pulled through a raw or measured native step.
Keeping the public inverse on the reference permits arbitrary terminal
reference matrices as well as a maximally mixed live reference. -/
theorem directBranch_reference {n : ℕ} [Fintype A] [DecidableEq A] [Fintype B]
    (L : NativeMBQCReferenceLayout A B) (s : RoundStep n) (cap : ℕ) (msg : Str)
    (K : Matrix (Qubits n) A ℂ) (undo : Matrix A A ℂ) (Ω : Matrix B B ℂ) :
    (∑ q : L.Label, ∑ a : Qubits s.outW.length, refMass Ω (L.directBranch s cap msg K undo q a)) =
      refMass (undo * L.prior Ω * undoᴴ) K := by
  have hTransfer : refMass (L.prior Ω) (K * undo) = refMass (undo * L.prior Ω * undoᴴ) K := by
    simp only [refMass,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  refine Eq.trans ?_ hTransfer
  cases L with
  | raw e =>
    change (∑ _ : Unit, ∑ a, refMass Ω (answerOperator s msg a * (K * undo).submatrix id e)) = _
    rw [Fintype.sum_unique]
    simpa only [prior,Matrix.mul_one,Matrix.one_mul,Matrix.conjTranspose_one] using
      nativeMBQCUnmeasuredRaw_reference s msg (K * undo) 1 Ω e (by simp)
  | measured e =>
    change (∑ q : W × W, ∑ a, refMass Ω (nativePacketResponsePauli s (nativeMBQCDirectClippedWord cap) msg
      ((K * undo).submatrix id e) a q)) = _
    rw [Finset.sum_comm]
    exact (nativePacketResponsePauli_reference s (nativeMBQCDirectClippedWord cap) msg ((K * undo).submatrix id e) Ω).trans
      (refMass_reindex_columns (K * undo) _ e)

end NativeMBQCReferenceLayout

/-- Replay one common public ciphertext history through arbitrary
measured and unmeasured original preparation rounds. -/
noncomputable def nativeMBQCInterleavedDirectOperator {n : ℕ} {D : ℕ → Type*} [∀ k, Fintype (D k)]
    (step : ℕ → RoundStep n) (cap : ℕ) (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1)))
    (next : Transcript → Str) (history : Transcript)
    (undo : (k : ℕ) → Transcript → Matrix (D k) (D k) ℂ) (initial : Matrix (Qubits n) (D 0) ℂ) :
    (k : ℕ) → NativeMBQCInterleavedHistory step layout k → Matrix (Qubits n) (D k) ℂ
  | 0, _ => initial
  | k+1, (h,q,a) =>
    let tr := nativeMBQCInterleavedTranscript step layout next history k h
    let K := nativeMBQCInterleavedDirectOperator step cap layout next history undo initial k h
    (layout k).directBranch (step k) cap (next tr) K (undo k tr) q a

/-- The complete original raw and Pauli history preserves the reference
obtained by pulling the terminal reference through the public cuts. -/
theorem nativeMBQCInterleavedDirectOperator_reference {n : ℕ} {D : ℕ → Type*}
    [∀ k, Fintype (D k)] [∀ k, DecidableEq (D k)] (step : ℕ → RoundStep n) (cap : ℕ)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1))) (next : Transcript → Str) (history : Transcript)
    (undo : (k : ℕ) → Transcript → Matrix (D k) (D k) ℂ) (initial : Matrix (Qubits n) (D 0) ℂ)
    (Ω : (k : ℕ) → Matrix (D k) (D k) ℂ) (limit : ℕ)
    (hRef : ∀ k < limit, ∀ tr, undo k tr * (layout k).prior (Ω (k+1)) * (undo k tr)ᴴ = Ω k)
    (k : ℕ) (hk : k ≤ limit) :
    ∑ h : NativeMBQCInterleavedHistory step layout k,
      refMass (Ω k) (nativeMBQCInterleavedDirectOperator step cap layout next history undo initial k h) =
        refMass (Ω 0) initial := by
  induction k with
  | zero =>
    change (∑ _ : Unit, refMass (Ω 0) initial) = _
    exact Fintype.sum_unique _
  | succ k ih =>
    have hlt : k < limit := by omega
    rw [← ih hlt.le]
    change (∑ p : NativeMBQCInterleavedHistory step layout k × ((layout k).Label × Qubits (step k).outW.length), _) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro h _
    rw [Fintype.sum_prod_type]
    let tr := nativeMBQCInterleavedTranscript step layout next history k h
    let K := nativeMBQCInterleavedDirectOperator step cap layout next history undo initial k h
    change (∑ q : (layout k).Label, ∑ a : Qubits (step k).outW.length,
      refMass (Ω (k+1)) ((layout k).directBranch (step k) cap (next tr) K (undo k tr) q a)) =
      refMass (Ω k) K
    rw [(layout k).directBranch_reference _ _ _ K (undo k tr) (Ω (k+1)),hRef k hlt tr]

end QSampVerif.NativeFixedTranscript
