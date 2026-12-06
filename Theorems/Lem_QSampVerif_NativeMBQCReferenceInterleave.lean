import Theorems.Lem_QSampVerif_NativeMBQCPauliHistory
import Theorems.Lem_QSampVerif_NativeAdaptiveEffect

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := Fin 1 → ZMod 2

/-- A complete outer Kraus instrument preserves the input reference mass. -/
theorem refMass_complete_outer {I A B C : Type*} [Fintype I] [Fintype A] [Fintype B] [DecidableEq B] [Fintype C]
    (Ω : Matrix A A ℂ) (K : Matrix B A ℂ) (M : I → Matrix C B ℂ) (hM : (∑ i, (M i)ᴴ * M i) = 1) :
    (∑ i, refMass Ω (M i * K)) = refMass Ω K := by
  let X := K * Ω * Kᴴ
  unfold refMass
  rw [← Complex.re_sum]
  apply congrArg Complex.re
  calc
    _ = ∑ i, (((M i)ᴴ * M i) * X).trace := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.conjTranspose_mul]
      have hEval : (M i * K) * Ω * (Kᴴ * (M i)ᴴ) = (M i * X) * (M i)ᴴ := by
        unfold X
        simp only [Matrix.mul_assoc]
      rw [hEval,Matrix.trace_mul_comm,Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.trace_sum,← Matrix.sum_mul,hM,Matrix.one_mul]

private theorem refMass_undo_preserves {A B : Type*} [Fintype A] [Fintype B]
    (Ω : Matrix A A ℂ) (K : Matrix B A ℂ) (undo : Matrix A A ℂ)
    (hUndo : undo * Ω * undoᴴ = Ω) : refMass Ω (K * undo) = refMass Ω K := by
  unfold refMass
  rw [Matrix.conjTranspose_mul]
  have h : (K * undo) * Ω * (undoᴴ * Kᴴ) = K * (undo * Ω * undoᴴ) * Kᴴ := by
    simp only [Matrix.mul_assoc]
  rw [h,hUndo]

/-- Each unmeasured step keeps the plaintext width. Its actual raw
reports and any public virtual inverse preserve the carried reference. -/
theorem nativeMBQCUnmeasuredRaw_reference {n : ℕ} {A C : Type*} [Fintype A] [Fintype C]
    (s : RoundStep n) (msg : Str) (K : Matrix (Qubits n) A ℂ) (undo : Matrix A A ℂ)
    (Ω : Matrix C C ℂ) (plain : C ≃ A)
    (hUndo : undo * (Ω.submatrix plain.symm plain.symm) * undoᴴ = Ω.submatrix plain.symm plain.symm) :
    (∑ a : Qubits s.outW.length, refMass Ω (answerOperator s msg a * (K * undo).submatrix id plain)) =
      refMass (Ω.submatrix plain.symm plain.symm) K := by
  rw [refMass_complete_outer Ω _ _ (answerOperator_gram s msg),refMass_reindex_columns,refMass_undo_preserves _ _ _ hUndo]

/-- Each measured step consumes one binary plaintext coordinate. Its
raw-response and measured-Pauli refinements preserve the incoming
reference after any public virtual inverse that preserves that reference. -/
theorem nativeMBQCMeasuredRaw_reference {n : ℕ} {A C D : Type*} [Fintype A] [Fintype C] [Fintype D]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (physical : W × A ≃ Qubits n) (plain : W × C ≃ D)
    (K : Matrix (Qubits n) D ℂ) (undo : Matrix D D ℂ) (Ω : Matrix C C ℂ)
    (hUndo : let prior := (((Fintype.card W : ℂ)⁻¹ • (1 : Matrix W W ℂ)) ⊗ₖ Ω).submatrix plain.symm plain.symm
      undo * prior * undoᴴ = prior) :
    (∑ q : W × W, ∑ a : Qubits s.outW.length,
      refMass Ω (nativeMBQCPauliRawBranch s cap msg physical ((K * undo).submatrix id plain) q a)) =
      refMass ((((Fintype.card W : ℂ)⁻¹ • (1 : Matrix W W ℂ)) ⊗ₖ Ω).submatrix plain.symm plain.symm) K := by
  rw [nativeMBQCPauliRawBranch_reference]
  exact refMass_undo_preserves _ _ _ hUndo

/-- A physical preparation step either preserves the live plaintext
register or consumes one measured coordinate. This selects the actual
raw-only or raw-plus-Pauli history type. -/
inductive NativeMBQCReferenceLayout (A B : Type*) where
  | raw (chart : B ≃ A)
  | measured (chart : W × B ≃ A)

namespace NativeMBQCReferenceLayout

variable {A B : Type*}

abbrev Label : NativeMBQCReferenceLayout A B → Type
  | .raw _ => Unit
  | .measured _ => W × W

noncomputable instance labelFintype (L : NativeMBQCReferenceLayout A B) : Fintype L.Label :=
  match L with
  | .raw _ => inferInstanceAs (Fintype Unit)
  | .measured _ => inferInstanceAs (Fintype (W × W))

/-- The earlier reference is the successor reference expressed in its
previous coordinate system, with a maximally mixed coordinate restored
only at a measured step. -/
def prior (L : NativeMBQCReferenceLayout A B) (Ω : Matrix B B ℂ) : Matrix A A ℂ :=
  match L with
  | .raw e => Ω.submatrix e.symm e.symm
  | .measured e => ((((Fintype.card W : ℂ)⁻¹) • (1 : Matrix W W ℂ)) ⊗ₖ Ω).submatrix e.symm e.symm

def branch {n : ℕ} {C : Type*} [Fintype C] [Fintype A]
    (L : NativeMBQCReferenceLayout A B) (s : RoundStep n) (cap : ℕ) (msg : Str)
    (physical : W × C ≃ Qubits n) (K : Matrix (Qubits n) A ℂ) (undo : Matrix A A ℂ)
    (q : L.Label) (a : Qubits s.outW.length) : Matrix (Qubits n) B ℂ :=
  match L with
  | .raw e => answerOperator s msg a * (K * undo).submatrix id e
  | .measured e => nativeMBQCPauliRawBranch s cap msg physical ((K * undo).submatrix id e) q a

theorem branch_reference {n : ℕ} {C : Type*} [Fintype C] [Fintype A] [Fintype B]
    (L : NativeMBQCReferenceLayout A B) (s : RoundStep n) (cap : ℕ) (msg : Str) (physical : W × C ≃ Qubits n)
    (K : Matrix (Qubits n) A ℂ) (undo : Matrix A A ℂ) (Ω : Matrix B B ℂ)
    (hUndo : undo * L.prior Ω * undoᴴ = L.prior Ω) :
    (∑ q : L.Label, ∑ a : Qubits s.outW.length, refMass Ω (L.branch s cap msg physical K undo q a)) =
      refMass (L.prior Ω) K := by
  cases L with
  | raw e =>
    change (∑ _ : Unit, ∑ a, refMass Ω (answerOperator s msg a * (K * undo).submatrix id e)) = _
    rw [Fintype.sum_unique]
    exact nativeMBQCUnmeasuredRaw_reference s msg K undo Ω e hUndo
  | measured e =>
    exact nativeMBQCMeasuredRaw_reference s cap msg physical e K undo Ω hUndo

end NativeMBQCReferenceLayout

abbrev NativeMBQCInterleavedHistory {n : ℕ} {D : ℕ → Type*} (step : ℕ → RoundStep n)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1))) : ℕ → Type
  | 0 => Unit
  | k+1 => NativeMBQCInterleavedHistory step layout k × ((layout k).Label × Qubits (step k).outW.length)

noncomputable instance nativeMBQCInterleavedHistoryFintype {n : ℕ} {D : ℕ → Type*} (step : ℕ → RoundStep n)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1))) :
    (k : ℕ) → Fintype (NativeMBQCInterleavedHistory step layout k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => @instFintypeProd (NativeMBQCInterleavedHistory step layout k)
      ((layout k).Label × Qubits (step k).outW.length) (nativeMBQCInterleavedHistoryFintype step layout k) inferInstance

/-- The virtual measured labels never enter the classical adaptive
prover transcript. All previous raw reply bits remain available. -/
def nativeMBQCInterleavedTranscript {n : ℕ} {D : ℕ → Type*} (step : ℕ → RoundStep n)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1))) (next : Transcript → Str) (history : Transcript) :
    (k : ℕ) → NativeMBQCInterleavedHistory step layout k → Transcript
  | 0, _ => history
  | k+1, (h,_,a) =>
    let tr := nativeMBQCInterleavedTranscript step layout next history k h
    tr ++ [(next tr,List.ofFn a)]

/-- Follow the actual public chronology, moving each published inverse
into the carried ciphertext operator before refining the raw response. -/
def nativeMBQCInterleavedOperator {n : ℕ} {C : Type*} [Fintype C] {D : ℕ → Type*} [∀ k,Fintype (D k)]
    (step : ℕ → RoundStep n) (cap : ℕ) (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1)))
    (next : Transcript → Str) (history : Transcript) (physical : ℕ → W × C ≃ Qubits n)
    (undo : (k : ℕ) → Transcript → Matrix (D k) (D k) ℂ) (initial : Matrix (Qubits n) (D 0) ℂ) :
    (k : ℕ) → NativeMBQCInterleavedHistory step layout k → Matrix (Qubits n) (D k) ℂ
  | 0, _ => initial
  | k+1, (h,q,a) =>
    let tr := nativeMBQCInterleavedTranscript step layout next history k h
    let K := nativeMBQCInterleavedOperator step cap layout next history physical undo initial k h
    (layout k).branch (step k) cap (next tr) (physical k) K (undo k tr) q a

/-- Summing all measured and unmeasured refinements of the adaptive
history preserves one common initial reference, provided each public
inverse preserves its current reference. -/
theorem nativeMBQCInterleavedOperator_reference {n : ℕ} {C : Type*} [Fintype C]
    {D : ℕ → Type*} [∀ k,Fintype (D k)] (step : ℕ → RoundStep n) (cap : ℕ)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1))) (next : Transcript → Str)
    (history : Transcript) (physical : ℕ → W × C ≃ Qubits n)
    (undo : (k : ℕ) → Transcript → Matrix (D k) (D k) ℂ) (initial : Matrix (Qubits n) (D 0) ℂ)
    (Ω : (k : ℕ) → Matrix (D k) (D k) ℂ) (limit : ℕ)
    (hRef : ∀ k < limit, (layout k).prior (Ω (k+1)) = Ω k)
    (hUndo : ∀ k < limit, ∀ tr, undo k tr * Ω k * (undo k tr)ᴴ = Ω k) (k : ℕ) (hk : k ≤ limit) :
    ∑ h : NativeMBQCInterleavedHistory step layout k,
      refMass (Ω k) (nativeMBQCInterleavedOperator step cap layout next history physical undo initial k h) =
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
    let K := nativeMBQCInterleavedOperator step cap layout next history physical undo initial k h
    change (∑ q : (layout k).Label, ∑ a : Qubits (step k).outW.length,
      refMass (Ω (k+1)) ((layout k).branch (step k) cap (next tr) (physical k) K (undo k tr) q a)) =
      refMass (Ω k) K
    rw [(layout k).branch_reference _ _ _ _ K (undo k tr) (Ω (k+1)) (by rw [hRef k hlt]; exact hUndo k hlt tr),
      hRef k hlt]

end

end QSampVerif.NativeFixedTranscript
