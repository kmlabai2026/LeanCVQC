import Theorems.Lem_QSampVerif_NativePacketPauliComposition

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation
open scoped Classical Matrix Kronecker

/-- Change the two carried coordinates of one physical pad transport
while preserving the measured word and its exact Pauli label. -/
theorem nativePacketPadTransport_reindex {width : ℕ} {B C B' C' : Type*}
    [Fintype B] [Fintype C] [Fintype B'] [Fintype C']
    (before : B' ≃ B) (after : C' ≃ C)
    (W U : Matrix (NativeMeasuredWord width × C) B ℂ)
    (P : Matrix B B ℂ) (Q : Matrix C C ℂ)
    (pad : NativeMeasuredWord width × NativeMeasuredWord width) (phase : ZMod 2)
    (h : W * P = PauliBinary.sign phase • ((wordPadMatrix pad ⊗ₖ Q) * U)) :
    let rows := (Equiv.refl (NativeMeasuredWord width)).prodCongr after
    W.submatrix rows before * P.submatrix before before =
      PauliBinary.sign phase • ((wordPadMatrix pad ⊗ₖ Q.submatrix after after) * U.submatrix rows before) := by
  intro rows
  rw [Matrix.submatrix_mul_equiv,h]
  change PauliBinary.sign phase • (((wordPadMatrix pad ⊗ₖ Q) * U).submatrix rows before) = _
  rw [← Matrix.submatrix_mul_equiv (wordPadMatrix pad ⊗ₖ Q) U rows rows before]
  rfl

/-- The carried chart can be reindexed between local physical reads
without changing the isometry of their preparation. -/
theorem nativePacketPreparation_reindex_isometry {width : ℕ} {B C B' C' : Type*}
    [Fintype B] [Fintype C] [Fintype B'] [Fintype C']
    (before : B' ≃ B) (after : C' ≃ C)
    (W : Matrix (NativeMeasuredWord width × C) B ℂ) (h : Wᴴ * W = 1) :
    let rows := (Equiv.refl (NativeMeasuredWord width)).prodCongr after
    (W.submatrix rows before)ᴴ * W.submatrix rows before = 1 := by
  intro rows
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,h]
  ext a b
  rw [Matrix.submatrix_apply,Matrix.one_apply,Matrix.one_apply]
  simp only [before.injective.eq_iff]

/-- Move an entire local pad history to the connected carried charts.
The measured masks keep the original chronological coordinate at each
read and the retained pad uses the same final coordinate map. -/
theorem nativePacketPadTransportAlong_reindex {B C : ℕ → Type*}
    [∀ k, Fintype (B k)] [∀ k, Fintype (C k)] (m : ℕ → ℕ)
    (chart : ∀ k, C k ≃ B k)
    (W U : ∀ k, Matrix (NativeMeasuredWord (m k) × B (k+1)) (B k) ℂ)
    (P terminal : ∀ k, Matrix (B k) (B k) ℂ)
    (k h : ℕ) (q : FutureUseMasks m k h) :
    let extend (T : ∀ k, Matrix (NativeMeasuredWord (m k) × B (k+1)) (B k) ℂ) (j : ℕ) :=
      (T j).submatrix ((Equiv.refl _).prodCongr (chart (j+1))) (chart j)
    let move (T : ∀ k, Matrix (B k) (B k) ℂ) (j : ℕ) := (T j).submatrix (chart j) (chart j)
    loadedPadTransportAlong m B W U P terminal k h q →
      loadedPadTransportAlong m C (extend W) (extend U) (move P) (move terminal) k h q := by
  intro extend move hAlong
  induction h generalizing k with
  | zero =>
    exact congrArg (fun T : Matrix (B k) (B k) ℂ => T.submatrix (chart k) (chart k)) hAlong
  | succ h ih =>
    obtain ⟨⟨phase,hPhase⟩,hTail⟩ := hAlong
    exact ⟨⟨phase,nativePacketPadTransport_reindex (chart k) (chart (k+1)) (W k) (U k) (P k) (P (k+1))
      q.1 phase hPhase⟩,ih (k+1) q.2 hTail⟩

end QSampVerif.CCZInjection
