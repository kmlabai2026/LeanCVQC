import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterChart
import Theorems.Lem_QSampVerif_NativeMBQCOriginalHorizontalOuter

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

universe u v w x

/-- The original native coefficient's label is unchanged by placing
the described graph cut in its surrounding live roster. -/
def rosterLayoutPullbackLabel {A B C D : Type*} (e : A ≃ C) (f : B ≃ D) (L : NativeMBQCReferenceLayout C D) :
    L.Label ≃ (rosterLayoutPullback e f L).Label := by
  cases L <;> exact Equiv.refl _

/-- The exact native ciphertext coefficient commutes with the complete
before/after roster coordinate changes, retaining the full raw reply. -/
theorem rosterLayoutPullback_directBranch {n : ℕ} {A : Type u} {B : Type v} {C : Type w} {D : Type x} [Fintype A] [Fintype C]
    (e : A ≃ C) (f : B ≃ D) (L : NativeMBQCReferenceLayout C D) (s : RoundStep n) (cap : ℕ) (msg : Str)
    (G : Matrix (Qubits n) A ℂ) (U : Matrix C C ℂ) (q : L.Label) (raw : Qubits s.outW.length) :
    (rosterLayoutPullback e f L).directBranch s cap msg G (U.submatrix e e) (rosterLayoutPullbackLabel e f L q) raw =
      (L.directBranch s cap msg (G.submatrix id e.symm) U q raw).submatrix id f := by
  let K := G * U.submatrix e e
  let K' := G.submatrix id e.symm * U
  have hK : K.submatrix id e.symm = K' := mbqcPad_mul_reindex e G U
  have hSub {X : Type v} (t : X → C) : K.submatrix id (e.symm ∘ t) = K'.submatrix id t :=
    congrArg (fun M : Matrix (Qubits n) C ℂ => M.submatrix id t) hK
  cases L with
  | raw g =>
    change answerOperator s msg raw * K.submatrix id (e.symm ∘ g ∘ f) =
      (answerOperator s msg raw * K'.submatrix id g).submatrix id f
    rw [hSub (g ∘ f),Matrix.submatrix_mul _ _ id id _ Function.bijective_id,Matrix.submatrix_id_id]
    rfl
  | measured g =>
    let select : Qubits s.outW.length → NativeMeasuredWord 1 := nativeMBQCDirectClippedWord cap
    change nativePacketResponsePauli s select msg (K.submatrix id (e.symm ∘ g ∘ Prod.map id f)) raw q =
      (nativePacketResponsePauli s select msg (K'.submatrix id g) raw q).submatrix id f
    rw [nativePacketResponsePauli_reindex_column,hSub (g ∘ Prod.map id f)]
    rfl

end QSampVerif
