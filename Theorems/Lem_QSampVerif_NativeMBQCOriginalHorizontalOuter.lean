import Theorems.Lem_QSampVerif_NativeMBQCOriginalClearRows
import Theorems.Lem_QSampVerif_NativeMBQCOriginalVerticalTransport

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9100

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Kronecker Classical

private abbrev W := Fin 1 → ZMod 2

private theorem nativePacketResponsePauli_reindex_column {n width : ℕ} {A B : Type*}
    (s : RoundStep n) (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (G : Matrix (Qubits n) (NativeMeasuredWord width × B) ℂ)
    (a : Qubits s.outW.length) (q : NativeMeasuredWord width × NativeMeasuredWord width) (e : A → B) :
    (nativePacketResponsePauli s select msg G a q).submatrix id e =
      nativePacketResponsePauli s select msg (G.submatrix id (Prod.map id e)) a q := by
  ext i j
  simp only [nativePacketResponsePauli,measuredPauliCoeff,Matrix.submatrix_apply,Matrix.of_apply,Matrix.mul_apply,
    Prod.map_apply,id_eq]

/-- The original horizontal ciphertext coefficient in the common outer
family agrees with the exact fixed-command Pauli response, transported
through the actual before and survivor charts. -/
theorem mbqcOriginalHorizontalOuter_eq_directBranch {n rows cols k r c : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (s : RoundStep n) (cap : ℕ) (δ : ZMod 8)
    (G : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
    (a : Qubits s.outW.length) (q : W × W) :
    let R0 := MBQCOriginalHorizontalRest h S
    let _ : Fintype R0 := Fintype.ofFinite _
    let eIn := mbqcOriginalHorizontalInputChart h S
    let eOut := mbqcOriginalHorizontalOutputChart h S
    let undo := mbqcOriginalHorizontalPlacedUndo h S δ
    (nativeMBQCOriginalHorizontalOuter s cap δ (G.submatrix id eIn.symm) a q).submatrix id eOut =
      (NativeMBQCReferenceLayout.measured (mbqcOriginalCopyMeasuredEquiv S h).symm).directBranch
        s cap (List.ofFn (MBQCPadWord.phaseBits δ)) G undo q a := by
  intro R0 _ eIn eOut undo
  let physical := nativeMBQCMeasuredChart R0
  let U := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R0 R0 ℂ)).submatrix physical physical
  have hU : undo = U.submatrix eIn eIn := by
    ext i j
    let E := eIn.trans physical
    by_cases hij : (E i).2 = (E j).2 <;> simp only [undo,mbqcOriginalHorizontalPlacedUndo,U,Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply,Matrix.one_apply,← Equiv.trans_apply,show mbqcOriginalHorizontalInputChart h S = eIn from rfl,
      show nativeMBQCMeasuredChart (MBQCOriginalHorizontalRest h S) = physical from rfl,E,hij,if_true,if_false]
  have hCast (x : W × MBQCOriginalCopyBasis rows cols S (k+1)) :
      eIn.symm (Prod.map id eOut x) = (mbqcOriginalCopyMeasuredEquiv S h).symm x := by
    have hx := eIn.symm_apply_apply ((mbqcOriginalCopyMeasuredEquiv S h).symm x)
    have hEq : eIn ((mbqcOriginalCopyMeasuredEquiv S h).symm x) = Prod.map id eOut x := by
      change Prod.map id eOut (mbqcOriginalCopyMeasuredEquiv S h ((mbqcOriginalCopyMeasuredEquiv S h).symm x)) = _
      rw [Equiv.apply_symm_apply]
    rwa [hEq] at hx
  have hG : (G.submatrix id eIn.symm * U).submatrix id (Prod.map id eOut) =
      (G * undo).submatrix id (mbqcOriginalCopyMeasuredEquiv S h).symm := by
    rw [← mbqcPad_mul_reindex eIn G U,← hU]
    ext i j
    simp only [Matrix.submatrix_apply,id_eq,hCast]
  let select : Qubits s.outW.length → W := nativeMBQCDirectClippedWord cap
  let msg := List.ofFn (MBQCPadWord.phaseBits δ)
  change (nativePacketResponsePauli s select msg (G.submatrix id eIn.symm * U) a q).submatrix id eOut =
    nativePacketResponsePauli s select msg ((G * undo).submatrix id (mbqcOriginalCopyMeasuredEquiv S h).symm) a q
  rw [nativePacketResponsePauli_reindex_column,hG]

end QSampVerif
