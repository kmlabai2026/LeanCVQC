import Theorems.Lem_QSampVerif_NativeMBQCOriginalLiveVertex
import Theorems.Lem_QSampVerif_NativeMBQCUndoReference

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

private abbrev WordBit := Fin 1 → ZMod 2
private abbrev NextLive (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take (k+1))

/-- The successor word of the next original horizontal command keeps its
own initial coordinate in the unchanged live chart. -/
def mbqcOriginalHorizontalRight {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) : NextLive rows cols k := by
  have hIn := brickworkEdges_inGrid rows cols (List.mem_iff_getElem?.mpr ⟨k,h⟩)
  have hr : r < rows := hIn.1
  have hc : c+1 < cols := hIn.2.2.2
  let a : Fin rows × Fin cols := (⟨r,hr⟩,⟨c+1,hc⟩)
  refine ⟨a,?_⟩
  have hk := (List.getElem?_eq_some_iff.mp h).1
  rw [List.take_succ_eq_append_getElem hk,(List.getElem?_eq_some_iff.mp h).2]
  intro hm
  rcases List.mem_append.mp hm with he | he
  · exact (mbqcOriginalHorizontal_live h hr hc).2 he
  · have heq := List.mem_singleton.mp he
    have hc := congrArg (fun e : BrickworkEdge => e.left.2) heq
    change c+1 = c at hc
    omega

/-- All native live coordinates other than the ordered left and right
horizontal endpoints remain in their original joint reference. -/
abbrev MBQCOriginalHorizontalRest {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (S : Type*) :=
  ({v : NextLive rows cols k // v ≠ mbqcOriginalHorizontalRight h} → Bool) × S

/-- Focus the surviving horizontal successor without changing the
placement of the other original live vertices. -/
noncomputable def mbqcOriginalHorizontalOutputChart {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (S : Type*) :
    MBQCOriginalCopyBasis rows cols S (k+1) ≃ Bool × MBQCOriginalHorizontalRest h S :=
  ((Equiv.funSplitAt (mbqcOriginalHorizontalRight h) Bool).prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _)

/-- The actual before chart orders the measured bit, successor and
spectators exactly as the direct native horizontal Kraus theorem. -/
noncomputable def mbqcOriginalHorizontalInputChart {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (S : Type*) :
    MBQCOriginalCopyBasis rows cols S k ≃ WordBit × (Bool × MBQCOriginalHorizontalRest h S) :=
  (mbqcOriginalCopyMeasuredEquiv S h).trans ((Equiv.refl _).prodCongr (mbqcOriginalHorizontalOutputChart h S))

/-- The literal public inverse is unitary when placed at its original
horizontal endpoints with every remaining register untouched. -/
noncomputable def mbqcOriginalHorizontalPlacedUndo {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (S : Type*) [DecidableEq S] (δ : ZMod 8) :
    Matrix (MBQCOriginalCopyBasis rows cols S k) (MBQCOriginalCopyBasis rows cols S k) ℂ :=
  let E := (mbqcOriginalHorizontalInputChart h S).trans (nativeMBQCMeasuredChart (MBQCOriginalHorizontalRest h S))
  (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix (MBQCOriginalHorizontalRest h S) (MBQCOriginalHorizontalRest h S) ℂ)).submatrix E E

/-- The original physical horizontal inverse meets the exact joint
ciphertext Kraus budget premise on the full original live chart. -/
theorem mbqcOriginalHorizontalPlacedUndo_isometry {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (S : Type*) [Fintype S] [DecidableEq S] (δ : ZMod 8) :
    (mbqcOriginalHorizontalPlacedUndo h S δ)ᴴ * mbqcOriginalHorizontalPlacedUndo h S δ = 1 := by
  let R := MBQCOriginalHorizontalRest h S
  let _ : Fintype R := Fintype.ofFinite _
  let e := (mbqcOriginalHorizontalInputChart h S).trans (nativeMBQCMeasuredChart R)
  let A := mbqcHorizontalKnownUndo δ
  let M : Matrix ((Bool × Bool) × R) ((Bool × Bool) × R) ℂ := A ⊗ₖ (1 : Matrix R R ℂ)
  have hA : Aᴴ * A = 1 := mul_eq_one_comm.mp (mbqcHorizontalKnownUndo_rightGram δ)
  change (M.submatrix e e)ᴴ * M.submatrix e e = 1
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  have hM : Mᴴ * M = 1 := by
    simp only [M,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      hA,Matrix.one_mul,Matrix.one_kronecker_one]
  rw [hM,Matrix.submatrix_one_equiv]

end QSampVerif
