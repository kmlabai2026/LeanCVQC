import Theorems.Lem_QSampVerif_NativeMBQCOriginalHorizontalGeometry
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyCoherentStep
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyReference

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 11500
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := Fin 1 → ZMod 2
private abbrev Vert (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)

universe u

/-- Reindexing the complete untouched graph spectator and changing the
local real/test instruction preserve the same original horizontal
ciphertext operator on the successor coordinate chart. -/
theorem MBQCOriginalCopyCoherentSide.horizontal_cipher_reindex
    {n rows cols k r c : ℕ} {S T : Type u} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (E : S ≃ T) (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (left : MBQCOriginalCopyCoherentSide n rows cols S k) (right : MBQCOriginalCopyCoherentSide n rows cols T k)
    (hCipher : left.cipher = right.cipher.submatrix id ((Equiv.refl (Vert rows cols k → Bool)).prodCongr E))
    (hCharge : left.charge = right.charge)
    (cap : ℕ) (s : RoundStep n) (raw : Qubits s.outW.length)
    (mode mode' : MBQCHorizontalMode) (δ : ZMod 8) (q : W × W) (d d' : W) (b : Bool) :
    let endChart := (Equiv.refl (Vert rows cols (k+1) → Bool)).prodCongr E
    (left.horizontal h cap s raw mode δ q d b).cipher =
      (right.horizontal h cap s raw mode' δ q d' b).cipher.submatrix id endChart := by
  intro endChart
  let R := MBQCOriginalHorizontalRest h S
  let R' := MBQCOriginalHorizontalRest h T
  let _ : Fintype R := Fintype.ofFinite _
  let _ : Fintype R' := Fintype.ofFinite _
  let inChart := (Equiv.refl (Vert rows cols k → Bool)).prodCongr E
  let carry : R ≃ R' := (Equiv.refl _).prodCongr E
  let carryOut := (Equiv.refl Bool).prodCongr carry
  let carryIn := (Equiv.refl W).prodCongr carryOut
  let inS := mbqcOriginalHorizontalInputChart h S
  let inT := mbqcOriginalHorizontalInputChart h T
  let outS := mbqcOriginalHorizontalOutputChart h S
  let outT := mbqcOriginalHorizontalOutputChart h T
  let f := right.charge (mbqcOriginalHorizontalLeft h)
  let g := right.charge (mbqcOriginalHorizontalSurvivors h (mbqcOriginalHorizontalRight h)).val
  let K := mbqcOriginalHorizontalCharacterOuter s cap δ (right.cipher.submatrix id inT.symm) raw f g b q
  have hIn : left.cipher.submatrix id inS.symm = (right.cipher.submatrix id inT.symm).submatrix id carryIn := by
    rw [hCipher]
    ext i ⟨j,a,w,s⟩
    change right.cipher i (inChart (inS.symm (j,a,w,s))) = right.cipher i (inT.symm (j,a,w,E s))
    rw [show inS = mbqcOriginalHorizontalInputChart h S from rfl,
      show inT = mbqcOriginalHorizontalInputChart h T from rfl,
      mbqcOriginalHorizontalInputChart_reference h S j a w s,
      mbqcOriginalHorizontalInputChart_reference h T j a w (E s)]
    rfl
  have hOut (z : MBQCOriginalCopyBasis rows cols S (k+1)) : carryOut (outS z) = outT (endChart z) := rfl
  unfold horizontal
  simp only [hCharge]
  change (mbqcOriginalHorizontalCharacterOuter s cap δ (left.cipher.submatrix id inS.symm) raw f g b q).submatrix id outS =
    (K.submatrix id outT).submatrix id endChart
  rw [hIn,← mbqcOriginalHorizontalCharacterOuter_reindex carry s cap δ _ raw f g b q]
  ext i j
  change K i (carryOut (outS j)) = K i (outT (endChart j))
  rw [hOut]

/-- The original vertical ciphertext operator is equally unchanged
by reindexing the entire untouched carried spectator. -/
theorem MBQCOriginalCopyCoherentSide.vertical_cipher_reindex
    {n rows cols k r c : ℕ} {S T : Type u} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (E : S ≃ T) (h : (brickworkEdges rows cols)[k]? = some (.vertical r c))
    (left : MBQCOriginalCopyCoherentSide n rows cols S k) (right : MBQCOriginalCopyCoherentSide n rows cols T k)
    (hCipher : left.cipher = right.cipher.submatrix id ((Equiv.refl (Vert rows cols k → Bool)).prodCongr E))
    (s : RoundStep n) (raw : Qubits s.outW.length) (b b' : Bool) :
    let endChart := (Equiv.refl (Vert rows cols (k+1) → Bool)).prodCongr E
    (left.vertical h s raw b).cipher = (right.vertical h s raw b').cipher.submatrix id endChart := by
  intro endChart
  let inChart := (Equiv.refl (Vert rows cols k → Bool)).prodCongr E
  let U (R : Type u) [DecidableEq R] := mbqcOriginalVerticalPlacedUndo h R
  let qS := mbqcOriginalCopyVerticalEquiv S h
  let qT := mbqcOriginalCopyVerticalEquiv T h
  have hQ (z : MBQCOriginalCopyBasis rows cols S (k+1)) : inChart (qS z) = qT (endChart z) := by
    simp only [qS,qT,mbqcOriginalCopyVerticalEquiv_transport]
    rfl
  have hU : U S = (U T).submatrix inChart inChart := by
    ext i j
    simp only [U,mbqcOriginalVerticalPlacedUndo,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.one_apply]
    let e : MBQCOriginalVerticalRest h S ≃ MBQCOriginalVerticalRest h T := (Equiv.refl _).prodCongr E
    have hChart (z : MBQCOriginalCopyBasis rows cols S k) :
        mbqcOriginalVerticalChart h T (inChart z) = (Equiv.refl (Bool × Bool)).prodCongr e (mbqcOriginalVerticalChart h S z) := rfl
    rw [hChart i,hChart j]
    have hFirst (z : (Bool × Bool) × MBQCOriginalVerticalRest h S) :
        ((Equiv.refl (Bool × Bool)).prodCongr e z).1 = z.1 := rfl
    have hRest (z : (Bool × Bool) × MBQCOriginalVerticalRest h S) :
        ((Equiv.refl (Bool × Bool)).prodCongr e z).2 = e z.2 := rfl
    simp only [hFirst,hRest,Equiv.apply_eq_iff_eq]
    by_cases he : (mbqcOriginalVerticalChart h S i).2 = (mbqcOriginalVerticalChart h S j).2 <;>
      simp only [he,if_true,if_false]
  have hComp : (left.cipher * U S).submatrix id qS = (right.cipher * U T).submatrix id (qT ∘ endChart) := by
    rw [hCipher,hU,Matrix.submatrix_mul_equiv]
    ext i j
    simp only [Matrix.submatrix_apply,Function.comp_apply,id_eq,hQ]
  unfold vertical
  change answerOperator s [] raw * (left.cipher * U S).submatrix id qS =
    (answerOperator s [] raw * (right.cipher * U T).submatrix id qT).submatrix id endChart
  rw [hComp]
  ext i j
  rfl

/-- Transport the original complete next ciphertext and source characters
across a reindex of the untouched reference at either graph edge. -/
theorem mbqcOriginalCopyCoherentAdvance_reindex
    {n rows cols k : ℕ} {S T : Type u} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (E : S ≃ T) (hk : k < (brickworkEdges rows cols).length)
    (left : MBQCOriginalCopyCoherentSide n rows cols S k) (right : MBQCOriginalCopyCoherentSide n rows cols T k)
    (hCipher : left.cipher = right.cipher.submatrix id ((Equiv.refl (Vert rows cols k → Bool)).prodCongr E))
    (hCharge : left.charge = right.charge)
    (cap : ℕ) (s : RoundStep n) (raw : Qubits s.outW.length) (mode mode' : ℕ → ℕ → MBQCHorizontalMode)
    (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (q : NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k) ×
      NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k))
    (d d' : NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)) (b : Bool) :
    let endChart := (Equiv.refl (Vert rows cols (k+1) → Bool)).prodCongr E
    let L := mbqcOriginalCopyCoherentAdvance left cap s raw mode angles q d b
    let R := mbqcOriginalCopyCoherentAdvance right cap s raw mode' angles q d' b
    L.cipher = R.cipher.submatrix id endChart ∧ L.charge = R.charge := by
  intro endChart L R
  have hEdge := List.getElem?_eq_getElem hk
  cases he : (brickworkEdges rows cols)[k]
  case horizontal r c =>
    have h := hEdge.trans (congrArg some he)
    simp only [L,R,mbqcOriginalCopyCoherentAdvance_horizontal h]
    refine ⟨MBQCOriginalCopyCoherentSide.horizontal_cipher_reindex E h left right hCipher hCharge cap s raw _ _ _ _ _ _ b,?_⟩
    simp only [MBQCOriginalCopyCoherentSide.horizontal,hCharge]
  case vertical r c =>
    have h := hEdge.trans (congrArg some he)
    simp only [L,R,mbqcOriginalCopyCoherentAdvance_vertical h]
    refine ⟨MBQCOriginalCopyCoherentSide.vertical_cipher_reindex E h left right hCipher s raw b b,?_⟩
    simp only [MBQCOriginalCopyCoherentSide.vertical,hCharge]

end

end QSampVerif
