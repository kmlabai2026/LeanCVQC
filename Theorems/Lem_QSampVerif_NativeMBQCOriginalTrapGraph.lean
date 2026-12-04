import Theorems.Lem_QSampVerif_NativeMBQCOriginalTrapClear
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyStep

set_option autoImplicit false
set_option maxHeartbeats 6150000
set_option maxRecDepth 9800

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Vert (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)
private abbrev W (rows cols k : ℕ) := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)

/-- The undamaged plaintext trap/dummy product on the actual live
vertices of one original copy, with its carried branch amplitude. -/
noncomputable def mbqcOriginalTrapLiveProduct (rows cols k : ℕ) (color : Bool) (c : ℂ)
    (p : MBQCOriginalCopyBasis rows cols Unit k) : ℂ :=
  c * ∏ v : Vert rows cols k, TrapCopy.vertexKet (TrapCopy.brickColor v.val == color) (p.1 v)

private theorem trapVertex_opposite {rows cols : ℕ} (a b : Fin rows × Fin cols)
    (h : TrapCopy.brickColor a ≠ TrapCopy.brickColor b) (color : Bool) :
    (TrapCopy.brickColor b == color) = !(TrapCopy.brickColor a == color) := by
  cases hA : TrapCopy.brickColor a <;> cases hB : TrapCopy.brickColor b <;> cases color <;> simp_all

/-- One original horizontal read of an undamaged trap copy retains
the same trap/dummy product on its surviving physical vertices. -/
theorem mbqcOriginalTrapLiveProduct_horizontal {rows cols k row col : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal row col))
    (color : Bool) (c : ℂ) (q : W rows cols k × W rows cols k) (d : W rows cols k) :
    let mode r s := (MBQCCopyChoice.trap color).mode r s
    let word := mbqcOriginalCopyHorizontalWord h
    let checked := TrapCopy.brickColor (mbqcOriginalHorizontalLeft h).val == color
    let scalar := TrapCopy.trapMeasuredKet checked (nativeMBQCMeasuredBit (word q.1))
      (nativeMBQCMeasuredBit (word q.2)) (nativeMBQCMeasuredBit (word d))
    mbqcOriginalCopyPlainAdvance rows cols Unit mode k (mbqcOriginalTrapLiveProduct rows cols k color c) q d =
      mbqcOriginalTrapLiveProduct rows cols (k+1) color (c * scalar) := by
  intro mode word checked scalar
  let left := mbqcOriginalHorizontalLeft h
  let right := mbqcOriginalHorizontalRight h
  let A := mbqcOriginalHorizontalSurvivors h
  let E := mbqcOriginalHorizontalInputChart h Unit
  let F := mbqcOriginalHorizontalOutputChart h Unit
  let R := MBQCOriginalHorizontalRest h Unit
  let _ : Fintype R := Fintype.ofFinite _
  let ket (v : Fin rows × Fin cols) := TrapCopy.vertexKet (TrapCopy.brickColor v == color)
  let ref (z : R) := c * ∏ j : {v : Vert rows cols (k+1) // v ≠ right}, ket j.val.val (z.1 j)
  have hNeighbors : TrapCopy.brickColor left.val ≠ TrapCopy.brickColor right.val :=
    TrapCopy.brickColor_neighbor left.val right.val (Or.inl ⟨Fin.ext rfl,rfl⟩)
  have hRight : ket right.val = TrapCopy.vertexKet (!checked) :=
    congrArg TrapCopy.vertexKet (trapVertex_opposite left.val right.val hNeighbors color)
  have hMode : mode row col = .trap checked := rfl
  have hRead (p : MBQCOriginalCopyBasis rows cols Unit k) :
      E p = (nativeMBQCMeasuredBit.symm (p.1 left),F (fun j => p.1 (A j).val,p.2)) := by
    change ((Equiv.refl _).prodCongr F) (mbqcOriginalCopyMeasuredEquiv Unit h p) = _
    rw [mbqcOriginalCopyMeasuredEquiv_value]
    rfl
  have hInput : mbqcOriginalTrapLiveProduct rows cols k color c ∘ E.symm =
      fun (y : NativeMeasuredWord 1 × (Bool × R)) =>
        TrapCopy.vertexKet checked (nativeMBQCMeasuredBit y.1) * TrapCopy.vertexKet (!checked) y.2.1 * ref y.2.2 := by
    funext y
    obtain ⟨p,rfl⟩ := E.surjective y
    rw [Function.comp_apply,Equiv.symm_apply_apply,hRead,Equiv.apply_symm_apply]
    let T := A.trans (Equiv.subtypeEquivRight (fun a => not_congr Subtype.val_injective.eq_iff))
    let f (v : {u : Vert rows cols k // u ≠ left}) := ket v.val.val (p.1 v.val)
    have hT (j : Vert rows cols (k+1)) : f (T j) = ket j.val (p.1 (A j).val) := by
      change ket (A j).val.val (p.1 (A j).val) = _
      rw [mbqcOriginalHorizontalSurvivors_address h j]
    have hProduct : (∏ v : Vert rows cols k, ket v.val (p.1 v)) =
        ket left.val (p.1 left) * ∏ j : Vert rows cols (k+1), ket j.val (p.1 (A j).val) := by
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ left]
      congr 1
      exact (T.prod_comp f).symm.trans (Finset.prod_congr rfl (fun j _ => hT j))
    change c * (∏ v : Vert rows cols k, ket v.val (p.1 v)) =
      ket left.val (p.1 left) * TrapCopy.vertexKet (!checked) (p.1 (A right).val) *
        (c * ∏ j : {v : Vert rows cols (k+1) // v ≠ right}, ket j.val.val (p.1 (A j.val).val))
    rw [hProduct,Fintype.prod_eq_mul_prod_subtype_ne _ right,hRight]
    ring
  rw [mbqcOriginalCopyPlainAdvance_horizontal h mode, hMode,hInput]
  funext p
  let b := (F p).1
  let r := (F p).2
  have hOutput := nativeMBQCOriginalHorizontalClearRow_trapProduct checked ref (word q.1,word q.2) (word d) b r
  have hResult : mbqcOriginalTrapLiveProduct rows cols (k+1) color (c * scalar) p =
      scalar * TrapCopy.vertexKet (!checked) b * ref r := by
    change (c * scalar) * (∏ v : Vert rows cols (k+1), ket v.val (p.1 v)) =
      scalar * TrapCopy.vertexKet (!checked) (p.1 right) *
        (c * ∏ j : {v : Vert rows cols (k+1) // v ≠ right}, ket j.val.val (p.1 j.val))
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ right,hRight]
    ring
  exact hOutput.trans hResult.symm

private theorem trapCZ_apply (v : Bool × Bool → ℂ) (a b : Bool) :
    (controlled pauliZ *ᵥ v) (a,b) = if a && b then -v (a,b) else v (a,b) := by
  cases a <;> cases b <;>
    simp [controlled,pauliZ,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]

/-- The actual vertical edge of an undamaged original trap copy
preserves its trap/dummy product on the same physical addresses. -/
theorem mbqcOriginalTrapLiveProduct_vertical {rows cols k row col : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical row col))
    (color : Bool) (c : ℂ) (q : W rows cols k × W rows cols k) (d : W rows cols k) :
    let mode r s := (MBQCCopyChoice.trap color).mode r s
    mbqcOriginalCopyPlainAdvance rows cols Unit mode k (mbqcOriginalTrapLiveProduct rows cols k color c) q d =
      mbqcOriginalTrapLiveProduct rows cols (k+1) color c := by
  intro mode
  let f := mbqcOriginalTrapLiveProduct rows cols k color c
  let E := mbqcOriginalVerticalChart h Unit
  let T := mbqcOriginalVerticalRetain h
  let a := mbqcOriginalVerticalEndpoints h 0
  let b := mbqcOriginalVerticalEndpoints h 1
  let ket (v : Fin rows × Fin cols) := TrapCopy.vertexKet (TrapCopy.brickColor v == color)
  have hNeighbors : TrapCopy.brickColor a.val ≠ TrapCopy.brickColor b.val :=
    TrapCopy.brickColor_neighbor a.val b.val (Or.inr ⟨Fin.ext rfl,by rfl⟩)
  have hDummy : (TrapCopy.brickColor a.val == color) = false ∨ (TrapCopy.brickColor b.val == color) = false := by
    cases ha : TrapCopy.brickColor a.val <;> cases hb : TrapCopy.brickColor b.val <;> cases color <;> simp_all
  have hVanished (v : MBQCOriginalCopyBasis rows cols Unit k) (ha : v.1 a = true) (hb : v.1 b = true) : f v = 0 := by
    rcases hDummy with hA | hB
    · change c * ∏ j : Vert rows cols k, ket j.val (v.1 j) = 0
      have hZero : ket a.val (v.1 a) = 0 := by
        change TrapCopy.vertexKet (TrapCopy.brickColor a.val == color) (v.1 a) = 0
        simp only [hA,ha,TrapCopy.vertexKet,Bool.false_eq_true,if_false,if_true]
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ a,hZero,zero_mul,mul_zero]
    · change c * ∏ j : Vert rows cols k, ket j.val (v.1 j) = 0
      have hZero : ket b.val (v.1 b) = 0 := by
        change TrapCopy.vertexKet (TrapCopy.brickColor b.val == color) (v.1 b) = 0
        simp only [hB,hb,TrapCopy.vertexKet,Bool.false_eq_true,if_false,if_true]
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ b,hZero,zero_mul,mul_zero]
  have hVertical : mbqcOriginalVerticalPlacedUndo h Unit *ᵥ f = f := by
    funext p
    let R := MBQCOriginalVerticalRest h Unit
    let _ : Fintype R := Fintype.ofFinite _
    unfold mbqcOriginalVerticalPlacedUndo
    simp only [Matrix.submatrix_mulVec_equiv,Function.comp_apply]
    have hRead : mbqcOriginalVerticalChart h Unit p = ((p.1 a,p.1 b),(E p).2) := rfl
    have hP : ((p.1 a,p.1 b),(E p).2) = mbqcOriginalVerticalChart h Unit p := hRead.symm
    nth_rw 1 [hRead]
    simp only [mbqcKroneckerIdentityFiber]
    rw [trapCZ_apply,hP]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    by_cases hs : (p.1 a && p.1 b) = true
    · obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hs
      rw [if_pos hs,hVanished p ha hb,neg_zero]
    · rw [if_neg hs]
  rw [mbqcOriginalCopyPlainAdvance_vertical h, hVertical, mbqcOriginalCopyVerticalEquiv_transport]
  funext p
  let α (j : Vert rows cols k) := ket j.val (p.1 (T.symm j))
  change c * (∏ j : Vert rows cols k, α j) = c * ∏ j : Vert rows cols (k+1), ket j.val (p.1 j)
  rw [← T.prod_comp α]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  change ket (T j).val (p.1 (T.symm (T j))) = _
  rw [T.symm_apply_apply,mbqcOriginalVerticalRetain_address h j]

end QSampVerif
