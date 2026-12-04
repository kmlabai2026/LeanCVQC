import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyStep
import Theorems.Lem_QSampVerif_NativeMBQCOriginalClearProduct
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyReference

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 9850

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Kronecker Classical

private abbrev W (rows cols k : ℕ) := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)
private abbrev Live (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k) → Bool

private theorem horizontalClear_product {rows cols k row col : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal row col)) (mode : ℕ → ℕ → MBQCHorizontalMode)
    (u : Live rows cols k → ℂ) (η : S → ℂ) (q : W rows cols k × W rows cols k) (d : W rows cols k)
    (w : Live rows cols (k+1)) (s : S) :
    mbqcOriginalCopyPlainAdvance rows cols S mode k (fun p => u p.1 * η p.2) q d (w,s) =
      mbqcOriginalCopyPlainAdvance rows cols Unit mode k (fun p => u p.1) q d (w,()) * η s := by
  let R := {v : MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take (k+1)) // v ≠ mbqcOriginalHorizontalRight h} → Bool
  let E := mbqcOriginalHorizontalInputChart h S
  let E₁ := mbqcOriginalHorizontalInputChart h Unit
  let T₁ := mbqcOriginalHorizontalOutputChart h Unit
  let χ (z : NativeMeasuredWord 1 × (Bool × R)) := u (E₁.symm (z.1,z.2.1,z.2.2,())).1
  have hIn (z : NativeMeasuredWord 1 × (Bool × (R × S))) :
      (fun p : MBQCOriginalCopyBasis rows cols S k => u p.1 * η p.2) (E.symm z) = χ (z.1,z.2.1,z.2.2.1) * η z.2.2.2 := by
    obtain ⟨a,b,t,s⟩ := z
    have hNat : E.symm (a,b,t,s) = ((E₁.symm (a,b,t,())).1,s) :=
      mbqcOriginalHorizontalInputChart_reference h S a b t s
    rw [hNat]
  have hIn₁ (z : NativeMeasuredWord 1 × (Bool × (R × Unit))) :
      u (E₁.symm z).1 = χ (z.1,z.2.1,z.2.2.1) * (fun _ : Unit => (1 : ℂ)) z.2.2.2 := by
    obtain ⟨a,b,t,⟨⟩⟩ := z
    rw [mul_one]
  let b := (T₁ (w,())).1
  let r := (T₁ (w,())).2.1
  have hOut : mbqcOriginalHorizontalOutputChart h S (w,s) = (b,r,s) := rfl
  have hOut₁ : mbqcOriginalHorizontalOutputChart h Unit (w,()) = (b,r,()) := rfl
  have hInFun : ((fun p : MBQCOriginalCopyBasis rows cols S k => u p.1 * η p.2) ∘ (mbqcOriginalHorizontalInputChart h S).symm) =
      (fun z : NativeMeasuredWord 1 × (Bool × (R × S)) => χ (z.1,z.2.1,z.2.2.1) * η z.2.2.2) := funext hIn
  have hInFun₁ : ((fun p : MBQCOriginalCopyBasis rows cols Unit k => u p.1) ∘ (mbqcOriginalHorizontalInputChart h Unit).symm) =
      (fun z : NativeMeasuredWord 1 × (Bool × (R × Unit)) => χ (z.1,z.2.1,z.2.2.1) * (fun _ : Unit => (1 : ℂ)) z.2.2.2) := funext hIn₁
  rw [mbqcOriginalCopyPlainAdvance_horizontal h,mbqcOriginalCopyPlainAdvance_horizontal h]
  simp only [Function.comp_apply]
  rw [hInFun,hInFun₁,hOut,hOut₁]
  let _ : Fintype R := Fintype.ofFinite _
  have hS : (Fintype.ofFinite (R × S)) = (inferInstance : Fintype (R × S)) := Subsingleton.elim _ _
  have hUnit : (Fintype.ofFinite (R × Unit)) = (inferInstance : Fintype (R × Unit)) := Subsingleton.elim _ _
  let word := mbqcOriginalCopyHorizontalWord h
  have hU := nativeMBQCOriginalHorizontalClearRow_product (mode row col) χ (fun _ : Unit => (1 : ℂ))
    (word q.1,word q.2) (word d) b r ()
  rw [hS,hUnit,nativeMBQCOriginalHorizontalClearRow_product,hU,mul_one]

private theorem verticalClear_product {rows cols k row col : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (h : (brickworkEdges rows cols)[k]? = some (.vertical row col)) (mode : ℕ → ℕ → MBQCHorizontalMode)
    (u : Live rows cols k → ℂ) (η : S → ℂ) (q : W rows cols k × W rows cols k) (d : W rows cols k)
    (w : Live rows cols (k+1)) (s : S) :
    mbqcOriginalCopyPlainAdvance rows cols S mode k (fun p => u p.1 * η p.2) q d (w,s) =
      mbqcOriginalCopyPlainAdvance rows cols Unit mode k (fun p => u p.1) q d (w,()) * η s := by
  let E₁ := mbqcOriginalVerticalChart h Unit
  let z := w ∘ (mbqcOriginalVerticalRetain h).symm
  let f : MBQCOriginalCopyBasis rows cols S k → ℂ := fun p => u p.1 * η p.2
  let g : MBQCOriginalCopyBasis rows cols Unit k → ℂ := fun p => u p.1
  rw [mbqcOriginalCopyPlainAdvance_vertical h,mbqcOriginalCopyPlainAdvance_vertical h]
  simp only [Function.comp_apply,mbqcOriginalCopyVerticalEquiv_transport]
  change ((mbqcOriginalVerticalPlacedUndo h S) *ᵥ f) (z,s) =
    ((mbqcOriginalVerticalPlacedUndo h Unit) *ᵥ g) (z,()) * η s
  let R := MBQCOriginalVerticalRest h S
  let R₁ := MBQCOriginalVerticalRest h Unit
  let _ : Fintype R := Fintype.ofFinite _
  let _ : Fintype R₁ := Fintype.ofFinite _
  unfold mbqcOriginalVerticalPlacedUndo
  simp only [Matrix.submatrix_mulVec_equiv,Function.comp_apply]
  let a := (E₁ (z,())).1
  let t := (E₁ (z,())).2.1
  have hOut : mbqcOriginalVerticalChart h S (z,s) = (a,t,s) := rfl
  have hOut₁ : mbqcOriginalVerticalChart h Unit (z,()) = (a,t,()) := rfl
  rw [hOut,hOut₁]
  simp only [mbqcKroneckerIdentityFiber]
  have hIn (b : Bool × Bool) : (f ∘ (mbqcOriginalVerticalChart h S).symm) (b,t,s) =
      (g ∘ (mbqcOriginalVerticalChart h Unit).symm) (b,t,()) * η s := rfl
  simp only [hIn,Matrix.mulVec,dotProduct,Finset.sum_mul,mul_assoc]

/-- Every real original graph turn acts on the active copy's clear
factor alone, while allowing an arbitrary entangled spectator vector. -/
theorem mbqcOriginalCopyPlainAdvance_product {rows cols k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k < (brickworkEdges rows cols).length) (mode : ℕ → ℕ → MBQCHorizontalMode)
    (u : Live rows cols k → ℂ) (η : S → ℂ) (q : W rows cols k × W rows cols k) (d : W rows cols k) :
    mbqcOriginalCopyPlainAdvance rows cols S mode k (fun p => u p.1 * η p.2) q d =
      fun p => mbqcOriginalCopyPlainAdvance rows cols Unit mode k (fun a => u a.1) q d (p.1,()) * η p.2 := by
  funext p
  obtain ⟨w,s⟩ := p
  let e := (brickworkEdges rows cols)[k]
  have he : (brickworkEdges rows cols)[k]? = some e := List.getElem?_eq_getElem hk
  cases he' : e with
  | horizontal row col => exact horizontalClear_product (he.trans (congrArg some he')) mode u η q d w s
  | vertical row col => exact verticalClear_product (he.trans (congrArg some he')) mode u η q d w s

end QSampVerif
