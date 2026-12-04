import Theorems.Lem_QSampVerif_NativeMBQCOriginalRealFrontier
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyStep
import Theorems.Lem_QSampVerif_NativeMBQCOriginalClearProduct

set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 9900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical Kronecker

noncomputable section

private abbrev Live (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)
private abbrev W (rows cols k : ℕ) := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)

private def realFutureWeight {rows cols k : ℕ} (hc : 0 < cols) (v : Live rows cols k) (b : Bool) : ℂ :=
  if mbqcOriginalRealFront rows cols k hc v.val.1 = v then 1 else equatorialState 0 b

/-- Place the logical real-copy state in the original still-live row
frontier, with each future graph vertex in its independent fresh state. -/
def mbqcOriginalRealLive {rows cols k : ℕ} (hc : 0 < cols) (u : QState rows)
    (p : MBQCOriginalCopyBasis rows cols Unit k) : ℂ :=
  u (fun i => p.1 (mbqcOriginalRealFront rows cols k hc i)) *
    ∏ v : Live rows cols k, realFutureWeight hc v (p.1 v)

private theorem horizontal_future_retain {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (hc : 0 < cols)
    (v : Live rows cols (k+1)) (hv : v ≠ mbqcOriginalHorizontalRight h) (b : Bool) :
    realFutureWeight hc (mbqcOriginalHorizontalSurvivors h v).val b = realFutureWeight hc v b := by
  let A := mbqcOriginalHorizontalSurvivors h
  let left := mbqcOriginalHorizontalLeft h
  let right := mbqcOriginalHorizontalRight h
  let old i := mbqcOriginalRealFront rows cols k hc i
  let next i := mbqcOriginalRealFront rows cols (k+1) hc i
  have hAddr : (A v).val.val = v.val := mbqcOriginalHorizontalSurvivors_address h v
  have hRow := congrArg Prod.fst hAddr
  have hOriginal := mbqcOriginalRealFront_horizontal h hc
  have hPred : old v.val.1 = (A v).val ↔ next v.val.1 = v := by
    by_cases hi : v.val.1.val = r
    · have hA : v.val.1 = left.val.1 := Fin.ext hi
      have hB : v.val.1 = right.val.1 := Fin.ext hi
      rw [show old v.val.1 = left from (congrArg old hA).trans hOriginal.1,
        show next v.val.1 = right from (congrArg next hB).trans hOriginal.2]
      exact iff_of_false (fun he => (A v).property (congrArg Subtype.val he.symm)) (fun he => hv he.symm)
    · have hOld : (A (next v.val.1)).val = old v.val.1 := mbqcOriginalRealFront_horizontal_away h hc v.val.1 hi
      rw [← hOld]
      constructor
      · intro he
        apply A.injective
        exact Subtype.ext he
      · intro he
        rw [he]
  change (if old (A v).val.val.1 = (A v).val then 1 else equatorialState 0 b) =
    (if next v.val.1 = v then 1 else equatorialState 0 b)
  have hReindex := congrArg old hRow
  rw [hReindex]
  by_cases hv : next v.val.1 = v
  · rw [if_pos (hPred.mpr hv),if_pos hv]
  · rw [if_neg (fun he => hv (hPred.mp he)),if_neg hv]

/-- The exact original horizontal measurement moves the logical row
and applies its recorded one-qubit Pauli response, preserving the other
logical rows and all still-fresh graph inputs. -/
theorem mbqcOriginalRealLive_horizontal {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (hc : 0 < cols)
    (angle : ℕ → ℕ → ZMod 8) (u : QState rows)
    (q : W rows cols k × W rows cols k) (d : W rows cols k) :
    let word := mbqcOriginalCopyHorizontalWord h
    let row := (mbqcOriginalHorizontalLeft h).val.1
    let flip := nativeMBQCMeasuredBit (word q.1)
    let sign := nativeMBQCMeasuredBit (word q.2)
    let decoded := nativeMBQCMeasuredBit (word d)
    mbqcOriginalCopyPlainAdvance rows cols Unit (fun a b => .real (angle a b)) k
        (mbqcOriginalRealLive hc u) q d =
      mbqcOriginalRealLive hc (realPauliRowResponse (angle r c) flip sign decoded row u) := by
  intro word row flip sign decoded
  let old i := mbqcOriginalRealFront rows cols k hc i
  let next i := mbqcOriginalRealFront rows cols (k+1) hc i
  let left := mbqcOriginalHorizontalLeft h
  let right := mbqcOriginalHorizontalRight h
  let A := mbqcOriginalHorizontalSurvivors h
  let E := mbqcOriginalHorizontalInputChart h Unit
  let F := mbqcOriginalHorizontalOutputChart h Unit
  let Rest := MBQCOriginalHorizontalRest h Unit
  let _ : Fintype Rest := Fintype.ofFinite _
  have hFront := mbqcOriginalRealFront_horizontal h hc
  have hRow : right.val.1 = row := rfl
  have hRight : next row = right := by rw [← hRow]; exact hFront.2
  have hLeft : old row = left := hFront.1
  have hNextAway (i : Fin rows) (hi : i ≠ row) : next i ≠ right := by
    intro he
    exact hi (congrArg (fun v : Live rows cols (k+1) => v.val.1) he)
  have hOldAway (i : Fin rows) (hi : i ≠ row) : (A (next i)).val = old i :=
    mbqcOriginalRealFront_horizontal_away h hc i (fun he => hi (Fin.ext he))
  let fresh (z : Rest) := ∏ v : {v : Live rows cols (k+1) // v ≠ right}, realFutureWeight hc v.val (z.1 v)
  let ψ (s : Bool × Rest) := u (fun i => if hi : i = row then s.1 else s.2.1 ⟨next i,hNextAway i hi⟩) * fresh s.2
  have hRead (p : MBQCOriginalCopyBasis rows cols Unit k) :
      E p = (nativeMBQCMeasuredBit.symm (p.1 left),F (fun j => p.1 (A j).val,p.2)) := by
    change ((Equiv.refl _).prodCongr F) (mbqcOriginalCopyMeasuredEquiv Unit h p) = _
    rw [mbqcOriginalCopyMeasuredEquiv_value]
    rfl
  have hFutureLeft (b : Bool) : realFutureWeight hc left b = 1 := by
    exact if_pos hLeft
  have hFutureRight (b : Bool) : realFutureWeight hc (A right).val b = equatorialState 0 b := by
    have hAddr : (A right).val.val = right.val := mbqcOriginalHorizontalSurvivors_address h right
    have hr := congrArg Prod.fst hAddr
    have hActive : old (A right).val.val.1 = left := (congrArg old (hr.trans hRow)).trans hLeft
    have hNe : old (A right).val.val.1 ≠ (A right).val := by
      intro he
      exact (A right).property (congrArg Subtype.val (he.symm.trans hActive))
    exact if_neg hNe
  have hInput : mbqcOriginalRealLive hc u ∘ E.symm = fun p : NativeMeasuredWord 1 × (Bool × Rest) =>
      ψ (nativeMBQCMeasuredBit p.1,p.2.2) * equatorialState 0 p.2.1 := by
    funext z
    obtain ⟨p,rfl⟩ := E.surjective z
    rw [Function.comp_apply,Equiv.symm_apply_apply,hRead,Equiv.apply_symm_apply]
    let T := A.trans (Equiv.subtypeEquivRight (fun a => not_congr Subtype.val_injective.eq_iff))
    let f (v : {v : Live rows cols k // v ≠ left}) := realFutureWeight hc v.val (p.1 v.val)
    let survivor (v : Live rows cols (k+1)) := p.1 (A v).val
    have hFactor : (∏ v : Live rows cols k, realFutureWeight hc v (p.1 v)) =
        equatorialState 0 (survivor right) * fresh (F (survivor,p.2)).2 := by
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ left,hFutureLeft,one_mul]
      have hReindex : (∏ v : {v : Live rows cols k // v ≠ left}, realFutureWeight hc v.val (p.1 v.val)) =
          ∏ v : Live rows cols (k+1), realFutureWeight hc (A v).val (survivor v) := (T.prod_comp f).symm
      rw [hReindex]
      change (∏ v : Live rows cols (k+1), realFutureWeight hc (A v).val (survivor v)) = _
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ right,hFutureRight]
      congr 1
      apply Finset.prod_congr rfl
      intro v _
      exact horizontal_future_retain h hc v.val v.property (survivor v.val)
    have hArgs : (fun i => p.1 (old i)) =
        fun i => if hi : i = row then p.1 left else (F (survivor,p.2)).2.1 ⟨next i,hNextAway i hi⟩ := by
      funext i
      by_cases hi : i = row
      · rw [dif_pos hi,hi,hLeft]
      · rw [dif_neg hi]
        change p.1 (old i) = p.1 (A (next i)).val
        rw [hOldAway i hi]
    change u (fun i => p.1 (old i)) * (∏ v : Live rows cols k, realFutureWeight hc v (p.1 v)) =
      ψ (p.1 left,(F (survivor,p.2)).2) * equatorialState 0 (survivor right)
    rw [hFactor,hArgs]
    unfold ψ
    ring
  rw [mbqcOriginalCopyPlainAdvance_horizontal h,hInput]
  funext p
  let read := fun i => p.1 (next i)
  have hFresh : (∏ v : Live rows cols (k+1), realFutureWeight hc v (p.1 v)) = fresh (F p).2 := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ right]
    have hOne : realFutureWeight hc right (p.1 right) = 1 := if_pos hFront.2
    rw [hOne,one_mul]
    rfl
  have hUpdate (b : Bool) : ψ (b,(F p).2) = u (Function.update read row b) * fresh (F p).2 := by
    unfold ψ
    congr 2
    funext i
    by_cases hi : i = row
    · rw [dif_pos hi,hi,Function.update_self]
    · rw [dif_neg hi,Function.update_of_ne hi]
      rfl
  calc
    _ = realTeleportPauliRecord (angle r c) flip sign (fun b => ψ (b,(F p).2)) (decoded,p.1 right) :=
      nativeMBQCOriginalHorizontalClearRow_realRecord (angle r c) ψ (word q.1,word q.2) (word d) (F p).1 (F p).2
    _ = _ := by
      change _ = realPauliRowResponse (angle r c) flip sign decoded row u read *
        ∏ v : Live rows cols (k+1), realFutureWeight hc v (p.1 v)
      rw [hFresh]
      simp_rw [hUpdate]
      have hBit : p.1 right = read row := by change p.1 right = p.1 (next row); rw [hRight]
      rw [hBit,realPauliRowResponse,realTeleportPauliRecord_factor,realTeleportPauliRecord_factor]
      simp only [Matrix.mulVec,dotProduct,Finset.sum_mul,mul_assoc]

private theorem realCZ_apply (v : Bool × Bool → ℂ) (a b : Bool) :
    (controlled pauliZ *ᵥ v) (a,b) = if a && b then -v (a,b) else v (a,b) := by
  cases a <;> cases b <;>
    simp [controlled,pauliZ,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]

/-- The CZ at an actual original vertical cut is precisely the same
logical CZ on the two live rows, while all fresh inputs remain placed. -/
theorem mbqcOriginalRealLive_vertical {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (hc : 0 < cols)
    (angle : ℕ → ℕ → ZMod 8) (u : QState rows)
    (q : W rows cols k × W rows cols k) (d : W rows cols k) :
    let a := (mbqcOriginalVerticalEndpoints h 0).val.1
    let b := (mbqcOriginalVerticalEndpoints h 1).val.1
    let u' : QState rows := fun x => if x a && x b then -u x else u x
    mbqcOriginalCopyPlainAdvance rows cols Unit (fun a b => .real (angle a b)) k
        (mbqcOriginalRealLive hc u) q d = mbqcOriginalRealLive hc u' := by
  intro a b u'
  let T := mbqcOriginalVerticalRetain h
  let A := mbqcOriginalVerticalEndpoints h 0
  let B := mbqcOriginalVerticalEndpoints h 1
  let E := mbqcOriginalVerticalChart h Unit
  let R := MBQCOriginalVerticalRest h Unit
  let _ : Fintype R := Fintype.ofFinite _
  let ψ : MBQCOriginalCopyBasis rows cols Unit k → ℂ := mbqcOriginalRealLive hc u
  let old i := mbqcOriginalRealFront rows cols k hc i
  let next i := mbqcOriginalRealFront rows cols (k+1) hc i
  have hFront := mbqcOriginalRealFront_vertical h hc
  have hA : old a = A := hFront.1 0
  have hB : old b = B := hFront.1 1
  have hMoved (i : Fin rows) : T (next i) = old i := hFront.2 i
  have hPlaced : mbqcOriginalVerticalPlacedUndo h Unit *ᵥ ψ = mbqcOriginalRealLive hc u' := by
    funext p
    unfold mbqcOriginalVerticalPlacedUndo
    simp only [Matrix.submatrix_mulVec_equiv,Function.comp_apply]
    have hRead : E p = ((p.1 A,p.1 B),(E p).2) := rfl
    have hInput : ((p.1 A,p.1 B),(E p).2) = mbqcOriginalVerticalChart h Unit p := hRead.symm
    nth_rw 1 [hRead]
    simp only [mbqcKroneckerIdentityFiber]
    rw [realCZ_apply,hInput]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    change (if p.1 A && p.1 B then -ψ p else ψ p) =
      (if p.1 (old a) && p.1 (old b) then -u (fun i => p.1 (old i)) else u (fun i => p.1 (old i))) *
        ∏ v : Live rows cols k, realFutureWeight hc v (p.1 v)
    rw [hA,hB]
    unfold ψ mbqcOriginalRealLive
    split <;> simp only [neg_mul, old]
  rw [mbqcOriginalCopyPlainAdvance_vertical h,hPlaced,mbqcOriginalCopyVerticalEquiv_transport]
  funext p
  let f (v : Live rows cols k) := realFutureWeight hc v (p.1 (T.symm v))
  have hFuture (v : Live rows cols (k+1)) : f (T v) = realFutureWeight hc v (p.1 v) := by
    have hAddr := mbqcOriginalVerticalRetain_address h v
    have hRow := congrArg Prod.fst hAddr
    change (if old (T v).val.1 = T v then 1 else equatorialState 0 (p.1 (T.symm (T v)))) =
      (if next v.val.1 = v then 1 else equatorialState 0 (p.1 v))
    rw [T.symm_apply_apply,congrArg old hRow,← hMoved v.val.1]
    simp only [T.injective.eq_iff]
  change u' (fun i => p.1 (T.symm (old i))) * (∏ v : Live rows cols k, f v) =
    u' (fun i => p.1 (next i)) * ∏ v : Live rows cols (k+1), realFutureWeight hc v (p.1 v)
  have hArg : (fun i => p.1 (T.symm (old i))) = fun i => p.1 (next i) := by
    funext i
    rw [← hMoved i,T.symm_apply_apply]
  rw [hArg,← T.prod_comp f]
  simp only [hFuture]

/-- The original all-plus real copy starts in the live logical chart,
with every other original graph vertex still in its source input. -/
theorem mbqcOriginalRealLive_plus {rows cols k : ℕ} (hc : 0 < cols)
    (p : MBQCOriginalCopyBasis rows cols Unit k) :
    mbqcOriginalRealLive hc (fun x => ∏ i, equatorialState 0 (x i)) p =
      ∏ v : Live rows cols k, equatorialState 0 (p.1 v) := by
  let front i := mbqcOriginalRealFront rows cols k hc i
  let active (v : Live rows cols k) := front v.val.1 = v
  let f (v : Live rows cols k) := equatorialState 0 (p.1 v)
  let e : Fin rows ≃ {v : Live rows cols k // active v} :=
    { toFun := fun i => ⟨front i,rfl⟩
      invFun := fun v => v.val.val.1
      left_inv := fun _ => rfl
      right_inv := fun v => Subtype.ext v.property }
  have hFront : (∏ i, f (front i)) = ∏ v : {v // active v}, f v.val :=
    e.prod_comp (fun v => f v.val)
  have hFuture : (∏ v : Live rows cols k, realFutureWeight hc v (p.1 v)) =
      ∏ v : {v // ¬ active v}, f v.val := by
    rw [← Fintype.prod_subtype_mul_prod_subtype active (fun v => realFutureWeight hc v (p.1 v))]
    have ha : (∏ v : {v // active v}, realFutureWeight hc v.val (p.1 v.val)) = 1 := by
      apply Finset.prod_eq_one
      intro v _
      exact if_pos v.property
    rw [ha,one_mul]
    apply Finset.prod_congr rfl
    intro v _
    exact if_neg v.property
  change (∏ i, f (front i)) * (∏ v : Live rows cols k, realFutureWeight hc v (p.1 v)) = ∏ v, f v
  rw [hFront,hFuture,Fintype.prod_subtype_mul_prod_subtype]

/-- The completed original real copy has only its original final-column
logical rows. Their extraction stays in physical row order. -/
theorem mbqcOriginalRealLive_terminal {rows cols : ℕ} (hc : 0 < cols) (u : QState rows)
    (p : MBQCOriginalCopyBasis rows cols Unit (brickworkEdges rows cols).length) :
    mbqcOriginalRealLive hc u p = u (fun i => p.1 (mbqcOriginalRealFront rows cols (brickworkEdges rows cols).length hc i)) := by
  let k := (brickworkEdges rows cols).length
  have hActive (v : Live rows cols k) : mbqcOriginalRealFront rows cols k hc v.val.1 = v := by
    apply (mbqcOriginalRealFront_eq hc v).mpr
    by_cases hZero : v.val.2.val = 0
    · exact Or.inl hZero
    · right
      let col := v.val.2.val
      have hBound : col-1+1 < cols := by have := v.val.2.isLt; change col < cols at this; omega
      have hMem : BrickworkEdge.horizontal v.val.1.val (col-1) ∈ brickworkEdges rows cols :=
        List.mem_iff_getElem?.mpr ⟨_,brickworkHorizontalRound_getElem? v.val.1.isLt hBound⟩
      change BrickworkEdge.horizontal v.val.1.val (col-1) ∈ (brickworkEdges rows cols).take (brickworkEdges rows cols).length
      simpa only [List.take_length] using hMem
  have hProd : (∏ v : Live rows cols k, realFutureWeight hc v (p.1 v)) = 1 := by
    apply Finset.prod_eq_one
    intro v _
    exact if_pos (hActive v)
  change u (fun i => p.1 (mbqcOriginalRealFront rows cols k hc i)) *
    (∏ v : Live rows cols k, realFutureWeight hc v (p.1 v)) = _
  rw [hProd,mul_one]

end

end QSampVerif
