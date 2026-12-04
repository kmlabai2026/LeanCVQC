import Theorems.Lem_QSampVerif_NativeMBQCOriginalHorizontalChart
import Theorems.Lem_QSampVerif_NativeMBQCOriginalPadBank

set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 9300

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

private abbrev Live (rows cols : ℕ) (done : List BrickworkEdge) := MBQCOriginalLiveVertex rows cols done
private abbrev Before (rows cols k : ℕ) := Live rows cols ((brickworkEdges rows cols).take k)
private abbrev After (rows cols k : ℕ) := Live rows cols ((brickworkEdges rows cols).take (k+1))
private abbrev Key := MBQCPadWord.Key

/-- The actual one-bit measurement removes this original physical
graph coordinate. -/
def mbqcOriginalHorizontalLeft {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) : Before rows cols k := by
  let hb := brickworkEdges_inGrid rows cols (List.mem_iff_getElem?.mpr ⟨k,h⟩)
  have hr : r < rows := hb.1
  have hc : c+1 < cols := hb.2.2.2
  exact ⟨(⟨r,hr⟩,⟨c,by omega⟩),(mbqcOriginalHorizontal_live h hr hc).1⟩

private theorem horizontal_after_prefix {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) :
    (brickworkEdges rows cols).take (k+1) =
      (brickworkEdges rows cols).take k ++ [.horizontal r c] := by
  obtain ⟨hk,he⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.take_succ_eq_append_getElem hk,he]

/-- Each surviving vertex preserves precisely the same original graph
address through the measured native horizontal round. -/
noncomputable def mbqcOriginalHorizontalSurvivors {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) :
    After rows cols k ≃ {v : Before rows cols k // v.val ≠ (mbqcOriginalHorizontalLeft h).val} :=
  (Equiv.cast (congrArg (Live rows cols) (horizontal_after_prefix h))).trans
    (mbqcOriginalLive_remove rows cols ((brickworkEdges rows cols).take k) (mbqcOriginalHorizontalLeft h).val)

theorem mbqcOriginalLiveCast_address {rows cols : ℕ} {a b : List BrickworkEdge} (h : a = b) (v : Live rows cols a) :
    ((Equiv.cast (congrArg (Live rows cols) h)) v).val = v.val := by
  subst b
  rfl

/-- The surviving original graph vertex retains its original physical
row and column through the horizontal deletion. -/
theorem mbqcOriginalHorizontalSurvivors_address {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (v : After rows cols k) :
    ((mbqcOriginalHorizontalSurvivors h v).val).val = v.val :=
  mbqcOriginalLiveCast_address (horizontal_after_prefix h) v

private theorem horizontalSplit_transport {rows cols : ℕ} {before after : List BrickworkEdge}
    (left : Live rows cols before) (S : Type*)
    (h : after = before ++ [.horizontal left.val.1.val left.val.2.val])
    (x : (Live rows cols before → Bool) × S) :
    let e : (Live rows cols before → Bool) × S ≃ (Fin 1 → ZMod 2) × ((Live rows cols after → Bool) × S) := by
      rw [h]
      exact mbqcOriginalHorizontalSplit left S
    let R := (Equiv.cast (congrArg (Live rows cols) h)).trans
      (mbqcOriginalLive_remove rows cols before left.val)
    e x = (nativeMBQCMeasuredBit.symm (x.1 left),(fun i => x.1 (R i).val),x.2) := by
  subst after
  intro e R
  exact mbqcOriginalHorizontalSplit_apply left S x

/-- The full measured-cut basis equivalence reads exactly the reported
physical vertex and keeps the other original coordinates unchanged. -/
theorem mbqcOriginalCopyMeasuredEquiv_value {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (S : Type*)
    (x : MBQCOriginalCopyBasis rows cols S k) :
    mbqcOriginalCopyMeasuredEquiv S h x =
      (nativeMBQCMeasuredBit.symm (x.1 (mbqcOriginalHorizontalLeft h)),
        (fun i => x.1 ((mbqcOriginalHorizontalSurvivors h) i).val),x.2) := by
  exact horizontalSplit_transport (mbqcOriginalHorizontalLeft h) S (horizontal_after_prefix h) x

/-- The surviving original vertex table keeps the original physical pad
key at its original address. -/
noncomputable def mbqcOriginalHorizontalSurvivorKeys {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (key : Before rows cols k → Key) :
    After rows cols k → Key := fun i => key ((mbqcOriginalHorizontalSurvivors h) i).val

/-- On the exact original measured graph cut, the old pad table factors
as the original measured bit pad and the entire surviving key table. -/
theorem mbqcOriginalPadBank_horizontal {rows cols k r c : ℕ} {S : Type*}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (key : Before rows cols k → Key)
    (M : Matrix S S ℂ) :
    let e := (mbqcOriginalCopyMeasuredEquiv S h).trans ((nativeMBQCMeasuredBit).prodCongr (Equiv.refl _))
    let l := key (mbqcOriginalHorizontalLeft h)
    mbqcOriginalPadBank key M =
      (padXT l.1 l.2 ⊗ₖ mbqcOriginalPadBank (mbqcOriginalHorizontalSurvivorKeys h key) M).submatrix e e := by
  intro e l
  ext ⟨x,s⟩ ⟨y,t⟩
  let I := Before rows cols k
  let j := mbqcOriginalHorizontalLeft h
  let R := mbqcOriginalHorizontalSurvivors h
  let F (i : I) := padXT (key i).1 (key i).2 (x i) (y i)
  have hCut (z : MBQCOriginalCopyBasis rows cols S k) : e z = (z.1 j,(fun i => z.1 (R i).val),z.2) := by
    unfold e
    rw [Equiv.trans_apply,mbqcOriginalCopyMeasuredEquiv_value]
    exact congrArg (fun b => (b,(fun i => z.1 (R i).val),z.2)) (nativeMBQCMeasuredBit.apply_symm_apply (z.1 j))
  simp only [Matrix.submatrix_apply,hCut,Matrix.kronecker_apply]
  change (∏ i : I, F i) * M s t = F j * ((∏ i : After rows cols k, F (R i).val) * M s t)
  let hen : {v : I // v.val ≠ j.val} ≃ {v : I // v ≠ j} :=
    Equiv.subtypeEquivRight (fun _ => not_congr Subtype.val_injective.eq_iff)
  let P := R.trans hen
  have hSum : (∏ i : After rows cols k, F (R i).val) = ∏ i : {v : I // v ≠ j}, F i.val := by
    apply Fintype.prod_equiv P
    intro i
    change F (R i).val = F (hen (R i)).val
    unfold hen
    simp only [Equiv.subtypeEquivRight_apply]
  rw [hSum,mbqcCoordinateProd_focus j,mul_assoc]

end QSampVerif
