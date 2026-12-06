import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyReference
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyBudget
import Theorems.Lem_QSampVerif_DistillationLiveReference

set_option autoImplicit false
set_option maxHeartbeats 7800000
set_option maxRecDepth 11600

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := NativeMeasuredWord 1
private abbrev Copy (rows cols r : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take r) → Bool

/-- Reindex a maximally mixed live register without changing its
arbitrary retained reference. -/
theorem mbqcLiveReference_reindex {A B S : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (e : A ≃ B) (Ω : Matrix S S ℂ) :
    (liveReference B Ω).submatrix (e.prodCongr (Equiv.refl S)) (e.prodCongr (Equiv.refl S)) =
      liveReference A Ω := by
  ext ⟨a,s⟩ ⟨b,t⟩
  have hCard := Fintype.card_congr e
  change liveReference B Ω (e a,s) (e b,t) = liveReference A Ω (a,s) (b,t)
  simp only [liveReference,Matrix.kronecker_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,e.injective.eq_iff,hCard]

/-- Separating the addressed live register from idle live coordinates
keeps both maximally mixed and preserves the same arbitrary spectator. -/
theorem mbqcLiveReference_regroup {L A B S : Type*} [Fintype L] [Fintype A] [Fintype B]
    [DecidableEq L] [DecidableEq A] [DecidableEq B] (e : L ≃ A × B) (Ω : Matrix S S ℂ) :
    let E := ((e.prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _))
    (liveReference A (liveReference B Ω)).submatrix E E = liveReference L Ω := by
  intro E
  ext ⟨p,s⟩ ⟨q,t⟩
  have hCard : (Fintype.card L : ℂ) = (Fintype.card A : ℂ) * (Fintype.card B : ℂ) := by
    rw [Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul]
  have hEq : (e p).1 = (e q).1 ∧ (e p).2 = (e q).2 ↔ p = q := by
    rw [← Prod.ext_iff,e.injective.eq_iff]
  change liveReference A (liveReference B Ω) ((e p).1,(e p).2,s) ((e q).1,(e q).2,t) = _
  simp only [liveReference,Matrix.kronecker_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,hCard,mul_inv_rev]
  by_cases ha : (e p).1 = (e q).1 <;> by_cases hb : (e p).2 = (e q).2 <;>
    simp only [← hEq,ha,hb,if_true,if_false,true_and,false_and,mul_zero,zero_mul,mul_one]
  ring

def mbqcOriginalHorizontalSplitLive {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) : Copy rows cols k ≃ W × Copy rows cols (k+1) :=
  ((Equiv.prodUnique _ Unit).symm.trans (mbqcOriginalCopyMeasuredEquiv Unit h)).trans
    ((Equiv.refl _).prodCongr (Equiv.prodUnique _ Unit))

private theorem horizontalSplitLive_apply {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (w : Copy rows cols k) :
    mbqcOriginalHorizontalSplitLive h w =
      (nativeMBQCMeasuredBit.symm (w (mbqcOriginalHorizontalLeft h)),fun i => w ((mbqcOriginalHorizontalSurvivors h i).val)) := by
  unfold mbqcOriginalHorizontalSplitLive
  simp only [Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.prodUnique_symm_apply,mbqcOriginalCopyMeasuredEquiv_value]
  rfl

theorem mbqcOriginalHorizontalSplitLive_chart {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (S : Type*) :
    mbqcOriginalCopyMeasuredEquiv S h = (liveBasisSplit (S := S) (mbqcOriginalHorizontalSplitLive h)).symm := by
  ext ⟨w,s⟩ : 1
  rw [mbqcOriginalCopyMeasuredEquiv_value]
  change _ = ((mbqcOriginalHorizontalSplitLive h w).1,(mbqcOriginalHorizontalSplitLive h w).2,s)
  rw [horizontalSplitLive_apply]

private theorem verticalChart_product {rows cols k r c : ℕ} {S : Type*}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    ∃ e : Copy rows cols (k+1) ≃ Copy rows cols k,
      mbqcOriginalCopyVerticalEquiv S h = e.prodCongr (Equiv.refl S) := by
  have hp : (brickworkEdges rows cols).take (k+1) = (brickworkEdges rows cols).take k ++ [.vertical r c] := by
    obtain ⟨hk,hEdge⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.take_succ_eq_append_getElem hk,hEdge]
  let copy (l : List BrickworkEdge) := MBQCOriginalLiveVertex rows cols l → Bool
  have hMove (l : List BrickworkEdge) (he : l = (brickworkEdges rows cols).take k ++ [.vertical r c]) :
      ∃ e : copy l ≃ Copy rows cols k, (show (copy l × S) ≃ (Copy rows cols k × S) from by
        rw [he]
        exact (Equiv.arrowCongr (mbqcOriginalLive_vertical rows cols _ r c) (Equiv.refl Bool)).prodCongr (Equiv.refl S)) =
      e.prodCongr (Equiv.refl S) := by
    subst l
    exact ⟨_,rfl⟩
  exact hMove _ hp

private theorem referenceLayout_horizontal {rows cols k r c : ℕ} (S : Type*)
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) :
    mbqcOriginalCopyReferenceLayout rows cols S k = .measured (mbqcOriginalCopyMeasuredEquiv S h).symm := by
  unfold mbqcOriginalCopyReferenceLayout
  split
  · rename_i r₀ c₀ h₀
    cases Option.some.inj (h.symm.trans h₀)
    rfl
  · rename_i r₀ c₀ h₀
    rw [h] at h₀
    cases h₀
  · rename_i h₀
    rw [h] at h₀
    cases h₀

private theorem referenceLayout_vertical {rows cols k r c : ℕ} (S : Type*)
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    mbqcOriginalCopyReferenceLayout rows cols S k = .raw (mbqcOriginalCopyVerticalEquiv S h) := by
  unfold mbqcOriginalCopyReferenceLayout
  split
  · rename_i r₀ c₀ h₀
    rw [h] at h₀
    cases h₀
  · rename_i r₀ c₀ h₀
    cases Option.some.inj (h.symm.trans h₀)
    rfl
  · rename_i h₀
    rw [h] at h₀
    cases h₀

/-- Pulling back a canonical live reference at an original graph edge
restores exactly the measuredly consumed bit and leaves the spectator
density unchanged. -/
theorem mbqcOriginalCopyReferenceLayout_prior_live {rows cols k : ℕ} {S : Type*}
    (hk : k < (brickworkEdges rows cols).length) (Ω : Matrix S S ℂ) :
    (mbqcOriginalCopyReferenceLayout rows cols S k).prior (liveReference (Copy rows cols (k+1)) Ω) =
      liveReference (Copy rows cols k) Ω := by
  have hs := List.getElem?_eq_getElem hk
  cases hEdge : (brickworkEdges rows cols)[k]
  case horizontal r c =>
    have h := hs.trans (congrArg some hEdge)
    rw [referenceLayout_horizontal S h,NativeMBQCReferenceLayout.prior,Equiv.symm_symm]
    let e := mbqcOriginalHorizontalSplitLive h
    have hChart := mbqcOriginalHorizontalSplitLive_chart (S := S) h
    have hSplit := liveReference_split e Ω
    have hReindex := congrArg (fun M => Matrix.submatrix M (liveBasisSplit (S := S) e).symm
      (liveBasisSplit (S := S) e).symm) hSplit
    have hAgain : ((liveReference (Copy rows cols k) Ω).submatrix (liveBasisSplit (S := S) e)
        (liveBasisSplit (S := S) e)).submatrix (liveBasisSplit (S := S) e).symm (liveBasisSplit (S := S) e).symm =
        liveReference (Copy rows cols k) Ω := by
      ext p q
      simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply]
    rw [hAgain] at hReindex
    rw [hChart]
    exact hReindex.symm
  case vertical r c =>
    have h := hs.trans (congrArg some hEdge)
    obtain ⟨e,he⟩ := verticalChart_product (S := S) h
    rw [referenceLayout_vertical S h,NativeMBQCReferenceLayout.prior,he]
    exact mbqcLiveReference_reindex e.symm Ω


end

end QSampVerif
