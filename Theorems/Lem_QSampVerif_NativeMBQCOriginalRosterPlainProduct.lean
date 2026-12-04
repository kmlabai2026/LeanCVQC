import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyPlainProduct
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCutData

set_option autoImplicit false
set_option maxHeartbeats 6900000
set_option maxRecDepth 9950

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

private abbrev CopyWord (plans : List MBQCCopyPlan) (i : Fin plans.length) (t : ℕ) :=
  MBQCOriginalLiveVertex plans[i].shape.rows plans[i].shape.columns
    ((brickworkEdges plans[i].shape.rows plans[i].shape.columns).take t) → Bool

abbrev MBQCOriginalRosterCopyWords (plans : List MBQCCopyPlan) (k : ℕ) (i : Fin plans.length) :=
  CopyWord plans i (mbqcOriginalCopyProgress plans k i)

/-- A product of the current under-pad clear copies with their
additional reference, on the exact original live roster. -/
noncomputable def mbqcOriginalRosterClearProduct {plans : List MBQCCopyPlan} {k : ℕ} {S : Type*}
    (u : ∀ i, MBQCOriginalRosterCopyWords plans k i → ℂ) (η : S → ℂ) (p : MBQCOriginalRosterBasis plans S k) : ℂ :=
  (∏ i, u i (p.1 i)) * η p.2

/-- Focus a product on its addressed original copy and retain the
unchanged product of idle copies and the original spectator. -/
theorem mbqcRosterProduct_focusEquiv {J S A : Type*} [Fintype J] [DecidableEq J] {U : J → Type*} {i : J}
    {V : {j : J // j ≠ i} → Type*} (e : U i ≃ A) (f : ∀ j : {j : J // j ≠ i}, U j.val ≃ V j)
    (u : ∀ j, U j → ℂ) (η : S → ℂ) :
    let X : ((∀ j, U j) × S) ≃ A × ((∀ j, V j) × S) :=
      (((Equiv.piSplitAt i U).prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _)).trans
        (e.prodCongr ((Equiv.piCongrRight f).prodCongr (Equiv.refl S)))
    (fun p : (∀ j, U j) × S => (∏ j, u j (p.1 j)) * η p.2) ∘ X.symm =
      fun z => u i (e.symm z.1) * ((∏ j : {j : J // j ≠ i}, u j.val ((f j).symm (z.2.1 j))) * η z.2.2) := by
  intro X
  funext z
  obtain ⟨p,rfl⟩ := X.surjective z
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  change (∏ j, u j (p.1 j)) * η p.2 = u i (e.symm (e (p.1 i))) *
    ((∏ j : {j : J // j ≠ i}, u j.val ((f j).symm (f j (p.1 j.val)))) * η p.2)
  simp only [Equiv.symm_apply_apply,Fintype.prod_eq_mul_prod_subtype_ne _ i,mul_assoc]

/-- One actual native graph cut updates only the original addressed
clear-copy factor. All idle copy factors are transported at their same
physical coordinates, and the separate reference is preserved. -/
theorem mbqcOriginalRosterCutAt_clear_product {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n)
    (u : ∀ j, MBQCOriginalRosterCopyWords plans k j → ℂ) (η : S → ℂ) :
    let D := mbqcOriginalRosterCutAt plans S hk cap mode s
    let i := mbqcOriginalEdgeCopy plans hk
    let r := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
    let input := Equiv.cast (congrArg (CopyWord plans i) (mbqcOriginalCopyProgress_current plans hk).1)
    let output := Equiv.cast (congrArg (CopyWord plans i) (mbqcOriginalCopyProgress_current plans hk).2)
    let idle (j : {j : Fin plans.length // j ≠ i}) :=
      Equiv.cast (congrArg (CopyWord plans j.val) (mbqcOriginalCopyProgress_away plans hk j.val j.property))
    ∀ (q : NativeMeasuredWord D.width × NativeMeasuredWord D.width) (d : NativeMeasuredWord D.width),
    let U := mbqcOriginalCopyPlainAdvance plans[i].shape.rows plans[i].shape.columns Unit (mode i) r
      (fun p => u i (input.symm p.1)) q d
    ∃ next : ∀ j, MBQCOriginalRosterCopyWords plans (k+1) j → ℂ,
      D.clear (mbqcOriginalRosterClearProduct u η) q d = mbqcOriginalRosterClearProduct next η ∧
      next i = (fun w => U (output w,())) ∧
      ∀ j : {j : Fin plans.length // j ≠ i}, next j.val = u j.val ∘ idle j := by
  intro D i r input output idle q d U
  let E := mbqcOriginalRosterEdgeBefore plans S hk
  let F := mbqcOriginalRosterEdgeAfter plans S hk
  let R := MBQCOriginalRosterRest plans S k i
  let _ : Fintype R := Fintype.ofFinite _
  let ref (p : R) := (∏ j : {j : Fin plans.length // j ≠ i}, u j.val (p.1 j)) * η p.2
  let I := Equiv.piSplitAt i (fun j => MBQCOriginalRosterCopyWords plans (k+1) j → ℂ)
  let next := I.symm ((fun w => U (output w,())),fun j => u j.val ∘ idle j)
  have hNext := I.apply_symm_apply ((fun w => U (output w,())),fun j => u j.val ∘ idle j)
  have hAt : next i = fun w => U (output w,()) := congrArg Prod.fst hNext
  have hAway : ∀ j : {j : Fin plans.length // j ≠ i}, next j.val = u j.val ∘ idle j :=
    fun j => congrFun (congrArg Prod.snd hNext) j
  refine ⟨next,?_,hAt,hAway⟩
  let w := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth plans[i].shape.rows plans[i].shape.columns r)
  let q₀ : w × w := q
  let d₀ : w := d
  change mbqcOriginalCopyPlainAdvance plans[i].shape.rows plans[i].shape.columns R (mode i) r
    (mbqcOriginalRosterClearProduct u η ∘ E.symm) q₀ d₀ ∘ F = _
  have hInput : mbqcOriginalRosterClearProduct u η ∘ E.symm = fun p => u i (input.symm p.1) * ref p.2 := by
    exact mbqcRosterProduct_focusEquiv (U := MBQCOriginalRosterCopyWords plans k) (i := i) input (fun _ => Equiv.refl _) u η
  have hLocal := mbqcOriginalCopyPlainAdvance_product (S := R) (rows := plans[i].shape.rows)
    (cols := plans[i].shape.columns) (k := r) (mbqcOriginalEdgeCopy_at plans hk) (mode i) (fun w => u i (input.symm w)) ref q₀ d₀
  rw [hInput,hLocal]
  have hOutput : mbqcOriginalRosterClearProduct next η ∘ F.symm =
      fun p => next i (output.symm p.1) * ((∏ j : {j : Fin plans.length // j ≠ i}, next j.val ((idle j).symm (p.2.1 j))) * η p.2.2) :=
    mbqcRosterProduct_focusEquiv (U := MBQCOriginalRosterCopyWords plans (k+1)) (i := i) output idle next η
  funext p
  have hOut := congrFun hOutput (F p)
  simp only [Function.comp_apply,Equiv.symm_apply_apply,Equiv.apply_symm_apply,hAt,hAway] at hOut
  exact hOut.symm

end QSampVerif
