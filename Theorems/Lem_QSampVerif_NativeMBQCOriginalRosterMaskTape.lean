import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterMaskCoins
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterReplayHistory

set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 9700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open HNTest.RSPMBQCSharedReplay
open scoped Classical

noncomputable section

private def nextClockCast (A : ℕ → Type) (k : ℕ) {h : ℕ} (j : Fin h) :
    A (k+j.succ.val) ≃ A ((k+1)+j.val) :=
  Equiv.cast (congrArg A (by rw [Fin.val_succ]; omega))

/-- The dependent chronological choice product has one entry at each
original clock of the specified interval. -/
def MBQCOriginalCopyChoices.ofArray (A : ℕ → Type) : (k h : ℕ) →
    (∀ j : Fin h, A (k+j.val)) ≃ MBQCOriginalCopyChoices A k h
  | _,0 => Equiv.ofUnique _ Unit
  | k,h+1 => (Fin.consEquiv (fun j : Fin (h+1) => A (k+j.val))).symm.trans
      ((Equiv.refl _).prodCongr ((Equiv.piCongrRight (nextClockCast A k)).trans (ofArray A (k+1) h)))

theorem MBQCOriginalCopyChoices.ofArray_ofFunction {A : ℕ → Type} (choice : ∀ j, A j) (k h : ℕ) :
    MBQCOriginalCopyChoices.ofArray A k h (fun i => choice (k+i.val)) = MBQCOriginalCopyChoices.ofFunction choice k h := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    have hLater (j : Fin h) : nextClockCast A k j (choice (k+j.succ.val)) = choice ((k+1)+j.val) := by
      have hCast (a b : ℕ) (he : a = b) : (Equiv.cast (congrArg A he)) (choice a) = choice b := by subst b; rfl
      exact hCast _ _ (by rw [Fin.val_succ]; omega)
    change (choice k,MBQCOriginalCopyChoices.ofArray A (k+1) h (fun j => nextClockCast A k j (choice (k+j.succ.val)))) = _
    simp only [hLater,ih,MBQCOriginalCopyChoices.ofFunction]

private def maskIsBit (plans : List MBQCCopyPlan) (j : Fin (mbqcPlanEdgeRounds plans)) : Prop :=
  mbqcOriginalRosterGraphWidth plans j = 1

private theorem maskType_of_width {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (j : Fin (mbqcPlanEdgeRounds plans)) :
    (mbqcOriginalRosterCuts plans S cap mode step j).Mask = if maskIsBit plans j then Bool else Unit := by
  let i := mbqcOriginalEdgeCopy plans j.isLt
  let off := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) j).2
  unfold maskIsBit mbqcOriginalRosterCuts mbqcOriginalRosterGraphWidth
  rw [dif_pos j.isLt,dif_pos j.isLt]
  change mbqcOriginalCopyFreshMask plans[i].shape.rows plans[i].shape.columns off =
    @ite Type (mbqcOriginalCopyMeasuredWidth plans[i].shape.rows plans[i].shape.columns off = 1)
      (Classical.propDecidable _) Bool Unit
  unfold mbqcOriginalCopyFreshMask mbqcOriginalCopyMeasuredWidth
  split <;> simp_all

/-- Every original native mask in the graph tape owns its measured
clock bit. Vertical commands carry a single possible empty value. -/
def mbqcOriginalRosterMaskFromClocks {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) :
    (MBQCOriginalRosterMeasuredClock plans → Bool) ≃
      MBQCOriginalCopyChoices (fun j => (mbqcOriginalRosterCuts plans S cap mode step j).Mask) 0 (mbqcPlanEdgeRounds plans) := by
  let D j := (mbqcOriginalRosterCuts plans S cap mode step j).Mask
  let E := Equiv.piEquivPiSubtypeProd (maskIsBit plans) (fun j : Fin (mbqcPlanEdgeRounds plans) => D j.val)
  let measured := Equiv.piCongrRight (fun j : MBQCOriginalRosterMeasuredClock plans =>
    Equiv.cast ((maskType_of_width plans S cap mode step j.val).trans (if_pos j.property)))
  let idle := Equiv.piCongrRight (fun j : {j : Fin (mbqcPlanEdgeRounds plans) // ¬ maskIsBit plans j} =>
    Equiv.cast ((maskType_of_width plans S cap mode step j.val).trans (if_neg j.property)))
  let discard := idle.trans (Equiv.ofUnique _ Unit)
  let flatten := (E.trans (measured.prodCongr discard)).symm
  exact (Equiv.prodUnique (MBQCOriginalRosterMeasuredClock plans → Bool) Unit).symm.trans
    (flatten.trans ((Equiv.piCongrRight (fun j : Fin (mbqcPlanEdgeRounds plans) =>
      Equiv.cast (congrArg D (Nat.zero_add j.val).symm))).trans
      (MBQCOriginalCopyChoices.ofArray D 0 (mbqcPlanEdgeRounds plans))))

/-- The full original verifier seed induces exactly the chronological
native mask tape, with the unused original source-slot bits separated. -/
def mbqcOriginalRosterMaskTapeEquiv {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) :
    (Fin (mbqcPlanVertices plans) → Bool) ≃
      MBQCOriginalCopyChoices (fun j => (mbqcOriginalRosterCuts plans S cap mode step j).Mask) 0 (mbqcPlanEdgeRounds plans) ×
        (MBQCOriginalRosterUnusedMask plans → Bool) :=
  (mbqcOriginalRosterMaskCoins plans).trans
    ((mbqcOriginalRosterMaskFromClocks plans S cap mode step).prodCongr (Equiv.refl _))

private theorem rosterMask_cast_heq {A B : Type} (h : A = B) (x : A) : HEq ((Equiv.cast h) x) x := by
  subst B
  rfl

private theorem maskFromClocks_eq_of_slots {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (coins : MBQCOriginalRosterMeasuredClock plans → Bool)
    (choice : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Mask)
    (hRead : ∀ j : MBQCOriginalRosterMeasuredClock plans, HEq (choice j.val.val) (coins j)) :
    mbqcOriginalRosterMaskFromClocks plans S cap mode step coins = MBQCOriginalCopyChoices.ofFunction choice 0 (mbqcPlanEdgeRounds plans) := by
  let D j := (mbqcOriginalRosterCuts plans S cap mode step j).Mask
  let E := Equiv.piEquivPiSubtypeProd (maskIsBit plans) (fun j : Fin (mbqcPlanEdgeRounds plans) => D j.val)
  let measured := Equiv.piCongrRight (fun j : MBQCOriginalRosterMeasuredClock plans =>
    Equiv.cast ((maskType_of_width plans S cap mode step j.val).trans (if_pos j.property)))
  let idle := Equiv.piCongrRight (fun j : {j : Fin (mbqcPlanEdgeRounds plans) // ¬ maskIsBit plans j} =>
    Equiv.cast ((maskType_of_width plans S cap mode step j.val).trans (if_neg j.property)))
  let flatten := E.trans (measured.prodCongr (idle.trans (Equiv.ofUnique _ Unit)))
  have hFlatten : flatten (fun j => choice j.val) = (coins,()) := by
    apply Prod.ext
    · funext j
      change ((Equiv.cast ((maskType_of_width plans S cap mode step j.val).trans (if_pos j.property)))
        (choice j.val.val)) = coins j
      exact eq_of_heq ((rosterMask_cast_heq _ _).trans (hRead j))
    · exact Subsingleton.elim _ _
  have hInvert : flatten.symm (coins,()) = fun j : Fin (mbqcPlanEdgeRounds plans) => choice j.val := by rw [← hFlatten,Equiv.symm_apply_apply]
  let e : (∀ j : Fin (mbqcPlanEdgeRounds plans), D j.val) ≃ (∀ j : Fin (mbqcPlanEdgeRounds plans), D (0+j.val)) :=
    Equiv.piCongrRight (fun j => Equiv.cast (congrArg D (Nat.zero_add j.val).symm))
  change MBQCOriginalCopyChoices.ofArray D 0 (mbqcPlanEdgeRounds plans) (e (flatten.symm (coins,()))) = _
  rw [hInvert,← MBQCOriginalCopyChoices.ofArray_ofFunction]
  apply congrArg (MBQCOriginalCopyChoices.ofArray D 0 (mbqcPlanEdgeRounds plans))
  funext j
  have hCast {a b : ℕ} (h : a = b) : (Equiv.cast (congrArg D h)) (choice a) = choice b := by subst b; rfl
  exact hCast (Nat.zero_add j.val).symm

/-- The chronological uniform-mask equivalence evaluates to exactly
what the original verifier reads from its full original source-slot tape. -/
theorem mbqcOriginalRosterMaskTapeEquiv_replay {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (keys : List Key) (seed : Fin (mbqcPlanVertices plans) → Bool)
    (V : ClassicalVerifier) (x : Str) (tr : Transcript) (step : ℕ → RoundStep n) :
    let B := mbqcOriginalRosterReplay plans keys (List.ofFn seed) V x tr
    let cap := V.msgBound x
    let mode j := (B j).choice.mode
    (mbqcOriginalRosterMaskTapeEquiv plans S cap mode step seed).1 =
      MBQCOriginalCopyChoices.ofFunction (mbqcOriginalRosterReplayMask plans S cap B step) 0 (mbqcPlanEdgeRounds plans) := by
  intro B cap mode
  let coins := (mbqcOriginalRosterMaskCoins plans seed).1
  change mbqcOriginalRosterMaskFromClocks plans S cap mode step coins = _
  apply maskFromClocks_eq_of_slots
  intro j
  obtain ⟨⟨i,row,col⟩,rfl⟩ := (mbqcOriginalRosterMeasuredSiteEquiv plans).surjective j
  let v : MBQCOriginalRosterMeasuredSite plans := ⟨i,row,col⟩
  let k := mbqcOriginalRosterSiteClock plans i (row,col)
  have hc : col.val+1 < plans[i].shape.columns := by have := col.isLt; omega
  obtain ⟨hk,hOwner,hEdge⟩ := mbqcOriginalRosterHorizontal_address_at plans i row.val col.val row.isLt hc
  change k < mbqcPlanEdgeRounds plans at hk
  change mbqcOriginalEdgeCopy plans hk = i at hOwner
  let off := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
  change (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[off]? = some (.horizontal row.val col.val) at hEdge
  have hMask := mbqcOriginalRosterReplayMask_at (S := S) plans cap B step k hk
  have hLocal : HEq (mbqcOriginalRosterReplayMaskAt plans S hk cap B (step k)) ((B i).mask row.val col.val) := by
    change HEq (mbqcOriginalCopyReplayMask plans[mbqcOriginalEdgeCopy plans hk].shape.rows
      plans[mbqcOriginalEdgeCopy plans hk].shape.columns off (B (mbqcOriginalEdgeCopy plans hk))) _
    have hSame {a b : Fin plans.length} (he : a = b) :
        HEq (mbqcOriginalCopyReplayMask plans[a].shape.rows plans[a].shape.columns off (B a))
          (mbqcOriginalCopyReplayMask plans[b].shape.rows plans[b].shape.columns off (B b)) := by
      subst b
      rfl
    have hBit := mbqcOriginalCopyReplayMask_horizontal hEdge (B i)
    exact (hSame hOwner).trans ((rosterMask_cast_heq _ _).symm.trans (heq_of_eq hBit))
  have hRead := mbqcOriginalRosterMaskCoins_replay plans keys seed V x tr v
  change (B i).mask row.val col.val = coins (mbqcOriginalRosterMeasuredSiteEquiv plans v) at hRead
  exact hMask.trans (hLocal.trans (heq_of_eq hRead))

end

end QSampVerif
