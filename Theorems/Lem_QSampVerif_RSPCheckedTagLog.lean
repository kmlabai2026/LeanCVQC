import Theorems.Lem_QSampVerif_RSPTagCheckedPorts
import Theorems.Lem_QSampVerif_RSPHonestTagPlacement
import Theorems.Lem_QSampVerif_RSPCheckedTagAssignments
import Theorems.Lem_QSampVerif_RSPTagUntestedLog
import Theorems.Lem_QSampVerif_RSPTagLiteralAverage

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical

private def replaceSourceTags (tag : ℕ → Fin 8 → Option (Axis × Bool))
    (k : ℕ) (p : RSPRetainedPreparation) : RSPRetainedPreparation :=
  let f (i : Fin 8) := (tag k i).getD (p.axes i.succ, p.label i.succ)
  { p with axes := Fin.cons (p.axes 0) (fun i => (f i).1),
           label := Fin.cons (p.label 0) (fun i => (f i).2) }

private theorem mapIdx_preserve {A B : Type*} (f : ℕ → A → A) (g : A → B)
    (hf : ∀ i x, g (f i x) = g x) (L : List A) : (L.mapIdx f).map g = L.map g := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, List.getElem?_mapIdx]
  cases L[i]? <;> simp only [Option.map_none, Option.map_some, hf]

variable (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r))

private noncomputable def rspCheckedTagAssignment
    (a : Fin (Fintype.card (RSPCheckedTagEdge r S)) → RSPTagPairLabel)
    (p : RSPTagVertex r × Fin 8) : Option (Axis × Bool) :=
  let port := rspCheckedTagPort r S
  if h : p ∈ Set.range port then
    let i := (Equiv.ofInjective port port.injective).symm ⟨p,h⟩
    some (bif i.2 then (a i.1).2 else (a i.1).1)
  else none

private theorem rspCheckedTagAssignment_at
    (a : Fin (Fintype.card (RSPCheckedTagEdge r S)) → RSPTagPairLabel)
    (i : Fin (Fintype.card (RSPCheckedTagEdge r S)) × Bool) :
    rspCheckedTagAssignment r S a (rspCheckedTagPort r S i) =
      some (bif i.2 then (a i.1).2 else (a i.1).1) := by
  unfold rspCheckedTagAssignment
  rw [dif_pos ⟨i,rfl⟩]
  simp only [show (⟨rspCheckedTagPort r S i, _⟩ :
      Set.range (rspCheckedTagPort r S)) = Equiv.ofInjective _ (rspCheckedTagPort r S).injective i from rfl,
    Equiv.symm_apply_apply]

private noncomputable def rspCheckedTagOrdinal
    (a : Fin (Fintype.card (RSPCheckedTagEdge r S)) → RSPTagPairLabel)
    (k : ℕ) (j : Fin 8) : Option (Axis × Bool) :=
  if h : k < r*r then rspCheckedTagAssignment r S a ((rspTagVertexOrder r).symm ⟨k,h⟩,j) else none

/-- Change just the checked, pristine tag ports in the original log. The
attempt indices, test outcomes and computation labels remain fixed. -/
noncomputable def RSPAttemptLog.withCheckedTags (log : RSPAttemptLog)
    (a : Fin (Fintype.card (RSPCheckedTagEdge r S)) → RSPTagPairLabel) : RSPAttemptLog :=
  { log with retained := (log.retained.reverse.mapIdx (replaceSourceTags (rspCheckedTagOrdinal r S a))).reverse }

variable (log : RSPAttemptLog)
variable (a : Fin (Fintype.card (RSPCheckedTagEdge r S)) → RSPTagPairLabel)

theorem RSPAttemptLog.withCheckedTags_question :
    rspVerifierTagMessage r (log.withCheckedTags r S a) = rspVerifierTagMessage r log := by
  simp only [rspVerifierTagMessage, RSPAttemptLog.withCheckedTags, List.reverse_reverse]
  rw [mapIdx_preserve (replaceSourceTags (rspCheckedTagOrdinal r S a))
    (fun kept => unary kept.attempt) (fun _ _ => rfl)]

theorem RSPAttemptLog.withCheckedTags_score (C₀ d K : ℕ) :
    rspAttemptChecks C₀ d K (log.withCheckedTags r S a) = rspAttemptChecks C₀ d K log := by
  simp only [rspAttemptChecks, RSPAttemptLog.withCheckedTags, List.length_reverse, List.length_mapIdx]

theorem RSPAttemptLog.withCheckedTags_computation :
    (log.withCheckedTags r S a).computationLabels = log.computationLabels := by
  simp only [RSPAttemptLog.computationLabels, RSPAttemptLog.withCheckedTags, List.reverse_reverse]
  exact mapIdx_preserve (replaceSourceTags (rspCheckedTagOrdinal r S a))
    rspComputationLabel (fun _ _ => rfl) _

theorem RSPAttemptLog.withCheckedTags_tag (hKeep : r*r ≤ log.retained.length)
    (p : RSPTagVertex r × Fin 8) :
    rspTagPrivateLabel r (log.withCheckedTags r S a) p =
      (rspCheckedTagAssignment r S a p).getD (rspTagPrivateLabel r log p) := by
  let j := rspTagVertexOrder r p.1
  have h : (rspTagVertexOrder r p.1).val < log.retained.reverse.length := by
    rw [List.length_reverse]
    exact j.isLt.trans_le hKeep
  unfold rspTagPrivateLabel RSPAttemptLog.withCheckedTags
  simp only [← rspTagVertexOrder_index r p.1, List.reverse_reverse, List.getElem?_mapIdx]
  rw [List.getElem?_eq_getElem h]
  simp only [Option.map_some, replaceSourceTags, Fin.cons_succ]
  have hOrdinal : rspCheckedTagOrdinal r S a j.val p.2 = rspCheckedTagAssignment r S a p := by
    unfold rspCheckedTagOrdinal
    rw [dif_pos j.isLt]
    change rspCheckedTagAssignment r S a ((rspTagVertexOrder r).symm (rspTagVertexOrder r p.1),p.2) = _
    rw [Equiv.symm_apply_apply, Prod.eta]
  rw [hOrdinal]

theorem RSPAttemptLog.withCheckedTags_tag_unchecked (hKeep : r*r ≤ log.retained.length)
    (p : RSPTagVertex r × Fin 8) (hp : p ∉ Set.range (rspCheckedTagPort r S)) :
    rspTagPrivateLabel r (log.withCheckedTags r S a) p = rspTagPrivateLabel r log p := by
  rw [RSPAttemptLog.withCheckedTags_tag r S log a hKeep]
  unfold rspCheckedTagAssignment
  rw [dif_neg hp]
  rfl

/-- The verifier's literal lookups on both sides of a checked edge read
the assigned private labels, at their original incidence coordinates. -/
theorem RSPAttemptLog.withCheckedTags_labels_at (hKeep : r*r ≤ log.retained.length)
    (i : Fin (Fintype.card (RSPCheckedTagEdge r S))) :
    let e := ((rspCheckedTagEdgeOrder r S) i).val
    rspTagPrivateLabel r (log.withCheckedTags r S a) (rspTagPort r (e,false)) = (a i).1 ∧
    rspTagPrivateLabel r (log.withCheckedTags r S a) (rspTagPort r (e,true)) = (a i).2 := by
  intro e
  change rspTagPrivateLabel r (log.withCheckedTags r S a) (rspCheckedTagPort r S (i,false)) = _ ∧
    rspTagPrivateLabel r (log.withCheckedTags r S a) (rspCheckedTagPort r S (i,true)) = _
  simp only [RSPAttemptLog.withCheckedTags_tag r S log a hKeep, rspCheckedTagAssignment_at, Option.getD_some]
  exact ⟨rfl,rfl⟩

/-- Splitting the actual original private label table and reloading
its checked labels reproduces the same original attempt log. -/
theorem RSPAttemptLog.withCheckedTags_original (log : RSPAttemptLog) :
    let a := (rspCheckedTagAssignments r S (rspTagPrivateLabel r log)).1
    log.withCheckedTags r S a = log := by
  intro a
  have hSame (p : RSPTagVertex r × Fin 8) :
      (rspCheckedTagAssignment r S a p).getD (rspTagPrivateLabel r log p) = rspTagPrivateLabel r log p := by
    by_cases hp : p ∈ Set.range (rspCheckedTagPort r S)
    · obtain ⟨⟨i,b⟩,rfl⟩ := hp
      rw [rspCheckedTagAssignment_at]
      have h := rspCheckedTagAssignments_pair r S (rspTagPrivateLabel r log) i
      change a i = _ at h
      rw [h]
      cases b <;> rfl
    · simp only [rspCheckedTagAssignment,dif_neg hp,Option.getD_none]
  have hMap : log.retained.reverse.mapIdx (replaceSourceTags (rspCheckedTagOrdinal r S a)) =
      log.retained.reverse := by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_mapIdx]
    cases hRecord : log.retained.reverse[j]? with
    | none => rfl
    | some p =>
      simp only [Option.map_some,Option.some.injEq]
      have hTag (i : Fin 8) :
          (rspCheckedTagOrdinal r S a j i).getD (p.axes i.succ,p.label i.succ) = (p.axes i.succ,p.label i.succ) := by
        by_cases hj : j < r*r
        · let v := (rspTagVertexOrder r).symm (⟨j,hj⟩ : Fin (r*r))
          have hv : (rspTagVertexOrder r v).val = j := congrArg Fin.val ((rspTagVertexOrder r).apply_symm_apply _)
          have hAt : rspTagPrivateLabel r log (v,i) = (p.axes i.succ,p.label i.succ) := by
            unfold rspTagPrivateLabel
            simp only [← rspTagVertexOrder_index r v,hv,hRecord]
          rw [rspCheckedTagOrdinal,dif_pos hj,← hAt]
          exact hSame (v,i)
        · simp only [rspCheckedTagOrdinal,dif_neg hj,Option.getD_none]
      have hAxes : (replaceSourceTags (rspCheckedTagOrdinal r S a) j p).axes = p.axes := by
        funext i
        refine Fin.cases rfl (fun i => ?_) i
        exact congrArg Prod.fst (hTag i)
      have hLabel : (replaceSourceTags (rspCheckedTagOrdinal r S a) j p).label = p.label := by
        funext i
        refine Fin.cases rfl (fun i => ?_) i
        exact congrArg Prod.snd (hTag i)
      cases p
      simp only [replaceSourceTags] at *
      congr
  unfold RSPAttemptLog.withCheckedTags
  rw [hMap,List.reverse_reverse]

end QSampVerif.HNTest
