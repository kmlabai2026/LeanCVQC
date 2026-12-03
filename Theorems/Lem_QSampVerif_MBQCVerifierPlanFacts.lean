import Theorems.Lem_QSampVerif_MBQCVerifierPlans

set_option autoImplicit false

namespace QSampVerif

def mbqcPlanVertices (plans : List MBQCCopyPlan) : ℕ :=
  ((plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.vertices).sum

def mbqcPlanEdgeRounds (plans : List MBQCCopyPlan) : ℕ :=
  ((plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.edgeRounds).sum

theorem mbqcVerifierCopies_at_zero (start : ℕ) (plans : List MBQCCopyPlan)
    (i : Fin (mbqcVerifierCopies 0 0 start plans).length) :
    let j : Fin plans.length := ⟨i.val,by simpa only [mbqcVerifierCopies_length] using i.isLt⟩
    let p := plans[j]
    let area := mbqcPlanVertices (plans.take i.val)
    (mbqcVerifierCopies 0 0 start plans)[i] =
      ⟨⟨p.shape.rows,p.shape.columns,area,area,start+mbqcPlanEdgeRounds (plans.take i.val)⟩,p.choice⟩ := by
  dsimp only
  have hi : i.val < plans.length := by simpa only [mbqcVerifierCopies_length] using i.isLt
  change (mbqcVerifierCopies 0 0 start plans)[i.val] = _
  rw [mbqcVerifierCopies_at 0 0 start plans i.val hi]
  simp only [Nat.zero_add]
  rfl

theorem mbqcVerifierCopies_orderedRounds (v m start : ℕ) (plans : List MBQCCopyPlan) :
    (mbqcVerifierCopies v m start plans).map MBQCVerifierCopy.rounds =
      (plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.edgeRounds := by
  apply List.ext_getElem
  · simp
  · intro i hLeft _
    have hi : i < plans.length := by simpa only [List.length_map,mbqcVerifierCopies_length] using hLeft
    simp only [List.getElem_map]
    rw [mbqcVerifierCopies_at _ _ _ _ _ hi]
    rfl

private theorem sum_take_succ_le {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    (xs.take i).sum + xs[i] ≤ xs.sum := by
  rw [← show (xs.take (i+1)).sum = (xs.take i).sum + xs[i] by
    rw [List.take_succ_eq_append_getElem hi,List.sum_append,List.sum_singleton]]
  conv_rhs => rw [← List.take_append_drop (i+1) xs]
  rw [List.sum_append]
  omega

theorem mbqcVerifierCopies_bounded (start : ℕ) (plans : List MBQCCopyPlan)
    (p : MBQCVerifierCopy) (hp : p ∈ mbqcVerifierCopies 0 0 start plans) :
    p.layout.firstVertex+p.layout.columns*p.layout.rows ≤ mbqcPlanVertices plans ∧
      p.layout.firstRound+p.rounds ≤ start+mbqcPlanEdgeRounds plans := by
  obtain ⟨i,hi,hp'⟩ := List.mem_iff_getElem.mp hp
  subst p
  let ix : Fin (mbqcVerifierCopies 0 0 start plans).length := ⟨i,hi⟩
  have hi' : i < plans.length := by simpa only [mbqcVerifierCopies_length] using hi
  have hAt : (mbqcVerifierCopies 0 0 start plans)[i] =
      ⟨⟨plans[i].shape.rows,plans[i].shape.columns,mbqcPlanVertices (plans.take i),mbqcPlanVertices (plans.take i),
        start+mbqcPlanEdgeRounds (plans.take i)⟩,plans[i].choice⟩ := mbqcVerifierCopies_at_zero start plans ix
  rw [hAt]
  constructor
  · let sizes := (plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.vertices
    have hs : i < sizes.length := by simpa only [sizes,List.length_map] using hi'
    change mbqcPlanVertices (plans.take i) + plans[i].dimensions.vertices ≤ mbqcPlanVertices plans
    simpa only [ix,sizes,mbqcPlanVertices,List.getElem_map, List.map_take] using (sum_take_succ_le hs)
  · let sizes := (plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.edgeRounds
    have hs : i < sizes.length := by simpa only [sizes,List.length_map] using hi'
    have h := sum_take_succ_le hs
    have h' : mbqcPlanEdgeRounds (plans.take i) + MBQCDimensions.edgeRounds plans[i].dimensions ≤ mbqcPlanEdgeRounds plans := by
      simpa only [sizes,mbqcPlanEdgeRounds,List.map_take,List.getElem_map] using h
    change start + mbqcPlanEdgeRounds (plans.take i) + MBQCDimensions.edgeRounds plans[i].dimensions ≤ _
    omega

theorem mbqcVerifierCopies_modes (start : ℕ) (plans : List MBQCCopyPlan)
    (hPlan : ∀ q ∈ plans, q.Valid) (p : MBQCVerifierCopy) (hp : p ∈ mbqcVerifierCopies 0 0 start plans)
    (r : ℕ) (hR : r < p.layout.rows) (c : ℕ) (hC : c < p.layout.columns) :
    ∃ h : MBQCCopyLayout.vertexIndex p.layout.rows r c p.layout.firstVertex < (mbqcPlanModeTable plans).length,
        (mbqcPlanModeTable plans)[MBQCCopyLayout.vertexIndex p.layout.rows r c p.layout.firstVertex] =
          List.ofFn (p.choice.mode r c).bits := by
  obtain ⟨i,hi,hp'⟩ := List.mem_iff_getElem.mp hp
  subst p
  let ix : Fin (mbqcVerifierCopies 0 0 start plans).length := ⟨i,hi⟩
  let p := (mbqcVerifierCopies 0 0 start plans)[ix]
  let j : Fin plans.length := ⟨i,by simpa only [mbqcVerifierCopies_length] using hi⟩
  have hEq := mbqcVerifierCopies_at_zero start plans ix
  change r < p.layout.rows at hR
  change c < p.layout.columns at hC
  rw [show p = _ from hEq] at hR hC
  have h := mbqcPlanModeTable_at plans hPlan j r c hR hC
  have hIndex : MBQCCopyLayout.vertexIndex p.layout.rows r c p.layout.firstVertex =
      ((plans.take i).map MBQCCopyPlan.vertexCount).sum+c*plans[j].shape.rows+r := by
    dsimp only [p]
    rw [hEq]
    simp only [MBQCCopyLayout.vertexIndex,mbqcPlanVertices,List.map_map,Function.comp_def]
    rfl
  change ∃ h : MBQCCopyLayout.vertexIndex p.layout.rows r c p.layout.firstVertex < (mbqcPlanModeTable plans).length,
    (mbqcPlanModeTable plans)[MBQCCopyLayout.vertexIndex p.layout.rows r c p.layout.firstVertex] = List.ofFn (p.choice.mode r c).bits
  rw [hIndex,show p.choice = plans[j].choice by dsimp only [p]; rw [hEq]]
  exact List.getElem?_eq_some_iff.mp h

end QSampVerif
