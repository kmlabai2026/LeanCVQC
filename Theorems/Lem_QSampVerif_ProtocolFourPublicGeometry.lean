import Theorems.Lem_QSampVerif_ProtocolFourRosterReplay

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7600

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation

/-- The original selected resource wire is an address in the public
copy geometry. Its value does not read the original terminal pad
bytes, private permutation, or gadget order. -/
theorem PreparationLeafPlacement.wire_publicValue {k : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (L : PreparationLeafPlacement k v base ambient sourceRounds plans)
    (i : Fin L.selected.length) (row : Fin (k.resourceRows v)) :
    (L.wire i row).val =
      base + mbqcPlanVertices (plans.take (L.first+L.selected[i])) +
        ((k.dimensions v).2-1) * (k.dimensions v).1 + row.val := by
  let copies := mbqcVerifierCopies 0 0 sourceRounds plans
  let p := copies[L.copyIndex i]
  have hShape : (p.layout.rows,p.layout.columns) = k.dimensions v :=
    (L.fits L.selected[i] (List.getElem_mem i.isLt)).choose_spec.1
  have hAt : p.layout.firstVertex = mbqcPlanVertices (plans.take (L.first+L.selected[i])) := by
    rw [show p = _ from mbqcVerifierCopies_at_zero sourceRounds plans (L.copyIndex i)]
    rfl
  change base+p.layout.firstVertex+(p.layout.columns-1)*p.layout.rows+row.val = _
  have hRows : p.layout.rows = (k.dimensions v).1 := congrArg Prod.fst hShape
  have hCols : p.layout.columns = (k.dimensions v).2 := congrArg Prod.snd hShape
  rw [hRows,hCols,hAt]

/-- Two original private preparations with the same public selected
copies use the same ordered Four leaf placement. -/
theorem PreparationLeafPlacement.fourPlacement_of_publicSelection
    {k : PreparationTreeKind} {v depth base ambient sourceRounds : ℕ}
    {leftPlans rightPlans : List MBQCCopyPlan}
    (left : PreparationLeafPlacement k v base ambient sourceRounds leftPlans)
    (right : PreparationLeafPlacement k v base ambient sourceRounds rightPlans)
    (hGeometry : leftPlans.map MBQCCopyPlan.dimensions = rightPlans.map MBQCCopyPlan.dimensions)
    (hFirst : left.first = right.first) (hSelected : left.selected = right.selected)
    (hLeft : left.selected.length = 4^depth) (hRight : right.selected.length = 4^depth) :
    left.fourPlacement hLeft = right.fourPlacement hRight := by
  ext ⟨i,row⟩
  change (left.wire (Fin.cast hLeft.symm i) row).val = (right.wire (Fin.cast hRight.symm i) row).val
  rw [left.wire_publicValue,right.wire_publicValue,hFirst]
  have hl : i.val < left.selected.length := hLeft.symm ▸ i.isLt
  have hr : i.val < right.selected.length := hRight.symm ▸ i.isLt
  have hLeaf : left.selected[Fin.cast hLeft.symm i] = right.selected[Fin.cast hRight.symm i] := by
    have h := congrArg (fun l : List ℕ => l.getD i.val 0) hSelected
    rw [List.getD_eq_getElem _ _ hl,List.getD_eq_getElem _ _ hr] at h
    exact h
  rw [hLeaf]
  unfold mbqcPlanVertices
  simp only [List.map_take,hGeometry]

namespace HNTest.NativeMeasurement.FourRosterReplay

/-- At the same original disclosed copy selector, a Four node sends a
single physical circuit across the private permutations, keys, and
gadget order bits. Only the kept-report checks use these private data. -/
theorem eval_of_publicSelection {v depth bits base ambient sourceRounds gates reports : ℕ}
    {leftPi rightPi : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind}
    {leftTapes rightTapes leftKeys rightKeys : List Str}
    (left : FourRosterReplay v depth bits base ambient sourceRounds gates reports leftPi jobs leftTapes leftKeys)
    (right : FourRosterReplay v depth bits base ambient sourceRounds gates reports rightPi jobs rightTapes rightKeys)
    (r : Fin (rounds jobs depth))
    (hSelected : (left.leaves r).selected = (right.leaves r).selected) :
    left.eval r = right.eval r := by
  have hGeometry := (preparationRosterPlans_geometry v depth bits leftPi jobs leftTapes left.rows).trans
    (preparationRosterPlans_geometry v depth bits rightPi jobs rightTapes right.rows).symm
  have hFirst : (left.leaves r).first = (right.leaves r).first :=
    (preparationRevealCopyOffset_eq v depth bits leftPi jobs leftTapes left.rows (job r).val).trans
      (preparationRevealCopyOffset_eq v depth bits rightPi jobs rightTapes right.rows (job r).val).symm
  exact congrArg ((node r).evalCircuit (jobs[job r].distillationOrientation v))
    ((left.leaves r).fourPlacement_of_publicSelection (right.leaves r) hGeometry hFirst hSelected
      (left.leaves_length r) (right.leaves_length r))

end HNTest.NativeMeasurement.FourRosterReplay
end QSampVerif
