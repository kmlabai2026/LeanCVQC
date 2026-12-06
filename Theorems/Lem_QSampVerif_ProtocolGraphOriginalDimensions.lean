import Theorems.Lem_QSampVerif_ProtocolRosterFromTape

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

private theorem preparationGeometry_dimensions_positive (v ell : ℕ) (jobs : List PreparationTreeKind)
    (plans : List MBQCCopyPlan) (h : plans.map MBQCCopyPlan.dimensions = preparationGeometry v ell jobs)
    (i : Fin plans.length) : 2 ≤ plans[i].shape.rows ∧ 0 < plans[i].shape.columns := by
  have hi : plans[i].dimensions ∈ plans.map MBQCCopyPlan.dimensions :=
    List.mem_map.mpr ⟨plans[i],List.getElem_mem i.isLt,rfl⟩
  rw [h] at hi
  unfold preparationGeometry at hi
  obtain ⟨job,_,hJob⟩ := List.mem_flatMap.mp hi
  have hSize : plans[i].dimensions = job.dimensions v := List.eq_of_mem_replicate hJob
  change 2 ≤ plans[i].dimensions.1 ∧ 0 < plans[i].dimensions.2
  rw [hSize]
  simp only [PreparationTreeKind.dimensions]
  omega

/-- Every literal original graph copy has a terminal column and at
least two rows. These bounds depend only on the public preparation
geometry and hold on each original private roster. -/
theorem protocolRosterPlansFromTape_dimensions_positive (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) :
    let plans := protocolRosterPlansFromTape lam C first raw
    ∀ i : Fin plans.length, 2 ≤ plans[i].shape.rows ∧ 0 < plans[i].shape.columns := by
  intro plans i
  exact preparationGeometry_dimensions_positive _ _ _ plans (protocolRosterPlansFromTape_geometry lam C first raw) i

end QSampVerif
