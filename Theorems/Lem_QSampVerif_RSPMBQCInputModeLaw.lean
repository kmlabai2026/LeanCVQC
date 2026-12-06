import Theorems.Lem_QSampVerif_RSPHonestMBQCInputState
import Theorems.Lem_QSampVerif_RSPMBQCCopyModes
import Theorems.Lem_QSampVerif_MBQCTrapBrickwork
import Theorems.Lem_QSampVerif_MBQCVerifierPlanFacts

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Matrix Classical

noncomputable section

/-- The logical state prepared by the announced source mode, with the
verifier's private X/T pad left in the classical key list. -/
def RSPComputationMode.plain : RSPComputationMode → Bool → ℂ
  | .computational => Pi.single false 1
  | .equatorial => equatorialState 0

theorem computationSiteLabel_axis_plain (mode : RSPComputationMode) (choice : Fin 4) (b : Bool) :
    (computationSiteLabel (mode.axis choice) b).unpadded = mode.plain := by
  cases mode with
  | computational =>
    rw [show computationSiteLabel (RSPComputationMode.computational.axis choice) b = .computational b from
      rspComputationLabel_computational ⟨0,fun _ => RSPComputationMode.computational.axis choice,fun _ => b⟩ rfl]
    rfl
  | equatorial =>
    rw [show computationSiteLabel (RSPComputationMode.equatorial.axis choice) b = .equatorial (rspEquatorPhase choice b) from
      rspComputationLabel_equatorial
        ⟨0,fun _ => RSPComputationMode.equatorial.axis choice,fun _ => b⟩ choice rfl]
    rfl

theorem RSPCopyShape.inputMode_plain (color : Bool) {rows cols : ℕ} (r : Fin rows) (c : Fin cols) :
    (inputMode (some color) r.val c.val).plain = TrapCopy.vertexKet (TrapCopy.checkedVertex color (r,c)) := by
  change (if TrapCopy.checkedVertex color (r,c) then RSPComputationMode.equatorial else
    RSPComputationMode.computational).plain = _
  cases h : TrapCopy.checkedVertex color (r,c)
  · simp only [Bool.false_eq_true, if_false, RSPComputationMode.plain, TrapCopy.vertexKet]
    funext b
    cases b <;> simp
  · simp [RSPComputationMode.plain,TrapCopy.vertexKet]

/-- The source mode at a public row address is the private mode of
exactly that vertex, in the column-major emitted word. -/
theorem RSPCopyShape.modes_at (shape : RSPCopyShape) (r : Fin shape.rows) (c : Fin shape.columns) :
    shape.modes.getD (c.val*shape.rows+r.val) .computational = inputMode shape.trapColor r.val c.val := by
  rw [List.getD_eq_getElem?_getD,sourceMode_at shape r.isLt c.isLt]
  rfl

theorem rspCopyModes_planLength (plans : List MBQCCopyPlan) :
    (rspCopyModes (plans.map MBQCCopyPlan.shape)).length = mbqcPlanVertices plans := by
  rw [rspCopyModes_length]
  simp only [mbqcPlanVertices, List.map_map, Function.comp_def, MBQCCopyPlan.dimensions, MBQCDimensions.vertices]
  congr 1
  exact List.map_congr_left (fun p _ => Nat.mul_comm _ _)

/-- The chronological source-mode list agrees with the copy's private
choice at the shared address used by the verifier's key replay. -/
theorem rspCopyModes_at_plan (plans : List MBQCCopyPlan) (i : Fin plans.length)
    (r : Fin plans[i].shape.rows) (c : Fin plans[i].shape.columns) :
    (rspCopyModes (plans.map MBQCCopyPlan.shape)).getD
        (mbqcPlanVertices (plans.take i.val) + c.val*plans[i].shape.rows+r.val) .computational =
      RSPCopyShape.inputMode plans[i].shape.trapColor r.val c.val := by
  let pre := plans.take i.val
  let rest := plans.drop (i.val+1)
  let shape := plans[i].shape
  let mode := rspCopyModes (pre.map MBQCCopyPlan.shape)
  let tail := rspCopyModes (rest.map MBQCCopyPlan.shape)
  have hSplit : plans = pre ++ plans[i] :: rest := by
    have h := List.take_append_drop (i.val+1) plans
    rw [List.take_succ_eq_append_getElem i.isLt,List.append_assoc,List.singleton_append] at h
    exact h.symm
  have hModes : rspCopyModes (plans.map MBQCCopyPlan.shape) = mode ++ shape.modes ++ tail := by
    conv_lhs => rw [hSplit]
    simp only [rspCopyModes,List.map_append,List.map_cons,List.flatMap_append,List.flatMap_cons,
      mode,tail,shape,List.append_assoc]
  have hLen : mode.length = mbqcPlanVertices pre := rspCopyModes_planLength pre
  have hMode := sourceMode_at shape r.isLt c.isLt
  have hLocal := (List.getElem?_eq_some_iff.mp hMode).1
  change (rspCopyModes (plans.map MBQCCopyPlan.shape)).getD
      (mbqcPlanVertices pre+c.val*shape.rows+r.val) .computational = _
  rw [List.getD_eq_getElem?_getD,hModes,List.append_assoc,
    List.getElem?_append_right (by rw [hLen]; omega),hLen,
    show mbqcPlanVertices pre+c.val*shape.rows+r.val-mbqcPlanVertices pre = c.val*shape.rows+r.val by omega,
    List.getElem?_append_left hLocal,hMode]
  rfl

variable {r : ℕ} [NeZero r]

/-- The ideal routed computation input uses the correct real/trap
plaintext at each site. Only the literal replayed pad remains on it. -/
theorem rspMBQCPaddedInput_modes (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length)
    {m : ℕ} (hM : m ≤ r*r) (mode : Fin m → RSPComputationMode) (tape : Str)
    (hModes : ∀ i : Fin m, ∃ choice : Fin 4,
      (keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm (Fin.castLE hM i))).axes 0 = (mode i).axis choice) :
    rspMBQCPaddedInput log m tape = fun x => ∏ i : Fin m,
      let key := (rspMBQCKeyList log m tape).getD i.val (0,0)
      (padXT key.1 key.2 *ᵥ (mode i).plain) (x i) := by
  funext x
  unfold rspMBQCPaddedInput
  apply Finset.prod_congr rfl
  intro i _
  let record := keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm (Fin.castLE hM i))
  have hLabel : (log.retained.reverse.map rspComputationLabel).getD i.val (.computational false) =
      computationSiteLabel (record.axes 0) (record.label 0) := by
    have hi : i.val < log.retained.length := i.isLt.trans_le (hM.trans hKeep)
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_reverse,List.length_map] using hi), List.getElem_map,
      computationSiteLabel_record]
    simp only [record,keptAtTagVertex, Equiv.apply_symm_apply, Fin.val_castLE]
    rfl
  obtain ⟨j,hj⟩ := hModes i
  change record.axes 0 = (mode i).axis j at hj
  simp only [hLabel,hj,computationSiteLabel_axis_plain]

end

end QSampVerif.HNTest
