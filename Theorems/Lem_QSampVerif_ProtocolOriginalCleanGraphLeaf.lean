import Theorems.Lem_QSampVerif_ProtocolFourPlainResource
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterRealOutput

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 11200

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript TrapCode
open MBQCRealTrajectory PauliBinary TrapCopy
open scoped Classical Matrix

/-- The exact clear output of a selected original ideal graph copy
factors into the normalized resource word and its three original spare
rows. Its fixed-slot padding contributes one unit-modulus phase. -/
theorem originalClearGraphOutput (k : PreparationTreeKind) (v : ℕ) (hv : 1 ≤ v)
    (order : Bool) (π : Equiv.Perm (Fin (3*7^v))) :
    let n := k.physicalWires v
    let plan := fixedGateSlotCopyPlan (k.preparationSlots v π order) none
    let θ (r c : ℕ) := plan.angles.getD (c*(n+2)+r) 0
    let out := logicalOutput (show 2 ≤ n+2 by omega) θ plan.shape.columns (MBQCRecordedCopy.plusRows (n+2))
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x : Qubits (n+2),
      out x = z * (k.plainResourceColumn v order π ((bitsEquiv _).symm (x ∘ k.resourceEmbedding v)) * ((Real.sqrt 2 : ℂ)⁻¹)^3) := by
  intro n plan θ out
  obtain ⟨z,hz,hOutput⟩ := fixedSlot_output (k.preparationSlots v π order) (MBQCRecordedCopy.plusRows (n+2))
  refine ⟨z,hz,?_⟩
  intro x
  let a := (bitsEquiv (n+2)).symm x
  have hBits : bitsOfZMod a = x := by rw [← bitsEquiv_apply]; exact (bitsEquiv _).apply_symm_apply _
  have hReport : k.terminalRegisterReport v a = k.resourceReportEquiv v (x ∘ k.resourceEmbedding v) := by
    funext j p
    unfold terminalRegisterReport
    rw [Function.comp_apply,resourceRow_flat]
    rfl
  have hRun := k.run_brickworkPadded_preparationSlots v hv order π a
  rw [hBits,hReport] at hRun
  have hOut := congrFun hOutput x
  change out x = z * runLayered (brickworkPaddedCircuit ((k.preparationSlots v π order).map Option.toList))
    (MBQCRecordedCopy.plusRows (n+2)) x at hOut
  rw [hOut,hRun]
  simp only [plainResourceColumn,Equiv.apply_symm_apply]
  rfl

end QSampVerif.PreparationTreeKind
