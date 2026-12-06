import Theorems.Lem_QSampVerif_RSPMBQCInputModeLaw
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterRealOutput
import Theorems.Lem_QSampVerif_NativeMBQCOriginalTrapGraph

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HNTest NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

/-- The clear factor of the original source mode on the actual
initial live chart of a graph copy. -/
def mbqcOriginalGraphModeInput (plans : List MBQCCopyPlan) (i : Fin plans.length)
    (u : MBQCOriginalRosterCopyWords plans 0 i) : ℂ :=
  ∏ v : MBQCOriginalRosterVertex plans 0 i,
    (RSPCopyShape.inputMode plans[i].shape.trapColor v.val.1.val v.val.2.val).plain (u v)

theorem mbqcOriginalGraphModeInput_real (plans : List MBQCCopyPlan) (i : Fin plans.length)
    (h : plans[i].shape.trapColor = none) (u : MBQCOriginalRosterCopyWords plans 0 i) :
    mbqcOriginalGraphModeInput plans i u = ∏ v : MBQCOriginalRosterVertex plans 0 i, equatorialState 0 (u v) := by
  simp only [mbqcOriginalGraphModeInput,h,RSPCopyShape.inputMode,RSPComputationMode.plain]

theorem mbqcOriginalGraphModeInput_trap (plans : List MBQCCopyPlan) (i : Fin plans.length)
    (color : Bool) (h : plans[i].shape.trapColor = some color) (u : MBQCOriginalRosterCopyWords plans 0 i) :
    mbqcOriginalGraphModeInput plans i u = mbqcOriginalTrapLiveProduct plans[i].shape.rows plans[i].shape.columns
      (mbqcOriginalCopyProgress plans 0 i) color 1 (u,()) := by
  simp only [mbqcOriginalGraphModeInput,mbqcOriginalTrapLiveProduct,h,RSPCopyShape.inputMode_plain,one_mul]
  rfl

private theorem graphModePlain_weight (mode : RSPComputationMode) : bornWeight mode.plain = 1 := by
  cases mode
  · simp [RSPComputationMode.plain,bornWeight]
  · exact TrapCopy.bornWeight_vertexKet true

theorem mbqcOriginalGraphModeInput_weight (plans : List MBQCCopyPlan) (i : Fin plans.length) :
    bornWeight (mbqcOriginalGraphModeInput plans i) = 1 := by
  let V := MBQCOriginalRosterVertex plans 0 i
  let ψ (v : V) := (RSPCopyShape.inputMode plans[i].shape.trapColor v.val.1.val v.val.2.val).plain
  simp only [bornWeight,mbqcOriginalGraphModeInput,norm_prod,← Finset.prod_pow]
  change (∑ u : V → Bool, ∏ v, ‖ψ v (u v)‖^2) = 1
  refine (Fintype.prod_sum (fun v : V => fun b : Bool => ‖ψ v b‖^2)).symm.trans ?_
  change (∏ v : V, bornWeight (ψ v)) = 1
  simp only [ψ,graphModePlain_weight,Finset.prod_const_one]

private theorem graphTensor_weight {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S]
    (A : J → Type*) [∀ j, Fintype (A j)] (u : ∀ j, A j → ℂ) (η : S → ℂ) :
    bornWeight (fun z : (∀ j, A j) × S => (∏ j, u j (z.1 j)) * η z.2) = (∏ j, bornWeight (u j)) * bornWeight η := by
  simp only [bornWeight,Fintype.sum_prod_type,norm_mul,mul_pow,norm_prod,← Finset.prod_pow,← Finset.mul_sum]
  rw [← Finset.sum_mul]
  exact congrArg (fun a => a * ∑ i, ‖η i‖^2) (Fintype.prod_sum (fun j (x : A j) => ‖u j x‖^2)).symm

/-- Its complete original clear input has the same norm as the
spectator, uniformly over the genuine scheduled real and trap choices. -/
theorem mbqcOriginalGraphModeInput_rosterWeight (plans : List MBQCCopyPlan) {S : Type*} [Fintype S]
    (η : S → ℂ) : bornWeight (mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput plans) η) = bornWeight η := by
  let A := MBQCOriginalRosterCopyWords plans 0
  let f (z : (∀ j, A j) × S) := (∏ j, mbqcOriginalGraphModeInput plans j (z.1 j)) * η z.2
  have hNorm := graphTensor_weight A (mbqcOriginalGraphModeInput plans) η
  have hCopies : (∏ j : Fin plans.length, bornWeight (mbqcOriginalGraphModeInput plans j)) = 1 :=
    Finset.prod_eq_one fun i _ => mbqcOriginalGraphModeInput_weight plans i
  let old : Fintype (MBQCOriginalRosterBasis plans S 0) := inferInstance
  let new : Fintype ((∀ j, A j) × S) := instFintypeProd _ _
  change @bornWeight ((∀ j, A j) × S) old f = _
  rw [Subsingleton.elim old new]
  exact hNorm.trans ((congrArg (fun z => z * bornWeight η) hCopies).trans (one_mul _))

end

end QSampVerif
