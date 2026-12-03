import Theorems.Lem_QSampVerif_MBQCRealPauliChronology
import Theorems.Lem_QSampVerif_MBQCCompiledNativeOutput

set_option autoImplicit false

namespace QSampVerif.MBQCRealTrajectory

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

/-- A harmless Pauli history in an original compiled private real-copy
plan yields the exact intended prepared resource. The verifier's full
private decoded record is retained until the final marginal. -/
theorem realPauliGood_fixedSlot_marginal {n : ℕ} (gates : List (Option (Instr n)))
    (sign : Fin (n+2) → ℕ → Bool) (u : QState (n+2)) :
    let p := fixedGateSlotCopyPlan gates none
    let last := p.shape.columns-1
    let angle := fun r c => p.angles.getD (c*(n+2)+r) 0
    let branch := realPauliCopyRecord (last := last) (show 2 ≤ n+2 by omega) angle (fun _ _ => false)
      (fun r c => sign r c.val) u
    let target := runLayered (brickworkPaddedCircuit (gates.map Option.toList)) u
    traceExtracted (Matrix.vecMulVec branch (star branch)) = Matrix.vecMulVec target (star target) := by
  intro p last angle branch target
  have hCols : last+1 = p.shape.columns := by simp [last,p,fixedGateSlotCopyPlan]
  rw [show traceExtracted (Matrix.vecMulVec branch (star branch)) =
      Matrix.vecMulVec (logicalOutput (show 2 ≤ n+2 by omega) angle (last+1) u)
        (star (logicalOutput (show 2 ≤ n+2 by omega) angle (last+1) u)) from
    realPauliCopyRecord_noFlip_cross _ angle (fun r c => sign r c.val) u u, hCols]
  obtain ⟨c,hc,h⟩ := fixedSlot_output gates u
  change logicalOutput _ angle p.shape.columns u = c • target at h
  rw [h]
  have hOne : c * star c = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc,one_pow,Complex.ofReal_one]
  ext x y
  simp only [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply,star_mul]
  rw [show c * target x * (star (target y) * star c) = (c * star c) * (target x * star (target y)) by ring,
    hOne,one_mul]

end

end QSampVerif.MBQCRealTrajectory
