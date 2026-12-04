import Theorems.Lem_QSampVerif_NativeMBQCOriginalRealChronology
import Theorems.Lem_QSampVerif_MBQCCompiledNativeOutput

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 9400

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity MBQCRealTrajectory
open scoped Matrix Classical

noncomputable section

/-- An original graph branch with harmless measured X history has the
actual fixed-slot preparation circuit's output. Its only multiplier is
the private decoded branch scalar and the compiler's unit phase. -/
theorem mbqcOriginalRealLogicalPrefix_compiled {n : ℕ} (gates : List (Option (Instr n)))
    (u : QState (n+2)) :
    let p := fixedGateSlotCopyPlan gates none
    let cols := p.shape.columns
    let angle := fun r c => p.angles.getD (c*(n+2)+r) 0
    ∀ (sign decoded : Fin (n+2) → Fin cols → Bool),
      ∃ a : ℂ, ‖a‖ = 1 ∧
        mbqcOriginalRealLogicalPrefix angle (fun _ _ => false) sign decoded u
          (brickworkEdges (n+2) cols).length =
          ((((List.finRange cols).map (pauliRecordedColumnScalar (fun _ _ => false) sign decoded)).prod) * a) •
            runLayered (brickworkPaddedCircuit (gates.map Option.toList)) u := by
  intro p cols angle sign decoded
  obtain ⟨a,ha,hCompiled⟩ := fixedSlot_output gates u
  refine ⟨a,ha,?_⟩
  rw [mbqcOriginalRealLogicalPrefix_noFlip (by omega : 2 ≤ n+2)]
  change logicalOutput _ angle cols u = a • _ at hCompiled
  rw [hCompiled,smul_smul]

end

end QSampVerif
