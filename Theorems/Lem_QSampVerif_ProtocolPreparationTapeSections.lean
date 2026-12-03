import Theorems.Lem_QSampVerif_ProtocolFrontTape
import Theorems.Lem_QSampVerif_RSPPhysicalFairCompleteness

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- Moving a segment extractor past an explicit tape prefix leaves the
original consecutive segment words. -/
theorem indexedTapeSegments_append_shift (first : ℕ) (widths : List ℕ) (pre later : Str) :
    indexedTapeSegments (pre.length+first) widths (pre++later) = indexedTapeSegments first widths later := by
  unfold indexedTapeSegments
  apply congrArg List.ofFn
  funext j
  apply congrArg List.ofFn
  funext i
  rw [List.getD_append_right _ _ _ _ (by omega)]
  congr 1
  omega

/-- Once the source prefix is fixed, the actual preparation roster uses
only the later private tape. -/
theorem protocolRosterPlansFromTape_append_shift (lam : ℕ) (C : TargetCircuit) (first : ℕ) (pre later : Str) :
    protocolRosterPlansFromTape lam C (pre.length+first) (pre++later) = protocolRosterPlansFromTape lam C first later := by
  have hPermutation : protocolPermutationTape lam C (pre.length+first) (pre++later) = protocolPermutationTape lam C first later := by
    unfold protocolPermutationTape
    funext i
    rw [List.getD_append_right _ _ _ _ (by omega)]
    congr 1
    omega
  have hRun := congrArg List.tail (indexedTapeSegments_append_shift first (protocolPreparationCoinWidths lam C) pre later)
  unfold protocolRosterPlansFromTape
  change preparationRosterPlans _ _ _ (priorityOrder (priorityTapeEquiv _ _ (protocolPermutationTape lam C (pre.length+first) (pre++later))))
    _ (protocolPreparationRunTapes lam C (pre.length+first) (pre++later)) = _
  rw [hPermutation,show protocolPreparationRunTapes lam C (pre.length+first) (pre++later) =
    protocolPreparationRunTapes lam C first later from hRun]

namespace HNTest

/-- Initial pads and measurement masks both start after the source tape. -/
theorem mbqcPrivateTape_append (vertices : ℕ) (pre later : Str) :
    mbqcKeyTape (pre++later) pre.length vertices = mbqcKeyTape later 0 vertices ∧
      mbqcMaskTape (pre++later) pre.length vertices = mbqcMaskTape later 0 vertices := by
  constructor
  · unfold mbqcKeyTape
    apply congrArg List.ofFn
    funext i
    rw [List.getD_append_right _ _ _ _ (by omega)]
    congr 1
    omega
  · unfold mbqcMaskTape
    apply congrArg List.ofFn
    funext i
    rw [List.getD_append_right _ _ _ _ (by omega)]
    congr 1
    omega

end HNTest

end QSampVerif
