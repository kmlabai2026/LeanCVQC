import Theorems.Lem_QSampVerif_ProtocolCCZOriginalAdaptiveSuffix
import Theorems.Lem_QSampVerif_ProtocolOriginalForestTargetOrderTape

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9600

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun.SuffixGeometryEq

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZGlobalPreparationLayout
open scoped Classical

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C

/-- Fixing the actual encoded Section 10 order component suffices for paired original replay, even when the target order words differ. -/
theorem of_decodedForestOrders {ambient lam : ℕ} {C : TargetCircuit}
    (R T : NativeCCZRun (V lam C) (D lam C) ambient)
    (hR : R.jobs = Jobs lam C) (hT : T.jobs = Jobs lam C) (hPerm : R.π = T.π)
    (hPlace : ∀ (i : ℕ) (hi : i < (cczRootJobIndices R.jobs).length) (hj : i < (cczRootJobIndices T.jobs).length),
      (R.rootAt ⟨i,hi⟩).layout.place = (T.rootAt ⟨i,hj⟩).layout.place) :
    let slots := protocolPreparationCoinSlots lam C
    let bits := HNTest.NativeMeasurement.protocolCoinPrecision (protocolScale lam C.encode.length)
    ∀ (preLeft preRight : Str) (left right : PreparationExactCoins slots) (πL πR : PreparationPermutations slots),
      let orderL := originalForestTargetDecodedOrderFields lam C (protocolPreparationExactCoinFields lam C left).2.1
      let orderR := originalForestTargetDecodedOrderFields lam C (protocolPreparationExactCoinFields lam C right).2.1
      R.orders = protocolDistillationOrderTable lam C preLeft.length
        (preLeft++List.ofFn (encodePreparationCoins slots bits left πL)) →
      T.orders = protocolDistillationOrderTable lam C preRight.length
        (preRight++List.ofFn (encodePreparationCoins slots bits right πR)) →
      orderL.1 = orderR.1 → R.SuffixGeometryEq T := by
  intro slots bits preLeft preRight left right πL πR orderL orderR hTapeL hTapeR hControls
  refine ⟨hR.trans hT.symm,hPerm,?_,hPlace⟩
  intro j n i g
  let e := targetOriginalCCZRootEquiv R hR
  obtain ⟨a,rfl⟩ := e.surjective j
  rw [originalForestCCZOrderJob_native R hR a n i g,hTapeL,hTapeR]
  exact ((originalForestTargetDecodedOrderFields_encoded_read lam C preLeft left πL).1 (a,n,i,g)).trans
    ((congrFun hControls (a,n,i,g)).trans ((originalForestTargetDecodedOrderFields_encoded_read lam C preRight right πR).1 (a,n,i,g)).symm)

end QSampVerif.TriorthogonalCCZ.NativeCCZRun.SuffixGeometryEq
