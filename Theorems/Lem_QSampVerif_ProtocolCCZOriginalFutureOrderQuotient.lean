import Theorems.Lem_QSampVerif_ProtocolCCZOriginalControlProjectionReplay
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalOrderQuotient

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9500

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun.SuffixGeometryOn

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZGlobalPreparationLayout
open scoped Classical

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Rounds := cczDistillationNodeRounds

/-- Fixing the original order coordinates for unfinished CCZ nodes
gives the paired replay geometry even after consumed orders have been
substituted using different private decoded records. -/
theorem of_decodedForestOrdersFrom {ambient lam : ℕ} {C : TargetCircuit}
    (R T : NativeCCZRun (V lam C) (D lam C) ambient) (past : ℕ)
    (hR : R.jobs = Jobs lam C) (hT : T.jobs = Jobs lam C) (hPerm : R.π = T.π)
    (hPlace : ∀ (i : ℕ) (hi : i < (cczRootJobIndices R.jobs).length) (hj : i < (cczRootJobIndices T.jobs).length),
      (R.rootAt ⟨i,hi⟩).layout.place = (T.rootAt ⟨i,hj⟩).layout.place) :
    let slots := protocolPreparationCoinSlots lam C
    let bits := HNTest.NativeMeasurement.protocolCoinPrecision (protocolScale lam C.encode.length)
    let e := targetOriginalCCZRootEquiv R hR
    ∀ (preLeft preRight : Str) (left right : PreparationExactCoins slots) (πL πR : PreparationPermutations slots),
      let orderL := originalForestTargetDecodedOrderFields lam C (protocolPreparationExactCoinFields lam C left).2.1
      let orderR := originalForestTargetDecodedOrderFields lam C (protocolPreparationExactCoinFields lam C right).2.1
      R.orders = protocolDistillationOrderTable lam C preLeft.length
        (preLeft++List.ofFn (encodePreparationCoins slots bits left πL)) →
      T.orders = protocolDistillationOrderTable lam C preRight.length
        (preRight++List.ofFn (encodePreparationCoins slots bits right πR)) →
      (∀ a n, past ≤ (R.literalForestNodeEquiv (e a,n)).val → ∀ i g, orderL.1 (a,n,i,g) = orderR.1 (a,n,i,g)) →
      R.SuffixGeometryOn T (past*Rounds) := by
  intro slots bits e preLeft preRight left right πL πR orderL orderR hTapeL hTapeR hControls
  refine ⟨hR.trans hT.symm,hPerm,?_,hPlace⟩
  intro k hk hPast i g j n
  let a := e.symm j
  have ha : e a = j := e.apply_symm_apply j
  have hr : (R.literalForestNodeEquiv (j,n)).val = k/Rounds := by
    rw [R.literalForestNodeEquiv_val]
    exact R.originalClock_nodeRank k hk
  have hf : past ≤ (R.literalForestNodeEquiv (e a,n)).val := by
    rw [ha,hr]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < Rounds)).2 hPast
  rw [← ha,originalForestCCZOrderJob_native R hR a n i g,hTapeL,hTapeR]
  exact ((originalForestTargetDecodedOrderFields_encoded_read lam C preLeft left πL).1 (a,n,i,g)).trans
    ((hControls a n hf i g).trans ((originalForestTargetDecodedOrderFields_encoded_read lam C preRight right πR).1 (a,n,i,g)).symm)

end QSampVerif.TriorthogonalCCZ.NativeCCZRun.SuffixGeometryOn
