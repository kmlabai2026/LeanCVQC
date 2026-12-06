import Theorems.Lem_QSampVerif_ProtocolTargetRetainedFourBank
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourHandoff

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9700

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms.Complexity HonestSourceEval Distillation

variable {v depth bits base ambient sourceRounds gates reports lam : ℕ} {C : TargetCircuit}
variable {π : Equiv.Perm (Fin (3*7^v))} {tapes keys : List Str}
variable (F : FourRosterReplay v depth bits base ambient sourceRounds gates reports π
  (protocolPreparationJobs lam C) tapes keys)

/-- At height zero the original replay exposes exactly the selected
graph leaf's terminal pad, at the same job and copy ordinal. -/
theorem targetOriginalRetainedPreparationWord_leaf
    (j : Fin (protocolPreparationJobs lam C).length) (first : ℕ) :
    F.targetAcceptedLayout.originalRetainedPreparationWord j first 0 = F.originalLeafPads j first := by
  unfold TargetAcceptedLayout.originalRetainedPreparationWord
  rw [distillationReplayKey_leaf]
  rfl

/-- All selected CCZ leaf words and the Four survivor words identify the
retained bank of the original physical prepared roster. -/
theorem retainedFourBankEq_of_leafWords
    {bits' base' sourceRounds' : ℕ} {π' : Equiv.Perm (Fin (3*7^v))} {tapes' keys' : List Str}
    (G : FourRosterReplay v depth bits' base' ambient sourceRounds' gates reports π'
      (protocolPreparationJobs lam C) tapes' keys')
    (hPlace : F.originalWirePlacement = G.originalWirePlacement) (hPerm : π = π')
    (hLeaf : ∀ j : Fin (protocolPreparationJobs lam C).length, (protocolPreparationJobs lam C)[j] = .ccz →
      ∀ i : Fin ((protocolPreparationJobs lam C)[j].realCopies depth),
        F.originalLeafPads j i.val = G.originalLeafPads j i.val)
    (hFour : F.originalRosterKeyTape.1 = G.originalRosterKeyTape.1) :
    (F.targetAcceptedLayout (lam := lam) (C := C)).RetainedFourBankEq G.targetAcceptedLayout := by
  refine ⟨hPlace,hPerm,?_,?_⟩
  · intro j hj first hFirst
    rw [F.targetOriginalRetainedPreparationWord_leaf j first,G.targetOriginalRetainedPreparationWord_leaf j first]
    exact hLeaf j hj ⟨first,hFirst⟩
  · intro j hj
    obtain ⟨i,hi⟩ := (originalRosterJobEquiv (protocolPreparationJobs lam C)).surjective ⟨j,hj⟩
    have hIndex : originalRosterJobIndex (protocolPreparationJobs lam C) i = j := congrArg Subtype.val hi
    subst j
    have hLeft : F.targetAcceptedLayout.originalRetainedPreparationWord _ 0 depth = F.originalRosterKeyTape.1 i :=
      (F.originalRosterKeyTape_kept i).symm
    have hRight : G.targetAcceptedLayout.originalRetainedPreparationWord _ 0 depth = G.originalRosterKeyTape.1 i :=
      (G.originalRosterKeyTape_kept i).symm
    exact hLeft.trans ((congrFun hFour i).trans hRight.symm)

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
