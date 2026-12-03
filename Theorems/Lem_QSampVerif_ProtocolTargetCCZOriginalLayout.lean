import Theorems.Lem_QSampVerif_ProtocolTargetAcceptedLayout

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TargetAcceptedLayout

open HonestSourceEval TriorthogonalCCZ

attribute [local irreducible] protocolPreparationJobs

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (B : TargetAcceptedLayout v depth ambient lam C)

/-- Read a root block directly from the authenticated original layout.
Every selected leaf and terminal key remains on the common physical chart. -/
def originalCCZBlock {before after : List PreparationTreeKind}
    (hJobs : protocolPreparationJobs lam C = cczGlobalJobs depth before after) :
    CCZGlobalPreparationLayout v depth ambient before after where
  bits := B.bits
  base := B.base
  sourceRounds := B.sourceRounds
  π := B.perm
  tapes := B.tapes
  keys := B.keys
  tapes_length := by rw [← hJobs]; exact B.tapesLength
  dataFits := by rw [← hJobs]; exact B.dataFits
  keysFit := by rw [← hJobs]; exact B.keysFit

@[simp] theorem originalCCZBlock_roster {before after : List PreparationTreeKind}
    (hJobs : protocolPreparationJobs lam C = cczGlobalJobs depth before after) :
    (B.originalCCZBlock hJobs).roster = B.roster := by
  change preparationSelectedRosterBank v B.base (cczGlobalJobs depth before after)
    (preparationRosterRevealRows v depth B.bits B.perm (cczGlobalJobs depth before after) B.tapes)
    (mbqcVerifierCopies 0 0 B.sourceRounds
      (preparationRosterPlans v depth B.bits B.perm (cczGlobalJobs depth before after) B.tapes)) B.keys = B.roster
  rw [← hJobs]
  rfl

/-- The CCZ root's packet address reaches the same physical wire as the
corresponding address in the original global layout. -/
theorem originalCCZBlock_place {before after : List PreparationTreeKind}
    (hJobs : protocolPreparationJobs lam C = cczGlobalJobs depth before after)
    (a : CCZTreePacket depth × Fin (3*7^v)) :
    (B.originalCCZBlock hJobs).place a = B.place (hJobs.symm ▸ cczTreePreparedAddress v depth before after a) := by
  have changeJobs (jobs : List PreparationTreeKind) (h : protocolPreparationJobs lam C = jobs)
      (addr : PreparedRosterAddress v depth jobs) :
      preparationRosterWirePlacement v depth B.bits B.base ambient B.sourceRounds B.perm jobs B.tapes B.keys
        ((congrArg List.length h).symm.trans B.tapesLength)
        (by rw [← h]; exact B.dataFits) (by rw [← h]; exact B.keysFit) addr = B.place (h.symm ▸ addr) := by
    subst jobs
    rfl
  exact changeJobs _ hJobs (cczTreePreparedAddress v depth before after a)

end QSampVerif.TargetAcceptedLayout
