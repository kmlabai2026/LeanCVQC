import Theorems.Lem_QSampVerif_ProtocolCCZForestFrontier
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFourHandoff

set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C)

/-- The auxiliary pads from the authenticated Four chart at the
original CCZ root and node addresses. -/
noncomputable def originalCCZForestAux (j : Fin (cczRootJobIndices R.jobs).length)
    (n : CCZTreeNode depth) (a : CCZNodeAuxPacket) : Pad (Positions v) :=
  (R.originalCCZReplayBlock B hJobs j).originalPacketPad (.inr (n,a)) B.keyDigits

/-- The private gadget order from the actual CCZ controller's tape. -/
noncomputable def originalCCZForestOrder (j : Fin (cczRootJobIndices R.jobs).length)
    (n : CCZTreeNode depth) (i : Fin 14) (g : Fin 3) : Bool :=
  R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before n) i g) false

/-- The original prepared leaf keys at each root of the native ledger. -/
noncomputable def originalCCZForestLeaf (j : Fin (cczRootJobIndices R.jobs).length)
    (l : Fin (14^depth)) : RegisterKeys v 3 :=
  fun r => (R.originalCCZReplayBlock B hJobs j).originalPacketPad (.inl (l,r)) B.keyDigits

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

namespace QSampVerif.TargetAcceptedLayout

open QAlgorithms.Complexity HonestSourceEval HNTest.NativeMeasurement

/-- Identifying the chart with the original Four replay fixes its
serialized preparation data, including the original terminal key bytes. -/
theorem matchesFourData_of_eq
    {v depth bits base ambient sourceRounds gates reports lam : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Fin (3*7^v))} {tapes keys : List Str}
    (B : TargetAcceptedLayout v depth ambient lam C)
    (F : FourRosterReplay v depth bits base ambient sourceRounds gates reports π (protocolPreparationJobs lam C) tapes keys)
    (h : B = F.targetAcceptedLayout) :
    B.MatchesFourData bits base sourceRounds π tapes keys := by
  subst B
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end QSampVerif.TargetAcceptedLayout
