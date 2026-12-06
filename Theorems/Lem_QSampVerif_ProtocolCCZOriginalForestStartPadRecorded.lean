import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartKet

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10700
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection CCZGlobalPreparationLayout
open HNTest.NativeMeasurement.FourRosterReplay
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C

variable {ambient lam gates reports : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (V lam C) (D lam C) ambient)
    (B : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
    (hJobs : R.jobs = Jobs lam C)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports)

/-- The initial whole-forest pad table is exactly the equivalence on
the original retained graph CCZ leaves and surviving Four root keys. -/
theorem originalCCZForestStartPads_recorded :
    let F := B.fourReplay gates reports hSlots
    let p := ((originalRosterSelectedGraphPadSplit (V lam C) (D lam C) (Jobs lam C) F.originalRosterSelectedGraphPadTable).2,
      F.originalRosterKeyTape.1)
    R.originalCCZForestStartPads B hJobs hSlots =
      targetOriginalForestPhysicalPadEquiv R (targetOriginalForestPadBanks R hJobs p) := by
  intro F p
  obtain ⟨hLeaf,hAux⟩ := B.targetOriginalForestPadBanks_recorded R hJobs hSlots
  let w := targetOriginalForestPadBanks R hJobs p
  let fresh := (targetOriginalFourPadBanksEquiv (V lam C) (D lam C) lam C F.originalRosterKeyTape.1).1
  have he : w = (R.originalCCZForestLeaf B hJobs,fresh,R.originalCCZForestAux B hJobs) :=
    Prod.ext hLeaf (Prod.ext rfl hAux)
  exact congrArg (targetOriginalForestPhysicalPadEquiv R) he.symm

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
