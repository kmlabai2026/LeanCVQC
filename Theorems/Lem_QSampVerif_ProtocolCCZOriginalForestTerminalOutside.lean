import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestTerminalReference
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestExterior

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10500

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C

variable {ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (V lam C) (D lam C) ambient)
    (B : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (hDepth : 0 < D lam C) (s : NativeCCZKeyState (V lam C))
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (D lam C))

/-- The complete original wire placement is fixed throughout the
private foreground CCZ replay. -/
theorem targetOriginalCCZForestPlace_eq_of_state (t : NativeCCZKeyState (V lam C)) :
    R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s =
      R.targetOriginalCCZForestPlace B hJobs hRoster hDepth t := by
  apply Function.Embedding.ext
  rintro ⟨⟨j,a⟩|a,u⟩
  · rfl
  · exact congrArg
      (fun f : TargetOriginalFreshPacket lam C × Fin (3*7^V lam C) ↪ Fin ambient => f (a,u))
      (targetOriginalFreshPacketPlacement_eq_of_state B R hJobs hRoster hDepth s t)

/-- The original terminal target exterior reads the exact carried
retired forest column on the same physical coordinate. -/
theorem originalCCZForestExterior_target_at
    (retired : Fin (cczRootJobIndices R.jobs).length → QState ambient) (blank : QState ambient)
    (hRetired : ∀ j : Fin (cczRootJobIndices R.jobs).length,
      (R.originalCCZReplayBlock B hJobs j).TreeResidueSupported (member j) (R.originalCCZTreePrefix R.nodes j) (retired j))
    (hMember : ∀ j, member j (cczTreeRoot hDepth) =
      cczStateMembers (j.val*cczDistillationNodes (D lam C)) s.verifierState (cczTreeRoot hDepth)) :
    let geom := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let final := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C R.nodes member)
    let chart := B.selectedPhysicalInput R hJobs hDepth s
    let hRange := R.targetOriginalCCZForestTerminal_range B hJobs hRoster hDepth s member hMember
    let ξ := R.originalCCZForestExterior final retired blank
    SupportedAwayFrom (Set.range final) blank → ∀ x : Qubits ambient,
      (∏ j, retired j x) * blank x = targetPlacedFrontierOutside chart final hRange ξ (fun w => x w.val) := by
  intro geom final chart hRange ξ hBlank x
  have h := R.originalCCZForestExterior_at B hJobs hRoster (targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth s)
    (targetOriginalFreshPacketPlacement_disjoint B R hJobs hRoster hDepth s) R.nodes le_rfl member retired blank hRetired hBlank x
  exact h.symm.trans (congrArg ξ (funext (ambientPacketBasis_unused final x)))

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
