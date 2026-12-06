import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestTerminalOutside

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

/-- Read an ambient exterior column on the original target's
unoccupied bit coordinates, filling the occupied registers with zero. -/
def targetOriginalAmbientExterior {v lam ambient : ℕ} {C : TargetCircuit}
    (chart : TargetSelectedPhysicalInput v lam C ambient) (ψ : QState ambient) : TargetInitialOutside chart → ℂ :=
  fun r => ψ (fun j => if h : j ∉ chart.initialWires then r ⟨j,h⟩ else false)

/-- An exterior factor specified on all ambient points gives the same
column on the exact target outside coordinates. -/
theorem targetOriginalAmbientExterior_eq {v lam ambient : ℕ} {C : TargetCircuit}
    (chart : TargetSelectedPhysicalInput v lam C ambient) (ψ : QState ambient) (η : TargetInitialOutside chart → ℂ)
    (h : ∀ x : Qubits ambient, ψ x = η (fun w => x w.val)) : targetOriginalAmbientExterior chart ψ = η := by
  funext r
  let x : Qubits ambient := fun j => if h : j ∉ chart.initialWires then r ⟨j,h⟩ else false
  have hExt : (fun w : {w : Fin ambient // w ∉ chart.initialWires} => x w.val) = r := by
    funext w
    dsimp only [x]
    rw [dif_pos w.property]
  exact (h x).trans (congrArg η hExt)

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C

namespace TriorthogonalCCZ.NativeCCZRun

/-- The chronological target exterior is determined by the original
retired ambient column and the public target wire chart. This removes
its dependence on the particular terminal verifier pad realization. -/
theorem originalCCZForestExterior_target_column {ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (B : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (hDepth : 0 < D lam C) (s : NativeCCZKeyState (V lam C))
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (D lam C))
    (retired : Fin (cczRootJobIndices R.jobs).length → QState ambient) (blank : QState ambient)
    (hRetired : ∀ j, (R.originalCCZReplayBlock B hJobs j).TreeResidueSupported (member j)
      (R.originalCCZTreePrefix R.nodes j) (retired j))
    (hMember : ∀ j, member j (cczTreeRoot hDepth) =
      cczStateMembers (j.val*cczDistillationNodes (D lam C)) s.verifierState (cczTreeRoot hDepth)) :
    let geom := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let final := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C R.nodes member)
    let chart := B.selectedPhysicalInput R hJobs hDepth s
    let hRange := R.targetOriginalCCZForestTerminal_range B hJobs hRoster hDepth s member hMember
    let ξ := R.originalCCZForestExterior final retired blank
    SupportedAwayFrom (Set.range final) blank →
    targetPlacedFrontierOutside chart final hRange ξ = targetOriginalAmbientExterior chart (fun x => (∏ j, retired j x) * blank x) := by
  intro geom final chart hRange ξ hBlank
  exact (targetOriginalAmbientExterior_eq chart _ _
    (R.originalCCZForestExterior_target_at B hJobs hRoster hDepth s member retired blank hRetired hMember hBlank)).symm

end TriorthogonalCCZ.NativeCCZRun

end

end QSampVerif
