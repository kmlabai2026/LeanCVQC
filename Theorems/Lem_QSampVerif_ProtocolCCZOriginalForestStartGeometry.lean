import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestStartGeometry
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalBoundaryRealization
import Theorems.Lem_QSampVerif_ProtocolTargetPublicCommands

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZBoundaryRealization

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection
open HNTest.NativeMeasurement.FourRosterReplay
open scoped Classical

noncomputable section

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C

variable {Vfy : ClassicalVerifier} {x : Str} {ambient lam start gates reports : ℕ} {C : TargetCircuit}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (A B : OriginalCCZBoundaryRealization (V lam C) (D lam C) ambient lam C Vfy x start gates reports 0 split tracks)

/-- The literal CCZ runtime has taken no steps at an admitted boundary
with the original zero ledger index. -/
theorem initialSeed : A.seed = NativeCCZKeyState.initial ambient A.run.nodes := by
  have hLength : A.prior.length = start := by simpa using A.length
  have h : A.run.stateAt split tracks start (Vfy.msgBound x) A.prior =
      some (NativeCCZKeyState.initial ambient A.run.nodes) := by
    unfold NativeCCZRun.stateAt
    rw [hLength,Nat.sub_self,Nat.zero_min]
    rfl
  exact Option.some.inj (A.state.symm.trans h)

/-- The unopened target wires are fixed by the common physical roster
already at the original zero CCZ boundary. -/
theorem startFreshPlacement_eq (hDepth : 0 < D lam C) (hPlace : A.layout.place = B.layout.place)
    (hGeometry : A.run.SuffixGeometryOn B.run 0) :
    targetOriginalFreshPacketPlacement A.layout A.run A.jobs A.roster hDepth A.seed =
      targetOriginalFreshPacketPlacement B.layout B.run B.jobs B.roster hDepth B.seed := by
  have hNodes : A.run.nodes = B.run.nodes := by
    unfold NativeCCZRun.nodes
    rw [hGeometry.jobs]
  have hState : A.seed = B.seed := A.initialSeed.trans
    ((congrArg (NativeCCZKeyState.initial ambient) hNodes).trans B.initialSeed.symm)
  have hChart := A.layout.selectedPhysicalInput_eq_of_place B.layout A.run B.run A.jobs B.jobs hDepth A.seed B.seed
    hPlace A.roster B.roster (fun _ => congrArg (cczStateMembers _ ∘ NativeCCZKeyState.verifierState) hState)
  apply Function.Embedding.ext
  intro z
  exact congrArg (fun chart : TargetSelectedPhysicalInput (V lam C) lam C ambient => chart.originalFreshWire z) hChart

/-- Equal physical selected rosters give the same untranslated blank
outside amplitude at the original forest entry. -/
theorem startBlank_eq (hDepth : 0 < D lam C) (hPlace : A.layout.place = B.layout.place)
    (slots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports) :
    let geomA := A.run.targetOriginalCCZForestPlace A.layout A.jobs A.roster hDepth A.seed
    let geomB := B.run.targetOriginalCCZForestPlace B.layout B.jobs B.roster hDepth B.seed
    let p := A.run.originalCCZForestPlaceOn geomA (A.run.originalCCZForestSlots lam C 0 A.member)
    let q := B.run.originalCCZForestPlaceOn geomB (B.run.originalCCZForestSlots lam C 0 B.member)
    (fun z : Qubits ambient => (if (ambientPacketBasis p z).2 = (fun _ => false) then 1 else 0 : ℂ)) =
      fun z : Qubits ambient => if (ambientPacketBasis q z).2 = (fun _ => false) then 1 else 0 := by
  intro geomA geomB p q
  have hRange : Set.range p = Set.range q := by
    have hLeft := A.run.targetOriginalCCZForestStart_range A.jobs A.member A.layout A.roster hDepth A.seed slots
    have hRight := B.run.targetOriginalCCZForestStart_range B.jobs B.member B.layout B.roster hDepth B.seed slots
    change Set.range p = forestSelectedWires A.layout.place isPreparedLeaf at hLeft
    change Set.range q = forestSelectedWires B.layout.place isPreparedLeaf at hRight
    exact hLeft.trans ((congrArg (fun z => forestSelectedWires z isPreparedLeaf) hPlace).trans hRight.symm)
  funext z
  have hZero : (ambientPacketBasis p z).2 = (fun _ => false) ↔ (ambientPacketBasis q z).2 = (fun _ => false) := by
    constructor
    · intro h
      funext j
      rw [ambientPacketBasis_unused]
      exact congrFun h ⟨j.val,by rw [hRange]; exact j.property⟩
    · intro h
      funext j
      rw [ambientPacketBasis_unused]
      exact congrFun h ⟨j.val,by rw [← hRange]; exact j.property⟩
  by_cases hz : (ambientPacketBasis p z).2 = (fun _ => false)
  · rw [if_pos hz,if_pos (hZero.mp hz)]
  · rw [if_neg hz,if_neg (fun h => hz (hZero.mpr h))]

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZBoundaryRealization
