import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPlacement
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalFreshPlacement

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 9400
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
attribute [local irreducible] protocolScale protocolPreparationJobs

variable {lam ambient : ℕ} {C : TargetCircuit}
  (R : NativeCCZRun (V lam C) (D lam C) ambient) (B : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
  (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
  (hDepth : 0 < D lam C) (s : NativeCCZKeyState (V lam C))

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length

/-- The common original packet chart uses the actual retained
preparation layout for each CCZ interval and all fresh target packets. -/
noncomputable def targetOriginalCCZForestPlace :
    R.OriginalCCZForestSlot lam C × Fin (3*7^V lam C) ↪ Fin ambient :=
  R.originalCCZForestPlace B hJobs hRoster (targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth s)
    (targetOriginalFreshPacketPlacement_disjoint B R hJobs hRoster hDepth s)

/-- The exact original full forest geometry supports the original
encoder cut and the retained parent cut in one physical chart. -/
theorem targetOriginalCCZForestTransition
    (member : R.Roots → CCZPublicMembers (D lam C)) (j : R.Roots) (node : CCZTreeNode (D lam C)) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let geom := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let P := R.originalCCZReplayBlock B hJobs j
    let S := R.originalCCZForestSlots lam C k member
    let J := S \ R.originalCCZForestNodeSlots lam C j node (member j)
    let T := R.originalCCZForestSlots lam C (k+1) member
    let p := P.fullBankPlace node (member j)
    let q := R.originalCCZForestPlaceOn geom J
    let all := R.originalCCZForestPlaceOn geom S
    let next := R.originalCCZForestPlaceOn geom T
    Disjoint (Set.range p) (Set.range q) ∧
      Set.range all = Set.range p ∪ Set.range q ∧
      Set.range next = Set.range (P.originalNodeDecoderActivePlace node (member j)) ∪ Set.range q ∧
      (∀ a ∈ node.retiredNodePackets (member j), ∀ u, P.place (a,u) ∉ Set.range next) := by
  intro k geom P S J T p q all next
  let fresh := targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth s
  let hFresh := targetOriginalFreshPacketPlacement_disjoint B R hJobs hRoster hDepth s
  obtain ⟨hApart,hAll⟩ := R.originalCCZForestPlaceOn_cut B hJobs hRoster fresh hFresh member j node
  obtain ⟨hNext,hRetired⟩ := R.originalCCZForestPlaceOn_next B hJobs hRoster fresh hFresh member j node
  exact ⟨hApart,hAll,hNext,hRetired⟩

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
