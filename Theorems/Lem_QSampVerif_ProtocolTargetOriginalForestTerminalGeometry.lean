import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestReference
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalDecoderRootChart
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCCZForestIndexMass
import Theorems.Lem_QSampVerif_CCZNativeTreeRootFactor

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 11700
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation CCZInjection
open CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C

private theorem originalCCZFrontierPackets_complete {d : ℕ} (hDepth : 0 < d) (member : CCZPublicMembers d) :
    originalCCZFrontierPackets member (cczTreeNodeOrder d) [] = Set.range ((cczTreeRoot hDepth).retainedPacket member) := by
  unfold originalCCZFrontierPackets
  rw [cczLiveSources_root hDepth]
  ext p
  change ((∃ a ∈ ({Sum.inr (cczTreeRoot hDepth)} : Finset (MagicSource d)), ∃ r, a.packet member r = p) ∨
    ∃ n ∈ ([] : List (CCZTreeNode d)), ∃ a : CCZNodeAuxPacket, Sum.inr (n,a) = p) ↔ _
  simp only [List.not_mem_nil,false_and,exists_false,or_false,Finset.mem_singleton]
  constructor
  · rintro ⟨_,rfl,r,h⟩
    exact ⟨r,h⟩
  · rintro ⟨r,h⟩
    exact ⟨_,rfl,r,h⟩

variable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)

private theorem originalCCZTreePrefix_complete (j : Fin (cczRootJobIndices R.jobs).length) :
    R.originalCCZTreePrefix R.nodes j = cczTreeNodeOrder depth := by
  let n := cczDistillationNodes depth
  have h : (j.val+1)*n ≤ R.nodes := Nat.mul_le_mul_right n (Nat.succ_le_of_lt j.isLt)
  have hLen : (cczTreeNodeOrder depth).length ≤ R.nodes-j.val*n := by
    rw [cczTreeNodeOrder_length]
    change n ≤ R.nodes-j.val*n
    rw [Nat.add_mul,one_mul] at h
    exact Nat.le_sub_of_add_le (by omega)
  unfold originalCCZTreePrefix
  exact List.take_of_length_le hLen

/-- The terminal forest keeps exactly the original triples and all of the target's unopened packets. -/
theorem originalCCZForestSlots_complete {lam : ℕ} {C : TargetCircuit} (hDepth : 0 < depth)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers depth)
    (j : Fin (cczRootJobIndices R.jobs).length) (p : CCZTreePacket depth) :
    Sum.inl (j,p) ∈ R.originalCCZForestSlots lam C R.nodes member ↔
      p ∈ Set.range ((cczTreeRoot hDepth).retainedPacket (member j)) := by
  have hPrefix := R.originalCCZTreePrefix_complete j
  have hRest : R.originalCCZTreeRest R.nodes j = [] := by unfold originalCCZTreeRest; rw [hPrefix,List.drop_length]
  change p ∈ originalCCZFrontierPackets (member j) (R.originalCCZTreePrefix R.nodes j) (R.originalCCZTreeRest R.nodes j) ↔ _
  rw [hPrefix,hRest,originalCCZFrontierPackets_complete hDepth]

variable {ambient lam : ℕ} {C : TargetCircuit}

/-- The original target CCZ read uses the retained triple from the corresponding final forest root. -/
theorem targetOriginalCCZForestTerminal_rootWire
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (B : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
    (hJobs : R.jobs = Jobs lam C) (hRoster : B.roster = R.roster) (hDepth : 0 < D lam C) (s : NativeCCZKeyState (V lam C))
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (D lam C))
    (i : TargetCCZIndex lam C) (q : Fin 3) (u : Fin (3*7^V lam C)) :
    let root := cczTreeRoot hDepth
    let input := B.selectedPhysicalInput R hJobs hDepth s
    let geom := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let e := targetOriginalCCZRootEquiv R hJobs
    member (e i) root = cczStateMembers ((e i).val*cczDistillationNodes (D lam C)) s.verifierState root →
    geom (.inl (e i,root.retainedPacket (member (e i)) q),u) = input.root i (q,u) := by
  intro root input geom e hMember
  let L := R.originalCCZReplayBlock B hJobs (e i)
  let first := (e i).val*cczDistillationNodes (D lam C)
  let live := cczStateMembers (depth := D lam C) first s.verifierState
  let retained := s.live (targetCCZRootPlacement L hDepth first s) (targetCCZRootOrigin L hDepth first s B.keyDigits)
  have hChart : input.root i = L.originalNodeDecoderActivePlace root live :=
    (B.selectedDecoderRoot_fromLedger R hJobs hRoster hDepth s (fun _ => ⟨0,0⟩) i retained rfl).1
  have hSelection : root.retainedPacket (member (e i)) q = root.retainedPacket live q := by
    unfold CCZTreeNode.retainedPacket
    rw [hMember]
  change L.place (root.retainedPacket (member (e i)) q,u) = _
  rw [hSelection,← L.originalNodeDecoderActivePlace_at root live q u]
  exact (congrFun hChart (q,u)).symm

/-- The final forest placement is exactly the original loaded target wire set, with all retired forest wires in its exterior. -/
theorem targetOriginalCCZForestTerminal_range
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (B : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
    (hJobs : R.jobs = Jobs lam C) (hRoster : B.roster = R.roster) (hDepth : 0 < D lam C) (s : NativeCCZKeyState (V lam C))
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (D lam C)) :
    let root := cczTreeRoot hDepth
    let input := B.selectedPhysicalInput R hJobs hDepth s
    let geom := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let final := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C R.nodes member)
    (∀ j, member j root = cczStateMembers (j.val*cczDistillationNodes (D lam C)) s.verifierState root) →
    Set.range final = input.initialWires := by
  intro root input geom final hMember
  let e := targetOriginalCCZRootEquiv R hJobs
  have hRoot (i : TargetCCZIndex lam C) (q : Fin 3) (u : Fin (3*7^V lam C)) :=
    R.targetOriginalCCZForestTerminal_rootWire B hJobs hRoster hDepth s member i q u (hMember (e i))
  rw [R.originalCCZForestPlaceOn_range]
  ext w
  constructor
  · rintro ⟨⟨j,p⟩|p,hp,u,hw⟩
    · obtain ⟨q,hq⟩ := (R.originalCCZForestSlots_complete hDepth member j p).1 hp
      obtain ⟨i,rfl⟩ := e.surjective j
      subst p
      exact Or.inr (Or.inr (Or.inl ⟨i,(q,u),(hRoot i q u).symm.trans hw⟩))
    · rcases p with (q | ⟨i,b⟩) | ⟨i,b⟩
      · exact Or.inl ⟨(q,u),hw⟩
      · exact Or.inr (Or.inl ⟨i,(finTwoEquiv.symm b,u),hw⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨i,(b,u),hw⟩))
  · rintro (⟨⟨q,u⟩,hw⟩ | ⟨i,⟨b,u⟩,hw⟩ | ⟨i,⟨q,u⟩,hw⟩ | ⟨i,⟨b,u⟩,hw⟩)
    · exact ⟨.inr (.inl (.inl q)),trivial,u,hw⟩
    · refine ⟨.inr (.inl (.inr (i,finTwoEquiv b))),trivial,u,?_⟩
      change input.hadamard i (finTwoEquiv.symm (finTwoEquiv b),u) = w
      rwa [finTwoEquiv.symm_apply_apply]
    · exact ⟨.inl (e i,root.retainedPacket (member (e i)) q),
        (R.originalCCZForestSlots_complete hDepth member _ _).2 ⟨q,rfl⟩,u,(hRoot i q u).trans hw⟩
    · exact ⟨.inr (.inr (i,b)),trivial,u,hw⟩

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
