import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestPartition
import Theorems.Lem_QSampVerif_ProtocolTargetCCZRootIndex

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation
open TriorthogonalCCZ CCZInjection NativeEvalProgram HNTest.NativeMeasurement
open scoped Classical BigOperators
attribute [local irreducible] protocolScale

noncomputable section

/-- The physical original selected wires for a single chronological
CCZ block, including its original temporary resource jobs. -/
def targetOriginalCCZBlockWires {v depth ambient lam : ℕ} {C : TargetCircuit}
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (i : TargetCCZIndex lam C) : Set (Fin ambient) :=
  forestSelectedWires global (fun a => FourRosterReplay.isPreparedLeaf a ∧ targetCCZRosterInterval i a.1.val)

/-- The actual selected prepared forest in that CCZ interval before
any Section 10 injection or decoder commands touch it. -/
def targetOriginalCCZBlockColumn {v depth ambient lam : ℕ} {C : TargetCircuit}
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (columns : ∀ j : Fin (protocolPreparationJobs lam C).length,
      Fin ((protocolPreparationJobs lam C)[j].realCopies depth) →
      (Fin ((protocolPreparationJobs lam C)[j].resourceRows v) → ZMod 2) → ℂ)
    (i : TargetCCZIndex lam C) : QState ambient :=
  forestSelectedProduct global (fun a => FourRosterReplay.isPreparedLeaf a ∧ targetCCZRosterInterval i a.1.val) columns

/-- The Section 10 chronological order is the actual original CCZ root
ledger order transported to the global compiled target instruction indices. -/
def targetOriginalCCZSchedule (lam : ℕ) (C : TargetCircuit) : List (TargetCCZIndex lam C) :=
  (List.finRange (cczRootJobIndices (protocolPreparationJobs lam C)).length).map (targetCCZRootIndexEquiv lam C).symm

theorem targetOriginalCCZSchedule_nodup (lam : ℕ) (C : TargetCircuit) : (targetOriginalCCZSchedule lam C).Nodup :=
  (List.nodup_finRange _).map (targetCCZRootIndexEquiv lam C).symm.injective

theorem targetOriginalCCZSchedule_toFinset (lam : ℕ) (C : TargetCircuit) :
    (targetOriginalCCZSchedule lam C).toFinset = Finset.univ := by
  ext i
  simp only [List.mem_toFinset,Finset.mem_univ,iff_true,targetOriginalCCZSchedule,List.mem_map,List.mem_finRange,true_and]
  exact (targetCCZRootIndexEquiv lam C).symm.surjective i

/-- The target block fold visits the original root ledger in its
literal increasing order. -/
theorem targetOriginalCCZSchedule_root_order (lam : ℕ) (C : TargetCircuit) :
    (targetOriginalCCZSchedule lam C).map (targetCCZRootIndexEquiv lam C) =
      List.finRange (cczRootJobIndices (protocolPreparationJobs lam C)).length := by
  simp only [targetOriginalCCZSchedule,List.map_map,Function.comp_def,Equiv.apply_symm_apply]
  exact List.map_id _

/-- Every frozen CCZ wire is in its original selected interval.
The retained root and every untouched auxiliary occupy copy zero of
their original roster jobs, with identical physical indices. -/
theorem targetFrozenCCZ_footprint_in_block {ambient lam : ℕ} {C : TargetCircuit} :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C)
      (R : NativeCCZRun v depth ambient) (hJobs : R.jobs = protocolPreparationJobs lam C)
      (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (order : Fin (compiledTargetWord lam C).length → Fin 3 → Bool)
      (resource : Fin (compiledTargetWord lam C).length → QState ambient)
      (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)),
      R.roster = B.roster →
      TargetResourceWithin B.place support →
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (order i) (resource i) (support i)) →
      ∀ i : TargetCCZIndex lam C, support i.val ⊆ targetOriginalCCZBlockWires B.place i := by
  intro μ v depth B R hJobs hDepth state order resource support hRoster hWithin hFrozen i w hw
  let j := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm) (targetCCZRootIndexEquiv lam C i)
  let root := R.rootAt j
  let P := root.layout
  let jobs := cczGlobalJobs depth root.before root.after
  let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π jobs P.tapes P.keys
    P.tapes_length P.dataFits P.keysFit
  obtain ⟨_,_,hActive⟩ := targetFrozenResource_ccz_rootIndex i B R hJobs hDepth state (order i.val)
    (resource i.val) (support i.val) (hFrozen i.val)
  have hHere : w ∈ targetFrozenCCZWires P hDepth (j.val*cczDistillationNodes depth) state := hActive ▸ hw
  have hSelected : ∃ a : PreparedRosterAddress v depth jobs, a.2.1.val = 0 ∧ global a = w := by
    rcases hHere with ⟨⟨r,b⟩,rfl⟩ | ⟨⟨p,b⟩,rfl⟩
    · let node := cczTreeRoot hDepth
      let members := cczStateMembers (depth := depth) (j.val*cczDistillationNodes depth) state.verifierState
      exact ⟨cczTreePreparedAddress v depth root.before root.after (node.retainedPacket members r,b),rfl,rfl⟩
    · exact ⟨targetCCZFreshPreparedAddress v depth root.before root.after p b,rfl,rfl⟩
  obtain ⟨a,ha,he⟩ := hSelected
  let hChart : jobs = protocolPreparationJobs lam C := root.jobsEq.symm.trans hJobs
  have hPlace : global a = B.place (transportPreparedRosterAddress hChart a) :=
    preparationRosterWire_transport v depth ambient hChart P.bits P.base P.sourceRounds B.bits B.base B.sourceRounds
      P.π B.perm P.tapes P.keys B.tapes B.keys P.tapes_length B.tapesLength P.dataFits B.dataFits P.keysFit B.keysFit
      (root.rosterEq.trans hRoster) a
  obtain ⟨b,hBefore,hAfter,hEq⟩ := hWithin i.val w hw
  have hab : transportPreparedRosterAddress hChart a = b := B.place.injective (hPlace.symm.trans (he.trans hEq.symm))
  have hb : b.2.1.val = 0 := by
    rw [← hab,(transportPreparedRosterAddress_coordinates hChart a).1]
    exact ha
  exact ⟨b,⟨Or.inr hb,⟨hBefore,hAfter⟩⟩,hEq⟩

/-- Assemble the original accepted Four forest and the actual
chronological Section 10 root actions into the full target input.
Each block's initial column is its original tree seed times its
untouched target auxiliary column. Its physical action outputs the
original frozen target factor and the genuine measured remainder. -/
theorem targetOriginalForest_fold_joint {ambient lam gates reports : ℕ} {C : TargetCircuit} :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C)
      (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
      (R : NativeCCZRun v depth ambient) (hJobs : R.jobs = protocolPreparationJobs lam C)
      (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (order : Fin (compiledTargetWord lam C).length → Fin 3 → Bool)
      (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
      (resource : Fin (compiledTargetWord lam C).length → QState ambient)
      (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)),
      let F := B.fourReplay gates reports hSlots
      let plans := preparationRosterPlans v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes
      let initial := (targetInitialLiveGeometry v depth lam C).place.trans B.place
      let _active := Set.range initial ∪ targetActiveFutureWires support 0
      let schedule := targetOriginalCCZSchedule lam C
      let selected := forestSelectedWires B.place FourRosterReplay.isPreparedLeaf
      let W := targetOriginalCCZBlockWires B.place
      B.perm = flatTrapPermutation R.π → R.roster = B.roster →
      (∀ q : Fin (ambientWidth C.n (targetTicketBits lam C)),
        ∃ (L : PreparationLeafPlacement .zero v B.base ambient B.sourceRounds plans),
          B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
          pads q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
            (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩) →
      (∀ i, TargetFrozenResourceAt i B R hJobs hDepth state (order i) (resource i) (support i)) →
      (∀ i (x y : Qubits ambient), (∀ w ∈ support i, x w = y w) → resource i x = resource i y) →
      TargetResourceWithin B.place support →
      ∀ (tree untouched : TargetCCZIndex lam C → QState ambient)
        (act : TargetCCZIndex lam C → QState ambient → QState ambient),
        (∀ i x, targetOriginalCCZBlockColumn B.place F.preparedLeaf i x = tree i x * untouched i x) →
        (∀ i (external : QState ambient), SupportedAwayFrom (W i) external →
          ∃ ρ : QState ambient, SupportedWithin (W i) ρ ∧ SupportedAwayFrom (support i.val) ρ ∧
            act i (fun x => tree i x * (untouched i x * external x)) =
              fun x => resource i.val x * (ρ x * external x)) →
        ∀ (φ history : QState ambient),
          SupportedAwayFrom selected history →
          (∀ x, φ x = forestSelectedProduct B.place FourRosterReplay.isPreparedLeaf F.preparedLeaf x * history x) →
          TargetInitializedJoint B.place resource support R.π pads (schedule.foldl (fun f j => act j f) φ) := by
  intro μ v depth B hSlots R hJobs hDepth state order pads resource support
    F plans initial active schedule selected W hPerm hRoster hZero hFrozen hSupport hWithin tree untouched act hTree hAct
    φ history hHistory hInput
  let roots := targetOriginalFourRoots v depth lam C
  have hFootprint := targetFrozenCCZ_footprint_in_block B R hJobs hDepth state order resource support hRoster hWithin hFrozen
  let leaf := fun a => a ∈ Set.range roots
  let fixedW := forestSelectedWires B.place leaf
  let fixed := forestSelectedProduct B.place leaf F.preparedLeaf
  let seed := targetOriginalCCZBlockColumn B.place F.preparedLeaf
  let result := fun i : TargetCCZIndex lam C => resource i.val
  have hFixedSubset : fixedW ⊆ selected := by
    rintro w ⟨a,⟨i,hi⟩,hw⟩
    exact ⟨a,hi ▸ targetOriginalFourRoots_prepared v depth lam C i,hw⟩
  have hBlockSubset (i : TargetCCZIndex lam C) : W i ⊆ selected := by
    rintro w ⟨a,ha,hw⟩
    exact ⟨a,ha.1,hw⟩
  have hFixedW := targetOriginalFourWires_frozen B R hJobs hDepth state order resource support hFrozen
  have hActiveSubset : active ⊆ selected := by
    intro w hw
    rcases hw with h | ⟨i,_,hi⟩
    · apply hFixedSubset
      rw [show fixedW = _ from hFixedW]
      exact Or.inl h
    · by_cases hGate : PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false
      · apply hFixedSubset
        rw [show fixedW = _ from hFixedW]
        exact Or.inr ⟨⟨i,hGate⟩,hi⟩
      · exact hBlockSubset ⟨i,hGate⟩ (hFootprint ⟨i,hGate⟩ hi)
  have hAway (scope : Set (Fin ambient)) (hSubset : scope ⊆ selected) : SupportedAwayFrom scope history :=
    fun x y h => hHistory x y (fun w hw => h w (fun hs => hw (hSubset hs)))
  obtain ⟨hFixedDisjoint,hDisjoint⟩ := targetOriginalForest_block_disjoint B.place
  have hStep (i : TargetCCZIndex lam C) (external : QState ambient) (h : SupportedAwayFrom (W i) external) :
      ∃ ρ : QState ambient, SupportedWithin (W i) ρ ∧ SupportedAwayFrom active ρ ∧
        act i (fun x => seed i x * external x) = fun x => result i x * (ρ x * external x) := by
    have hSame : (fun x => seed i x * external x) = fun x => tree i x * (untouched i x * external x) := by
      funext x
      change targetOriginalCCZBlockColumn B.place F.preparedLeaf i x * external x = _
      rw [hTree i x,mul_assoc]
    rw [hSame]
    obtain ⟨ρ,hScoped,hLocal,hProjected⟩ := hAct i external h
    let elsewhere : Set (Fin ambient) := {w | w ∈ active ∧ w ∉ support i.val}
    have hElsewhere : Disjoint (W i) elsewhere := by
      apply Set.disjoint_left.mpr
      rintro w hw ⟨hAct,hOff⟩
      rcases hAct with hInitial | ⟨j,_,hj⟩
      · have hFixedWire : w ∈ fixedW := by
          rw [show fixedW = _ from hFixedW]
          exact Or.inl hInitial
        exact Set.disjoint_left.mp (hFixedDisjoint i) hFixedWire hw
      · by_cases hGate : PhysicalEmitter.gateTag (compiledTargetWord lam C)[j] = false
        · have hFixedWire : w ∈ fixedW := by
            rw [show fixedW = _ from hFixedW]
            exact Or.inr ⟨⟨j,hGate⟩,hj⟩
          exact Set.disjoint_left.mp (hFixedDisjoint i) hFixedWire hw
        · let k : TargetCCZIndex lam C := ⟨j,hGate⟩
          have hne : i ≠ k := fun e => hOff ((congrArg Subtype.val e).symm ▸ hj)
          exact Set.disjoint_left.mp (hDisjoint i k hne) hw (hFootprint k hj)
    have hActiveAway := hLocal.union (hScoped.away_of_disjoint hElsewhere)
    have hActiveSubset' : active ⊆ support i.val ∪ elsewhere := fun w hw => by
      by_cases hw' : w ∈ support i.val
      · exact Or.inl hw'
      · exact Or.inr ⟨hw,hw'⟩
    exact ⟨ρ,hScoped,hActiveAway.of_subset hActiveSubset',hProjected⟩
  obtain ⟨residue,hResidue,_,_,hFold⟩ := fold_preparedBlockProduct_fixed W active fixedW fixed seed result act
    hDisjoint hFixedDisjoint (forestSelectedProduct_within B.place leaf F.preparedLeaf)
    (fun _ => forestSelectedProduct_within B.place _ F.preparedLeaf)
    (fun i x y h => hSupport i.val x y (fun w hw => h w (hFootprint i hw))) hStep
    schedule (targetOriginalCCZSchedule_nodup lam C) ∅ (fun i _ => Finset.notMem_empty _) history
    (hAway active hActiveSubset) (hAway fixedW hFixedSubset) (fun i _ => hAway _ (hBlockSubset i))
  have hBefore : φ = fun x => fixed x * preparedBlockProduct ∅ seed result history x := by
    funext x
    rw [hInput x,targetOriginalForest_partition B.place F.preparedLeaf x]
    simp only [preparedBlockProduct,Finset.notMem_empty]
    exact mul_assoc ..
  have hSchedule : (∅ : Finset (TargetCCZIndex lam C)) ∪ schedule.toFinset = Finset.univ := by
    rw [Finset.empty_union,targetOriginalCCZSchedule_toFinset]
  rw [hBefore,hFold,hSchedule]
  apply targetInitializedJoint_of_fourCCZProduct B hSlots R hJobs hDepth state order pads resource support
    hPerm hZero hFrozen _ residue hResidue
  intro x
  simp only [preparedBlockProduct,Finset.mem_univ,if_pos]
  exact (mul_assoc ..).symm

end

end QSampVerif
