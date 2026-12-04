import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCCZRoot
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestWeight
import Theorems.Lem_QSampVerif_CCZNativeOriginalStrictTreeMass

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 350000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection
open TriorthogonalCCZ TriorthogonalCCZ.CCZGlobalPreparationLayout HNTest.NativeMeasurement NativeEvalProgram RealCompilerLayout
open scoped Classical

attribute [local irreducible] protocolScale

noncomputable section

private theorem originalRootInput_product {ambient : ℕ} {seed tree untouched : QState ambient}
    (hSeed : ∀ x, seed x = tree x * untouched x) (external : QState ambient) :
    (fun x => seed x * external x) = fun x => tree x * (untouched x * external x) := by
  funext x
  rw [hSeed x,mul_assoc]

set_option cleanup.letToHave false in
/-- Each strict original report family gives its exact chronological
Born weight on the actual accepted forest of physical CCZ blocks. -/
theorem targetOriginalCCZForest_strict_weight {ambient lam gates reports : ℕ} {C : TargetCircuit} :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let nodes : Finset (CCZTreeNode depth) := Finset.univ
    ∀ (B : TargetAcceptedLayout v depth ambient lam C)
      (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
      (run : NativeCCZRun v depth ambient) (hJobs : run.jobs = protocolPreparationJobs lam C)
      (hDepth : 0 < depth) (state : NativeCCZKeyState v) (_hPerm : B.perm = flatTrapPermutation run.π)
      (_hRoster : run.roster = B.roster) (_hOrders : run.orders = FourRosterReplay.secrets B.tapes)
      (secret : Fin (compiledTargetWord lam C).length → Fin 3 → Bool)
      (resource : Fin (compiledTargetWord lam C).length → QState ambient)
      (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)),
    let chart := B.originalCCZRootLayout run hJobs
    let π (i : TargetCCZIndex lam C) := PreparationTreeKind.reportPerm v (chart i).π
    let order (i : TargetCCZIndex lam C) := (chart i).auxNodeOriginalOrder gates reports B.keyDigits hSlots
    let first (i : TargetCCZIndex lam C) := (targetCCZRootIndexEquiv lam C i).val*cczDistillationNodes depth
    let leaf (i : TargetCCZIndex lam C) (l : Fin (14^depth)) (r : Fin 3) := (chart i).originalPacketPad (.inl (l,r)) B.keyDigits
    let aux (i : TargetCCZIndex lam C) (n : CCZTreeNode depth) (a : CCZNodeAuxPacket) :=
      (chart i).originalPacketPad (.inr (n,a)) B.keyDigits
    (∀ i, TargetFrozenResourceAt i B run hJobs hDepth state (secret i) (resource i) (support i)) →
    (∀ i : TargetCCZIndex lam C, secret i.val = targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) run.orders) →
    (∀ i (x y : Qubits ambient), (∀ w ∈ support i, x w = y w) → resource i x = resource i y) →
    TargetResourceWithin B.place support →
    ∀ (raw : TargetCCZIndex lam C → CCZTreeNode depth → OriginalNodeRecords v)
      (member : TargetCCZIndex lam C → CCZPublicMembers depth)
      (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
      (model : ∀ i n, HonestPlacedNodeReplay (v := v) n (member i) split tracks (π i)),
    (∀ i, OriginalTreeStrict split tracks (π i) (aux i) (order i) (leaf i) (raw i)) →
    (∀ i n, OriginalNodeReplayMatches split tracks (π i) n (member i) (aux i n)
      (originalTreeChildKeys split tracks (π i) (aux i) (order i) (leaf i) (raw i) n) (order i n) (raw i n) (model i n)) →
    (∀ i n j, childInitialKeys n (member i) split tracks (π i) (model i n) j =
      treeSourceKeys (member i) split tracks (π i) (model i) (leaf i) (n.childSource j)) →
    (∀ i, member i (cczTreeRoot hDepth) = cczStateMembers (first i) state.verifierState (cczTreeRoot hDepth)) →
    (∀ i (r : Fin 3), (chart i).liveTreePad B.keyDigits state ((cczTreeRoot hDepth).retainedPacket (member i) r) =
      (model i (cczTreeRoot hDepth)).final (firstCandidateAddress r)) →
    ∀ (φ history : QState ambient),
      SupportedAwayFrom (forestSelectedWires B.place FourRosterReplay.isPreparedLeaf) history →
      (∀ x, φ x = forestSelectedProduct B.place FourRosterReplay.isPreparedLeaf (B.fourReplay gates reports hSlots).preparedLeaf x * history x) →
      let act (i : TargetCCZIndex lam C) := (chart i).honestTreePrefix (member i) split tracks (π i) (model i) (cczTreeNodeOrder depth).length
      let w (i : TargetCCZIndex lam C) :=
        ∏ n ∈ nodes, originalTreeNodeRecordWeight split tracks (π i) (aux i) (order i) (leaf i) (raw i) n (raw i n)
      bornWeight ((targetOriginalCCZSchedule lam C).foldl (fun f j => act j f) φ) = (∏ i : TargetCCZIndex lam C, w i) * bornWeight φ := by
  intro μ v depth nodes B hSlots run hJobs hDepth state hPerm hRoster hOrders secret resource support chart π order first leaf aux
    hFrozen hSecret hSupport hWithin raw member split tracks model hValid hModel hChildren hMember hPads φ history hHistory hInput act w
  let F := B.fourReplay gates reports hSlots
  let W := targetOriginalCCZBlockWires B.place
  let seed := targetOriginalCCZBlockColumn B.place F.preparedLeaf
  have hFootprint := targetFrozenCCZ_footprint_in_block B run hJobs hDepth state secret resource support hRoster hWithin hFrozen
  have hFrozenAt (i : TargetCCZIndex lam C) : TargetFrozenResourceAt i.val B run hJobs hDepth state
      (targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) run.orders) (resource i.val) (support i.val) :=
    Eq.mp (congrArg (fun o => TargetFrozenResourceAt i.val B run hJobs hDepth state o (resource i.val) (support i.val))
      (hSecret i)) (hFrozen i.val)
  have hOrder (i : TargetCCZIndex lam C) (n : CCZTreeNode depth) : (model i n).order = order i n := by
    obtain ⟨data,hMatch⟩ := hModel i n
    exact (congrArg HonestPlacedNodeReplay.order hMatch).trans data.raw_fields.2.2.2
  have hRoot (i : TargetCCZIndex lam C) := targetOriginalCCZRoot i B run hJobs hDepth state hSlots hPerm hRoster hOrders
    (resource i.val) (support i.val) (hFrozenAt i) (member i) split tracks (model i)
    (fun n => (hModel i n).prepared.1) (fun n => (hModel i n).prepared.2.1)
    (fun n => (hModel i n).placedInactive (chart i)) (fun n j g => congrFun (congrFun (hOrder i n) j) g)
    (hChildren i) (hMember i) (hPads i)
  have hResult (i : TargetCCZIndex lam C) : SupportedWithin (W i) (resource i.val) :=
    fun x y hxy => hSupport i.val x y (fun z hz => hxy z (hFootprint i hz))
  have hAct (i : TargetCCZIndex lam C) (external : QState ambient) (hExternal : SupportedAwayFrom (W i) external) :
      ∃ ρ : QState ambient, SupportedWithin (W i) ρ ∧
        act i (fun x => seed i x * external x) = fun x => resource i.val x * (ρ x * external x) := by
    obtain ⟨ρ,hScoped,_,hStep⟩ := (hRoot i).2 external hExternal
    exact ⟨ρ,hScoped,(congrArg (act i) (originalRootInput_product (hRoot i).1 external)).trans hStep⟩
  have hWeight (i : TargetCCZIndex lam C) (external : QState ambient) (hExternal : SupportedAwayFrom (W i) external) :
      bornWeight (act i (fun x => seed i x * external x)) = w i * bornWeight (fun x => seed i x * external x) := by
    let k := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm) (targetCCZRootIndexEquiv lam C i)
    let root := run.rootAt k
    let P := chart i
    let localFour := P.fourRosterReplay gates reports B.keyDigits hSlots
    let untouched := forestSelectedProduct localFour.originalWirePlacement
      (fun a => FourRosterReplay.isPreparedLeaf a ∧ root.before.length < a.1.val ∧ a.1.val < root.before.length+cczEvaluationJobs.length)
      localFour.preparedLeaf
    let tree := P.physicalRootSeed (member i) split tracks (π i) (model i) (leaf i)
    obtain ⟨A,_,_⟩ := targetFrozenResource_ccz_rootIndex i B run hJobs hDepth state
      (targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) run.orders) (resource i.val) (support i.val) (hFrozenAt i)
    have hChart := hJobs.symm.trans root.jobsEq
    have hEq : root.layout.roster = P.roster := root.rosterEq.trans (hRoster.trans (B.originalCCZBlock_roster hChart).symm)
    let localAux := cast (congrArg (TargetCCZAuxiliaryBank v root.before.length depth) hEq) A
    have hAux : SupportedAwayFrom (Set.range P.place) untouched := P.originalRootUntouched_away gates reports B.keyDigits hSlots localAux
    obtain ⟨hStart,hEnd⟩ := targetCCZRootIndex_run_bounds i run hJobs
    have hScoped : Set.range P.place ⊆ W i := B.originalCCZBlock_place_in_interval hChart i hStart hEnd
    have hSame : (fun x => seed i x * external x) = fun x => tree x * (untouched x * external x) :=
      originalRootInput_product (hRoot i).1 external
    rw [hSame]
    exact P.originalStrictTree_weight gates reports B.keyDigits hSlots (member i) split tracks (raw i)
      (fun x => untouched x * external x) (hAux.mul (hExternal.of_subset hScoped)) (hValid i) (model i) (hChildren i) (hModel i)
  exact targetOriginalForest_fold_weight B hSlots act (fun i => resource i.val) w hResult hAct hWeight φ history hHistory hInput

end

end QSampVerif
