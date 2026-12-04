import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCCZRoot
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestFold

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 220000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection
open TriorthogonalCCZ TriorthogonalCCZ.CCZGlobalPreparationLayout HNTest.NativeMeasurement RealCompilerLayout NativeEvalProgram
open scoped Classical

attribute [local irreducible] protocolScale

noncomputable section

/-- Run every original strict Section 10 tree on its accepted Four
input, producing the exact joint state at the start of Section 11. -/
theorem targetOriginalCCZForest_fold {ambient lam gates reports : ℕ} {C : TargetCircuit} :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C)
      (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
      (run : NativeCCZRun v depth ambient) (hJobs : run.jobs = protocolPreparationJobs lam C)
      (hDepth : 0 < depth) (state : NativeCCZKeyState v) (_hPerm : B.perm = flatTrapPermutation run.π)
      (_hRoster : run.roster = B.roster) (_hOrders : run.orders = FourRosterReplay.secrets B.tapes)
      (order : Fin (compiledTargetWord lam C).length → Fin 3 → Bool)
      (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
      (resource : Fin (compiledTargetWord lam C).length → QState ambient)
      (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)),
    let plans := preparationRosterPlans v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes
    let chart := B.originalCCZRootLayout run hJobs
    let π (i : TargetCCZIndex lam C) := PreparationTreeKind.reportPerm v (chart i).π
    let first (i : TargetCCZIndex lam C) := (targetCCZRootIndexEquiv lam C i).val*cczDistillationNodes depth
    let leafKeys (i : TargetCCZIndex lam C) (l : Fin (14^depth)) (r : Fin 3) :=
      (chart i).originalPacketPad (.inl (l,r)) B.keyDigits
    let freshKeys (i : TargetCCZIndex lam C) (n : CCZTreeNode depth) (a : CCZNodeAuxPacket) :=
      (chart i).originalPacketPad (.inr (n,a)) B.keyDigits
    (∀ q : Fin (ambientWidth C.n (targetTicketBits lam C)),
      ∃ L : PreparationLeafPlacement .zero v B.base ambient B.sourceRounds plans,
        B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
        pads q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
          (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩) →
    (∀ i, TargetFrozenResourceAt i B run hJobs hDepth state (order i) (resource i) (support i)) →
    (∀ i : TargetCCZIndex lam C, order i.val =
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) run.orders) →
    (∀ i (x y : Qubits ambient), (∀ w ∈ support i, x w = y w) → resource i x = resource i y) →
    TargetResourceWithin B.place support →
    ∀ (member : TargetCCZIndex lam C → CCZPublicMembers depth)
      (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
      (model : ∀ i n, HonestPlacedNodeReplay (v := v) n (member i) split tracks (π i)),
    (∀ i n, PostFourBasicPads n (member i) split tracks (π i) (model i n) (freshKeys i n)) →
    (∀ i n, nativeControlledRootPadChart n (member i) split tracks (π i) (model i n) (freshKeys i n)) →
    (∀ i n j x, (model i n).inactive j ((chart i).placedInactiveAux n (member i) j x) =
      ∏ g : Fin 3, (chart i).placedDecoratedMember n (π i) (freshKeys i n) j g (!(member i n j g))
        ((model i n).order j g) x) →
    (∀ i n j g, (model i n).order j g = (chart i).auxNodeOriginalOrder gates reports B.keyDigits hSlots n j g) →
    (∀ i n j, childInitialKeys n (member i) split tracks (π i) (model i n) j =
      treeSourceKeys (member i) split tracks (π i) (model i) (leafKeys i) (n.childSource j)) →
    (∀ i, member i (cczTreeRoot hDepth) = cczStateMembers (first i) state.verifierState (cczTreeRoot hDepth)) →
    (∀ i (r : Fin 3), (chart i).liveTreePad B.keyDigits state ((cczTreeRoot hDepth).retainedPacket (member i) r) =
      (model i (cczTreeRoot hDepth)).final (firstCandidateAddress r)) →
    ∀ (φ history : QState ambient),
      SupportedAwayFrom (forestSelectedWires B.place FourRosterReplay.isPreparedLeaf) history →
      (∀ x, φ x = forestSelectedProduct B.place FourRosterReplay.isPreparedLeaf (B.fourReplay gates reports hSlots).preparedLeaf x * history x) →
      let act (i : TargetCCZIndex lam C) :=
        (chart i).honestTreePrefix (member i) split tracks (π i) (model i) (cczTreeNodeOrder depth).length
      TargetInitializedJoint B.place resource support run.π pads ((targetOriginalCCZSchedule lam C).foldl (fun f j => act j f) φ) := by
  intro μ v depth B hSlots run hJobs hDepth state hPerm hRoster hOrders order pads resource support
    plans chart π first leafKeys freshKeys hZero hFrozen hSecret hSupport hWithin member split tracks model
    hBasic hCtrl hInactive hOrder hChildren hMember hPads φ history hHistory hInput act
  let tree (i : TargetCCZIndex lam C) := (chart i).physicalRootSeed (member i) split tracks (π i) (model i) (leafKeys i)
  let untouched (i : TargetCCZIndex lam C) :=
    let k := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm) (targetCCZRootIndexEquiv lam C i)
    let root := run.rootAt k
    let F := (chart i).fourRosterReplay gates reports B.keyDigits hSlots
    forestSelectedProduct F.originalWirePlacement
      (fun a => FourRosterReplay.isPreparedLeaf a ∧ root.before.length < a.1.val ∧ a.1.val < root.before.length+cczEvaluationJobs.length)
      F.preparedLeaf
  have hRoot (i : TargetCCZIndex lam C) := targetOriginalCCZRoot i B run hJobs hDepth state hSlots hPerm hRoster hOrders
    (resource i.val) (support i.val)
    (Eq.mp (congrArg (fun secret => TargetFrozenResourceAt i.val B run hJobs hDepth state secret (resource i.val) (support i.val))
      (hSecret i)) (hFrozen i.val)) (member i) split tracks (model i)
    (hBasic i) (hCtrl i) (hInactive i) (hOrder i) (hChildren i) (hMember i) (hPads i)
  exact targetOriginalForest_fold_joint B hSlots run hJobs hDepth state order pads resource support
    hPerm hRoster hZero hFrozen hSupport hWithin tree untouched act (fun i => (hRoot i).1) (fun i => (hRoot i).2)
    φ history hHistory hInput

end

end QSampVerif
