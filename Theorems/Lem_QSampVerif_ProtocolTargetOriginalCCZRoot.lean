import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCCZChart
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCCZFreeze
import Theorems.Lem_QSampVerif_CCZNativeOriginalRootHandoff

set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 220000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection
open TriorthogonalCCZ HNTest.NativeMeasurement
open TriorthogonalCCZ.CCZGlobalPreparationLayout
open scoped Classical

attribute [local irreducible] protocolScale

noncomputable section

/-- Use the authenticated original layout at the root's actual ledger
index, keeping the offset of the future target gate. -/
def TargetAcceptedLayout.originalCCZRootLayout {v depth ambient lam : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) (run : NativeCCZRun v depth ambient)
    (hJobs : run.jobs = protocolPreparationJobs lam C) (i : TargetCCZIndex lam C) :
    let k := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm) (targetCCZRootIndexEquiv lam C i)
    let root := run.rootAt k
    CCZGlobalPreparationLayout v depth ambient root.before root.after :=
  let k := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm) (targetCCZRootIndexEquiv lam C i)
  B.originalCCZBlock (hJobs.symm.trans (run.rootAt k).jobsEq)

/-- A complete strict Section 10 tree supplies the frozen factor of its
original compiled target instruction, on the same accepted forest. -/
theorem targetOriginalCCZRoot {ambient lam gates reports : ℕ} {C : TargetCircuit}
    (i : TargetCCZIndex lam C) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (run : NativeCCZRun v depth ambient)
      (hJobs : run.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
      (_hPerm : B.perm = flatTrapPermutation run.π) (_hRoster : run.roster = B.roster)
      (_hOrders : run.orders = FourRosterReplay.secrets B.tapes)
      (resource : QState ambient) (support : Set (Fin ambient)),
    let k := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm) (targetCCZRootIndexEquiv lam C i)
    let root := run.rootAt k
    let first := k.val*cczDistillationNodes depth
    let P := B.originalCCZRootLayout run hJobs i
    let F := P.fourRosterReplay gates reports B.keyDigits hSlots
    let π := PreparationTreeKind.reportPerm v P.π
    let order := targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) run.orders
    let leafKeys (l : Fin (14^depth)) (r : Fin 3) := P.originalPacketPad (.inl (l,r)) B.keyDigits
    let keep := fun a : (Σ j : Fin (cczGlobalJobs depth root.before root.after).length,
        Fin ((cczGlobalJobs depth root.before root.after)[j].realCopies depth)) =>
      FourRosterReplay.isPreparedLeaf a ∧ root.before.length < a.1.val ∧ a.1.val < root.before.length+cczEvaluationJobs.length
    let untouched := forestSelectedProduct F.originalWirePlacement keep F.preparedLeaf
    TargetFrozenResourceAt i.val B run hJobs hDepth state order resource support →
    ∀ (member : CCZPublicMembers depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
      (R : ∀ n, HonestPlacedNodeReplay (v := v) n member split tracks π),
    let seed := P.physicalRootSeed member split tracks π R leafKeys
    let act := P.honestTreePrefix member split tracks π R (cczTreeNodeOrder depth).length
    (∀ n, PostFourBasicPads n member split tracks π (R n) (fun a => P.originalPacketPad (.inr (n,a)) B.keyDigits)) →
    (∀ n, nativeControlledRootPadChart n member split tracks π (R n) (fun a => P.originalPacketPad (.inr (n,a)) B.keyDigits)) →
    (∀ n j x, (R n).inactive j (P.placedInactiveAux n member j x) =
      ∏ g : Fin 3, P.placedDecoratedMember n π (fun a => P.originalPacketPad (.inr (n,a)) B.keyDigits)
        j g (!(member n j g)) ((R n).order j g) x) →
    (∀ n j g, (R n).order j g = P.auxNodeOriginalOrder gates reports B.keyDigits hSlots n j g) →
    (∀ n j, childInitialKeys n member split tracks π (R n) j = treeSourceKeys member split tracks π R leafKeys (n.childSource j)) →
    member (cczTreeRoot hDepth) = cczStateMembers first state.verifierState (cczTreeRoot hDepth) →
    (∀ r : Fin 3, P.liveTreePad B.keyDigits state ((cczTreeRoot hDepth).retainedPacket member r) =
      (R (cczTreeRoot hDepth)).final (firstCandidateAddress r)) →
    (∀ x, targetOriginalCCZBlockColumn B.place (B.fourReplay gates reports hSlots).preparedLeaf i x = seed x * untouched x) ∧
    ∀ external : QState ambient, SupportedAwayFrom (targetOriginalCCZBlockWires B.place i) external →
      ∃ ρ : QState ambient, SupportedWithin (targetOriginalCCZBlockWires B.place i) ρ ∧ SupportedAwayFrom support ρ ∧
        act (fun x => seed x * (untouched x * external x)) = fun x => resource x * (ρ x * external x) := by
  intro μ v depth B run hJobs hDepth state hSlots hPerm hRoster hOrders resource support k root first P F π order leafKeys keep
    untouched hFrozen member split tracks R seed act hBasic hCtrl hInactive hOrder hChildren hMember hPads
  let hChart := hJobs.symm.trans root.jobsEq
  obtain ⟨hStart,hEnd⟩ := targetCCZRootIndex_run_bounds i run hJobs
  have hInterval : Set.range P.place ⊆ targetOriginalCCZBlockWires B.place i :=
    B.originalCCZBlock_place_in_interval hChart i hStart hEnd
  refine ⟨?_,?_⟩
  · intro x
    have hLocal := P.selectedCCZInterval_treeSeed gates reports B.keyDigits hSlots member split tracks R
      hBasic hCtrl hInactive hOrder x
    have hGlobal := B.originalCCZBlock_selectedProduct hChart gates reports hSlots
      (fun j => root.before.length ≤ j ∧ j < root.before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length) x
    dsimp only at hGlobal hLocal
    refine Eq.trans ?_ (hGlobal.trans hLocal)
    unfold targetOriginalCCZBlockColumn targetCCZRosterInterval
    rw [← hStart,← hEnd]
  · intro external hExternal
    obtain ⟨A,hResource,hSupport⟩ := targetFrozenResource_ccz_rootIndex i B run hJobs hDepth state order resource support hFrozen
    have hLayoutRoster : root.layout.roster = P.roster := root.rosterEq.trans
      (hRoster.trans (B.originalCCZBlock_roster hChart).symm)
    have hPi : π = run.π := by
      change PreparationTreeKind.reportPerm v B.perm = run.π
      rw [hPerm]
      apply Equiv.ext
      intro p
      simp only [PreparationTreeKind.reportPerm,flatTrapPermutation,Equiv.trans_apply,Equiv.symm_apply_apply]
    have hOrder' : order = targetCCZSecretOrder root.before.length (FourRosterReplay.secrets P.tapes) := by
      change targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) run.orders =
        targetCCZSecretOrder root.before.length (FourRosterReplay.secrets B.tapes)
      rw [hOrders,hStart]
    let A' : TargetCCZAuxiliaryBank v root.before.length depth P.roster :=
      cast (congrArg (TargetCCZAuxiliaryBank v root.before.length depth) hLayoutRoster) A
    have hTransport := root.layout.targetFrozenCCZ_eq_of_roster P hLayoutRoster hDepth first state root.keyDigits B.keyDigits run.π order A
    have hResource' : resource = targetFrozenCCZResource P hDepth B.keyDigits first state π
        (targetCCZSecretOrder root.before.length (FourRosterReplay.secrets P.tapes)) A' := by
      exact hResource.trans (hTransport.1.trans (congrArg₂
        (fun π' order' => targetFrozenCCZResource P hDepth B.keyDigits first state π' order' A') hPi.symm hOrder'))
    have hSupport' : support = targetFrozenCCZWires P hDepth first state := hSupport.trans hTransport.2
    obtain ⟨ρ,hWithin,hAway,hAct⟩ := P.originalRootHandoff gates reports B.keyDigits hSlots hDepth first state A'
      member split tracks R hMember hPads hChildren external (hExternal.of_subset hInterval)
    refine ⟨ρ,fun x y h => hWithin x y (fun z hz => h z (hInterval hz)),hSupport'.symm ▸ hAway,?_⟩
    exact hAct.trans (congrArg (fun ψ : QState ambient => fun x => ψ x * (ρ x * external x)) hResource'.symm)

end

end QSampVerif
