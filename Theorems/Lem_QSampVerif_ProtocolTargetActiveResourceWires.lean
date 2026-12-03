import Theorems.Lem_QSampVerif_ProtocolTargetFrozenCCZResource

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection Distillation
open scoped Classical

/-- The original target CCZ acts on its three selected magic packets
and on these original fresh use packets, together with its live data. -/
def targetFrozenCCZWires {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (hDepth : 0 < depth)
    (node : ℕ) (state : NativeCCZKeyState v) : Set (Fin ambient) :=
  Set.range (targetCCZRootPlacement P hDepth node state) ∪ Set.range P.targetUseFreshPlacement

theorem targetFrozenCCZResource_onWires {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (hDepth : 0 < depth)
    (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (node : ℕ) (state : NativeCCZKeyState v) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (bank : TargetCCZAuxiliaryBank v before.length depth P.roster) (x y : Qubits ambient)
    (h : ∀ j ∈ targetFrozenCCZWires P hDepth node state, x j = y j) :
    targetFrozenCCZResource P hDepth hDigits node state π order bank x =
      targetFrozenCCZResource P hDepth hDigits node state π order bank y := by
  exact targetFrozenCCZResource_congrBits P hDepth hDigits node state π order bank x y
    (fun p => h _ (Or.inl ⟨p,rfl⟩)) (fun p => h _ (Or.inr ⟨p,rfl⟩))

theorem targetFrozenCCZWires_between {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (hDepth : 0 < depth)
    (node : ℕ) (state : NativeCCZKeyState v) :
    let cut := before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length
    let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
      (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
    ∀ w ∈ targetFrozenCCZWires P hDepth node state, ∃ a : PreparedRosterAddress v depth (cczGlobalJobs depth before after),
      before.length ≤ a.1.val ∧ a.1.val < cut ∧ global a = w := by
  intro cut global w hw
  rcases hw with ⟨⟨r,j⟩,rfl⟩ | ⟨⟨p,j⟩,rfl⟩
  · let root := cczTreeRoot hDepth
    let chosen := cczStateMembers (depth := depth) node state.verifierState
    let packet := cczPreparedAuxPacketEquiv (CCZNodeAuxPacket.retained (chosen root) r)
    let a := cczTreePreparedAddress v depth before after (root.retainedPacket chosen r,j)
    refine ⟨a,(Nat.le_add_right ..).trans (targetCCZRootJob_after (before := before) (after := after) hDepth chosen r j),?_,rfl⟩
    change (cczGlobalAuxJob before after root packet).val < cut
    have hj := (cczTreeAuxGateJob root packet).isLt
    change cczNodeRosterBase cczEvaluationJobs.length (cczTreeNodeOrdinal root).val+packet.job.val <
      (gatePreparationJobs (cczDistillationNodes depth) true).length at hj
    rw [cczGlobalAuxJob_val]
    unfold cut cczNodeRosterBase at *
    omega
  · let a := targetCCZFreshPreparedAddress v depth before after p j
    refine ⟨a,Nat.le_add_right ..,?_,rfl⟩
    change before.length+p.jobOffset < cut
    have hK : cczEvaluationJobs.length ≤ (gatePreparationJobs (cczDistillationNodes depth) true).length := by
      rw [gatePreparationJobs,List.length_append]
      exact Nat.le_add_right ..
    exact Nat.add_lt_add_left ((List.getElem?_eq_some_iff.mp p.rosterKind).choose.trans_le hK) _

/-- Exactly the still-unused target resource wires. A retired leaf can
retain its projected computational bits while the target runs. -/
def targetActiveFutureWires {ambient n : ℕ} (support : Fin n → Set (Fin ambient)) (i : ℕ) : Set (Fin ambient) :=
  {w | ∃ g : Fin n, i ≤ g.val ∧ w ∈ support g}

theorem targetActiveFutureWires_antitone {ambient n : ℕ} (support : Fin n → Set (Fin ambient)) :
    Antitone (targetActiveFutureWires support) := fun _ _ h _ ⟨i,hi,hw⟩ => ⟨i,h.trans hi,hw⟩

end QSampVerif
