import Theorems.Lem_QSampVerif_ProtocolTargetResourceKeyUnique
import Theorems.Lem_QSampVerif_ProtocolTargetCCZActiveGeometry

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection Distillation
open scoped Classical

/-- The future resource for a target CCZ is the fixed original retained
root under its final Section 10 masks times the fixed fresh auxiliary
columns from the original accepted preparation roster. -/
noncomputable def targetFrozenCCZResource {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (hDepth : 0 < depth)
    (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (node : ℕ) (state : NativeCCZKeyState v) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (bank : TargetCCZAuxiliaryBank v before.length depth P.roster) : QState ambient :=
  let magic := targetCCZRootPlacement P hDepth node state
  let keys := state.live magic (targetCCZRootOrigin P hDepth node state hDigits)
  let original (p : TargetCCZAuxPacket) :=
    let o := bank.keyOrigin p
    nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row
  fun x => authenticatedMagicColumn π keys (ambientPacketBasis magic x).1 *
    targetCCZFreshResource π order original P.targetUseFreshPlacement x

/-- Reopening the future resource on any subsequent live chart gives
the exact product expected by the verified physical CCZ branch. -/
theorem targetFrozenCCZResource_load {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (hDepth : 0 < depth)
    (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (node : ℕ) (state : NativeCCZKeyState v) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (bank A : TargetCCZAuxiliaryBank v before.length depth P.roster)
    {incoming : Fin 6 → Str} (G : TargetCCZInjectionGeometry A incoming ambient)
    (fallback : Fin 6 → NativeRosterKeyOrigin v P.roster) (incomingKeys : RegisterKeys v 6)
    (hFresh : ∀ p j, G.place (.inr p,j) = P.targetUseFreshPlacement (p,j)) (x : Qubits ambient) :
    let magic := targetCCZRootPlacement P hDepth node state
    let keys := state.live magic (targetCCZRootOrigin P hDepth node state hDigits)
    let aux := orderedNativeUsePlace order (targetCCZLocalBankPlace G.place)
    let assigned := targetCCZOrderedPadTable (targetCCZBankKey G fallback
      (targetCCZInitialKeyState G.incomingPlace incomingKeys)) order
    targetFrozenCCZResource P hDepth hDigits node state π order bank x =
      authenticatedMagicColumn π keys (ambientPacketBasis magic x).1 *
        targetCCZPreparedAuxColumn π assigned (ambientPacketBasis aux x).1 := by
  intro magic keys aux assigned
  unfold targetFrozenCCZResource
  rw [targetCCZFreshResource_eq_loaded G fallback π order incomingKeys x]
  apply congrArg (authenticatedMagicColumn π keys (ambientPacketBasis magic x).1 * ·)
  have hPlace : (fun p => G.place (.inr p.1,p.2)) = ⇑P.targetUseFreshPlacement := funext (fun p => hFresh p.1 p.2)
  rw [hPlace]
  exact congrFun (targetCCZFreshResource_eq_of_roster bank A π order _) x

/-- The frozen resource sees only the original selected Section 10 root
and fresh auxiliary wires. This property uses no current live chart. -/
theorem targetFrozenCCZResource_congrBits {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (hDepth : 0 < depth)
    (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (node : ℕ) (state : NativeCCZKeyState v) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (bank : TargetCCZAuxiliaryBank v before.length depth P.roster) (x y : Qubits ambient)
    (hMagic : ∀ p, x (targetCCZRootPlacement P hDepth node state p) = y (targetCCZRootPlacement P hDepth node state p))
    (hFresh : ∀ p, x (P.targetUseFreshPlacement p) = y (P.targetUseFreshPlacement p)) :
    targetFrozenCCZResource P hDepth hDigits node state π order bank x =
      targetFrozenCCZResource P hDepth hDigits node state π order bank y := by
  unfold targetFrozenCCZResource
  have hA : (ambientPacketBasis (targetCCZRootPlacement P hDepth node state) x).1 =
      (ambientPacketBasis (targetCCZRootPlacement P hDepth node state) y).1 := by
    funext i j
    rw [ambientPacketBasis_used,ambientPacketBasis_used,hMagic]
  dsimp only
  rw [hA,targetCCZFreshResource_congrBits _ _ _ _ _ _ hFresh]

/-- A frozen target CCZ factor depends only on its own chronological
job block in the original preparation roster, with the retained root
and fresh auxiliary roles both in that same interval. -/
theorem targetFrozenCCZResource_between {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (hDepth : 0 < depth)
    (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (node : ℕ) (state : NativeCCZKeyState v) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (bank : TargetCCZAuxiliaryBank v before.length depth P.roster) (x y : Qubits ambient) :
    let cut := before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length
    let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
      (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
    (∀ a : PreparedRosterAddress v depth (cczGlobalJobs depth before after),
      before.length ≤ a.1.val → a.1.val < cut → x (global a) = y (global a)) →
    targetFrozenCCZResource P hDepth hDigits node state π order bank x =
      targetFrozenCCZResource P hDepth hDigits node state π order bank y := by
  intro cut global hAgree
  apply targetFrozenCCZResource_congrBits
  · rintro ⟨r,j⟩
    let root := cczTreeRoot hDepth
    let chosen := cczStateMembers (depth := depth) node state.verifierState
    let packet := cczPreparedAuxPacketEquiv (CCZNodeAuxPacket.retained (chosen root) r)
    let a := cczTreePreparedAddress v depth before after (root.retainedPacket chosen r,j)
    change x (global a) = y (global a)
    apply hAgree
    · exact (Nat.le_add_right ..).trans (targetCCZRootJob_after (before := before) (after := after) hDepth chosen r j)
    · change (cczGlobalAuxJob before after root packet).val < cut
      have hj := (cczTreeAuxGateJob root packet).isLt
      change cczNodeRosterBase cczEvaluationJobs.length (cczTreeNodeOrdinal root).val+packet.job.val <
        (gatePreparationJobs (cczDistillationNodes depth) true).length at hj
      rw [cczGlobalAuxJob_val]
      unfold cut cczNodeRosterBase at *
      omega
  · rintro ⟨p,j⟩
    let a := targetCCZFreshPreparedAddress v depth before after p j
    change x (global a) = y (global a)
    apply hAgree
    · exact Nat.le_add_right ..
    · change before.length+p.jobOffset < cut
      have hK : cczEvaluationJobs.length ≤ (gatePreparationJobs (cczDistillationNodes depth) true).length := by
        rw [gatePreparationJobs,List.length_append]
        exact Nat.le_add_right ..
      exact Nat.add_lt_add_left ((List.getElem?_eq_some_iff.mp p.rosterKind).choose.trans_le hK) _

end QSampVerif
