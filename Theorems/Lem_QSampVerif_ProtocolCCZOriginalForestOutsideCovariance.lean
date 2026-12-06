import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestSlotTransport
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestOutsideKet
import Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierCovariance

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun v depth ambient) (B D : TargetAcceptedLayout v depth ambient lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

/-- The unchanged physical outside amplitude depends only on the keys
in the original outside part of the occupied pad table. Future
untouched Four root pads are read at their own original packet slots. -/
theorem originalCCZForestTreeOutsideKet_eq_of_physical
    (hPerm : B.perm = D.perm) (member : R.Roots → CCZPublicMembers depth)
    (j : R.Roots) (node : CCZTreeNode depth)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : R.Roots → MagicSource depth → RegisterBasis v 3 → ℂ)
    (left right : R.OriginalCCZForestSlot lam C → Pad (Positions v))
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : R.Roots → QState ambient) (blank : QState ambient)
    (hPlace : ∀ i : R.Roots, (R.originalCCZReplayBlock B hJobs i).place = (R.originalCCZReplayBlock D hJobs i).place)
    (hPads : ∀ p ∈ R.OriginalCCZForestOutside (lam := lam) (C := C) member j node, left p = right p)
    (hKeysB : ∀ i n, n ∈ R.originalCCZTreeRest (R.literalForestNodeEquiv (j,node)).val i → ∀ a : CCZNodeAuxPacket,
      (R.originalCCZReplayBlock B hJobs i).originalPacketPad (.inr (n,a)) B.keyDigits = left (.inl (i,.inr (n,a))))
    (hKeysD : ∀ i n, n ∈ R.originalCCZTreeRest (R.literalForestNodeEquiv (j,node)).val i → ∀ a : CCZNodeAuxPacket,
      (R.originalCCZReplayBlock D hJobs i).originalPacketPad (.inr (n,a)) D.keyDigits = right (.inl (i,.inr (n,a))))
    (hOrders : ∀ i n, (R.literalForestNodeEquiv (j,node)).val < (R.literalForestNodeEquiv (i,n)).val → ∀ a : CCZPreparedAuxJob,
      (R.originalCCZReplayBlock B hJobs i).auxOriginalOrder gates reports B.keyDigits hSlots n a =
        (R.originalCCZReplayBlock D hJobs i).auxOriginalOrder gates reports D.keyDigits hSlots n a) :
    let past := (R.literalForestNodeEquiv (j,node)).val
    let done := R.originalCCZTreePrefix past j
    let future := (cczTreeNodeOrder depth).drop ((cczTreeNodeOrdinal node).val+1)
    let P := R.originalCCZReplayBlock B hJobs j
    let Q := R.originalCCZReplayBlock D hJobs j
    let column := R.originalCCZForestPaddedColumns member clear left j
    let column' := R.originalCCZForestPaddedColumns member clear right j
    let ext := R.originalCCZForestTreeExternalKet B hJobs past member gates reports hSlots clear left order fresh retired blank j
    let ext' := R.originalCCZForestTreeExternalKet D hJobs past member gates reports hSlots clear right order fresh retired blank j
    P.originalArbitraryFrontierOutside (member j) gates reports B.keyDigits hSlots column done future node (retired j) ext =
      Q.originalArbitraryFrontierOutside (member j) gates reports D.keyDigits hSlots column' done future node (retired j) ext' := by
  intro past done future P Q column column' ext ext'
  funext x
  rw [R.originalCCZForestTreeOutsideKet_eq_groupProduct B hJobs member j node gates reports hSlots clear left order fresh retired blank x,
    R.originalCCZForestTreeOutsideKet_eq_groupProduct D hJobs member j node gates reports hSlots clear right order fresh retired blank x]
  apply congrArg (· * ((∏ i : R.Roots, retired i x) * blank x))
  apply Finset.prod_congr rfl
  intro a _
  obtain (⟨i,u⟩|⟨i,n,a⟩)|a := a
  · have hPadded : (fun r => left (.inl (i,u.1.packet (member i) r))) =
        fun r => right (.inl (i,u.1.packet (member i) r)) := funext fun r => hPads _ (u.2.2 r)
    have hReports (r : Fin 3) : (R.originalCCZReplayBlock B hJobs i).decoderPacketReport x (u.1.packet (member i) r) =
        (R.originalCCZReplayBlock D hJobs i).decoderPacketReport x (u.1.packet (member i) r) := by
      unfold CCZGlobalPreparationLayout.decoderPacketReport
      rw [hPlace i]
    simp only [originalCCZForestOutsideCipherGroup,hPadded,hReports]
  · have h := (R.originalCCZReplayBlock B hJobs i).originalAuxRootColumn_eq_of_physical
      (R.originalCCZReplayBlock D hJobs i) (hPlace i) hPerm gates reports B.keyDigits D.keyDigits hSlots n.1 a
      (fun r => (hKeysB i n.1 n.2.1 (a.nodePacket r)).trans
        ((hPads _ (n.2.2 (a.nodePacket r))).trans (hKeysD i n.1 n.2.1 (a.nodePacket r)).symm))
      (hOrders i n.1 (by
        have hRank := (R.mem_originalCCZTreeRest_iff _ i n.1).1 n.2.1
        refine lt_of_le_of_ne hRank ?_
        intro hSame
        have hPair : (j,node) = (i,n.1) := R.literalForestNodeEquiv.injective (Fin.ext hSame)
        let z : CCZNodeAuxPacket := .inl (0,0)
        exact (n.2.2 z).2 ⟨.inr (node,z),Or.inl ⟨z,rfl⟩,
          congrArg (fun q : R.Roots × CCZTreeNode depth => Sum.inl (q.1,Sum.inr (q.2,z))) hPair.symm⟩) a) x
    exact h
  · unfold originalCCZForestOutsideCipherGroup
    apply congrArg (fun k => originalTargetFreshCipher R.π order a k _)
    funext r
    apply hPads
    refine ⟨trivial,?_⟩
    rintro ⟨p,_,hp⟩
    cases hp

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
