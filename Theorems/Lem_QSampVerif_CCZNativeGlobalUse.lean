import Theorems.Lem_QSampVerif_CCZNativeGlobalPlacement
import Theorems.Lem_QSampVerif_CCZNativeUseRosterDispatch

set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1900000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity

namespace CCZTreeNode

variable {depth : ℕ}

/-- Put a resolved use packet at its original selected or fresh address. -/
def resolveUseAddress (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) :
    CCZResolvedUsePacket → CCZTreePacket depth
  | .inl r => node.useInputPacket member i r
  | .inr a => .inr (node,a)

private theorem readRole_injective (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10) :
    Function.Injective (fun r => node.resolveUseAddress member i
      (resolveUsePacket (member node) (cczUseReadRole split tracks i s r))) := by
  intro a b h
  apply cczUseReadRole_injective split tracks (member node) i s
  change resolveUsePacket (member node) (cczUseReadRole split tracks i s a) =
    resolveUsePacket (member node) (cczUseReadRole split tracks i s b)
  change node.resolveUseAddress member i (resolveUsePacket (member node) (cczUseReadRole split tracks i s a)) =
    node.resolveUseAddress member i (resolveUsePacket (member node) (cczUseReadRole split tracks i s b)) at h
  generalize hA : resolveUsePacket (member node) (cczUseReadRole split tracks i s a) = A at h ⊢
  generalize hB : resolveUsePacket (member node) (cczUseReadRole split tracks i s b) = B at h ⊢
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  have hSeparate (x : Fin 6) (p : CCZNodeAuxPacket)
      (hp : ∀ r : Fin 3, p ≠ CCZNodeAuxPacket.outer r i) : node.useInputPacket member i x ≠ .inr (node,p) := by
    intro he
    change (match E.symm x with
      | .inl r => node.childPacket member i r
      | .inr r => .inr (node,CCZNodeAuxPacket.outer r i)) = .inr (node,p) at he
    cases hx : E.symm x with
    | inl r => exact node.childPacket_ne_fresh member i r p (by simpa only [hx] using he)
    | inr r =>
      rw [hx] at he
      exact hp r (congrArg Prod.snd (Sum.inr.inj he)).symm
  cases A <;> cases B
  · exact congrArg Sum.inl ((node.useInputPacket member i).injective h)
  · rename_i x p
    exact (hSeparate x p (fun r hp => cczUseReadRole_ne_outer split tracks (member node) i s b r i
      (hB.trans (congrArg Sum.inr hp))) h).elim
  · rename_i p x
    exact (hSeparate x p (fun r hp => cczUseReadRole_ne_outer split tracks (member node) i s a r i
      (hA.trans (congrArg Sum.inr hp))) h.symm).elim
  · exact congrArg Sum.inr (congrArg Prod.snd (Sum.inr.inj h))

/-- Exact node and packet address for every operand of a native
injection group, including both placements of a selected member. -/
def readRole (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10) :
    Fin (cczUseReadRoleCount s) ↪ CCZTreePacket depth :=
  ⟨fun r => node.resolveUseAddress member i (resolveUsePacket (member node) (cczUseReadRole split tracks i s r)),
    node.readRole_injective member split tracks i s⟩

end CCZTreeNode

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The literal grouped physical placement into the original prover
core. Distinct operands occupy distinct physical wires. -/
noncomputable def useReadPlace (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10) :
    Fin (cczUseReadRoleCount s) × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets (node.readRole member split tracks i s) P.place

theorem usePacketWire_eq (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14)
    (q : CCZUsePacketChoice) (j : Fin (3*7^v)) :
    cczUsePacketWire (P.nodeRoster node) (member node) (P.useInput node member i) q j =
      P.place (node.resolveUseAddress member i (resolveUsePacket (member node) q),j) := by
  cases q with
  | inl a => rfl
  | inr p => exact P.nodeRoster_wire node (p.selected (member node)) j

theorem useReadPlace_eq (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10)
    (r : Fin (cczUseReadRoleCount s)) (j : Fin (3*7^v)) :
    cczUsePacketWire (P.nodeRoster node) (member node) (P.useInput node member i)
      (cczUseReadRole split tracks i s r) j = P.useReadPlace node member split tracks i s (r,j) := by
  exact P.usePacketWire_eq node member i _ j

end CCZGlobalPreparationLayout

/-- The common 140-command physical dispatcher specialized to the
original accepted records and their injective global wire placement. -/
theorem cczGlobalUseReadProgram_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
      (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
      (member : CCZPublicMembers depth) (i : Fin 14) (s : Fin 10) (gates reports : ℕ),
      16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      f (tup [unary ((finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin 140) (i,s)).val,
        tup [unary ambient,unary gates,unary reports,unary (3*7^v),
          tup [tup [unary (CCZGlobalPreparationLayout.firstNodeJob before node),unary (3*7^v),
            cczPublicMemberWord (member node),tup P.roster], packetRows (P.useInput node member i)]]]) =
        NativeProgramEncoding.evalProgram ambient gates reports
          (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s))
          le_rfl := by
  obtain ⟨f,hf,h⟩ := cczUseReadProgramFromRoster_polytime split tracks
  refine ⟨f,hf,?_⟩
  intro v depth ambient before after P node member i s gates reports hG hR
  exact h i s (P.nodeRoster node) (member node) (P.useInput node member i)
    (P.useReadPlace node member split tracks i s) gates reports
    (fun r j => P.useReadPlace_eq node member split tracks i s r j) hG hR

end QSampVerif.TriorthogonalCCZ
