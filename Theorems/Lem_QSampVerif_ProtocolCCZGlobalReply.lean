import Theorems.Lem_QSampVerif_ProtocolCCZTypedNodeReplay
import Theorems.Lem_QSampVerif_CCZNativeGlobalClock

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval TrapCode UnaryTupleArithmetic

/-- Feed the same state request used by the literal command to the private
reply machine, adding only the original clipped report and order table. -/
theorem nativeCCZReplyFromStateRequest_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
        (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (first : ℕ)
        (k : Fin cczDistillationNodeRounds) (π : Equiv.Perm (Positions v)) (orders : List Bool)
        (hDigits : ∀ d ∈ P.keys,d.length ≤ 2) (raw : Str) (s : NativeCCZKeyState v),
        s.pads.length = ambient → 42*(first+cczDistillationNodes depth) ≤ s.controls.length →
        (∀ c ∈ s.controls,c.length ≤ 2) → orders.length = P.roster.length →
        f (tup [tup [unary k.val,unary (4^depth),unary (cczDistillationNodes depth),unary (cczTreeNodeOrdinal node).val,
          unary before.length,unary (3*7^v),unary first,s.verifierState.code,tup P.roster],
          cczStaticReplyContext π raw,tup (orders.map fun b => [b])]) =
          encOpt ((P.roundAdvance split tracks node first π orders hDigits k raw s).map
            (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨placed,hPlaced,hp⟩ := cczRoundPlacedContextFromState_polytime split tracks
  obtain ⟨advance,hAdvance,ha⟩ := nativeCCZTypedNodeReplay_polytime split tracks
  obtain ⟨baseAt,hBase,hb⟩ := cczNodeRosterBase_polytime
  choose top hTop ht using (fun j : Fin 3 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 9 => tupField_polytime j)
  let fieldAt (j : Fin 9) := field j ∘ top 0
  have hFieldAt (j : Fin 9) : PolyTimeComputable (fieldAt j) := (hField j).comp (hTop 0)
  let chart := placed ∘ top 0
  have hChart : PolyTimeComputable chart := hPlaced.comp (hTop 0)
  let absolute (w : Str) := fieldAt 6 w ++ fieldAt 3 w
  have hAbsolute : PolyTimeComputable absolute := (hFieldAt 6).append (hFieldAt 3)
  let shift := StringTransducers.rewriteBits (unary cczEvaluationJobs.length) [] (fun b => [b])
  have hShift : PolyTimeComputable shift := StringTransducers.rewriteBits_polytime ..
  let base (w : Str) := baseAt (tup [shift (fieldAt 4 w),fieldAt 3 w])
  have hBase' : PolyTimeComputable base := hBase.comp ((hShift.comp (hFieldAt 4)).tup2 (hFieldAt 3))
  let entries := [fieldAt 5,fieldAt 8,chart,top 1,fieldAt 7,absolute,base,top 2]
  let context (w : Str) := tup (entries.map fun f => f w)
  have hContext : PolyTimeComputable context := by
    apply tuple_polytime entries
    intro f hf
    simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hFieldAt 5
    · exact hFieldAt 8
    · exact hChart
    · exact hTop 1
    · exact hFieldAt 7
    · exact hAbsolute
    · exact hBase'
    · exact hTop 2
  refine ⟨fun w => advance (tup [fieldAt 0 w,context w]),hAdvance.comp ((hFieldAt 0).tup2 hContext),?_⟩
  intro v depth ambient before after P node first k π orders hDigits raw s hLen hCapacity hControls hOrders
  let a : Fin 9 → Str := ![unary k.val,unary (4^depth),unary (cczDistillationNodes depth),unary (cczTreeNodeOrdinal node).val,
    unary before.length,unary (3*7^v),unary first,s.verifierState.code,tup P.roster]
  let request := tup (List.ofFn a)
  let static := cczStaticReplyContext π raw
  let order := tup (orders.map fun b => [b])
  let w := tup [request,static,order]
  have hA (j : Fin 9) : fieldAt j w = a j := (congrArg (field j) (ht 0 ![request,static,order])).trans (hF j a)
  have hp' : chart w = P.roundPacketContext split tracks node (cczStateMembers first s.verifierState) k :=
    (congrArg placed (ht 0 ![request,static,order])).trans (hp P node k first s.verifierState hCapacity hControls)
  have hAbsolute' : absolute w = unary (first+(cczTreeNodeOrdinal node).val) := by
    change fieldAt 6 w ++ fieldAt 3 w = _
    rw [show fieldAt 6 w = unary first from hA 6,
      show fieldAt 3 w = unary (cczTreeNodeOrdinal node).val from hA 3]
    exact (List.replicate_add _ _ true).symm
  have hBaseAt : base w = unary (CCZGlobalPreparationLayout.firstNodeJob before node) := by
    change baseAt (tup [shift (fieldAt 4 w),fieldAt 3 w]) = _
    rw [show fieldAt 4 w = unary before.length from hA 4,
      show fieldAt 3 w = unary (cczTreeNodeOrdinal node).val from hA 3]
    have hShift' : shift (unary before.length) = unary (before.length+cczEvaluationJobs.length) := by
      simp only [shift,StringTransducers.rewriteBits,List.flatMap_singleton',List.append_nil]
      rw [Nat.add_comm before.length cczEvaluationJobs.length]
      exact (List.replicate_add _ _ true).symm
    rw [hShift']
    exact hb (before.length+cczEvaluationJobs.length) (cczTreeNodeOrdinal node).val
  have hContext' : context w = cczNodeReplyContext π raw P.roster
      (P.roundPacketContext split tracks node (cczStateMembers first s.verifierState) k) s.verifierState
      (first+(cczTreeNodeOrdinal node).val) (CCZGlobalPreparationLayout.firstNodeJob before node) orders := by
    change tup [fieldAt 5 w,fieldAt 8 w,chart w,top 1 w,fieldAt 7 w,absolute w,base w,top 2 w] = _
    rw [hA,hA,hp',show top 1 w = static from ht 1 ![request,static,order],hA,hAbsolute',hBaseAt,
      show top 2 w = order from ht 2 ![request,static,order]]
    rfl
  change advance (tup [fieldAt 0 w,context w]) = _
  rw [show fieldAt 0 w = unary k.val from hA 0,hContext']
  exact ha P node first π orders hDigits k raw s hLen hCapacity hControls hOrders

/-- Select the original absolute node and local round directly from the
global CCZ clock. This is the reply counterpart of `cczGlobalClockCommand_polytime`. -/
theorem nativeCCZGlobalClockReply_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
      (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
      (π : Equiv.Perm (Positions v)) (orders : List Bool) (hDigits : ∀ d ∈ P.keys,d.length ≤ 2)
      (round : ℕ) (raw : Str) (s : NativeCCZKeyState v),
      let jobs := cczGlobalJobs depth before after
      let a := cczDistillationRoundAddress depth round
      ∀ (hRoot : a.1 < (cczRootJobIndices jobs).length) (k : Fin cczDistillationNodeRounds),
        (cczRootJobIndices jobs)[a.1]'hRoot = before.length → a.2.1 = (cczTreeNodeOrdinal node).val → a.2.2 = k.val →
        s.pads.length = ambient → 42*(a.1+1)*cczDistillationNodes depth ≤ s.controls.length →
        (∀ c ∈ s.controls,c.length ≤ 2) → orders.length = P.roster.length →
        f (tup [cczGlobalClockRequest depth (3*7^v) round jobs s.verifierState P.roster,
          cczStaticReplyContext π raw,tup (orders.map fun b => [b])]) =
          encOpt ((P.roundAdvance split tracks node (a.1*cczDistillationNodes depth) π orders hDigits k raw s).map
            (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨request,hRequest,hr⟩ := cczRoundStateRequestFromClock_polytime
  obtain ⟨reply,hReply,h⟩ := nativeCCZReplyFromStateRequest_polytime split tracks
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let ready := request ∘ field 0
  have hReady : PolyTimeComputable ready := hRequest.comp (hField 0)
  refine ⟨fun w => reply (tup [ready w,field 1 w,field 2 w]),hReply.comp (tuple_polytime [ready,field 1,field 2] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hReady
    · exact hField 1
    · exact hField 2
  intro v depth ambient before after P node π orders hDigits round raw s jobs a hRoot k hJob hNode hRound hLen hCapacity hControls hOrders
  let arg := cczGlobalClockRequest depth (3*7^v) round jobs s.verifierState P.roster
  let ctx := cczStaticReplyContext π raw
  let order := tup (orders.map fun b => [b])
  let w := tup [arg,ctx,order]
  have h0 : field 0 w = arg := hF 0 ![arg,ctx,order]
  have h1 : field 1 w = ctx := hF 1 ![arg,ctx,order]
  have h2 : field 2 w = order := hF 2 ![arg,ctx,order]
  have hReady' : ready w = tup [unary k.val,unary (4^depth),unary (cczDistillationNodes depth),unary (cczTreeNodeOrdinal node).val,
      unary before.length,unary (3*7^v),unary (a.1*cczDistillationNodes depth),s.verifierState.code,tup P.roster] := by
    change request (field 0 w) = _
    rw [h0,hr depth (3*7^v) round jobs s.verifierState P.roster hRoot,hJob,hNode,hRound]
  have hCap : 42*(a.1*cczDistillationNodes depth+cczDistillationNodes depth) ≤ s.controls.length := by
    simpa only [Nat.add_mul,one_mul,Nat.mul_add,Nat.mul_assoc] using hCapacity
  change reply (tup [ready w,field 1 w,field 2 w]) = _
  rw [hReady',h1,h2]
  exact h P node (a.1*cczDistillationNodes depth) k π orders hDigits raw s hLen hCap hControls hOrders

end QSampVerif.TriorthogonalCCZ
