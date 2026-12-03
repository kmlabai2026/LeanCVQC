import Theorems.Lem_QSampVerif_CCZNativeProtectedReports

set_option autoImplicit false
set_option maxRecDepth 4700
set_option maxHeartbeats 1650000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation HNTest
open scoped Classical

/-- Coordinates of resources that have yet to be consumed by any earlier
command of the same local invocation. -/
inductive FutureUsePacket (i : Fin 14) (s : Fin 10) : CCZNodeAuxPacket → Prop where
  | hadamard (g : Fin 4) (e : Fin 2) (h : s.val < (cczUseOpenHadamard g).val) :
      FutureUsePacket i s (CCZNodeAuxPacket.useH i g e)
  | gadget (g : Fin 3) (e : GadgetEndpoint 2) (h : s.val < (cczUseControlCut g).val) :
      FutureUsePacket i s (CCZNodeAuxPacket.gadget i g e)
  | lower (g : Fin 3) (j : Fin 2) (h : s.val < (cczUseControlCut g).val) :
      FutureUsePacket i s (CCZNodeAuxPacket.lower i g j)

private theorem futureUsePacket_ne_outer {i : Fin 14} {s : Fin 10} {a : CCZNodeAuxPacket}
    (h : FutureUsePacket i s a) (r : Fin 3) : a ≠ CCZNodeAuxPacket.outer r i := by
  cases h <;> intro he <;> cases he

private theorem CCZUseOpened.ne_future {i : Fin 14} {s : Fin 10} {q : CCZResolvedUsePacket}
    (h : CCZUseOpened i s q) {a : CCZNodeAuxPacket} (h' : FutureUsePacket i s a) : q ≠ .inr a := by
  cases h with
  | incoming r => intro he; cases he
  | hadamard g e hOpen =>
    cases h' with
    | hadamard g' e' hFuture =>
      intro he
      have h := Sum.inr.inj he
      simp only [CCZNodeAuxPacket.useH,CCZNodeAuxPacket.hadamard,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at h
      have hg : g = g' := congrArg Prod.snd (Sum.inl.inj (CCZNodeAuxPacket.hadamardRoster.injective h.1))
      exact (Nat.not_lt_of_ge hOpen) (hg ▸ hFuture)
    | gadget => intro he; cases he
    | lower => intro he; cases he
  | gadget g e hOpen =>
    cases h' with
    | hadamard => intro he; cases he
    | gadget g' e' hFuture =>
      intro he
      have h := Sum.inr.inj he
      simp only [CCZNodeAuxPacket.gadget,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq,true_and] at h
      exact (Nat.not_lt_of_ge hOpen) (h.1 ▸ hFuture)
    | lower => intro he; cases he
  | lower g j hOpen =>
    cases h' with
    | hadamard => intro he; cases he
    | gadget => intro he; cases he
    | lower g' j' hFuture =>
      intro he
      have h := Sum.inr.inj he
      simp only [CCZNodeAuxPacket.lower,Sum.inr.injEq,Prod.mk.injEq,true_and] at h
      exact (Nat.not_lt_of_ge hOpen) (h.1 ▸ hFuture)

namespace CCZTreeNode

/-- The actual native command's whole operand table excludes the original
addresses of all future auxiliary resources. -/
theorem readRole_ne_future {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10)
    (r : Fin (cczUseReadRoleCount s)) (a : CCZNodeAuxPacket) (ha : FutureUsePacket i s a) :
    node.readRole member split tracks i s r ≠ .inr (node,a) := by
  let used := resolveUsePacket (member node) (cczUseReadRole split tracks i s r)
  have hNe : used ≠ .inr a := (cczUseReadRole_opened split tracks (member node) i s r).ne_future ha
  let roles (b : Bool) : CCZResolvedUsePacket := if b then used else .inr a
  have hRoles : Function.Injective roles := by
    intro b b' hb
    cases b <;> cases b' <;> first | rfl | exact (hNe hb).elim | exact (hNe hb.symm).elim
  have hFresh (b : Bool) (t : Fin 3) : roles b ≠ .inr (CCZNodeAuxPacket.outer t i) := by
    cases b
    · exact fun h => futureUsePacket_ne_outer ha t (Sum.inr.inj h)
    · apply cczUseReadRole_cases split tracks (member node) i
        (fun p => p ≠ .inr (CCZNodeAuxPacket.outer t i))
      · intro _ h
        cases h
      · intro _ _ h
        cases h
      · intro _ _ h
        cases h
      · intro _ _ h
        cases h
  intro he
  exact Bool.noConfusion (node.resolveUseAddress_injective member i roles hRoles hFresh he : true = false)

end CCZTreeNode

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10)

/-- Coherent coordinates of the original resource packets still unopened
after the current group. -/
noncomputable def futureUseBasis (x : Qubits ambient) :
    {a : CCZNodeAuxPacket // FutureUsePacket i s a} → Report v :=
  fun a p => packetBit (x (P.place (.inr (node,a.1),finProdFinEquiv p)))

/-- Holding future resources fixed commutes with every actual gate at
this cut. In particular the native prelude cannot modify later auxiliaries. -/
theorem runUseGroup_futureFiber (r : {a : CCZNodeAuxPacket // FutureUsePacket i s a} → Report v) (ψ : QState ambient) :
    markedHistoryFiber (P.futureUseBasis node i s) r (P.runUseGroup node member split tracks i s ψ) =
      P.runUseGroup node member split tracks i s (markedHistoryFiber (P.futureUseBasis node i s) r ψ) := by
  let q := P.useReadPlace node member split tracks i s
  let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) q
  let C : Layered ambient := E.circ
  change markedHistoryFiber (P.futureUseBasis node i s) r (@runLayered ambient C ψ) =
    @runLayered ambient C (markedHistoryFiber (P.futureUseBasis node i s) r ψ)
  apply runLayered_historyFiber _ r C _ ψ
  intro l hl g hg j hj x b
  have hSup : j ∈ g.support := by cases g <;> simp_all [historyMixingWire,Instr.support]
  obtain ⟨role,k,rfl⟩ := P.useEval_support_role node member split tracks i s g
    (List.mem_flatten.mpr ⟨l,hl,hg⟩) j hSup
  funext a p
  unfold futureUseBasis
  rw [Function.update_of_ne]
  intro he
  have hPacket := congrArg Prod.fst (P.place.injective he)
  exact node.readRole_ne_future member split tracks i s role a.1 a.2 hPacket.symm

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
