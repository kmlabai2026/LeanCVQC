import Theorems.Lem_QSampVerif_CCZNativePhysicalReadSplit
import Theorems.Lem_QSampVerif_TriorthogonalHonestFinalH

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary CCZInjection

namespace CCZNodeAuxPacket

private theorem decoderH_address_inj {g h : Fin 11} {s t : Fin 2} (e : decoderH g s = decoderH h t) : g = h ∧ s = t := by
  change hadamard (hadamardRoster (.inr g)) s = hadamard (hadamardRoster (.inr h)) t at e
  have he := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj e)))
  exact ⟨Sum.inr.inj (hadamardRoster.injective (congrArg Prod.fst he)),congrArg Prod.snd he⟩

private theorem decoderH_new (member : Fin 3 → Bool) (i : Fin 14) (r : Fin 3) (g : Fin 11) (s : Fin 2) :
    useOutput member i r ≠ decoderH g s := by
  fin_cases r
  · intro h; cases h
  · intro h; cases h
  · exact useH_ne_decoderH i 3 g 1 s

/-- The actual live decoder packet after exactly `completed` H reports. -/
def decoderPacketAfter (member : Fin 14 → Fin 3 → Bool) (completed : Fin 12) (p : Fin 3 × Fin 14) : CCZNodeAuxPacket :=
  if h : decoderHadamards.idxOf p < completed.val then
    decoderH ⟨decoderHadamards.idxOf p,h.trans_le (Nat.le_of_lt_succ completed.isLt)⟩ 1
  else useOutput (member p.2) p.2 p.1

theorem decoderPacketAfter_injective (member : Fin 14 → Fin 3 → Bool) (completed : Fin 12) :
    Function.Injective (decoderPacketAfter member completed) := by
  intro p q h
  unfold decoderPacketAfter at h
  split at h <;> split at h
  · rename_i hp hq
    have e := congrArg Fin.val (decoderH_address_inj h).1
    have hp' : decoderHadamards.idxOf p < decoderHadamards.length := hp.trans_le (Nat.le_of_lt_succ completed.isLt)
    have hq' : decoderHadamards.idxOf q < decoderHadamards.length := hq.trans_le (Nat.le_of_lt_succ completed.isLt)
    exact (List.getElem_idxOf hp').symm.trans ((congrArg decoderHadamardWire (Fin.ext e)).trans (List.getElem_idxOf hq'))
  · exact (decoderH_new (member q.2) q.2 q.1 _ 1 h.symm).elim
  · exact (decoderH_new (member p.2) p.2 p.1 _ 1 h).elim
  · exact useOutput_injective member h

theorem decoderPacketAfter_zero (member : Fin 14 → Fin 3 → Bool) (p : Fin 3 × Fin 14) :
    decoderPacketAfter member 0 p = useOutput (member p.2) p.2 p.1 := by
  unfold decoderPacketAfter
  exact dif_neg (show ¬decoderHadamards.idxOf p < (0 : ℕ) from Nat.not_lt_zero _)

theorem decoderPacketAfter_full (member : Fin 14 → Fin 3 → Bool) (p : Fin 3 × Fin 14) :
    decoderPacketAfter member 11 p = decoderPacket member p := rfl

private theorem decoderWire_idxOf (g : Fin 11) : decoderHadamards.idxOf (decoderHadamardWire g) = g.val :=
  decoderHadamards_nodup.idxOf_getElem g.val g.isLt

theorem decoderPacketAfter_at (member : Fin 14 → Fin 3 → Bool) (g : Fin 11) :
    let p := decoderHadamardWire g
    decoderPacketAfter member (g.castAdd 1) p = useOutput (member p.2) p.2 p.1 := by
  intro p
  have h : ¬decoderHadamards.idxOf p < g.val := by rw [decoderWire_idxOf]; exact Nat.lt_irrefl _
  exact dif_neg h

theorem decoderPacketAfter_next (member : Fin 14 → Fin 3 → Bool) (g : Fin 11) :
    decoderPacketAfter member g.succ =
      Function.update (decoderPacketAfter member (g.castAdd 1)) (decoderHadamardWire g) (decoderH g 1) := by
  funext p
  by_cases h : p = decoderHadamardWire g
  · subst p
    rw [Function.update_self]
    unfold decoderPacketAfter
    have ht : decoderHadamards.idxOf (decoderHadamardWire g) < g.succ.val := by
      rw [decoderWire_idxOf]
      exact Nat.lt_succ_self _
    rw [dif_pos ht]
    exact congrArg (fun j => decoderH j 1) (Fin.ext (decoderWire_idxOf g))
  · rw [Function.update_of_ne h]
    unfold decoderPacketAfter
    by_cases hl : decoderHadamards.idxOf p < g.val
    · rw [dif_pos (hl.trans (Nat.lt_succ_self _) : _ < g.succ.val),dif_pos (show _ < (g.castAdd 1).val from hl)]
    · have he : decoderHadamards.idxOf p ≠ g.val := by
        intro he
        have hb : decoderHadamards.idxOf p < decoderHadamards.length := he ▸ g.isLt
        apply h
        exact (List.getElem_idxOf hb).symm.trans (congrArg decoderHadamardWire (Fin.ext he))
      have hn : ¬decoderHadamards.idxOf p < g.succ.val := by
        change ¬decoderHadamards.idxOf p < g.val+1
        omega
      rw [dif_neg hn,dif_neg (show ¬_ < (g.castAdd 1).val from hl)]

/-- No fresh decoder right or left endpoint has been installed in a live
slot before its own cut. -/
theorem decoderPacketAfter_ne_fresh_before (member : Fin 14 → Fin 3 → Bool) (g : Fin 11) (completed : Fin 12)
    (hCompleted : completed.val ≤ g.val) (p : Fin 3 × Fin 14) (s : Fin 2) :
    decoderPacketAfter member completed p ≠ decoderH g s := by
  unfold decoderPacketAfter
  split
  · rename_i h
    intro he
    have hh := congrArg Fin.val (decoderH_address_inj he).1
    change decoderHadamards.idxOf p = g.val at hh
    exact Nat.not_lt_of_ge hCompleted (hh ▸ h)
  · exact decoderH_new (member p.2) p.2 p.1 g s

theorem decoderPacketAfter_ne_fresh (member : Fin 14 → Fin 3 → Bool) (g : Fin 11) (p : Fin 3 × Fin 14) (s : Fin 2) :
    decoderPacketAfter member (g.castAdd 1) p ≠ decoderH g s :=
  decoderPacketAfter_ne_fresh_before member g (g.castAdd 1) le_rfl p s

end CCZNodeAuxPacket

namespace CCZTreeNode

/-- All 42 working packets at a literal decoder boundary. -/
def decoderWorkingPackets {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (completed : Fin 12) : Fin 42 ↪ CCZTreePacket depth where
  toFun j := .inr (node,CCZNodeAuxPacket.decoderPacketAfter (member node) completed (finProdFinEquiv.symm j))
  inj' := fun _ _ h => finProdFinEquiv.symm.injective (CCZNodeAuxPacket.decoderPacketAfter_injective (member node) completed
    (congrArg Prod.snd (Sum.inr.inj h)))

theorem decoderWorkingPackets_zero {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth) :
    node.decoderWorkingPackets member 0 = node.decoderInputPacket member := by
  apply Function.Embedding.ext
  intro i
  let p : Fin 3 × Fin 14 := finProdFinEquiv.symm i
  change Sum.inr (node,CCZNodeAuxPacket.decoderPacketAfter (member node) 0 p) =
    node.syndromePacket member (syndromeDataSite p.1 p.2)
  rw [CCZNodeAuxPacket.decoderPacketAfter_zero]
  change Sum.inr (node,CCZNodeAuxPacket.useOutput (member node p.2) p.2 p.1) =
    Sum.inr (node,match syndromeSites.symm (syndromeSites (.inl (p.1,p.2))) with
    | .inl (r,j) => CCZNodeAuxPacket.useOutput (member node j) j r
    | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
    | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c)
  rw [Equiv.symm_apply_apply]

theorem decoderWorkingPackets_Bell_data {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (g : Fin 11) :
    node.decoderWorkingPackets member (g.castAdd 1) (finProdFinEquiv (decoderHadamardWire g)) =
      cczDecoderBellPacket node member g 0 := by
  change Sum.inr (node,CCZNodeAuxPacket.decoderPacketAfter (member node) (g.castAdd 1)
    (finProdFinEquiv.symm (finProdFinEquiv (decoderHadamardWire g)))) =
    Sum.inr (node,(cczDecoderBellPacketChoice g 0).selected (member node))
  rw [Equiv.symm_apply_apply,CCZNodeAuxPacket.decoderPacketAfter_at,cczDecoderBellPacketChoice_data]

theorem decoderWorkingPackets_next {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (g : Fin 11) :
    (node.decoderWorkingPackets member g.succ : Fin 42 → CCZTreePacket depth) =
      Function.update (node.decoderWorkingPackets member (g.castAdd 1) : Fin 42 → CCZTreePacket depth)
        (finProdFinEquiv (decoderHadamardWire g)) (.inr (node,CCZNodeAuxPacket.decoderH g 1)) := by
  funext j
  let p : Fin 3 × Fin 14 := finProdFinEquiv.symm j
  by_cases h : j = finProdFinEquiv (decoderHadamardWire g)
  · subst j
    rw [Function.update_self]
    change Sum.inr (node,CCZNodeAuxPacket.decoderPacketAfter (member node) g.succ
      (finProdFinEquiv.symm (finProdFinEquiv (decoderHadamardWire g)))) = _
    rw [Equiv.symm_apply_apply,CCZNodeAuxPacket.decoderPacketAfter_next,Function.update_self]
  · rw [Function.update_of_ne h]
    change Sum.inr (node,CCZNodeAuxPacket.decoderPacketAfter (member node) g.succ p) =
      Sum.inr (node,CCZNodeAuxPacket.decoderPacketAfter (member node) (g.castAdd 1) p)
    rw [CCZNodeAuxPacket.decoderPacketAfter_next,Function.update_of_ne]
    intro h'
    let E : Fin 3 × Fin 14 ≃ Fin 42 := finProdFinEquiv
    exact h ((E.apply_symm_apply j).symm.trans (congrArg E h'))

theorem decoderWorkingPackets_ne_fresh {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (g : Fin 11) (j : Fin 42) (s : Fin 2) :
    node.decoderWorkingPackets member (g.castAdd 1) j ≠ .inr (node,CCZNodeAuxPacket.decoderH g s) :=
  fun h => CCZNodeAuxPacket.decoderPacketAfter_ne_fresh (member node) g (finProdFinEquiv.symm j) s
    (congrArg Prod.snd (Sum.inr.inj h))

theorem decoderWorkingPackets_terminal {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (r : Fin 3) : node.decoderWorkingPackets member 11 (firstCandidateAddress r) = node.retainedPacket member r := by
  change Sum.inr (node,CCZNodeAuxPacket.decoderPacketAfter (member node) 11
    (finProdFinEquiv.symm (firstCandidateAddress r))) = Sum.inr (node,CCZNodeAuxPacket.retained (member node) r)
  rw [CCZNodeAuxPacket.decoderPacketAfter_full,CCZNodeAuxPacket.retained_atFirstCandidate]

end CCZTreeNode

end QSampVerif.TriorthogonalCCZ
