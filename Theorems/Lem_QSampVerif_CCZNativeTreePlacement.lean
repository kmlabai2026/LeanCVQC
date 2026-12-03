import Theorems.Lem_QSampVerif_CCZNativeTreeRoster
import Theorems.Lem_QSampVerif_TriorthogonalHonestRetained
import Theorems.Lem_QSampVerif_CCZDecoderPads
import Theorems.Lem_QSampVerif_TriorthogonalSyndromeWord

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.TriorthogonalCCZ

open Distillation

namespace CCZNodeAuxPacket

private theorem decoderH_injective : Function.Injective (fun g : Fin 11 => decoderH g 1) := by
  intro i j h
  simp only [decoderH,hadamard,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq, and_true] at h
  exact Sum.inr.inj (hadamardRoster.injective h)

private theorem useOutput_ne_decoderH (member : Fin 3 → Bool) (i : Fin 14) (r : Fin 3) (g : Fin 11) :
    useOutput member i r ≠ decoderH g 1 := by
  fin_cases r
  · exact fun e => by cases e
  · exact fun e => by cases e
  · exact useH_ne_decoderH i 3 g 1 1

/-- The literal eleven-H suffix updates exactly the coordinates of the
ordered decoder list. Every other address is the original use output. -/
def decoderPacket (member : Fin 14 → Fin 3 → Bool) (p : Fin 3 × Fin 14) : CCZNodeAuxPacket :=
  if h : decoderHadamards.idxOf p < 11 then decoderH ⟨decoderHadamards.idxOf p,h⟩ 1
  else useOutput (member p.2) p.2 p.1

theorem decoderPacket_atH (member : Fin 14 → Fin 3 → Bool) (g : Fin 11) :
    decoderPacket member (decoderHadamardWire g) = decoderH g 1 := by
  have h : decoderHadamards.idxOf (decoderHadamardWire g) = g.val :=
    decoderHadamards_nodup.idxOf_getElem g.val g.isLt
  simp only [decoderPacket,h,dif_pos g.isLt,Fin.eta]

theorem decoderPacket_injective (member : Fin 14 → Fin 3 → Bool) : Function.Injective (decoderPacket member) := by
  intro p q h
  unfold decoderPacket at h
  split at h <;> split at h
  · rename_i hp hq
    have e := congrArg Fin.val (decoderH_injective h)
    exact (List.getElem_idxOf hp).symm.trans ((congrArg decoderHadamardWire (Fin.ext e)).trans (List.getElem_idxOf hq))
  · exact (useOutput_ne_decoderH (member q.2) q.2 q.1 _ h.symm).elim
  · exact (useOutput_ne_decoderH (member p.2) p.2 p.1 _ h).elim
  · exact useOutput_injective member h

/-- The first decoded logical output in each of the three paper rows. -/
def retained (member : Fin 14 → Fin 3 → Bool) (r : Fin 3) : CCZNodeAuxPacket := decoderPacket member (r,0)

theorem retained_first (member : Fin 14 → Fin 3 → Bool) :
    retained member 0 = upper 0 1 (member 0 1) 0 := rfl

theorem retained_second (member : Fin 14 → Fin 3 → Bool) :
    retained member 1 = upper 0 2 (member 0 2) 0 := rfl

theorem retained_third (member : Fin 14 → Fin 3 → Bool) :
    retained member 2 = decoderH 9 1 := rfl

theorem retained_atFirstCandidate (member : Fin 14 → Fin 3 → Bool) (r : Fin 3) :
    decoderPacket member ((finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm (firstCandidateAddress r)) =
      retained member r := by
  change decoderPacket member (finProdFinEquiv.symm (finProdFinEquiv (r,0))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem retained_injective (member : Fin 14 → Fin 3 → Bool) : Function.Injective (retained member) :=
  fun _ _ h => congrArg Prod.fst (decoderPacket_injective member h)

end CCZNodeAuxPacket

abbrev CCZPublicMembers (depth : ℕ) := CCZTreeNode depth → Fin 14 → Fin 3 → Bool

namespace CCZTreeNode

variable {depth : ℕ}

/-- One newly retained triple, already resident on the actual final
physical endpoints of the independently addressed node. -/
def retainedPacket (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (r : Fin 3) : CCZTreePacket depth :=
  .inr (node,CCZNodeAuxPacket.retained (member node) r)

/-- The original source of the magic operand of a use call. At the
bottom level it is the selected leaf. Otherwise its address is exactly
the earlier child's first decoded output, with no copying or reloading. -/
def childPacket (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) (r : Fin 3) :
    CCZTreePacket depth :=
  if h : node.1.val+1 < depth then (node.childNode i h).retainedPacket member r
  else .inl (node.childLeaf i (by have := node.1.isLt; omega),r)

theorem childPacket_node (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) (r : Fin 3)
    (h : node.1.val+1 < depth) : node.childPacket member i r = (node.childNode i h).retainedPacket member r :=
  dif_pos h

theorem childPacket_leaf (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) (r : Fin 3)
    (h : node.1.val+1 = depth) : node.childPacket member i r = .inl (node.childLeaf i h,r) :=
  dif_neg (by omega)

theorem childPacket_injective (node : CCZTreeNode depth) (member : CCZPublicMembers depth) :
    Function.Injective (fun p : Fin 14 × Fin 3 => node.childPacket member p.1 p.2) := by
  rintro ⟨i,r⟩ ⟨j,s⟩ he
  by_cases h : node.1.val+1 < depth
  · simp only [childPacket_node _ _ _ _ h,retainedPacket,Sum.inr.injEq,Prod.mk.injEq] at he
    have hij := node.childNode_injective h he.1
    subst j
    exact Prod.ext rfl (CCZNodeAuxPacket.retained_injective _ he.2)
  · have h' : node.1.val+1 = depth := by have := node.1.isLt; omega
    simp only [childPacket_leaf _ _ _ _ h',Sum.inl.injEq,Prod.mk.injEq] at he
    exact Prod.ext (node.childLeaf_injective h' he.1) he.2

theorem childPacket_ne_fresh (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (r : Fin 3) (a : CCZNodeAuxPacket) : node.childPacket member i r ≠ .inr (node,a) := by
  intro he
  by_cases h : node.1.val+1 < depth
  · simp only [childPacket_node _ _ _ _ h,retainedPacket,Sum.inr.injEq,Prod.mk.injEq] at he
    have hh := congrArg (fun p : CCZTreeNode depth => p.1.val) he.1
    change node.1.val+1 = node.1.val at hh
    omega
  · have h' : node.1.val+1 = depth := by have := node.1.isLt; omega
    rw [childPacket_leaf _ _ _ _ h'] at he
    cases he

/-- The actual initial six wires of a Section 10 use invocation. The
three magic roles use the earlier child's retained physical output,
and the three data roles start at the node's outer-code packets. -/
def useInputPacket (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) :
    Fin 6 ↪ CCZTreePacket depth where
  toFun w := match (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm w with
    | .inl r => node.childPacket member i r
    | .inr r => .inr (node,CCZNodeAuxPacket.outer r i)
  inj' := by
    intro w z he
    let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    apply E.symm.injective
    change (match E.symm w with
      | .inl r => node.childPacket member i r
      | .inr r => Sum.inr (node,CCZNodeAuxPacket.outer r i)) =
      (match E.symm z with
      | .inl r => node.childPacket member i r
      | .inr r => Sum.inr (node,CCZNodeAuxPacket.outer r i)) at he
    cases hw : E.symm w with
    | inl a =>
      cases hz : E.symm z with
      | inl b =>
        rw [hw,hz] at he
        have hh : (i,a) = (i,b) := node.childPacket_injective member he
        exact congrArg Sum.inl (congrArg Prod.snd hh)
      | inr b =>
        rw [hw,hz] at he
        exact (node.childPacket_ne_fresh member i a _ he).elim
    | inr a =>
      cases hz : E.symm z with
      | inl b =>
        rw [hw,hz] at he
        exact (node.childPacket_ne_fresh member i b _ he.symm).elim
      | inr b =>
        rw [hw,hz] at he
        simpa only [CCZNodeAuxPacket.outer,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq,true_and,and_true] using he

/-- The independently addressed syndrome roster in exactly the public
78-role layout of the verified native Clifford compiler. -/
def syndromePacket (node : CCZTreeNode depth) (member : CCZPublicMembers depth) : Fin 78 ↪ CCZTreePacket depth where
  toFun w := .inr (node, match syndromeSites.symm w with
    | .inl (r,i) => CCZNodeAuxPacket.useOutput (member node i) i r
    | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
    | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c)
  inj' := by
    intro a b h
    apply syndromeSites.symm.injective
    have h' := congrArg Prod.snd (Sum.inr.inj h)
    change (match syndromeSites.symm a with
      | .inl (r,i) => CCZNodeAuxPacket.useOutput (member node i) i r
      | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
      | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c) =
      (match syndromeSites.symm b with
      | .inl (r,i) => CCZNodeAuxPacket.useOutput (member node i) i r
      | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
      | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c) at h'
    rcases ha : syndromeSites.symm a with ⟨r,i⟩ | (⟨r,i⟩ | ⟨r,i⟩) <;>
      rcases hb : syndromeSites.symm b with ⟨s,j⟩ | (⟨s,j⟩ | ⟨s,j⟩) <;> simp only [ha,hb] at h'
    all_goals try first | exact congrArg Sum.inl (CCZNodeAuxPacket.useOutput_injective (member node) h') |
      simpa [CCZNodeAuxPacket.checkX,CCZNodeAuxPacket.checkZ] using h'
    all_goals first | fin_cases r <;> cases h' | fin_cases s <;> cases h'

/-- The physical 42-row inverse CNOT decoder starts on the same 42
surviving data packets that were used by the preceding syndrome. -/
def decoderInputPacket (node : CCZTreeNode depth) (member : CCZPublicMembers depth) : Fin 42 ↪ CCZTreePacket depth :=
  ((finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm.toEmbedding.trans
    ⟨fun p => syndromeDataSite p.1 p.2,fun _ _ h => Sum.inl.inj (syndromeSites.injective h)⟩).trans
    (node.syndromePacket member)

theorem decoderInputPacket_at (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) (r : Fin 3) :
    node.decoderInputPacket member (transversalAddress i r) = node.syndromePacket member (syndromeDataSite r i) := by
  change node.syndromePacket member (syndromeDataSite (finProdFinEquiv.symm (finProdFinEquiv (r,i))).1
    (finProdFinEquiv.symm (finProdFinEquiv (r,i))).2) = _
  rw [Equiv.symm_apply_apply]

/-- Lift original packet roles into physical qubit addresses using the
same global injection for selected leaves and independently named ancillas. -/
def placePackets {roles width ambient : ℕ} (rolesAt : Fin roles ↪ CCZTreePacket depth)
    (place : CCZTreePacket depth × Fin width ↪ Fin ambient) : Fin roles × Fin width ↪ Fin ambient :=
  (rolesAt.prodMap (Function.Embedding.refl _)).trans place

end CCZTreeNode

end QSampVerif.TriorthogonalCCZ
