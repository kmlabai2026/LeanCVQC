import Theorems.Lem_QSampVerif_CCZNativePlacedNodeMemory

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1900000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode
open scoped BigOperators

/-- Fresh original syndrome and decoder packet addresses, as distinct
from every old injection bank packet. -/
abbrev NodePostUseFresh := (Fin 3 × Fin 3) ⊕ ((Fin 3 × Fin 9) ⊕ (Fin 11 × Fin 2))

def nodePostUseFreshPacket : NodePostUseFresh → CCZNodeAuxPacket
  | .inl (r,j) => CCZNodeAuxPacket.checkX r j
  | .inr (.inl (r,j)) => CCZNodeAuxPacket.checkZ r j
  | .inr (.inr (g,s)) => CCZNodeAuxPacket.decoderH g s

private theorem useInputPacket_ne_postUseFresh {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (r : Fin 6) (f : NodePostUseFresh) :
    node.useInputPacket member i r ≠ .inr (node,nodePostUseFreshPacket f) := by
  intro h
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  change (match E.symm r with | .inl j => node.childPacket member i j | .inr j => .inr (node,CCZNodeAuxPacket.outer j i)) = _ at h
  rcases hE : E.symm r with j | j
  · rw [hE] at h
    exact node.childPacket_ne_fresh member i j (nodePostUseFreshPacket f) h
  · rw [hE] at h
    have he := congrArg Prod.snd (Sum.inr.inj h)
    rcases f with ⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩) <;> cases he

theorem useBankPacket_ne_postUseFresh {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (a : UseBankPacket) (f : NodePostUseFresh) :
    node.useBankPacket member i a ≠ .inr (node,nodePostUseFreshPacket f) := by
  rcases a with r | (⟨g,e⟩ | (⟨g,e⟩ | ⟨g,e⟩))
  · exact useInputPacket_ne_postUseFresh node member i r f
  · intro h
    have he : CCZNodeAuxPacket.useH i g e = nodePostUseFreshPacket f := congrArg Prod.snd (Sum.inr.inj h)
    rcases f with ⟨r,j⟩ | (⟨r,j⟩ | ⟨k,s⟩)
    · cases he
    · cases he
    · exact CCZNodeAuxPacket.useH_ne_decoderH i g k e s he
  · intro h
    have he : CCZNodeAuxPacket.gadget i g e = nodePostUseFreshPacket f := congrArg Prod.snd (Sum.inr.inj h)
    rcases f with ⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩) <;> cases he
  · intro h
    have he : CCZNodeAuxPacket.lower i g e = nodePostUseFreshPacket f := congrArg Prod.snd (Sum.inr.inj h)
    rcases f with ⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩) <;> cases he

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

theorem postUseFresh_offBank (i : Fin 14) (f : NodePostUseFresh) (j : Fin (3*7^v)) :
    P.place (.inr (node,nodePostUseFreshPacket f),j) ∉ Set.range (P.useBankPlace node member i) := by
  rintro ⟨⟨b,k⟩,h⟩
  obtain ⟨a,rfl⟩ := useBankPacketIndex.surjective b
  rw [P.useBankPlace_packet node member i] at h
  exact useBankPacket_ne_postUseFresh node member i a f (congrArg Prod.fst (P.place.injective h))

/-- Changing a local invocation basis leaves every originally loaded
checker and decoder resource packet unchanged. -/
theorem replaceUseBank_postUseFresh (i : Fin 14) (f : NodePostUseFresh) (x : Qubits ambient)
    (a : RegisterBasis v (Fintype.card UseBankPacket)) :
    P.decoderPacketReport (P.replaceUseBank node member i x a) (.inr (node,nodePostUseFreshPacket f)) =
      P.decoderPacketReport x (.inr (node,nodePostUseFreshPacket f)) := by
  let q := P.useBankPlace node member i
  let y := P.replaceUseBank node member i x a
  have hq : ambientPacketBasis q y = (a,(ambientPacketBasis q x).2) := Equiv.apply_symm_apply _ _
  funext p
  let j := P.place (.inr (node,nodePostUseFreshPacket f),finProdFinEquiv p)
  let r : {k : Fin ambient // k ∉ Set.range q} := ⟨j,P.postUseFresh_offBank node member i f _⟩
  have h : y j = x j := (ambientPacketBasis_unused q y r).symm.trans
    ((congrFun (congrArg Prod.snd hq) r).trans (ambientPacketBasis_unused q x r))
  exact congrArg packetBit h

/-- The original unopened decoder resource amplitude is fixed by its
own exact physical packet coordinates. -/
theorem decoderFutureAmplitude_postUseFresh_congr (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    {x y : Qubits ambient} (h : ∀ f : NodePostUseFresh, P.decoderPacketReport y (.inr (node,nodePostUseFreshPacket f)) =
      P.decoderPacketReport x (.inr (node,nodePostUseFreshPacket f))) :
    P.decoderFutureAmplitude node π keys 0 y = P.decoderFutureAmplitude node π keys 0 x := by
  unfold decoderFutureAmplitude
  apply Finset.prod_congr rfl
  intro g _
  unfold decoderFreshAmplitude
  exact congrArg₂ (encryptedHadamardResource v π (keys g).1 (keys g).2)
    (h (.inr (.inr (g,0)))) (h (.inr (.inr (g,1))))

/-- All original unopened decoder resources are spectators of any of the
fourteen injection banks. -/
theorem decoderFutureAmplitude_replaceUseBank (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    (i : Fin 14) (x : Qubits ambient) (a : RegisterBasis v (Fintype.card UseBankPacket)) :
    P.decoderFutureAmplitude node π keys 0 (P.replaceUseBank node member i x a) = P.decoderFutureAmplitude node π keys 0 x :=
  P.decoderFutureAmplitude_postUseFresh_congr node π keys
    (fun f => P.replaceUseBank_postUseFresh node member i f x a)

/-- The syndrome resource amplitude is fixed by the original checks. -/
theorem placedSyndromeFreshColumn_postUseFresh_congr (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78)
    {x y : Qubits ambient} (h : ∀ f : NodePostUseFresh, P.decoderPacketReport y (.inr (node,nodePostUseFreshPacket f)) =
      P.decoderPacketReport x (.inr (node,nodePostUseFreshPacket f))) :
    P.placedSyndromeFreshColumn node member π keys y = P.placedSyndromeFreshColumn node member π keys x := by
  unfold placedSyndromeFreshColumn
  dsimp only
  let q := P.syndromePlace node member
  apply congrArg₂ (syndromeFreshColumn π keys)
  · funext j k p
    change (ambientPacketBasis q y).1 (syndromeXSite j k) p =
      (ambientPacketBasis q x).1 (syndromeXSite j k) p
    rw [ambientPacketBasis_used,ambientPacketBasis_used]
    have hq : node.syndromePacket member (syndromeXSite j k) = .inr (node,CCZNodeAuxPacket.checkX j k) := by
      change Sum.inr (node,match syndromeSites.symm (syndromeSites (.inr (.inl (j,k)))) with
        | .inl (r,l) => CCZNodeAuxPacket.useOutput (member node l) l r
        | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
        | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c) = _
      rw [Equiv.symm_apply_apply]
    change packetBit (y (P.place (node.syndromePacket member (syndromeXSite j k),finProdFinEquiv p))) = _
    change _ = packetBit (x (P.place (node.syndromePacket member (syndromeXSite j k),finProdFinEquiv p)))
    rw [hq]
    exact congrFun (h (.inl (j,k))) p
  · funext j k p
    change (ambientPacketBasis q y).1 (syndromeZSite j k) p =
      (ambientPacketBasis q x).1 (syndromeZSite j k) p
    rw [ambientPacketBasis_used,ambientPacketBasis_used]
    have hq : node.syndromePacket member (syndromeZSite j k) = .inr (node,CCZNodeAuxPacket.checkZ j k) := by
      change Sum.inr (node,match syndromeSites.symm (syndromeSites (.inr (.inr (j,k)))) with
        | .inl (r,l) => CCZNodeAuxPacket.useOutput (member node l) l r
        | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
        | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c) = _
      rw [Equiv.symm_apply_apply]
    change packetBit (y (P.place (node.syndromePacket member (syndromeZSite j k),finProdFinEquiv p))) = _
    change _ = packetBit (x (P.place (node.syndromePacket member (syndromeZSite j k),finProdFinEquiv p)))
    rw [hq]
    exact congrFun (h (.inr (.inl (j,k)))) p

/-- All original syndrome-check inputs are spectators of each invocation
in the preceding independent fourteen-bank layer. -/
theorem placedSyndromeFreshColumn_replaceUseBank (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78)
    (i : Fin 14) (x : Qubits ambient) (a : RegisterBasis v (Fintype.card UseBankPacket)) :
    P.placedSyndromeFreshColumn node member π keys (P.replaceUseBank node member i x a) =
      P.placedSyndromeFreshColumn node member π keys x :=
  P.placedSyndromeFreshColumn_postUseFresh_congr node member π keys
    (fun f => P.replaceUseBank_postUseFresh node member i f x a)

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
