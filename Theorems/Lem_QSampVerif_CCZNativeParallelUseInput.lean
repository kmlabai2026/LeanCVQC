import Theorems.Lem_QSampVerif_CCZNativeHonestStatic

set_option autoImplicit false
set_option maxRecDepth 4300
set_option maxHeartbeats 1700000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

namespace CCZTreeNode

variable {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The six incoming ciphertexts of all fourteen uses occupy distinct
physical packets. The first three of each use are the actual retained
child output, and the last three are the outer encoder's data. -/
def parallelUseInput : Fin 14 × Fin 6 ↪ CCZTreePacket depth where
  toFun x := node.useInputPacket member x.1 x.2
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    have hLeft (r : Fin 3) (q : Fin 14) : node.useInputPacket member q (E (.inl r)) = node.childPacket member q r := by
      change (match E.symm (E (.inl r)) with
        | .inl t => node.childPacket member q t
        | .inr t => Sum.inr (node,CCZNodeAuxPacket.outer t q)) = _
      rw [Equiv.symm_apply_apply]
    have hRight (r : Fin 3) (q : Fin 14) : node.useInputPacket member q (E (.inr r)) = .inr (node,CCZNodeAuxPacket.outer r q) := by
      change (match E.symm (E (.inr r)) with
        | .inl t => node.childPacket member q t
        | .inr t => Sum.inr (node,CCZNodeAuxPacket.outer t q)) = _
      rw [Equiv.symm_apply_apply]
    obtain ⟨a,rfl⟩ := E.surjective a
    obtain ⟨b,rfl⟩ := E.surjective b
    change node.useInputPacket member i (E a) = node.useInputPacket member j (E b) at h
    rcases a with r | r <;> rcases b with s | s
    · rw [hLeft,hLeft] at h
      have he : (i,r) = (j,s) := node.childPacket_injective member h
      exact Prod.ext (congrArg (Prod.fst : Fin 14 × Fin 3 → Fin 14) he)
        (congrArg (fun t : Fin 3 => E (.inl t)) (congrArg Prod.snd he))
    · rw [hLeft,hRight] at h
      exact (node.childPacket_ne_fresh member i r _ h).elim
    · rw [hRight,hLeft] at h
      exact (node.childPacket_ne_fresh member j s _ h.symm).elim
    · rw [hRight,hRight] at h
      have he := Sum.inl.inj (congrArg Prod.snd (Sum.inr.inj h))
      exact Prod.ext (congrArg (Prod.snd : Fin 3 × Fin 14 → Fin 14) he)
        (congrArg (fun t : Fin 3 => E (.inr t)) (congrArg Prod.fst he))

theorem parallelUseInput_magic (i : Fin 14) (r : Fin 3) :
    node.parallelUseInput member (i,r.castAdd 3) = node.childPacket member i r := by
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  change (match E.symm (E (.inl r)) with
    | .inl t => node.childPacket member i t
    | .inr t => Sum.inr (node,CCZNodeAuxPacket.outer t i)) = _
  rw [Equiv.symm_apply_apply]

/-- The second half of each local use's input comes directly from the three
outer-code blocks at that coordinate. -/
theorem parallelUseInput_encoded (i : Fin 14) (r : Fin 3) :
    node.parallelUseInput member (i,r.natAdd 3) = cczEncoderPacket node (transversalAddress i r) := by
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  change (match E.symm (E (.inr r)) with
    | .inl t => node.childPacket member i t
    | .inr t => Sum.inr (node,CCZNodeAuxPacket.outer t i)) =
    Sum.inr (node,CCZNodeAuxPacket.outer ((finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm (finProdFinEquiv (r,i))).1
      ((finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm (finProdFinEquiv (r,i))).2)
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

end CCZTreeNode

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- One joint placement of every incoming ciphertext in the complete
fourteen-use layer, before consuming any fresh gadget resource. -/
noncomputable def parallelUseInputPlace : Fin 84 × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets (finProdFinEquiv.symm.toEmbedding.trans (node.parallelUseInput member)) P.place

theorem parallelUseInputPlace_at (i : Fin 14) (r : Fin 6) (j : Fin (3*7^v)) :
    P.parallelUseInputPlace node member (finProdFinEquiv (i,r),j) = P.useInput node member i (r,j) := by
  change P.place (node.parallelUseInput member (finProdFinEquiv.symm (finProdFinEquiv (i,r))),j) = _
  rw [Equiv.symm_apply_apply]
  rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
