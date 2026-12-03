import Theorems.Lem_QSampVerif_CCZNativeHonestReplaySpectators

set_option autoImplicit false
set_option maxRecDepth 4900
set_option maxHeartbeats 1400000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation HNTest
open scoped Classical

private def unusedUseRole (chosen : Fin 3 → Bool) (g : Fin 3) (e : GadgetMemberEndpoint 2) : UseBankPacket :=
  .inr (.inr (.inl (g,((!chosen g,e.1),e.2))))

private theorem useReadRole_ne_unusedMember {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10)
    (r : Fin (cczUseReadRoleCount s)) (g : Fin 3) (e : GadgetMemberEndpoint 2) :
    node.readRole member split tr i s r ≠ node.useBankPacket member i (unusedUseRole (member node i) g e) := by
  let u := unusedUseRole (member node i) g e
  let F (a : CCZResolvedUsePacket) := node.resolveUseAddress member i a ≠ node.useBankPacket member i u
  change F (resolveUsePacket (member node) (cczUseReadRole split tr i s r))
  apply cczUseReadRole_selected_cases split tr (member node) i F _ _ _ _ s r
  · intro j h
    have he : (i,.inl j) = (i,u) := node.useBankPacket_injective member h
    cases congrArg Prod.snd he
  · intro j k h
    have he : (i,.inr (.inl (j,k))) = (i,u) := node.useBankPacket_injective member h
    cases congrArg Prod.snd he
  · intro g' e' h
    have he : ((i,.inr (.inr (.inl (g',((member node i g',e'.1),e'.2))))) : Fin 14 × UseBankPacket) = (i,u) :=
      node.useBankPacket_injective member h
    have hG := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (congrArg Prod.snd he)))
    have hAt : g' = g := congrArg Prod.fst hG
    subst g'
    have hMember : member node i g = !member node i g := congrArg (fun x : Fin 3 × GadgetEndpoint 2 => x.2.1.1) hG
    cases hh : member node i g <;> simp [hh] at hMember
  · intro j k h
    have he : (i,.inr (.inr (.inr (j,k)))) = (i,u) := node.useBankPacket_injective member h
    cases congrArg Prod.snd he


/-- The inactive part of a relative invocation bank, retaining the entire
unchosen resource member at each controlled cut. -/
noncomputable def literalUseInactiveBankBasis {v : ℕ} (chosen : Fin 3 → Bool)
    (a : RegisterBasis v (Fintype.card UseBankPacket)) : Fin 3 → GadgetMemberEndpoint 2 → Report v :=
  fun g e => a (useBankPacketIndex (unusedUseRole chosen g e))

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)

/-- Exactly the unselected resource endpoints are retained as spectator
coordinates of each invocation. -/
noncomputable def literalUseInactiveBasis (x : Qubits ambient) : Fin 3 → GadgetMemberEndpoint 2 → Report v :=
  literalUseInactiveBankBasis (member node i) (ambientPacketBasis (P.useBankPlace node member i) x).1

/-- Every literal subgroup preserves an arbitrary entangled amplitude on
all unselected resource member endpoints. -/
theorem preservesUseMultiplier_inactive (s : Fin 10) (φ : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ) :
    P.PreservesUseMultiplier node member split tr i s (fun x => φ (P.literalUseInactiveBasis node member i x)) := by
  intro ψ
  let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tr i s)
  let C : Layered ambient := E.circ
  change @runLayered ambient C (fun x => ψ x * φ (P.literalUseInactiveBasis node member i x)) =
    fun x => @runLayered ambient C ψ x * φ (P.literalUseInactiveBasis node member i x)
  apply runLayered_mulRef_of_fiber C (P.literalUseInactiveBasis node member i) _ ψ φ
  intro word χ
  apply runLayered_historyFiber _ word C _ χ
  intro l hl gate hg j hj x b
  have hSup : j ∈ gate.support := by cases gate <;> simp_all [historyMixingWire,Instr.support]
  obtain ⟨a,k,rfl⟩ := P.useEval_support_role node member split tr i s gate
    (List.mem_flatten.mpr ⟨l,hl,hg⟩) j hSup
  funext g e p
  unfold literalUseInactiveBasis literalUseInactiveBankBasis
  rw [ambientPacketBasis_used,ambientPacketBasis_used,P.useBankPlace_packet,Function.update_of_ne]
  intro he
  have hd := congrArg Prod.fst (P.place.injective he)
  exact useReadRole_ne_unusedMember node member split tr i s a g e hd.symm

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
