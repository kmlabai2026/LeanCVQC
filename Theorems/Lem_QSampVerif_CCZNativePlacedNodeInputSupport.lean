import Theorems.Lem_QSampVerif_CCZNativePlacedNodeComplete

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2050000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection GardenHose Distillation
open scoped BigOperators

private abbrev BankBasis (v : ℕ) := RegisterBasis v (Fintype.card UseBankPacket)

/-- The measured auxiliary part of a controlled resource excludes the
two working-data inputs and is routed to its original auxiliary slots. -/
private theorem nativeControlledRead_auxiliary (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (chosen : Fin 3 → Bool) (i : Fin 14) (g : Fin 3) (a : BellResourceSite (controlledInputSites split tr)) :
    ∃ t : UseBankAux, nativeLocalUseRole split tr chosen i (cczUseControlCut g) (cczUseControlledRoleIndex g a.val) = .inr t := by
  rw [nativeLocalUseRole_controlled]
  let E := controlledEndpointEquiv split tr
  rcases h : E (.inl a.val) with r | (e | r)
  · exfalso
    have hh := E.injective (h.trans (controlledEndpointEquiv_data split tr r).symm)
    exact a.property ⟨r,(Sum.inl.inj hh).symm⟩
  · exact ⟨.inr (.inl (g,((chosen g,e.1),e.2))),rfl⟩
  · exact ⟨.inr (.inr (g,r)),rfl⟩

private theorem literalLocalUseResourceTail_support {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (chosen : Fin 3 → Bool) (i : Fin 14) (π : Equiv.Perm (Positions v))
    (aux : LiteralUseResourceKeys v) (s : Fin 11) (a b : BankBasis v)
    (h : ∀ t : UseBankAux, a (useBankPacketIndex (.inr t)) = b (useBankPacketIndex (.inr t))) :
    literalLocalUseResourceTail split tr chosen i π aux s a = literalLocalUseResourceTail split tr chosen i π aux s b := by
  unfold literalLocalUseResourceTail
  apply congrArg₂ (fun a b : ℂ => a * b)
  · apply Finset.prod_congr rfl
    intro g _
    rw [h (.inl (g,0)), h (.inl (g,1))]
  · apply Finset.prod_congr rfl
    intro g _
    have hIn : (fun j : BellResourceSite (controlledInputSites split tr) =>
      a (nativeLocalUseWires split tr chosen i (cczUseControlCut g) (cczUseControlledRoleIndex g j.val))) =
      fun j => b (nativeLocalUseWires split tr chosen i (cczUseControlCut g) (cczUseControlledRoleIndex g j.val)) := by
      funext j
      obtain ⟨t,ht⟩ := nativeControlledRead_auxiliary split tr chosen i g j
      unfold nativeLocalUseWires
      simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,ht,h t]
    have hOut : (fun j : Fin 4 => a (useBankPacketIndex (.inr (.inr (.inl (g,((chosen g,false,(tr j).1,(tr j).2),1))))))) =
      fun j : Fin 4 => b (useBankPacketIndex (.inr (.inr (.inl (g,((chosen g,false,(tr j).1,(tr j).2),1)))))) := by
      funext j
      exact h _
    rw [hIn,hOut]

/-- The complete supplied resource of an original invocation depends
only on the three child magic and named auxiliary packets. -/
theorem orderedCCZResourceColumn_support {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (π : Equiv.Perm (Positions v))
    (p : OriginalUsePads v) (decoded : UseDecodedRecord)
    (order : Fin 3 → Bool) (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ)
    (a b : BankBasis v)
    (hM : ∀ r : Fin 3, a (useBankPacketIndex (.inl (r.castAdd 3))) = b (useBankPacketIndex (.inl (r.castAdd 3))))
    (hA : ∀ t : UseBankAux, a (useBankPacketIndex (.inr t)) = b (useBankPacketIndex (.inr t))) :
    orderedCCZResourceColumn split tr i π p decoded order extra a =
      orderedCCZResourceColumn split tr i π p decoded order extra b := by
  let A := a ∘ nativeUseMemberPerm order
  let B := b ∘ nativeUseMemberPerm order
  let chosen := useDecodedBit decoded.2.2
  let aux := literalUseReplayAux split tr π p decoded
  have hMagic : (fun r : Fin 3 => A (useBankPacketIndex (.inl (r.castAdd 3)))) =
      fun r : Fin 3 => B (useBankPacketIndex (.inl (r.castAdd 3))) := by
    funext r
    unfold A B
    rw [Function.comp_apply,Function.comp_apply,nativeUseMemberPerm_packet]
    exact hM r
  have hAux (t : UseBankAux) : A (useBankPacketIndex (.inr t)) = B (useBankPacketIndex (.inr t)) := by
    unfold A B
    rw [Function.comp_apply,Function.comp_apply,nativeUseMemberPerm_packet]
    rcases t with ⟨g,s⟩ | (⟨g,⟨⟨c,l,k,j⟩,s⟩⟩ | ⟨g,r⟩)
    · exact hA _
    · exact hA _
    · exact hA _
  have hInactive : literalUseInactiveBankBasis chosen A = literalUseInactiveBankBasis chosen B := by
    funext g j
    change A (useBankPacketIndex (terminalInactiveSlot chosen (g,j))) =
      B (useBankPacketIndex (terminalInactiveSlot chosen (g,j)))
    exact hAux _
  have hTail := literalLocalUseResourceTail_support split tr chosen i π aux 0 A B hAux
  change logicalCCZResourceColumn split tr i π p decoded extra A = logicalCCZResourceColumn split tr i π p decoded extra B
  unfold logicalCCZResourceColumn
  dsimp only
  rw [hMagic,hTail,hInactive]

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- Canonical ambient word for the untouched reference of the outer encoder. -/
noncomputable def outerEncoderReferenceWord (x : Qubits ambient) : Qubits ambient :=
  let q := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
  (ambientPacketBasis q).symm (0,(ambientPacketBasis q x).2)

private theorem outerEncoderReferenceWord_off (x : Qubits ambient) (z : Fin ambient)
    (h : z ∉ Set.range (CCZTreeNode.placePackets (cczEncoderPacket node) P.place)) :
    P.outerEncoderReferenceWord node x z = x z := by
  let q := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
  let y := P.outerEncoderReferenceWord node x
  let i : {i : Fin ambient // i ∉ Set.range q} := ⟨z,h⟩
  have hY : ambientPacketBasis q y = (0,(ambientPacketBasis q x).2) := Equiv.apply_symm_apply _ _
  exact (ambientPacketBasis_unused q y i).symm.trans
    ((congrFun (congrArg Prod.snd hY) i).trans (ambientPacketBasis_unused q x i))

private theorem outerEncoderReferenceWord_packet (x : Qubits ambient) (a : CCZTreePacket depth)
    (h : ∀ j : Fin 42, a ≠ cczEncoderPacket node j) (p : Fin (3*7^v)) :
    P.outerEncoderReferenceWord node x (P.place (a,p)) = x (P.place (a,p)) := by
  apply P.outerEncoderReferenceWord_off node x
  rintro ⟨⟨j,q⟩,he⟩
  exact h j (congrArg Prod.fst (P.place.injective he)).symm

private theorem useBankReference_report (i : Fin 14) (a : UseBankPacket)
    (h : ∀ j : Fin 42, node.useBankPacket member i a ≠ cczEncoderPacket node j) (x : Qubits ambient) :
    (ambientPacketBasis (P.useBankPlace node member i) (P.outerEncoderReferenceWord node x)).1 (useBankPacketIndex a) =
      (ambientPacketBasis (P.useBankPlace node member i) x).1 (useBankPacketIndex a) := by
  funext p
  rw [ambientPacketBasis_used,ambientPacketBasis_used,P.useBankPlace_packet]
  exact congrArg packetBit (P.outerEncoderReferenceWord_packet node x (node.useBankPacket member i a) h (finProdFinEquiv p))

private theorem inputMagic_not_outer (i : Fin 14) (r : Fin 3) (j : Fin 42) :
    node.useBankPacket member i (.inl (r.castAdd 3)) ≠ cczEncoderPacket node j := by
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  change (match E.symm (r.castAdd 3) with
    | .inl w => node.childPacket member i w
    | .inr w => .inr (node,CCZNodeAuxPacket.outer w i)) ≠ _
  rw [← finSumFinEquiv_apply_left,Equiv.symm_apply_apply]
  exact node.childPacket_ne_fresh member i r _

private theorem inputAux_not_outer (i : Fin 14) (a : UseBankAux) (j : Fin 42) :
    node.useBankPacket member i (.inr a) ≠ cczEncoderPacket node j := by
  rcases a with ⟨g,s⟩ | (⟨g,e⟩ | ⟨g,r⟩) <;> intro h <;> cases h

private theorem postUseFresh_not_outer (f : NodePostUseFresh) (j : Fin 42) :
    ((.inr (node,nodePostUseFreshPacket f)) : CCZTreePacket depth) ≠ cczEncoderPacket node j := by
  rcases f with ⟨r,s⟩ | (⟨r,s⟩ | ⟨r,s⟩) <;> intro h <;> cases h

/-- Both the physically loaded independent invocation banks and the
original fresh syndrome/decoder amplitude are untouched by the outer
encoder. Only the separate ambient spectator needs its own support law. -/
theorem honestOrderedNodeResources_outerReference (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (syndromeKeys : RegisterKeys v 78) (decoderKeys : DecoderPairKeys v)
    (pads : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord) (order : Fin 14 → Fin 3 → Bool)
    (extra : Fin 14 → (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ)
    (outside : P.NativeNodeMemory node member → ℂ) (x : Qubits ambient)
    (hOutside : outside (P.nodeMemoryWord node member (P.outerEncoderReferenceWord node x)) = outside (P.nodeMemoryWord node member x)) :
    P.honestOrderedNodeResources node member split tr π syndromeKeys decoderKeys pads b order extra outside
        (P.outerEncoderReferenceWord node x) =
      P.honestOrderedNodeResources node member split tr π syndromeKeys decoderKeys pads b order extra outside x := by
  let y := P.outerEncoderReferenceWord node x
  have hFresh (f : NodePostUseFresh) :
      P.decoderPacketReport y (.inr (node,nodePostUseFreshPacket f)) =
      P.decoderPacketReport x (.inr (node,nodePostUseFreshPacket f)) := by
    funext p
    exact congrArg packetBit
      (P.outerEncoderReferenceWord_packet node x _ (postUseFresh_not_outer node f) (finProdFinEquiv p))
  unfold honestOrderedNodeResources useBankProduct nodeUnopenedResourceColumn
  apply congrArg₂ (fun a b : ℂ => a * b)
  · apply Finset.prod_congr rfl
    intro i _
    apply orderedCCZResourceColumn_support
    · intro r
      exact P.useBankReference_report node member i (.inl (r.castAdd 3)) (inputMagic_not_outer node member i r) x
    · intro r
      exact P.useBankReference_report node member i (.inr r) (inputAux_not_outer node member i r) x
  · rw [P.placedSyndromeFreshColumn_postUseFresh_congr node member π syndromeKeys hFresh,
      P.decoderFutureAmplitude_postUseFresh_congr node π decoderKeys hFresh]
    exact congrArg (fun t : ℂ => P.placedSyndromeFreshColumn node member π syndromeKeys x *
      P.decoderFutureAmplitude node π decoderKeys 0 x * t) hOutside

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
