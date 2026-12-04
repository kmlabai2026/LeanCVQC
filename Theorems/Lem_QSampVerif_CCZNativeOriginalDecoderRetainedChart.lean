import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeDecoderChart

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 9500

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection
open scoped Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev SyndromeOutside := {j : Fin ambient // j ∉ Set.range (P.syndromePlace node member)}

private noncomputable def decoderSecondFreshWire (x : Fin 11 × Fin (3*7^v)) : P.SyndromeOutside node member :=
  ⟨P.place (.inr (node,CCZNodeAuxPacket.decoderH x.1 1),x.2),by
    let u : Positions v := finProdFinEquiv.symm x.2
    rw [show x.2 = finProdFinEquiv u from (finProdFinEquiv.apply_symm_apply x.2).symm]
    exact P.decoderResource_outsideSyndrome node member x.1 1 u⟩

private theorem decoderSecondFreshWire_injective : Function.Injective (P.decoderSecondFreshWire node member) := by
  intro x y h
  have he := P.place.injective (congrArg Subtype.val h)
  have hp := congrArg Prod.snd (Sum.inr.inj (congrArg Prod.fst he))
  have hh := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hp)))
  have ha := Sum.inr.inj (CCZNodeAuxPacket.hadamardRoster.injective (congrArg Prod.fst hh))
  exact Prod.ext ha (congrArg (fun t : CCZTreePacket depth × Fin (3*7^v) => t.2) he)

private theorem decoderSecondFreshWire_outsideFirst (x : Fin 11 × Fin (3*7^v)) :
    P.decoderSecondFreshWire node member x ∉ Set.range (P.originalDecoderFirstFreshPlace node member) := by
  rintro ⟨y,h⟩
  have he := P.place.injective (congrArg Subtype.val h)
  have hp := congrArg Prod.snd (Sum.inr.inj (congrArg Prod.fst he))
  have hh := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hp)))
  have hf := congrArg Prod.snd hh
  exact (by decide : (0 : Fin 2) ≠ 1) hf

/-- The eleven original fresh recipients occur outside every already
consumed syndrome wire and every measured decoder resource endpoint. -/
noncomputable def originalDecoderSecondFreshPlace : Fin 11 × Fin (3*7^v) ↪
    {j : P.SyndromeOutside node member // j ∉ Set.range (P.originalDecoderFirstFreshPlace node member)} where
  toFun x := ⟨P.decoderSecondFreshWire node member x,P.decoderSecondFreshWire_outsideFirst node member x⟩
  inj' _ _ h := P.decoderSecondFreshWire_injective node member (congrArg Subtype.val h)

abbrev OriginalDecoderExternalReference :=
  RelativePacketReference (P.originalDecoderSecondFreshPlace node member)

abbrev OriginalDecoderRetainedBasis :=
  (OriginalDecoderOutsideData → Report v) ×
    ((Fin 11 → Report v) × P.OriginalDecoderExternalReference node member)

/-- Identify the actual remaining decoder chart with original unmeasured
data packets, all eleven original recipients and untouched external wires. -/
noncomputable def originalDecoderRetainedBasis :
    P.OriginalDecoderSyndromeReference node member ≃ P.OriginalDecoderRetainedBasis node member :=
  (Equiv.refl _).prodCongr (relativePacketBasis (P.originalDecoderSecondFreshPlace node member))

theorem originalDecoderRetainedBasis_secondFresh
    (r : P.OriginalDecoderSyndromeReference node member) (j : Fin 11) (u : Positions v) :
    (P.originalDecoderRetainedBasis node member r).2.1 j u =
      packetBit (r.2 (P.originalDecoderSecondFreshPlace node member (j,finProdFinEquiv u))) :=
  relativePacketBasis_placed (P.originalDecoderSecondFreshPlace node member) r.2 j u

/-- Decoder input chart with the complete selected Bell table and the
exact remaining original data, recipient and external coordinates. -/
noncomputable def originalDecoderFullInputBasis :
    RegisterBasis v 42 × AmbientPacketReference (P.syndromePlace node member) ≃
      OriginalDecoderBasis v (P.OriginalDecoderRetainedBasis node member) 0 :=
  (P.originalDecoderSyndromeBasis node member).trans
    ((Equiv.refl _).prodCongr (P.originalDecoderRetainedBasis node member))

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
