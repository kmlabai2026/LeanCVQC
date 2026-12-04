import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeDecoderChart
import Theorems.Lem_QSampVerif_CCZNativeLocalTerminalRecord
import Theorems.Lem_QSampVerif_CCZOneBadSyndromePads

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev SyndromeOutside := {j : Fin ambient // j ∉ Set.range (P.syndromePlace node member)}
private abbrev RetiredIndex := Fin 14 × Fin 6

/-- The original retained lower endpoint selected at a controlled cut. -/
def originalUseLowerPacket (a : RetiredIndex) : CCZTreePacket depth :=
  let t : Fin 3 × Fin 2 := finProdFinEquiv.symm a.2
  node.useBankPacket member a.1 (useBankLowerSlot (member node a.1) t.1 t.2)

private theorem originalUseLowerPacket_injective : Function.Injective (originalUseLowerPacket node member) := by
  intro a b h
  let t : Fin 3 × Fin 2 ≃ Fin 6 := finProdFinEquiv
  let f (a : RetiredIndex) : Fin 14 × UseBankPacket :=
    (a.1,useBankLowerSlot (member node a.1) (t.symm a.2).1 (t.symm a.2).2)
  have hp : f a = f b := node.useBankPacket_injective member (a₁ := f a) (a₂ := f b) h
  have hi := congrArg (Prod.fst : Fin 14 × UseBankPacket → Fin 14) hp
  have he := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (congrArg
    (Prod.snd : Fin 14 × UseBankPacket → UseBankPacket) hp)))
  have ht : t.symm a.2 = t.symm b.2 := by
    apply Prod.ext
    · exact congrArg (Prod.fst : Fin 3 × GadgetEndpoint 2 → Fin 3) he
    · exact congrArg (fun x : Fin 3 × GadgetEndpoint 2 => x.2.1.2.2.2) he
  exact Prod.ext hi (t.symm.injective ht)

private theorem originalUseLowerWire_outsideSyndrome (a : RetiredIndex) (p : Fin (3*7^v)) :
    P.place (originalUseLowerPacket node member a,p) ∉ Set.range (P.syndromePlace node member) := by
  rintro ⟨⟨r,j⟩,h⟩
  have he := congrArg Prod.fst (P.place.injective h)
  let t : Fin 3 × Fin 2 := finProdFinEquiv.symm a.2
  change Sum.inr (node,match syndromeSites.symm r with
    | .inl (i,k) => CCZNodeAuxPacket.useOutput (member node k) k i
    | .inr (.inl (i,c)) => CCZNodeAuxPacket.checkX i c
    | .inr (.inr (i,c)) => CCZNodeAuxPacket.checkZ i c) =
      Sum.inr (node,CCZNodeAuxPacket.gadget a.1 t.1 ((member node a.1 t.1,false,true,t.2),1)) at he
  have hh := congrArg Prod.snd (Sum.inr.inj he)
  rcases hSite : syndromeSites.symm r with ⟨i,k⟩ | (⟨i,c⟩ | ⟨i,c⟩) <;> simp only [hSite] at hh
  · fin_cases i
    · have ht := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hh))))
      exact Bool.false_ne_true (congrArg (fun x : Fin 14 × Fin 3 × GadgetEndpoint 2 => x.2.2.1.2.2.1) ht)
    · have ht := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hh))))
      exact Bool.false_ne_true (congrArg (fun x : Fin 14 × Fin 3 × GadgetEndpoint 2 => x.2.2.1.2.2.1) ht)
    · cases hh
  · cases hh
  · cases hh

/-- All 84 original lower endpoints occur outside the syndrome bank,
in the same order as the terminal native 140-cut carrier. -/
noncomputable def originalUseLowerPlace :
    Fin (14*6) × Fin (3*7^v) ↪ P.SyndromeOutside node member where
  toFun a := ⟨P.place (originalUseLowerPacket node member (finProdFinEquiv.symm a.1),a.2),
    P.originalUseLowerWire_outsideSyndrome node member (finProdFinEquiv.symm a.1) a.2⟩
  inj' := by
    intro a b h
    have he := P.place.injective (congrArg Subtype.val h)
    exact Prod.ext (finProdFinEquiv.symm.injective
      (originalUseLowerPacket_injective node member (congrArg (Prod.fst : CCZTreePacket depth × Fin (3*7^v) → _) he)))
      (congrArg (Prod.snd : CCZTreePacket depth × Fin (3*7^v) → _) he)

abbrev OriginalUseSyndromeExternal :=
  RelativePacketReference (P.originalUseLowerPlace node member)

/-- Factor the original syndrome's untouched physical reference into
the ordered native lower register and its still untouched complement. -/
noncomputable def originalUseSyndromeReferenceBasis :
    AmbientPacketReference (P.syndromePlace node member) ≃
      SyndromeRetiredBank v × P.OriginalUseSyndromeExternal node member :=
  (relativePacketBasis (P.originalUseLowerPlace node member)).trans
    ((Equiv.arrowCongr (finProdFinEquiv : RetiredIndex ≃ Fin (14*6)).symm (Equiv.refl _)).prodCongr (Equiv.refl _))

theorem originalUseSyndromeReferenceBasis_lower (x : Qubits ambient) (i : Fin 14) (g : Fin 3) (r : Fin 2) :
    (P.originalUseSyndromeReferenceBasis node member
      (ambientPacketBasis (P.syndromePlace node member) x).2).1 (i,finProdFinEquiv (g,r)) =
      useBankLowerReport (member node i) (ambientPacketBasis (P.useBankPlace node member i) x).1 g r := by
  funext p
  let a : RetiredIndex := (i,finProdFinEquiv (g,r))
  let place := P.originalUseLowerPlace node member
  let wire := place (finProdFinEquiv a,finProdFinEquiv p)
  change (relativePacketBasis place (ambientPacketBasis (P.syndromePlace node member) x).2).1
    (finProdFinEquiv a) p = _
  rw [relativePacketBasis_placed,ambientPacketBasis_unused]
  unfold useBankLowerReport
  rw [ambientPacketBasis_used,P.useBankPlace_packet]
  change packetBit (x wire.val) = _
  apply congrArg (packetBit ∘ x)
  change P.place (originalUseLowerPacket node member (finProdFinEquiv.symm (finProdFinEquiv a)),finProdFinEquiv p) = _
  rw [Equiv.symm_apply_apply]
  unfold originalUseLowerPacket
  dsimp only [a]
  rw [Equiv.symm_apply_apply]

/-- The live and retired original output packets from the injection layer
are the precise inputs of the actual physical syndrome command. -/
noncomputable def originalUseSyndromeBoundary (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    NativeUseLayerRegister v split tr (14*10) (P.OriginalUseSyndromeExternal node member) ≃
      RegisterBasis v 42 × AmbientPacketReference (P.syndromePlace node member) :=
  (nativeUseLayerSyndromeBankEquiv v split tr).trans
    ((Equiv.refl _).prodCongr (P.originalUseSyndromeReferenceBasis node member).symm)

theorem originalUseSyndromeBoundary_data (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : NativeUseLayerRegister v split tr (14*10) (P.OriginalUseSyndromeExternal node member)) :
    (P.originalUseSyndromeBoundary node member split tr x).1 = nativeUseLayerSyndromeData v split tr x := rfl

theorem originalUseSyndromeBoundary_lower (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : NativeUseLayerRegister v split tr (14*10) (P.OriginalUseSyndromeExternal node member))
    (i : Fin 14) (g : Fin 3) (r : Fin 2) :
    (P.originalUseSyndromeReferenceBasis node member
      (P.originalUseSyndromeBoundary node member split tr x).2).1 (i,finProdFinEquiv (g,r)) =
      (nativeUseLayerTerminalEquiv v split tr _ x).1.2 i (finProdFinEquiv (g,r)) := by
  unfold originalUseSyndromeBoundary
  let B := P.originalUseSyndromeReferenceBasis node member
  let y := nativeUseLayerSyndromeBankEquiv v split tr x
  change (B (B.symm y.2)).1 (i,finProdFinEquiv (g,r)) = _
  rw [Equiv.apply_symm_apply]
  exact nativeUseLayerSyndromeBankEquiv_retired v split tr x i _

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
