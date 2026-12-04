import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderKeyTape
import Theorems.Lem_QSampVerif_CCZNativeSyndromeDecoderSeparation

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode PauliBinary CCZInjection
open scoped Classical

private abbrev RelativePacketReference {roles width : ℕ} {A : Type*} (place : Fin roles × Fin width ↪ A) :=
  {j : A // j ∉ Set.range place} → Bool

private noncomputable def relativePacketBasis {v roles : ℕ} {A : Type*}
    (place : Fin roles × Fin (3*7^v) ↪ A) : (A → Bool) ≃ RegisterBasis v roles × RelativePacketReference place :=
  let routing := ((Equiv.ofInjective place place.injective).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl _)
  let chart := ((Equiv.arrowCongr routing.symm (Equiv.refl Bool))).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)
  let index : Fin (3*7^v) ≃ Positions v := finProdFinEquiv.symm
  let packet := (Equiv.curry (Fin roles) (Fin (3*7^v)) Bool).trans
    (Equiv.piCongrRight fun _ : Fin roles => (bitsEquiv (3*7^v)).symm.trans (Equiv.arrowCongr index (Equiv.refl (ZMod 2))))
  chart.trans (packet.prodCongr (Equiv.refl _))

private theorem relativePacketBasis_placed {v roles : ℕ} {A : Type*}
    (place : Fin roles × Fin (3*7^v) ↪ A) (r : A → Bool) (i : Fin roles) (u : Positions v) :
    (relativePacketBasis place r).1 i u = packetBit (r (place (i,finProdFinEquiv u))) := rfl

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The first endpoint of each original decoder Bell resource is on its
own untouched physical wire after the syndrome has been read. -/
noncomputable def originalDecoderFirstFreshPlace :
    Fin 11 × Fin (3*7^v) ↪ {j : Fin ambient // j ∉ Set.range (P.syndromePlace node member)} where
  toFun x := ⟨P.place (.inr (node,CCZNodeAuxPacket.decoderH x.1 0),x.2),by
    let u : Positions v := finProdFinEquiv.symm x.2
    rw [show x.2 = finProdFinEquiv u from (finProdFinEquiv.apply_symm_apply x.2).symm]
    exact P.decoderResource_outsideSyndrome node member x.1 0 u⟩
  inj' := by
    intro x y h
    have he := P.place.injective (congrArg Subtype.val h)
    have hp := congrArg Prod.snd (Sum.inr.inj (congrArg Prod.fst he))
    have hh := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hp)))
    have ha := Sum.inr.inj (CCZNodeAuxPacket.hadamardRoster.injective (congrArg Prod.fst hh))
    exact Prod.ext ha (congrArg (fun t : CCZTreePacket depth × Fin (3*7^v) => t.2) he)

abbrev OriginalDecoderSyndromeReference :=
  (OriginalDecoderOutsideData → Report v) × RelativePacketReference (P.originalDecoderFirstFreshPlace node member)

/-- The literal syndrome residual is exactly the decoder input pair
chart, with the consumed data packets and original fresh first
endpoints in their scheduled pairs. All other wires remain reference. -/
noncomputable def originalDecoderSyndromeBasis :
    RegisterBasis v 42 × AmbientPacketReference (P.syndromePlace node member) ≃
      OriginalDecoderBasis v (P.OriginalDecoderSyndromeReference node member) 0 :=
  let R := RelativePacketReference (P.originalDecoderFirstFreshPlace node member)
  let D := OriginalDecoderOutsideData → Report v
  let zero : OriginalDecoderRemaining 0 ≃ Fin 11 := ⟨Subtype.val,fun i => ⟨i,Nat.zero_le _⟩,fun _ => rfl,fun _ => rfl⟩
  let shuffle : (((Fin 11 → Report v) × D) × ((Fin 11 → Report v) × R)) ≃
      (((Fin 11 → Report v) × (Fin 11 → Report v)) × (D × R)) :=
    ⟨fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2)),fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2)),fun _ => rfl,fun _ => rfl⟩
  let pair := (Equiv.arrowProdEquivProdArrow (Fin 11) (fun _ => Report v) (fun _ => Report v)).symm
  ((selectedRegister originalDecoderDataSlots (Report v)).prodCongr (relativePacketBasis (P.originalDecoderFirstFreshPlace node member))).trans
    (shuffle.trans ((pair.trans (Equiv.arrowCongr zero.symm (Equiv.refl _))).prodCongr (Equiv.refl _)))

theorem originalDecoderSyndromeBasis_selectedPair
    (a : RegisterBasis v 42) (r : AmbientPacketReference (P.syndromePlace node member)) (g : Fin 11) (u : Positions v) :
    let x := P.originalDecoderSyndromeBasis node member (a,r)
    (x.1 ⟨g,Nat.zero_le _⟩).1 = a (decoderHData g) ∧
    (x.1 ⟨g,Nat.zero_le _⟩).2 u = packetBit (r ((P.originalDecoderFirstFreshPlace node member) (g,finProdFinEquiv u))) := by
  intro x
  exact ⟨rfl,relativePacketBasis_placed (P.originalDecoderFirstFreshPlace node member) r g u⟩

end CCZGlobalPreparationLayout

/-- Move the exact original live syndrome pads through the inverse
CNOT decoder before revealing any original Bell report. -/
theorem originalDecoderInverseCNOT_applyRegisterPads {v : ℕ} {Ref : Type*} (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v 42) (φ : RegisterBasis v 42 → Ref → ℂ) :
    runThreeBlockCnot outerDecoderGates (applyRegisterPads π keys φ) =
      applyRegisterPads π (runThreeBlockCnotKeys outerDecoderGates keys) (runThreeBlockCnot outerDecoderGates φ) := by
  rw [runThreeBlockCnot_eq_word,runThreeBlockCnot_eq_word,runThreeBlockCnotKeys_eq_word]
  exact addressedCipher_applyPads id (threeBlockCNOTWord outerDecoderGates) π keys φ

end QSampVerif.TriorthogonalCCZ
