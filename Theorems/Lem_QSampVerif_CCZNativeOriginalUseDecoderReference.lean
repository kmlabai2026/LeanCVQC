import Theorems.Lem_QSampVerif_CCZNativeOriginalUseSyndromeInput
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderActualCleanInput

set_option autoImplicit false
set_option maxHeartbeats 1880000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix

private theorem relativePacketBasis_unused {v roles : ℕ} {A : Type*}
    (place : Fin roles × Fin (3*7^v) ↪ A) (r : A → Bool)
    (j : {i : A // i ∉ Set.range place}) :
    (relativePacketBasis place r).2 j = r j.val := rfl

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev LowerWires (v : ℕ) := Fin (14*6) × Fin (3*7^v)

/-- Each carried lower endpoint is disjoint from both endpoints of
every original decoder H resource. -/
theorem originalUseLowerWire_ne_decoderFresh (p : LowerWires v)
    (g : Fin 11) (s : Fin 2) (j : Fin (3*7^v)) :
    (P.originalUseLowerPlace node member p).val ≠ P.place (.inr (node,CCZNodeAuxPacket.decoderH g s),j) := by
  intro h
  have hh := P.place.injective h
  have he : originalUseLowerPacket node member (finProdFinEquiv.symm p.1) = .inr (node,CCZNodeAuxPacket.decoderH g s) :=
    congrArg Prod.fst hh
  have he' := congrArg Prod.snd (Sum.inr.inj he)
  have h' := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj he'))
  cases h'

private theorem originalUseLowerWire_outsideDecoderFirst (p : LowerWires v) :
    P.originalUseLowerPlace node member p ∉ Set.range (P.originalDecoderFirstFreshPlace node member) := by
  rintro ⟨⟨g,j⟩,h⟩
  exact P.originalUseLowerWire_ne_decoderFresh node member p g 0 j (congrArg Subtype.val h.symm)

private noncomputable def originalUseLowerBeforeDecoderSecond (p : LowerWires v) :
    {j : {i : Fin ambient // i ∉ Set.range (P.syndromePlace node member)} //
      j ∉ Set.range (P.originalDecoderFirstFreshPlace node member)} :=
  ⟨P.originalUseLowerPlace node member p,P.originalUseLowerWire_outsideDecoderFirst node member p⟩

private theorem originalUseLowerWire_outsideDecoderSecond (p : LowerWires v) :
    P.originalUseLowerBeforeDecoderSecond node member p ∉ Set.range (P.originalDecoderSecondFreshPlace node member) := by
  rintro ⟨⟨g,j⟩,h⟩
  exact P.originalUseLowerWire_ne_decoderFresh node member p g 1 j (congrArg (Subtype.val ∘ Subtype.val) h.symm)

/-- Every original lower endpoint is still carried in the decoder's
external reference, with both endpoints of each fresh decoder H pair
separated out. -/
noncomputable def originalUseLowerDecoderWire (p : LowerWires v) :
    {j // j ∉ Set.range (P.originalDecoderSecondFreshPlace node member)} :=
  ⟨P.originalUseLowerBeforeDecoderSecond node member p,P.originalUseLowerWire_outsideDecoderSecond node member p⟩

/-- The same original lower report through the full original decoder
input chart. No lower coordinate is identified with a fresh H pair. -/
noncomputable def originalUseDecoderLowerBank
    (r : P.OriginalDecoderExternalReference node member) : Fin 14 → RegisterBasis v 6 :=
  fun i t p => packetBit (r (P.originalUseLowerDecoderWire node member
    (finProdFinEquiv (i,t),finProdFinEquiv p)))

theorem originalUseDecoderLowerBank_syndrome
    (a : RegisterBasis v 42) (r : AmbientPacketReference (P.syndromePlace node member)) :
    P.originalUseDecoderLowerBank node member (P.originalDecoderFullInputBasis node member (a,r)).2.2.2 =
      P.originalUseSyndromeLowerBank node member r := by
  funext i t p
  let z : Fin (14*6) × Fin (3*7^v) := (finProdFinEquiv (i,t),finProdFinEquiv p)
  let P₁ := P.originalDecoderFirstFreshPlace node member
  let P₂ := P.originalDecoderSecondFreshPlace node member
  let d := (relativePacketBasis P₁ r).2
  let j := P.originalUseLowerDecoderWire node member z
  change packetBit ((relativePacketBasis P₂ d).2 j) =
    (relativePacketBasis (P.originalUseLowerPlace node member) r).1 z.1 p
  rw [relativePacketBasis_unused,relativePacketBasis_placed]
  change packetBit ((relativePacketBasis P₁ r).2 j.val) = _
  rw [relativePacketBasis_unused]
  rfl

/-- An arbitrary coherent coefficient on the previously retained lower
packets passes through the fresh original H preparation on the same
reference. In particular, it can be the complete one-bad syndrome
Fourier coefficient. -/
theorem originalDecoderSyndromeFreshInput_lowerCoeff (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    (η : P.OriginalDecoderExternalReference node member → ℂ) (f : (Fin 14 → RegisterBasis v 6) → ℂ)
    (r : AmbientPacketReference (P.syndromePlace node member)) :
    f (P.originalUseSyndromeLowerBank node member r) *
      P.originalDecoderSyndromeFreshInput node member π keys η r =
      P.originalDecoderSyndromeFreshInput node member π keys
        (fun t => f (P.originalUseDecoderLowerBank node member t) * η t) r := by
  unfold originalDecoderSyndromeFreshInput
  dsimp only
  rw [P.originalUseDecoderLowerBank_syndrome,mul_assoc]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
