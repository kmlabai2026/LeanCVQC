import Theorems.Lem_QSampVerif_CCZNativeUseRelativeRoles
import Theorems.Lem_QSampVerif_ProtocolCCZHonestDecoderReplay
import Theorems.Lem_QSampVerif_ProtocolCCZUsePadAgreement
import Theorems.Lem_QSampVerif_ProtocolTargetCCZBankKeys
import Theorems.Lem_QSampVerif_HNQuestionDecoding

set_option autoImplicit false
set_option maxRecDepth 10300
set_option maxHeartbeats 3300000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

private theorem distillationKeyRecords_injective : Function.Injective distillationKeyRecords := by
  unfold distillationKeyRecords
  apply Function.Injective.comp HNTest.tup_inj
  apply List.map_injective_iff.mpr
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have he := HNTest.tup_inj h
  change [a,tup b] = [c,tup d] at he
  simp only [List.cons.injEq,and_true] at he
  exact Prod.ext he.1 (HNTest.tup_inj he.2)

/-- Embed the abstract six live arguments and the reindexed genuine
auxiliary bank in the exact original physical subbank. -/
def relativeUseGeometryPlace (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) :
    (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient :=
  (((targetCCZLocalBank.symm.trans useBankPacketIndex).toEmbedding).prodMap (Function.Embedding.refl _)).trans
    (P.useBankPlace node member i)

theorem relativeUseGeometryPlace_apply (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (p : Fin 6 ⊕ TargetCCZAuxPacket) (j : Fin (3*7^v)) :
    P.relativeUseGeometryPlace node member i (p,j) =
      P.place (node.resolveUseAddress member i (nodeUseRelativeRole i p),j) := by
  change P.useBankPlace node member i (useBankPacketIndex (targetCCZLocalBank.symm p),j) = _
  rw [P.useBankPlace_packet]
  rcases p with r | p
  · rfl
  · cases p <;> rfl

/-- The shared verifier geometry consumes exactly the original prepared
packets and their original key origins. The incoming values are the
already-live pads at the six native physical addresses. -/
theorem relativeUseGeometry_exists (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14)
    (hDigits : ∀ w ∈ P.keys, w.length ≤ 2) (keys : RegisterKeys v 6) :
    let place := P.relativeUseGeometryPlace node member i
    let incoming (r : Fin 6) := targetLivePacket (fun j => place (.inl r,j)) (keys r)
    ∃ (R : TargetCCZAuxiliaryBank v 0 depth (P.relativeUseRoster node i))
      (G : TargetCCZInjectionGeometry R incoming ambient)
      (origin : Fin 6 → NativeRosterKeyOrigin v (P.relativeUseRoster node i)),
      G.place = place ∧ ∀ p : Fin 6 ⊕ TargetCCZAuxPacket,
        nativeCCZFallbackPad (Sum.elim origin R.keyOrigin p) =
          P.originalPacketPad (node.resolveUseAddress member i (nodeUseRelativeRole i p)) hDigits := by
  intro place incoming
  obtain ⟨R,hR⟩ := P.relativeUseAuxBank_physical node i hDigits
  let pad (p : TargetCCZAuxPacket) := P.originalPacketPad (.inr (node,nodeUseAuxAddress i p)) hDigits
  let G : TargetCCZInjectionGeometry R incoming ambient :=
    { place := place
      initialKey := Sum.elim (fun r => nativePacketKey (keys r)) (fun p => nativePacketKey (pad p))
      recordAt := fun p => by
        cases p with
        | inl r => rfl
        | inr p =>
          rw [show Sum.elim incoming R.packet (.inr p) = R.packet p from rfl,hR]
          refine congrArg (fun f => targetLivePacket f (pad p)) (funext fun j => ?_)
          exact (P.relativeUseGeometryPlace_apply node member i (.inr p) j).symm }
  let origin (r : Fin 6) := P.relativeUseIncomingOrigin node i (P.originalPacketKey (node.useInputPacket member i r) hDigits)
  refine ⟨R,G,origin,rfl,?_⟩
  intro p
  cases p with
  | inl r => rfl
  | inr p =>
    have h := P.relativeUseRoster_at node i p
    have ho := R.original p
    rw [List.getElem?_eq_getElem (by simpa only [Nat.zero_add] using R.jobFits p),Option.some.injEq] at h
    have hf : p.jobOffset < (P.relativeUseRoster node i).length := by simpa only [Nat.zero_add] using R.jobFits p
    have ho' : (P.relativeUseRoster node i)[p.jobOffset]'hf = distillationKeyRecords (R.keyOrigin p).bank := by
      simpa only [TargetCCZAuxiliaryBank.keyOrigin,Nat.zero_add] using ho
    have he : (R.keyOrigin p).bank = (P.relativeUseLeaf node i p).distillationBank P.keys :=
      distillationKeyRecords_injective (ho'.symm.trans h)
    change nativePreparedPacketKeys p.kind v (R.keyOrigin p).bank 0 depth p.row = pad p
    rw [he,P.relativeUseLeaf_pad node i p hDigits]

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
