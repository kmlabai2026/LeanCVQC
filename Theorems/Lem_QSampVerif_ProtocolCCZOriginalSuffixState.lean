import Theorems.Lem_QSampVerif_ProtocolCCZOriginalSuffixGeometry
import Theorems.Lem_QSampVerif_ProtocolCCZLiteralPrefix

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode NativeFixedTranscript

variable {v depth ambient : ℕ} {R T : NativeCCZRun v depth ambient}

private theorem optionRel_bind {α β : Type} {g : α → β → Prop} {l : Option α} {r : Option β}
    (hlr : Option.Rel g l r) (f : α → Option α) (q : β → Option β)
    (hStep : ∀ a b, l = some a → g a b → Option.Rel g (f a) (q b)) : Option.Rel g (l.bind f) (r.bind q) := by
  cases hlr with
  | none => exact Option.Rel.none
  | some hab => exact hStep _ _ rfl hab

/-- Replay the exact original options along a common raw suffix using any
locally preserved relation on their actual continuing controller states. -/
theorem stateAt_related (rel : NativeCCZKeyState v → NativeCCZKeyState v → Prop)
    (hHorizonPair : R.horizon = T.horizon) (offset cap start count : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (left right : Transcript) (hLeft : offset+(start+count) ≤ left.length)
    (hRight : offset+(start+count) ≤ right.length) (hHorizon : start+count ≤ R.horizon)
    (s t : NativeCCZKeyState v)
    (hs : R.stateAt split tracks offset cap (left.take (offset+start)) = some s)
    (ht : T.stateAt split tracks offset cap (right.take (offset+start)) = some t)
    (hp : rel s t)
    (hRaw : ∀ k, start ≤ k → k < start+count →
      ((((left[offset+k]?).map Prod.snd).getD []).take cap) = ((((right[offset+k]?).map Prod.snd).getD []).take cap))
    (hStep : ∀ k, start ≤ k → k < start+count → ∀ a b,
      R.stateAt split tracks offset cap (left.take (offset+k)) = some a → rel a b →
      ∀ raw, Option.Rel rel (R.advance split tracks k raw a) (T.advance split tracks k raw b)) :
    Option.Rel rel
      (R.stateAt split tracks offset cap (left.take (offset+(start+count))))
      (T.stateAt split tracks offset cap (right.take (offset+(start+count)))) := by
  induction count with
  | zero =>
    rw [Nat.add_zero,hs,ht]
    exact Option.Rel.some hp
  | succ n ih =>
    let k := start+n
    have hBound : k+1 ≤ R.horizon := by change start+n+1 ≤ _; omega
    have hl : offset+k+1 ≤ left.length := by unfold k; omega
    have hr : offset+k+1 ≤ right.length := by unfold k; omega
    have hPrev := ih (by omega) (by omega) (by omega) (fun j hj hj' => hRaw j hj (by omega))
      (fun j hj hj' a b ha hab => hStep j hj (by omega) a b ha hab)
    change Option.Rel _ (R.stateAt split tracks offset cap (left.take (offset+(k+1))))
      (T.stateAt split tracks offset cap (right.take (offset+(k+1))))
    rw [← Nat.add_assoc,R.stateAt_literal_next split tracks offset cap k left hl hBound,
      T.stateAt_literal_next split tracks offset cap k right hr (hHorizonPair ▸ hBound)]
    have he := hRaw k (by unfold k; omega) (by unfold k; omega)
    rw [← he]
    exact optionRel_bind hPrev _ _ fun a b ha hab =>
      hStep k (by unfold k; omega) (by unfold k; omega) a b ha hab _

namespace SuffixGeometryEq

variable (h : R.SuffixGeometryEq T)

include h in
/-- Starting from paired admitted original prefixes, any fixed original suffix replay
keeps the same guards and agrees on all subsequent effective pads. Additional target pad
slots may be included and are carried by the same relation. -/
theorem stateAt_on_scope {slots : Set ℕ} (offset cap start count : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (left right : Transcript) (hLeft : offset+(start+count) ≤ left.length)
    (hRight : offset+(start+count) ≤ right.length) (hHorizon : start+count ≤ R.horizon)
    (s t : NativeCCZKeyState v)
    (hs : R.stateAt split tracks offset cap (left.take (offset+start)) = some s)
    (ht : T.stateAt split tracks offset cap (right.take (offset+start)) = some t)
    (hp : CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback s t)
    (hRaw : ∀ k, start ≤ k → k < start+count →
      ((((left[offset+k]?).map Prod.snd).getD []).take cap) = ((((right[offset+k]?).map Prod.snd).getD []).take cap))
    (hScope : ∀ k, start ≤ k → k < start+count → ∀ a,
      R.stateAt split tracks offset cap (left.take (offset+k)) = some a → R.coversRoundPadSlots slots k a) :
    Option.Rel (CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback)
      (R.stateAt split tracks offset cap (left.take (offset+(start+count))))
      (T.stateAt split tracks offset cap (right.take (offset+(start+count)))) :=
  stateAt_related _ h.horizon offset cap start count split tracks left right hLeft hRight hHorizon
    s t hs ht hp hRaw (fun k hk hEnd a b ha hab raw =>
      h.advance_on_scope split tracks k raw a b hab (hScope k hk hEnd a ha))

include h in
/-- Every remaining original packet slot suffices for paired suffix replay. -/
theorem stateAt {slots : Set ℕ} (offset cap start count : ℕ) (hSlots : R.suffixPadSlots start ⊆ slots)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (left right : Transcript) (hLeft : offset+(start+count) ≤ left.length)
    (hRight : offset+(start+count) ≤ right.length) (hHorizon : start+count ≤ R.horizon)
    (s t : NativeCCZKeyState v)
    (hs : R.stateAt split tracks offset cap (left.take (offset+start)) = some s)
    (ht : T.stateAt split tracks offset cap (right.take (offset+start)) = some t)
    (hp : CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback s t)
    (hRaw : ∀ k, start ≤ k → k < start+count →
      ((((left[offset+k]?).map Prod.snd).getD []).take cap) = ((((right[offset+k]?).map Prod.snd).getD []).take cap)) :
    Option.Rel (CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback)
      (R.stateAt split tracks offset cap (left.take (offset+(start+count))))
      (T.stateAt split tracks offset cap (right.take (offset+(start+count)))) :=
  h.stateAt_on_scope offset cap start count split tracks left right hLeft hRight hHorizon s t hs ht hp hRaw
    (fun k hk _ a _ => R.suffixPadSlots_coversRound slots start k hk hSlots a)

end SuffixGeometryEq
end QSampVerif.TriorthogonalCCZ.NativeCCZRun
