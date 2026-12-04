import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderLiteral
import Theorems.Lem_QSampVerif_CCZNativeTreeDecoderMass
import Theorems.Lem_QSampVerif_ProtocolCCZLiteralDecoderReverse

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical

/-- A successful original decoder frame gives strict Bell labels on
the exact original independent input pads of all eleven measurements. -/
theorem decoderFramePrefix_decodeAll {v : ℕ} (π : Equiv.Perm (Positions v)) (fresh : DecoderPairKeys v)
    (raw : Fin 11 → BellRecord v) (keys : RegisterKeys v 42) (z : RegisterKeys v 42 × ℂ)
    (h : decoderFramePrefix π fresh raw keys 11 = some z) :
    ∃ decoded : Fin 11 → BellLabel, ∀ g, decodeBell v π (keys (decoderHData g)) (fresh g).1 (raw g) = some (decoded g) := by
  let replay := decoderFramePrefix π fresh raw keys
  have next (g : Fin 11) : replay g.succ = (replay g.castSucc).bind (decoderFrameStep π fresh raw g) := by
    unfold replay decoderFramePrefix
    rw [Fin.induction_succ]
  have hAt (j : Fin 12) : ∃ q, replay j = some q := by
    induction j using Fin.reverseInduction with
    | last => exact ⟨z,h⟩
    | cast g ih =>
      obtain ⟨q,hq⟩ := ih
      rw [next] at hq
      exact ⟨(Option.bind_eq_some_iff.mp hq).choose,(Option.bind_eq_some_iff.mp hq).choose_spec.1⟩
  have accepted (g : Fin 11) : ∃ b, decodeBell v π (keys (decoderHData g)) (fresh g).1 (raw g) = some b := by
    obtain ⟨q,hq⟩ := hAt g.succ
    rw [next] at hq
    obtain ⟨p,hp,hStep⟩ := Option.bind_eq_some_iff.mp hq
    have hData : p.1 (decoderHData g) = keys (decoderHData g) := decoderFramePrefix_pending π fresh raw keys g.castSucc p hp g le_rfl
    unfold decoderFrameStep at hStep
    dsimp only at hStep
    rw [hData] at hStep
    exact ⟨(Option.bind_eq_some_iff.mp hStep).choose,(Option.bind_eq_some_iff.mp hStep).choose_spec.1⟩
  choose decoded hDecoded using accepted
  exact ⟨decoded,hDecoded⟩

/-- Every real accepted original decoder tail realizes exactly a
strict native Bell word path on the original initial data and fresh
input pads, keeping the decoder's actual final authenticated outputs. -/
theorem CCZGlobalPreparationLayout.literalDecoderReplay_passesOriginal {v depth ambient : ℕ}
    {before after : List PreparationTreeKind} (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth) (first : ℕ)
    (π : Equiv.Perm (Positions v)) (orders : List Bool) (digits : ∀ w ∈ P.keys, w.length ≤ 2)
    (cap : ℕ) (F : NativePacketPathFields ambient) (s t : NativeCCZKeyState v) (hLen : s.pads.length = ambient)
    (keys : RegisterKeys v 42) (fresh : DecoderPairKeys v)
    (hInput : ∀ j, P.liveTreePad digits s (node.decoderWorkingPackets (cczStateMembers first s.verifierState) 0 j) = keys j)
    (hFresh : ∀ (g : Fin 11) (r : Fin 2), P.liveTreePad digits s (.inr (node,CCZNodeAuxPacket.decoderH g r)) =
      if r = 0 then (fresh g).1 else (fresh g).2)
    (hAccepted : P.literalDecoderReplayPrefix split tracks node first π orders digits
      (fun g => (List.ofFn (F.raw g)).take cap) s 11 = some t) :
    let p (g : Fin 11) := (keys (decoderHData g),(fresh g).1)
    let raw (g : Fin 11) := originalDecoderClippedBell v cap (F.raw g)
    ∃ (decoded : Fin 11 → BellLabel) (z : RegisterKeys v 42 × ℂ),
      (originalDecoderLiteralReadPath cap F π decoded).passes 0 11 (originalDecoderPadTape v p) ∧
      decoderFramePrefix π fresh raw keys 11 = some z ∧ t.controls = s.controls ∧
      ∀ j, P.liveTreePad digits t (node.decoderWorkingPackets (cczStateMembers first t.verifierState) 11 j) = z.1 j := by
  intro p raw
  obtain ⟨hWidth,z,hFrame,hControl,hKept,_⟩ := P.literalDecoderReplayPrefix_recoverFrame split tracks node first π orders
    digits (fun g => (List.ofFn (F.raw g)).take cap) s t hLen fresh keys hInput hFresh hAccepted
  obtain ⟨decoded,hDecoded⟩ := decoderFramePrefix_decodeAll π fresh raw keys z hFrame
  refine ⟨decoded,z,?_,hFrame,hControl,hKept⟩
  apply (originalDecoderLiteralReadPath_passes cap F π decoded p).2
  exact fun g => ⟨hWidth g,hDecoded g⟩

end QSampVerif.TriorthogonalCCZ
