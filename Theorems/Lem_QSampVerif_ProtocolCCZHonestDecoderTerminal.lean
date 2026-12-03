import Theorems.Lem_QSampVerif_ProtocolCCZHonestDecoderReplay
import Theorems.Lem_QSampVerif_ProtocolTargetCCZRootPackets

set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 4400000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

private def decoderRound (g : Fin 11) : Fin cczDistillationNodeRounds :=
  ⟨143+g.val,by have := g.isLt; unfold cczDistillationNodeRounds; omega⟩

/-- Execute the literal eleven measurement commands through the same
typed state transition the original verifier applies to each reply. -/
def literalDecoderReplayPrefix
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hDigits : ∀ k ∈ P.keys,k.length ≤ 2) (raw : Fin 11 → Str) (s : NativeCCZKeyState v)
    (endAt : Fin 12) : Option (NativeCCZKeyState v) :=
  Fin.induction (some s) (fun g previous => previous.bind
    (P.roundAdvance split tracks node first π orders hDigits (decoderRound g) (raw g))) endAt

private theorem decoderH_group_of_eq {g j : Fin 11} {b c : Fin 2}
    (h : CCZNodeAuxPacket.decoderH g b = CCZNodeAuxPacket.decoderH j c) : g = j := by
  change CCZNodeAuxPacket.hadamard (CCZNodeAuxPacket.hadamardRoster (.inr g)) b =
    CCZNodeAuxPacket.hadamard (CCZNodeAuxPacket.hadamardRoster (.inr j)) c at h
  have hPair := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))
  exact Sum.inr.inj (CCZNodeAuxPacket.hadamardRoster.injective (congrArg Prod.fst hPair))

/-- An accepted honest mathematical decoder history reaches the same
literal private key table and preserves all not-yet-used endpoints. -/
theorem literalDecoderReplayPrefix_honest
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hDigits : ∀ k ∈ P.keys,k.length ≤ 2) (raw : Fin 11 → Str) (s : NativeCCZKeyState v)
    (hLen : s.pads.length = ambient) (hRaw : ∀ g, 2*(3*7^v) ≤ (raw g).length)
    (fresh : DecoderPairKeys v) (reports : Fin 11 → BellRecord v)
    (hReport : ∀ g, nativeBellRawPair (pairs := 1) (fun j => (raw g).getD j.val false) 0 = reports g)
    (k : RegisterKeys v 42)
    (hInitial : ∀ j, P.liveTreePad hDigits s
      (node.decoderWorkingPackets (cczStateMembers first s.verifierState) 0 j) = k j)
    (hFresh : ∀ (g : Fin 11) (b : Fin 2), P.liveTreePad hDigits s (.inr (node,CCZNodeAuxPacket.decoderH g b)) =
      if b = 0 then (fresh g).1 else (fresh g).2)
    (endAt : Fin 12) (z : RegisterKeys v 42 × ℂ)
    (hFrame : decoderFramePrefix π fresh reports k endAt = some z) :
    ∃ s', P.literalDecoderReplayPrefix split tracks node first π orders hDigits raw s endAt = some s' ∧
      s'.controls = s.controls ∧ s'.pads.length = ambient ∧
      (∀ j, P.liveTreePad hDigits s'
        (node.decoderWorkingPackets (cczStateMembers first s'.verifierState) endAt j) = z.1 j) ∧
      ∀ a, (∀ (g : Fin 11), g.val < endAt.val → a ≠ .inr (node,CCZNodeAuxPacket.decoderH g 1)) →
        P.liveTreePad hDigits s' a = P.liveTreePad hDigits s a := by
  induction endAt using Fin.induction generalizing z with
  | zero =>
      change some (k,1) = some z at hFrame
      obtain rfl := Option.some.inj hFrame
      exact ⟨s,rfl,rfl,hLen,hInitial,fun _ _ => rfl⟩
  | succ g ih =>
      rw [decoderFramePrefix,Fin.induction_succ] at hFrame
      change (decoderFramePrefix π fresh reports k g.castSucc).bind (decoderFrameStep π fresh reports g) = some z at hFrame
      cases he : decoderFramePrefix π fresh reports k g.castSucc with
      | none =>
          rw [he] at hFrame
          exact nomatch hFrame
      | some prev =>
          rw [he] at hFrame
          obtain ⟨mid,hMid,hControl,hMidLen,hWorking,hBefore⟩ := ih prev he
          have hUnopened (b : Fin 2) : P.liveTreePad hDigits mid (.inr (node,CCZNodeAuxPacket.decoderH g b)) =
              if b = 0 then (fresh g).1 else (fresh g).2 := by
            rw [hBefore _]
            · exact hFresh g b
            · intro j hj he'
              have hGroup := decoderH_group_of_eq (congrArg Prod.snd (Sum.inr.inj he'))
              exact (Nat.ne_of_lt hj) (congrArg Fin.val hGroup.symm)
          obtain ⟨next,hNext,hControls,hNextLen,hNextWork,hAfter⟩ :=
            P.roundAdvance_decoderH_honest split tracks node first π orders hDigits (decoderRound g) g
              (cczDistillationRoundAt_hadamard g) (raw g) mid hMidLen (hRaw g) fresh reports (hReport g) prev z
              hWorking hUnopened hFrame
          refine ⟨next,?_,hControls.trans hControl,hNextLen,hNextWork,?_⟩
          · rw [literalDecoderReplayPrefix,Fin.induction_succ]
            change (P.literalDecoderReplayPrefix split tracks node first π orders hDigits raw s g.castSucc).bind
              (P.roundAdvance split tracks node first π orders hDigits (decoderRound g) (raw g)) = _
            rw [hMid]
            exact hNext
          · intro a hUnchanged
            rw [hAfter _ (hUnchanged g (Nat.lt_succ_self g.val)),hBefore _]
            intro j hj
            exact hUnchanged j (Nat.lt_succ_of_lt hj)

theorem targetCCZRootPad_eq_liveTreePad (hDepth : 0 < depth) (first : ℕ)
    (s : NativeCCZKeyState v) (hDigits : ∀ k ∈ P.keys,k.length ≤ 2) (r : Fin 3) :
    s.live (targetCCZRootPlacement P hDepth first s) (targetCCZRootOrigin P hDepth first s hDigits) r =
      P.liveTreePad hDigits s ((cczTreeRoot hDepth).retainedPacket (cczStateMembers first s.verifierState) r) := rfl

/-- The final reply state gives the exact three pads of the retained
magic column consumed by the original native target gate. -/
theorem targetCCZRootPad_of_decoderBoundary (hDepth : 0 < depth) (first : ℕ)
    (s : NativeCCZKeyState v) (hDigits : ∀ k ∈ P.keys,k.length ≤ 2) (k : RegisterKeys v 42)
    (hWork : ∀ j, P.liveTreePad hDigits s ((cczTreeRoot hDepth).decoderWorkingPackets
      (cczStateMembers first s.verifierState) 11 j) = k j) :
    s.live (targetCCZRootPlacement P hDepth first s) (targetCCZRootOrigin P hDepth first s hDigits) =
      k ∘ firstCandidateAddress := by
  funext r
  rw [P.targetCCZRootPad_eq_liveTreePad,← (cczTreeRoot hDepth).decoderWorkingPackets_terminal]
  exact hWork (firstCandidateAddress r)

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
