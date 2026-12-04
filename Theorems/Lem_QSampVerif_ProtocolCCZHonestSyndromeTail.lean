import Theorems.Lem_QSampVerif_ProtocolCCZHonestStaticReplay

set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 4400000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- No original decoder input address is one of its newly prepared H packets. -/
theorem decoderInput_ne_fresh (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (j : Fin 42) (g : Fin 11) (b : Fin 2) :
    node.decoderInputPacket member j ≠ .inr (node,CCZNodeAuxPacket.decoderH g b) := by
  rw [← node.decoderWorkingPackets_zero member]
  intro he
  exact CCZNodeAuxPacket.decoderPacketAfter_ne_fresh_before (member node) g 0 (Nat.zero_le _)
    (finProdFinEquiv.symm j) b (congrArg Prod.snd (Sum.inr.inj he))

/-- The thirteen rounds following the fourteen injections accept exactly
the chosen strict syndrome and decoder path and expose its original
retained physical pad table. The prior control table is preserved. -/
theorem literalSyndromeTail_honest
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hDigits : ∀ k ∈ P.keys,k.length ≤ 2) (rawSyndrome rawClifford : Str) (rawH : Fin 11 → Str)
    (s : NativeCCZKeyState v) (hLen : s.pads.length = ambient) (keys : RegisterKeys v 78)
    (syndrome : SyndromeRegisters (Report v)) (hRawSyndrome : 36*(3*7^v) ≤ rawSyndrome.length)
    (hSyndrome : syndromeRawPackets (fun i => rawSyndrome.getD i.val false) = syndrome)
    (hAccept : zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys keys)) syndrome)
    (hRead : ∀ j, P.liveTreePad hDigits s (node.syndromePacket (cczStateMembers first s.verifierState) j) = keys j)
    (fresh : DecoderPairKeys v) (reports : Fin 11 → BellRecord v)
    (hRawH : ∀ g, 2*(3*7^v) ≤ (rawH g).length)
    (hReport : ∀ g, nativeBellRawPair (pairs := 1) (fun j => (rawH g).getD j.val false) 0 = reports g)
    (hFresh : ∀ (g : Fin 11) (b : Fin 2), P.liveTreePad hDigits s (.inr (node,CCZNodeAuxPacket.decoderH g b)) =
      if b = 0 then (fresh g).1 else (fresh g).2)
    (final : RegisterKeys v 42) (scalar : ℂ)
    (hDecode : decoderFramePrefix π fresh reports
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys keys))) 11 = some (final,scalar)) :
    ∃ q,
      ((P.roundAdvance split tracks node first π orders hDigits ⟨141,by decide⟩ rawSyndrome s).bind
        (P.roundAdvance split tracks node first π orders hDigits ⟨142,by decide⟩ rawClifford)).bind
        (fun t => P.literalDecoderReplayPrefix split tracks node first π orders hDigits rawH t 11) = some q ∧
      q.controls = s.controls ∧ q.pads.length = ambient ∧
      (∀ j, P.liveTreePad hDigits q (node.decoderWorkingPackets (cczStateMembers first q.verifierState) 11 j) = final j) ∧
      (∀ a, (∀ j, node.decoderInputPacket (cczStateMembers first s.verifierState) j ≠ a) →
        (∀ g, a ≠ .inr (node,CCZNodeAuxPacket.decoderH g 1)) →
        P.liveTreePad hDigits q a = P.liveTreePad hDigits s a) ∧
      ∃ (mid : NativeCCZKeyState v) (D : Fin 12 → NativeCCZKeyState v),
        P.roundAdvance split tracks node first π orders hDigits ⟨141,by decide⟩ rawSyndrome s = some mid ∧
        P.roundAdvance split tracks node first π orders hDigits ⟨142,by decide⟩ rawClifford mid = some (D 0) ∧
        D 11 = q ∧ mid.controls = s.controls ∧ (∀ d, (D d).controls = s.controls) ∧
        ∀ g : Fin 11, P.roundAdvance split tracks node first π orders hDigits
          ⟨143+g.val,by have := g.isLt; change 143+g.val < 154; omega⟩ (rawH g) (D g.castSucc) = some (D g.succ) := by
  obtain ⟨mid,hMid,hMidControl,hMidLength,hMidKeys,hMidAway⟩ :=
    P.roundAdvance_syndrome_honest split tracks node first π orders hDigits rawSyndrome s hLen keys syndrome
      hRawSyndrome hSyndrome hAccept hRead
  obtain ⟨ready,hReady,hReadyControl,hReadyLen,hReadyKeys,hReadyAway⟩ :=
    P.roundAdvance_outerDecoder_honest split tracks node first π orders hDigits rawClifford mid hMidLength
      (syndromeDataKeys (runSyndromeKeys keys)) hMidKeys
  have hFresh' (g : Fin 11) (b : Fin 2) :
      P.liveTreePad hDigits ready (.inr (node,CCZNodeAuxPacket.decoderH g b)) =
        if b = 0 then (fresh g).1 else (fresh g).2 := by
    rw [hReadyAway _ (fun j => decoderInput_ne_fresh node _ j g b),
      hMidAway _ (fun j => decoderInput_ne_fresh node _ j g b),hFresh]
  obtain ⟨finalState,hFinal,hFinalControl,hFinalLen,hFinalKeys,hFinalAway⟩ :=
    P.literalDecoderReplayPrefix_honest split tracks node first π orders hDigits rawH ready hReadyLen
      hRawH fresh reports hReport _ hReadyKeys hFresh' 11 (final,scalar) hDecode
  have hMembers : cczStateMembers (depth := depth) first mid.verifierState = cczStateMembers first s.verifierState := by
    unfold cczStateMembers NativeCCZVerifierState.member
    rw [show mid.verifierState.controls = s.verifierState.controls from hMidControl]
  refine ⟨finalState,?_,hFinalControl.trans (hReadyControl.trans hMidControl),hFinalLen,hFinalKeys,?_,?_⟩
  · rw [hMid]
    change ((P.roundAdvance split tracks node first π orders hDigits ⟨142,by decide⟩ rawClifford mid).bind
      (fun t => P.literalDecoderReplayPrefix split tracks node first π orders hDigits rawH t 11)) = _
    rw [hReady]
    exact hFinal
  · intro a hOutside hH
    rw [hFinalAway a (fun g _ => hH g),hReadyAway a,hMidAway a hOutside]
    rw [hMembers]
    exact hOutside
  · obtain ⟨D,hZero,hLast,hSteps,hControls⟩ := P.literalDecoderReplayPrefix_path split tracks node first π orders hDigits
      rawH ready finalState hFinal
    exact ⟨mid,D,hMid,hZero.symm ▸ hReady,hLast,hMidControl,
      fun d => (hControls d).trans (hReadyControl.trans hMidControl),hSteps⟩

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
