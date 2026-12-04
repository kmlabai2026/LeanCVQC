import Theorems.Lem_QSampVerif_ProtocolCCZLiteralStaticDecoders
import Theorems.Lem_QSampVerif_ProtocolCCZHonestSyndromeTail

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection
open scoped Classical

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}

/-- Every accepted literal eleven-Bell decoder supplies a full strict
mathematical decoder history on exactly the original clipped records
and physical keys. Its final keys occupy the actual surviving slots. -/
theorem literalDecoderReplayPrefix_recoverFrame (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hDigits : ∀ k ∈ P.keys, k.length ≤ 2) (raw : Fin 11 → Str) (s t : NativeCCZKeyState v)
    (hLen : s.pads.length = ambient) (fresh : DecoderPairKeys v) (keys : RegisterKeys v 42)
    (hInitial : ∀ j, P.liveTreePad hDigits s
      (node.decoderWorkingPackets (cczStateMembers first s.verifierState) 0 j) = keys j)
    (hFresh : ∀ (g : Fin 11) (r : Fin 2), P.liveTreePad hDigits s (.inr (node,CCZNodeAuxPacket.decoderH g r)) =
      if r = 0 then (fresh g).1 else (fresh g).2)
    (hAccept : P.literalDecoderReplayPrefix split tracks node first π orders hDigits raw s 11 = some t) :
    let record (g : Fin 11) := nativeSingleBellRawEquiv v (fun j => (raw g).getD j.val false)
    (∀ g : Fin 11, 2*(3*7^v) ≤ (raw g).length) ∧
    ∃ z, decoderFramePrefix π fresh record keys 11 = some z ∧ t.controls = s.controls ∧
      (∀ j, P.liveTreePad hDigits t
        (node.decoderWorkingPackets (cczStateMembers first t.verifierState) 11 j) = z.1 j) ∧
      ∀ a, (∀ g : Fin 11, a ≠ .inr (node,CCZNodeAuxPacket.decoderH g 1)) →
        P.liveTreePad hDigits t a = P.liveTreePad hDigits s a := by
  intro record
  obtain ⟨state,hZero,hLast,hSteps,_⟩ :=
    P.literalDecoderReplayPrefix_path split tracks node first π orders hDigits raw s t hAccept
  let replay := P.literalDecoderReplayPrefix split tracks node first π orders hDigits raw s
  have hAt (j : Fin 12) : replay j = some (state j) := by
    induction j using Fin.induction with
    | zero => exact congrArg some hZero.symm
    | succ g ih =>
      unfold replay literalDecoderReplayPrefix
      rw [Fin.induction_succ]
      change (replay g.castSucc).bind _ = _
      rw [ih,Option.bind_some]
      exact hSteps g
  have hStrict (g : Fin 11) := (P.roundAdvance_decoderH_literal split tracks node first π orders hDigits
    g (raw g) (state g.castSucc) (state g.succ)).1 (hSteps g)
  have hWidth (g : Fin 11) : 2*(3*7^v) ≤ (raw g).length := (hStrict g).1
  have hReport (g : Fin 11) : nativeBellRawPair (pairs := 1) (fun j => (raw g).getD j.val false) 0 = record g := rfl
  have hAnalytic (j : Fin 12) : ∃ z, decoderFramePrefix π fresh record keys j = some z := by
    induction j using Fin.induction with
    | zero => exact ⟨(keys,1),rfl⟩
    | succ g ih =>
      obtain ⟨prev,hPrev⟩ := ih
      obtain ⟨mid,hMid,_,_,hWork,hOutside⟩ :=
        P.literalDecoderReplayPrefix_honest split tracks node first π orders hDigits raw s hLen hWidth
          fresh record hReport keys hInitial hFresh g.castSucc prev hPrev
      have hm : mid = state g.castSucc := Option.some.inj (hMid.symm.trans (hAt g.castSucc))
      subst mid
      let m : CCZPublicMembers depth := cczStateMembers first (state g.castSucc).verifierState
      let chart := P.typedPacketContext (cczDecoderHKeyPacket node m g) (cczDecoderHRecipient node g) hDigits
      have hRead0 : chart.readKeys (state g.castSucc) 0 = prev.1 (decoderHData g) := by
        rw [typedPacketContext_readKeys_at,cczDecoderHKeyPacket_zero]
        exact hWork (decoderHData g)
      have hRead1 : chart.readKeys (state g.castSucc) 1 = (fresh g).1 := by
        rw [typedPacketContext_readKeys_at,cczDecoderHKeyPacket_first,hOutside,hFresh,if_pos rfl]
        intro j hj he
        have hAddr : CCZNodeAuxPacket.decoderH g 0 = CCZNodeAuxPacket.decoderH j 1 :=
          congrArg Prod.snd (Sum.inr.inj he)
        have hPair := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hAddr)))
        exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd hPair)
      obtain ⟨b,hBell,_⟩ := (hStrict g).2
      change decodeBell v π (chart.readKeys (state g.castSucc) 0) (chart.readKeys (state g.castSucc) 1) (record g) = some b at hBell
      rw [hRead0,hRead1] at hBell
      unfold decoderFramePrefix
      rw [Fin.induction_succ]
      change ∃ z, (decoderFramePrefix π fresh record keys g.castSucc).bind (decoderFrameStep π fresh record g) = some z
      rw [hPrev,Option.bind_some]
      unfold decoderFrameStep
      simp only [hBell]
      exact ⟨_,rfl⟩
  obtain ⟨z,hFrame⟩ := hAnalytic 11
  obtain ⟨last,hReplay,hControls,_,hWorking,hOutside⟩ :=
    P.literalDecoderReplayPrefix_honest split tracks node first π orders hDigits raw s hLen hWidth fresh record
      hReport keys hInitial hFresh 11 z hFrame
  have hEq : last = t := Option.some.inj (hReplay.symm.trans hAccept)
  exact ⟨hWidth,z,hFrame,hEq ▸ hControls,hEq ▸ hWorking,fun a ha =>
    hEq ▸ hOutside a (fun g _ => ha g)⟩

/-- On any accepted original node suffix, the literal syndrome reply
and eleven decoder replies determine their exact strict mathematical
records and retained root keys. The middle Clifford accepts every raw
reply while applying its original pad-frame update. -/
theorem literalSyndromeTail_recoverFrame (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hDigits : ∀ k ∈ P.keys, k.length ≤ 2) (rawSyndrome rawClifford : Str) (rawH : Fin 11 → Str)
    (s t : NativeCCZKeyState v) (hLen : s.pads.length = ambient) (keys : RegisterKeys v 78)
    (hRead : ∀ j, P.liveTreePad hDigits s (node.syndromePacket (cczStateMembers first s.verifierState) j) = keys j)
    (fresh : DecoderPairKeys v)
    (hFresh : ∀ (g : Fin 11) (r : Fin 2), P.liveTreePad hDigits s (.inr (node,CCZNodeAuxPacket.decoderH g r)) =
      if r = 0 then (fresh g).1 else (fresh g).2)
    (hAccept : ((P.roundAdvance split tracks node first π orders hDigits ⟨141,by decide⟩ rawSyndrome s).bind
        (P.roundAdvance split tracks node first π orders hDigits ⟨142,by decide⟩ rawClifford)).bind
        (fun q => P.literalDecoderReplayPrefix split tracks node first π orders hDigits rawH q 11) = some t) :
    let syndrome := nativeSyndromeRawEquiv v (fun j => rawSyndrome.getD j.val false)
    let record (g : Fin 11) := nativeSingleBellRawEquiv v (fun j => (rawH g).getD j.val false)
    36*(3*7^v) ≤ rawSyndrome.length ∧ zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys keys)) syndrome ∧
      (∀ g : Fin 11, 2*(3*7^v) ≤ (rawH g).length) ∧
      ∃ z, decoderFramePrefix π fresh record
        (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys keys))) 11 = some z ∧
        t.controls = s.controls ∧
        (∀ j, P.liveTreePad hDigits t
          (node.decoderWorkingPackets (cczStateMembers first t.verifierState) 11 j) = z.1 j) ∧
        ∀ a, (∀ j, node.decoderInputPacket (cczStateMembers first s.verifierState) j ≠ a) →
          (∀ g, a ≠ .inr (node,CCZNodeAuxPacket.decoderH g 1)) →
          P.liveTreePad hDigits t a = P.liveTreePad hDigits s a := by
  intro syndrome record
  obtain ⟨ready,hReady,hDecoder⟩ := Option.bind_eq_some_iff.mp hAccept
  obtain ⟨mid,hMid,hClifford⟩ := Option.bind_eq_some_iff.mp hReady
  let m : CCZPublicMembers depth := cczStateMembers first s.verifierState
  let chart := P.typedPacketContext (node.syndromePacket m) (node.decoderInputPacket m) hDigits
  have hKeys : chart.readKeys s = keys := funext hRead
  obtain ⟨hWidth,hSyndrome,_⟩ :=
    (P.roundAdvance_syndrome_literal split tracks node first π orders hDigits rawSyndrome s mid).1 hMid
  change zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys (chart.readKeys s))) syndrome at hSyndrome
  rw [hKeys] at hSyndrome
  obtain ⟨mid',hMid',hMidControl,hMidLen,hMidKeys,hMidAway⟩ :=
    P.roundAdvance_syndrome_honest split tracks node first π orders hDigits rawSyndrome s hLen keys syndrome
      hWidth rfl hSyndrome hRead
  have hm : mid' = mid := Option.some.inj (hMid'.symm.trans hMid)
  subst mid'
  obtain ⟨ready',hReady',hReadyControl,hReadyLen,hReadyKeys,hReadyAway⟩ :=
    P.roundAdvance_outerDecoder_honest split tracks node first π orders hDigits rawClifford mid hMidLen
      (syndromeDataKeys (runSyndromeKeys keys)) hMidKeys
  have hr : ready' = ready := Option.some.inj (hReady'.symm.trans hClifford)
  subst ready'
  have hFresh' (g : Fin 11) (r : Fin 2) : P.liveTreePad hDigits ready (.inr (node,CCZNodeAuxPacket.decoderH g r)) =
      if r = 0 then (fresh g).1 else (fresh g).2 := by
    rw [hReadyAway _ (fun j => decoderInput_ne_fresh node _ j g r),
      hMidAway _ (fun j => decoderInput_ne_fresh node _ j g r),hFresh]
  obtain ⟨hWidths,z,hFrame,hControl,hFinal,hDecoderAway⟩ := P.literalDecoderReplayPrefix_recoverFrame split tracks node first π orders
    hDigits rawH ready t hReadyLen fresh _ hReadyKeys hFresh' hDecoder
  refine ⟨hWidth,hSyndrome,hWidths,z,hFrame,hControl.trans (hReadyControl.trans hMidControl),hFinal,?_⟩
  intro a hOutside hH
  have hMembers : cczStateMembers (depth := depth) first mid.verifierState = cczStateMembers first s.verifierState := by
    unfold cczStateMembers NativeCCZVerifierState.member
    rw [show mid.verifierState.controls = s.verifierState.controls from hMidControl]
  rw [hDecoderAway a hH,hReadyAway a,hMidAway a hOutside]
  rw [hMembers]
  exact hOutside

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
