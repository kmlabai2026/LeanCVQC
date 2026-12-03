import Theorems.Lem_QSampVerif_ProtocolCCZHonestDecoderTerminal

set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 4200000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

private theorem typedPacketContext_applyPatch_some {reads writes : ℕ}
    (read : Fin reads ↪ CCZTreePacket depth) (write : Fin writes ↪ CCZTreePacket depth)
    (hDigits : ∀ k ∈ P.keys,k.length ≤ 2) (s : NativeCCZKeyState v)
    (hLen : s.pads.length = ambient) (keys : RegisterKeys v writes) :
    ∃ s', (P.typedPacketContext read write hDigits).applyPatch s (some keys) = some s' ∧
      s'.controls = s.controls ∧ s'.pads.length = ambient ∧
      (∀ r, P.liveTreePad hDigits s' (write r) = keys r) ∧
      ∀ a, (∀ r, write r ≠ a) → P.liveTreePad hDigits s' a = P.liveTreePad hDigits s a := by
  let chart := P.typedPacketContext read write hDigits
  let s' := s.writePads (packetKeyAddress chart.write (by positivity)) keys
  exact ⟨s',rfl,rfl,(s.writePads_length _ _).trans hLen,
    P.packetPatch_liveTreePad write hDigits s keys hLen,
    P.packetPatch_liveTreePad_away write hDigits s keys hLen⟩

/-- The original outer encoder changes only the keys of its 42
independently prepared inputs, by the exact three-block Clifford action. -/
theorem roundAdvance_outerEncoder_honest
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hDigits : ∀ k ∈ P.keys,k.length ≤ 2) (raw : Str) (s : NativeCCZKeyState v)
    (hLen : s.pads.length = ambient) (keys : RegisterKeys v 42)
    (hRead : ∀ j, P.liveTreePad hDigits s (cczEncoderPacket node j) = keys j) :
    ∃ s', P.roundAdvance split tracks node first π orders hDigits ⟨0,by decide⟩ raw s = some s' ∧
      s'.controls = s.controls ∧ s'.pads.length = ambient ∧
      (∀ j, P.liveTreePad hDigits s' (cczEncoderPacket node j) = runThreeBlockCnotKeys outerEncoderGates keys j) ∧
      ∀ a, (∀ j, cczEncoderPacket node j ≠ a) → P.liveTreePad hDigits s' a = P.liveTreePad hDigits s a := by
  let q := cczEncoderPacket node
  let chart := P.typedPacketContext q q hDigits
  have he : chart.readKeys s = keys := funext hRead
  obtain ⟨out,hOut,hControls,hSize,hFrames,hAway⟩ := P.typedPacketContext_applyPatch_some q q hDigits s hLen
    (runThreeBlockCnotKeys outerEncoderGates keys)
  refine ⟨out,?_,hControls,hSize,hFrames,hAway⟩
  unfold roundAdvance
  rw [cczDistillationRoundAt_encoder]
  change chart.applyPatch s (some (runThreeBlockCnotKeys outerEncoderGates (chart.readKeys s))) = _
  rw [he]
  exact hOut

/-- The live syndrome reply is accepted on the original zero-syndrome
report, reads all 78 actual keys, and updates the 42 unmeasured packets. -/
theorem roundAdvance_syndrome_honest
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hDigits : ∀ k ∈ P.keys,k.length ≤ 2) (raw : Str) (s : NativeCCZKeyState v)
    (hLen : s.pads.length = ambient) (keys : RegisterKeys v 78)
    (outcome : SyndromeRegisters (Report v)) (hRaw : 36*(3*7^v) ≤ raw.length)
    (hReport : syndromeRawPackets (fun i => raw.getD i.val false) = outcome)
    (hAccept : zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys keys)) outcome)
    (hRead : ∀ j, P.liveTreePad hDigits s (node.syndromePacket (cczStateMembers first s.verifierState) j) = keys j) :
    ∃ s', P.roundAdvance split tracks node first π orders hDigits ⟨141,by decide⟩ raw s = some s' ∧
      s'.controls = s.controls ∧ s'.pads.length = ambient ∧
      (∀ j, P.liveTreePad hDigits s' (node.decoderInputPacket (cczStateMembers first s'.verifierState) j) =
        syndromeDataKeys (runSyndromeKeys keys) j) ∧
      ∀ a, (∀ j, node.decoderInputPacket (cczStateMembers first s.verifierState) j ≠ a) →
        P.liveTreePad hDigits s' a = P.liveTreePad hDigits s a := by
  let member : CCZPublicMembers depth := cczStateMembers first s.verifierState
  let chart := P.typedPacketContext (node.syndromePacket member) (node.decoderInputPacket member) hDigits
  have he : chart.readKeys s = keys := funext hRead
  obtain ⟨out,hOut,hControls,hSize,hFrames,hAway⟩ := P.typedPacketContext_applyPatch_some
    (node.syndromePacket member) (node.decoderInputPacket member) hDigits s hLen (syndromeDataKeys (runSyndromeKeys keys))
  have hMember : cczStateMembers (depth := depth) first out.verifierState = member := by
    unfold cczStateMembers member NativeCCZVerifierState.member
    rw [show out.verifierState.controls = s.verifierState.controls from hControls]
    rfl
  refine ⟨out,?_,hControls,hSize,fun j => ?_,hAway⟩
  · unfold roundAdvance
    rw [cczDistillationRoundAt_syndrome]
    change chart.applyPatch s (nativeCCZAuthenticatedSyndromeKeys π (chart.readKeys s) raw) = _
    rw [he]
    unfold nativeCCZAuthenticatedSyndromeKeys
    rw [hReport,if_pos ⟨hRaw,hAccept⟩]
    exact hOut
  · rw [hMember]
    exact hFrames j

/-- The actual outer inverse decoder starts the eleven H reads at the
analytical three-block key frame, preserving all fresh recipient keys. -/
theorem roundAdvance_outerDecoder_honest
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hDigits : ∀ k ∈ P.keys,k.length ≤ 2) (raw : Str) (s : NativeCCZKeyState v)
    (hLen : s.pads.length = ambient) (keys : RegisterKeys v 42)
    (hRead : ∀ j, P.liveTreePad hDigits s (node.decoderInputPacket (cczStateMembers first s.verifierState) j) = keys j) :
    ∃ s', P.roundAdvance split tracks node first π orders hDigits ⟨142,by decide⟩ raw s = some s' ∧
      s'.controls = s.controls ∧ s'.pads.length = ambient ∧
      (∀ j, P.liveTreePad hDigits s' (node.decoderWorkingPackets (cczStateMembers first s'.verifierState) 0 j) =
        runThreeBlockCnotKeys outerDecoderGates keys j) ∧
      ∀ a, (∀ j, node.decoderInputPacket (cczStateMembers first s.verifierState) j ≠ a) →
        P.liveTreePad hDigits s' a = P.liveTreePad hDigits s a := by
  let member : CCZPublicMembers depth := cczStateMembers first s.verifierState
  let q := node.decoderInputPacket member
  let chart := P.typedPacketContext q q hDigits
  have he : chart.readKeys s = keys := funext hRead
  obtain ⟨out,hOut,hControls,hSize,hFrames,hAway⟩ := P.typedPacketContext_applyPatch_some q q hDigits s hLen
    (runThreeBlockCnotKeys outerDecoderGates keys)
  have hMember : cczStateMembers (depth := depth) first out.verifierState = member := by
    unfold cczStateMembers member NativeCCZVerifierState.member
    rw [show out.verifierState.controls = s.verifierState.controls from hControls]
    rfl
  refine ⟨out,?_,hControls,hSize,fun j => ?_,hAway⟩
  · unfold roundAdvance
    rw [cczDistillationRoundAt_decoder]
    change chart.applyPatch s (some (runThreeBlockCnotKeys outerDecoderGates (chart.readKeys s))) = _
    rw [he]
    exact hOut
  · rw [hMember,node.decoderWorkingPackets_zero]
    exact hFrames j

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
