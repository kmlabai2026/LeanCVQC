import Theorems.Lem_QSampVerif_ProtocolCCZTypedNodeReplay
import Theorems.Lem_QSampVerif_CCZNativeTreePreparedAux
import Theorems.Lem_QSampVerif_CCZNativeHonestDecoderOutput

set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 4200000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The actual currently stored pad on an original packet address, with
its originally replayed leaf or root pad as the fallback. -/
def liveTreePad (hDigits : ∀ k ∈ P.keys,k.length ≤ 2) (s : NativeCCZKeyState v)
    (a : CCZTreePacket depth) : Pad (Positions v) :=
  (s.pads[(P.place (a,⟨0,by positivity⟩)).val]?.getD none).getD (P.originalPacketPad a hDigits)

theorem typedPacketContext_readKeys_at {reads writes : ℕ} (read : Fin reads ↪ CCZTreePacket depth)
    (write : Fin writes ↪ CCZTreePacket depth) (hDigits : ∀ k ∈ P.keys,k.length ≤ 2)
    (s : NativeCCZKeyState v) (r : Fin reads) :
    (P.typedPacketContext read write hDigits).readKeys s r = P.liveTreePad hDigits s (read r) := rfl

theorem typedPacketContext_writeKeys_at {reads writes : ℕ} (read : Fin reads ↪ CCZTreePacket depth)
    (write : Fin writes ↪ CCZTreePacket depth) (hDigits : ∀ k ∈ P.keys,k.length ≤ 2)
    (s : NativeCCZKeyState v) (r : Fin writes) :
    (P.typedPacketContext read write hDigits).writeKeys s r = P.liveTreePad hDigits s (write r) := rfl

theorem packetPatch_liveTreePad {writes : ℕ} (write : Fin writes ↪ CCZTreePacket depth)
    (hDigits : ∀ k ∈ P.keys,k.length ≤ 2) (s : NativeCCZKeyState v)
    (keys : RegisterKeys v writes) (hLen : s.pads.length = ambient) (r : Fin writes) :
    let chart := P.typedPacketContext write write hDigits
    let s' := s.writePads (packetKeyAddress chart.write (by positivity)) keys
    P.liveTreePad hDigits s' (write r) = keys r := by
  intro chart s'
  change s'.live chart.write chart.writeOrigin r = _
  exact s.writePads_live _ _ keys hLen r

theorem packetPatch_liveTreePad_away {writes : ℕ} (write : Fin writes ↪ CCZTreePacket depth)
    (hDigits : ∀ k ∈ P.keys,k.length ≤ 2) (s : NativeCCZKeyState v)
    (keys : RegisterKeys v writes) (hLen : s.pads.length = ambient) (a : CCZTreePacket depth)
    (hAway : ∀ r, write r ≠ a) :
    let chart := P.typedPacketContext write write hDigits
    let s' := s.writePads (packetKeyAddress chart.write (by positivity)) keys
    P.liveTreePad hDigits s' a = P.liveTreePad hDigits s a := by
  intro chart s'
  let singleton : Fin 1 ↪ CCZTreePacket depth := ⟨fun _ => a,fun _ _ _ => Subsingleton.elim ..⟩
  let read := P.typedPacketContext singleton singleton hDigits
  change s'.live read.read read.readOrigin 0 = s.live read.read read.readOrigin 0
  apply s.writePads_live_away _ _ _ keys hLen 0
  intro r h
  apply hAway r
  exact congrArg Prod.fst (P.place.injective (Fin.ext h))

/-- The source of the decoder Bell read is its currently addressed data packet. -/
theorem cczDecoderHKeyPacket_zero (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (g : Fin 11) :
    cczDecoderHKeyPacket node member g 0 =
      node.decoderWorkingPackets member (g.castAdd 1) (decoderHData g) := by
  unfold decoderHData
  rw [node.decoderWorkingPackets_Bell_data member g]
  rfl

/-- The other input of the decoder Bell read is its original prepared H packet. -/
theorem cczDecoderHKeyPacket_first (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (g : Fin 11) :
    cczDecoderHKeyPacket node member g 1 = .inr (node,CCZNodeAuxPacket.decoderH g 0) := by
  change Sum.inr (node,(cczDecoderBellPacketChoice g 1).selected (member node)) = _
  rw [cczDecoderBellPacketChoice_first]

/-- Each literal decoder-H verifier transition accepts exactly the
specified strict honest Bell branch and updates the next live placement
to that branch's mathematical decoder frame. -/
theorem roundAdvance_decoderH_honest
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hDigits : ∀ k ∈ P.keys,k.length ≤ 2) (k : Fin cczDistillationNodeRounds) (g : Fin 11)
    (hRound : cczDistillationRoundAt k = .decoderH g) (raw : Str) (s : NativeCCZKeyState v)
    (hLen : s.pads.length = ambient) (hRaw : 2*(3*7^v) ≤ raw.length)
    (fresh : DecoderPairKeys v) (reports : Fin 11 → BellRecord v)
    (hReport : nativeBellRawPair (pairs := 1) (fun j => raw.getD j.val false) 0 = reports g)
    (p z : RegisterKeys v 42 × ℂ)
    (hWorking : ∀ j, P.liveTreePad hDigits s
      (node.decoderWorkingPackets (cczStateMembers first s.verifierState) (g.castAdd 1) j) = p.1 j)
    (hFresh : ∀ b : Fin 2, P.liveTreePad hDigits s (.inr (node,CCZNodeAuxPacket.decoderH g b)) =
      if b = 0 then (fresh g).1 else (fresh g).2)
    (hStep : decoderFrameStep π fresh reports g p = some z) :
    ∃ s', P.roundAdvance split tracks node first π orders hDigits k raw s = some s' ∧
      s'.controls = s.controls ∧ s'.pads.length = ambient ∧
      (∀ j, P.liveTreePad hDigits s'
        (node.decoderWorkingPackets (cczStateMembers first s'.verifierState) g.succ j) = z.1 j) ∧
      ∀ a, a ≠ .inr (node,CCZNodeAuxPacket.decoderH g 1) →
        P.liveTreePad hDigits s' a = P.liveTreePad hDigits s a := by
  let member : CCZPublicMembers depth := cczStateMembers first s.verifierState
  let write := cczDecoderHRecipient node g
  let chart := P.typedPacketContext (cczDecoderHKeyPacket node member g) write hDigits
  have hRead0 : chart.readKeys s 0 = p.1 (decoderHData g) := by
    rw [typedPacketContext_readKeys_at,cczDecoderHKeyPacket_zero]
    exact hWorking _
  have hRead1 : chart.readKeys s 1 = (fresh g).1 := by
    rw [typedPacketContext_readKeys_at,cczDecoderHKeyPacket_first,hFresh,if_pos rfl]
  have hRead2 : chart.readKeys s 2 = (fresh g).2 := by
    rw [typedPacketContext_readKeys_at]
    have hRecipient : cczDecoderHKeyPacket node member g 2 = .inr (node,CCZNodeAuxPacket.decoderH g 1) := by
      change Sum.inr (node,(Fin.append (cczDecoderBellPacketChoice g)
        (fun _ : Fin 1 => CCZPacketChoice.fixed (CCZNodeAuxPacket.decoderH g 1)) ((0 : Fin 1).natAdd 2)).selected (member node)) = _
      rw [Fin.append_right]
      unfold CCZPacketChoice.fixed CCZPacketChoice.selected
      split <;> rfl
    rw [hRecipient,hFresh,if_neg (by decide : (1 : Fin 2) ≠ 0)]
  unfold decoderFrameStep at hStep
  dsimp only at hStep
  cases hBell : decodeBell v π (p.1 (decoderHData g)) (fresh g).1 (reports g) with
  | none =>
    rw [hBell] at hStep
    exact nomatch hStep
  | some b =>
    rw [hBell] at hStep
    have hFrame : z.1 = Function.update p.1 (decoderHData g) (absorbLogicalFrame π (fresh g).2 b.1 b.2) :=
      congrArg Prod.fst (Option.some.inj hStep).symm
    let out : RegisterKeys v 1 := fun _ => absorbLogicalFrame π (fresh g).2 b.1 b.2
    let s' := s.writePads (packetKeyAddress chart.write (by positivity)) out
    have hControl : s'.controls = s.controls := rfl
    have hMember : cczStateMembers first s'.verifierState = member := rfl
    refine ⟨s',?_,hControl,(s.writePads_length _ out).trans hLen,?_,?_⟩
    · unfold roundAdvance
      rw [hRound]
      change chart.applyPatch s (nativeCCZAuthenticatedHKeys π (chart.readKeys s) 0 1 (chart.readKeys s 2) raw) = _
      unfold nativeCCZAuthenticatedHKeys
      rw [if_pos hRaw,hReport,hRead0,hRead1,hRead2,hBell]
      rfl
    · intro j
      rw [hMember,hFrame]
      have hNext := congrFun (node.decoderWorkingPackets_next member g) j
      change node.decoderWorkingPackets member g.succ j =
        Function.update (node.decoderWorkingPackets member (g.castAdd 1) : Fin 42 → CCZTreePacket depth)
          (decoderHData g) (.inr (node,CCZNodeAuxPacket.decoderH g 1)) j at hNext
      rw [hNext]
      by_cases he : j = decoderHData g
      · subst j
        rw [Function.update_self,Function.update_self]
        exact P.packetPatch_liveTreePad write hDigits s out hLen 0
      · rw [Function.update_of_ne he,Function.update_of_ne he]
        exact (P.packetPatch_liveTreePad_away write hDigits s out hLen _ (fun r h =>
          node.decoderWorkingPackets_ne_fresh member g j 1 h.symm)).trans (hWorking j)
    · intro a ha
      exact P.packetPatch_liveTreePad_away write hDigits s out hLen a (fun _ e => ha e.symm)

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
