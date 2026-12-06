import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeReplay
import Theorems.Lem_QSampVerif_ProtocolCCZPreparedNodeClock

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 8500

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeProgramEncoding NativeFixedTranscript
open scoped Classical

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)

private theorem useReadPlace_literalInputs
    (node : CCZTreeNode depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (m fixed : CCZPublicMembers depth) (i : Fin 14) (s : Fin 10)
    (hKnown : ∀ g, (cczUseControlCut g).val ≤ s.val → m node i g = fixed node i g)
    (hInputs : ∀ r, node.useInputPacket m i r = node.useInputPacket fixed i r) :
    P.useReadPlace node m split tr i s = P.useReadPlace node fixed split tr i s := by
  apply Function.Embedding.ext
  rintro ⟨r,p⟩
  change P.place (node.resolveUseAddress m i
      (resolveUsePacket (m node) (cczUseReadRole split tr i s r)),p) =
    P.place (node.resolveUseAddress fixed i
      (resolveUsePacket (fixed node) (cczUseReadRole split tr i s r)),p)
  rw [cczUseReadRole_agrees split tr (m node) (fixed node) i s hKnown]
  cases h : resolveUsePacket (fixed node) (cczUseReadRole split tr i s r) with
  | inl a => exact congrArg (fun x => P.place (x,p)) (hInputs a)
  | inr a => rfl

/-- Each actual verifier instruction along a strict original node path
equals the instruction on the fixed public member table. The proof
uses only child input placements and member bits that have arrived. -/
theorem roundEval_onOriginalSelectedPath
    (node : CCZTreeNode depth) (fixed : CCZPublicMembers depth) (first : ℕ)
    (digits : ∀ w ∈ P.keys, w.length ≤ 2)
    (advance : Fin cczDistillationNodeRounds → Str → NativeCCZKeyState v → Option (NativeCCZKeyState v))
    (raw : Fin cczDistillationNodeRounds → Str) (seed : NativeCCZKeyState v) (final : RegisterKeys v 42)
    (path : P.HonestCCZNodeLiteralPath node fixed first digits advance raw seed final)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin cczDistillationNodeRounds) :
    P.roundEval split tr node (cczStateMembers first (path.state k.castSucc).verifierState) k =
      P.roundEval split tr node fixed k := by
  rcases literalNodeRoundCases k with rfl | ⟨i,s,rfl⟩ | rfl | rfl | ⟨g,hg⟩
  · rfl
  · let m := cczStateMembers (depth := depth) first (path.state (useNodeRound i s).castSucc).verifierState
    have hRound : cczDistillationRoundAt (useNodeRound i s) = .use i s := cczDistillationRoundAt_use i s
    simp only [CCZGlobalPreparationLayout.roundEval,hRound]
    change packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node m split tr i s) =
      packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node fixed split tr i s)
    rw [P.useReadPlace_literalInputs node split tr m fixed i s (path.known i s) (path.inputs i s)]
  · have h := path.static ⟨141,by decide⟩ (by decide)
    change nativeSyndromeEval (CCZTreeNode.placePackets (node.syndromePacket _) P.place) =
      nativeSyndromeEval (CCZTreeNode.placePackets (node.syndromePacket fixed) P.place)
    simp only [CCZTreeNode.syndromePacket,h]
  · have h := path.static ⟨142,by decide⟩ (by decide)
    change nativeOuterDecoderEval (CCZTreeNode.placePackets (node.decoderInputPacket _) P.place) =
      nativeOuterDecoderEval (CCZTreeNode.placePackets (node.decoderInputPacket fixed) P.place)
    simp only [CCZTreeNode.decoderInputPacket,CCZTreeNode.syndromePacket,h]
  · let j : Fin cczDistillationNodeRounds := ⟨143+g.val,Nat.add_lt_add_left g.isLt 143⟩
    rw [show k = j from Fin.ext hg]
    have h := path.static j (by dsimp [j]; omega)
    have hRound : cczDistillationRoundAt j = .decoderH g := cczDistillationRoundAt_hadamard g
    simp only [CCZGlobalPreparationLayout.roundEval,hRound]
    change nativeBellReadEval (pairs := 1) (CCZTreeNode.placePackets (cczDecoderBellPacket node _ g) P.place) =
      nativeBellReadEval (pairs := 1) (CCZTreeNode.placePackets (cczDecoderBellPacket node fixed g) P.place)
    simp only [cczDecoderBellPacket,h]

/-- The original node's fixed-member native instructions, used with
the same raw adaptive replies as its accepted verifier trajectory. -/
noncomputable def originalCCZSelectedNodeNext
    (node : CCZTreeNode depth) (fixed : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (start gates reports cap : ℕ)
    (history : Transcript) : Str :=
  if hk : history.length-start < cczDistillationNodeRounds then
    let k : Fin cczDistillationNodeRounds := ⟨history.length-start,hk⟩
    (evalProgram ambient gates reports (P.roundEval split tr node fixed k)
      (P.roundEval_wires split tr node fixed k).le).take cap
  else []

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
