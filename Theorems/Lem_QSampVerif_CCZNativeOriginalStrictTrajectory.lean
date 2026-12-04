import Theorems.Lem_QSampVerif_CCZNativeOriginalStrictReplay
import Theorems.Lem_QSampVerif_CCZNativeOriginalRawRender
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeReplay

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeEvalProgram TrapCode CCZInjection Distillation

attribute [local irreducible] originalNodeDecodedCandidates originalUseDecodedCandidate

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

private theorem serializedPaddedNodeReport {reports : ℕ} (raw : OriginalNodeRecords v)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (k : Fin cczDistillationNodeRounds) :
    List.ofFn (originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell k) =
      match cczDistillationRoundAt k with
      | .outerEncoder => List.ofFn (0 : Qubits reports)
      | .use i s => List.ofFn (paddedOutcome (hUse s) ((nativeRawPacketEquiv v _).symm (raw.1 i s)))
      | .syndrome => List.ofFn (paddedOutcome hSyndrome ((nativeSyndromeRawEquiv v).symm raw.2.1))
      | .outerDecoder => List.ofFn (0 : Qubits reports)
      | .decoderH g => List.ofFn (paddedOutcome hBell ((nativeSingleBellRawEquiv v).symm (raw.2.2 g))) := by
  unfold originalNodePaddedReply
  cases cczDistillationRoundAt k <;> rfl

structure OriginalNodeLiteralInputs (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 14 → Fin 3 → Bool) (K : CCZNodeAuxPacket → Pad (Positions v))
    (child : Fin 14 → RegisterKeys v 3) (raw : OriginalNodeRecords v) (final : RegisterKeys v 42) (scalar : ℂ)
    (decoded : Fin 14 → UseDecodedRecord) where
  use : ∀ i, OriginalUseDecoded split tracks π i (order i) K (originalNodeUseInput K child i) (raw.1 i) (decoded i)
  members : ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (decoded i).2.2) (order i)
  syndrome : zeroSyndromeAccepted v π
    (syndromeReportKeys (runSyndromeKeys (originalNodeSyndromeKeys node member split tracks π K child decoded))) raw.2.1
  decoder : decoderFramePrefix π (originalNodeDecoderKeys K) raw.2.2
    (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys
      (originalNodeSyndromeKeys node member split tracks π K child decoded)))) 11 = some (final,scalar)

private theorem originalNodeReplay_padded {reports nodes : ℕ}
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (first : ℕ)
    (hNode : first+(cczTreeNodeOrdinal node).val < nodes)
    (digits : ∀ w ∈ P.keys, w.length ≤ 2)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (orders : List Bool) (order : Fin 14 → Fin 3 → Bool)
    (hOrder : ∀ i g, orders.getD (cczUseControlJob (firstNodeJob before node) i g) false = order i g)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (child : Fin 14 → RegisterKeys v 3) (seed : NativeCCZKeyState v)
    (hValid : seed.Valid ambient nodes)
    (hChild : ∀ i r, P.liveTreePad digits seed (node.childPacket member i r) = child i r)
    (hFresh : ∀ p, P.liveTreePad digits seed (.inr (node,p)) = P.originalPacketPad (.inr (node,p)) digits)
    (hCells : ∀ (i : Fin 14) (g : Fin 3),
      seed.controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]? = some [])
    (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val →
      cczStateMembers first seed.verifierState u = member u)
    (raw : OriginalNodeRecords v) (final : RegisterKeys v 42) (scalar : ℂ) :
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) digits
    let replies := originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell
    ∀ (decoded : Fin 14 → UseDecodedRecord),
      let syndrome := originalNodeSyndromeKeys node member split tracks π K child decoded
      (∀ i, OriginalUseDecoded split tracks π i (order i) K (originalNodeUseInput K child i) (raw.1 i) (decoded i)) →
      (∀ i, member node i = orderedNativeUseMembers (useDecodedBit (decoded i).2.2) (order i)) →
      zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys syndrome)) raw.2.1 →
      decoderFramePrefix π (originalNodeDecoderKeys K) raw.2.2
        (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys syndrome))) 11 = some (final,scalar) →
    Nonempty (P.HonestCCZNodeLiteralPath node member first digits (P.roundAdvance split tracks node first π orders digits)
      (fun k => List.ofFn (replies k)) seed final) := by
  intro K replies decoded syndrome hUseDecode hOrders hSyn hDecode
  let rawEncoder := List.ofFn (0 : Qubits reports)
  let rawSyn := List.ofFn (paddedOutcome hSyndrome ((nativeSyndromeRawEquiv v).symm raw.2.1))
  let rawH (g : Fin 11) := List.ofFn (paddedOutcome hBell ((nativeSingleBellRawEquiv v).symm (raw.2.2 g)))
  have hRawSyn : 36*(3*7^v) ≤ rawSyn.length := by rw [List.length_ofFn]; exact hSyndrome
  have hSynWord : syndromeRawPackets (fun i => rawSyn.getD i.val false) = raw.2.1 := by
    rw [originalPaddedReply_prefix]
    exact (nativeSyndromeRawEquiv v).apply_symm_apply raw.2.1
  have hRawH (g : Fin 11) : 2*(3*7^v) ≤ (rawH g).length := by rw [List.length_ofFn]; exact hBell
  have hHWord (g : Fin 11) : nativeBellRawPair (pairs := 1) (fun i => (rawH g).getD i.val false) 0 = raw.2.2 g := by
    rw [originalPaddedReply_prefix]
    exact (nativeSingleBellRawEquiv v).apply_symm_apply (raw.2.2 g)
  have hReplay := P.literalNodeReplay_honest node member first hNode digits split tracks π orders order hOrder raw.1 hUse child decoded seed
      hValid hChild hFresh hCells hEarlier hOrders rawEncoder rawSyn rawEncoder rawH raw.2.1 hRawSyn hSynWord
      raw.2.2 hRawH hHWord final scalar hUseDecode hSyn hDecode
  let nativeReplies (k : Fin cczDistillationNodeRounds) := match cczDistillationRoundAt k with
    | .outerEncoder => rawEncoder
    | .use i s => List.ofFn (paddedOutcome (hUse s) ((nativeRawPacketEquiv v _).symm (raw.1 i s)))
    | .syndrome => rawSyn
    | .outerDecoder => rawEncoder
    | .decoderH g => rawH g
  have hWords : (fun k => List.ofFn (replies k)) = nativeReplies :=
    funext (serializedPaddedNodeReport raw hUse hSyndrome hBell)
  have hNative : Nonempty (P.HonestCCZNodeLiteralPath node member first digits (P.roundAdvance split tracks node first π orders digits)
      nativeReplies seed final) := hReplay
  exact hWords.symm ▸ hNative

/-- Run an accepted original raw node record on its strict padded public
trajectory. Every literal command sees precisely this carried key state. -/
theorem originalStrictNode_keyPath {reports nodes : ℕ}
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (first : ℕ)
    (hNode : first+(cczTreeNodeOrdinal node).val < nodes)
    (digits : ∀ w ∈ P.keys, w.length ≤ 2)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (orders : List Bool) (order : Fin 14 → Fin 3 → Bool)
    (hOrder : ∀ i g, orders.getD (cczUseControlJob (firstNodeJob before node) i g) false = order i g)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (child : Fin 14 → RegisterKeys v 3) (seed : NativeCCZKeyState v)
    (hValid : seed.Valid ambient nodes)
    (hChild : ∀ i r, P.liveTreePad digits seed (node.childPacket member i r) = child i r)
    (hFresh : ∀ p, P.liveTreePad digits seed (.inr (node,p)) = P.originalPacketPad (.inr (node,p)) digits)
    (hCells : ∀ (i : Fin 14) (g : Fin 3),
      seed.controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]? = some [])
    (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val →
      cczStateMembers first seed.verifierState u = member u)
    (raw : OriginalNodeRecords v) (final : RegisterKeys v 42) (scalar : ℂ) :
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) digits
    let replies := originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell
    let decoded := originalNodeDecodedCandidates split tracks π order K child raw.1
    Nonempty (OriginalNodeLiteralInputs node member split tracks π order K child raw final scalar decoded) →
    Nonempty (P.HonestCCZNodeLiteralPath node member first digits (P.roundAdvance split tracks node first π orders digits)
      (fun k => List.ofFn (replies k)) seed final) := by
  intro K replies decoded hData
  let data := Classical.choice hData
  exact P.originalNodeReplay_padded node member first hNode digits split tracks π orders order hOrder hUse hSyndrome hBell
    child seed hValid hChild hFresh hCells hEarlier raw final scalar decoded data.use data.members data.syndrome data.decoder

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
