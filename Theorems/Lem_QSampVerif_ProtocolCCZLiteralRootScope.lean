import Theorems.Lem_QSampVerif_ProtocolCCZTypedNodeReplay

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection

private theorem patch_preserves_slots {v ambient reads writes : ℕ} {roster : List Str}
    (chart : NativeCCZPlacedUse v reads writes ambient roster) (s t : NativeCCZKeyState v)
    (patch : Option (RegisterKeys v writes)) (h : chart.applyPatch s patch = some t) (hSize : s.pads.length = ambient) :
    (∀ w : Fin ambient, (∀ r, packetKeyAddress chart.write (by positivity) r ≠ w.val) → t.pads[w.val]? = s.pads[w.val]?) ∧
    t.controls = s.controls := by
  obtain ⟨keys,_,rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨?_,rfl⟩
  intro w hAway
  let addr := packetKeyAddress chart.write (by positivity)
  let t := s.writePads addr keys
  have hFit : w.val < s.pads.length := hSize ▸ w.isLt
  have hNext : w.val < t.pads.length := by rw [NativeCCZKeyState.writePads_length]; exact hFit
  change t.pads[w.val]? = s.pads[w.val]?
  rw [List.getElem?_eq_getElem hNext,List.getElem?_eq_getElem hFit]
  exact congrArg some (nativePadSlotsWrite_retains addr _ _ w.val hFit hAway)

/-- A native node update changes pad slots only within its original root
block and private controls only within its own original node. -/
theorem roundAdvance_preserves_otherRoots {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hDigits : ∀ k ∈ P.keys, k.length ≤ 2) (k : Fin cczDistillationNodeRounds) (raw : Str)
    (s t : NativeCCZKeyState v) (hSize : s.pads.length = ambient)
    (hStep : P.roundAdvance split tracks node first π orders hDigits k raw s = some t) :
    (∀ w : Fin ambient, w ∉ Set.range P.place → t.pads[w.val]? = s.pads[w.val]?) ∧
    ∀ j, (∀ i g, NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g ≠ j) →
      t.controls[j]? = s.controls[j]? := by
  have hKeyAway {roles : ℕ} (loc : Fin roles ↪ CCZTreePacket depth) (w : Fin ambient) (hw : w ∉ Set.range P.place)
      (r : Fin roles) : packetKeyAddress (CCZTreeNode.placePackets loc P.place) (by positivity) r ≠ w.val := by
    intro h
    exact hw ⟨(loc r,⟨0,by positivity⟩),Fin.ext h⟩
  have hPatch {reads writes : ℕ} (read : Fin reads ↪ CCZTreePacket depth) (write : Fin writes ↪ CCZTreePacket depth)
      (patch : Option (RegisterKeys v writes)) (h : (P.typedPacketContext read write hDigits).applyPatch s patch = some t) :
      (∀ w : Fin ambient, w ∉ Set.range P.place → t.pads[w.val]? = s.pads[w.val]?) ∧
      ∀ j, (∀ i g, NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g ≠ j) →
        t.controls[j]? = s.controls[j]? := by
    obtain ⟨hPads,hControls⟩ := patch_preserves_slots _ _ _ _ h hSize
    exact ⟨fun w hw => hPads w (hKeyAway write w hw),fun j _ => congrArg (fun table : List Str => table[j]?) hControls⟩
  let member : CCZPublicMembers depth := cczStateMembers first s.verifierState
  unfold CCZGlobalPreparationLayout.roundAdvance at hStep
  cases hRound : cczDistillationRoundAt k with
  | outerEncoder =>
    rw [hRound] at hStep
    exact hPatch (cczEncoderPacket node) (cczEncoderPacket node) _ hStep
  | use i stage =>
    rw [hRound] at hStep
    let chart := P.typedUseContext split tracks node member i stage hDigits
    let g := cczUseControlGroup stage
    let abs := first+(cczTreeNodeOrdinal node).val
    let cell := NativeCCZVerifierState.controlIndex abs i g
    let bit := s.verifierState.privateControl abs i g
    let order := orders.getD (cczUseControlJob (firstNodeJob before node) i g) false
    have h := show nativeCCZUseAdvance split tracks π s raw bit order cell stage chart = some t from hStep
    refine ⟨?_,?_⟩
    · intro w hw
      exact nativeCCZUseAdvance_pad_away split tracks π stage chart s t raw bit order cell w.val hSize w.isLt
        (hKeyAway _ w hw) (hKeyAway _ w hw) h
    · intro j hj
      exact nativeCCZUseAdvance_control_at split tracks π stage chart s t raw bit order cell j (fun _ => hj i g) h
  | syndrome =>
    rw [hRound] at hStep
    exact hPatch (node.syndromePacket member) (node.decoderInputPacket member) _ hStep
  | outerDecoder =>
    rw [hRound] at hStep
    exact hPatch (node.decoderInputPacket member) (node.decoderInputPacket member) _ hStep
  | decoderH g =>
    rw [hRound] at hStep
    exact hPatch (cczDecoderHKeyPacket node member g) (cczDecoderHRecipient node g) _ hStep

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
