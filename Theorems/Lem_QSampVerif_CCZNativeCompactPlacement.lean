import Theorems.Lem_QSampVerif_CCZNativeContextCommands
import Theorems.Lem_QSampVerif_NativeSharedCorePlacement
import Theorems.Lem_QSampVerif_ProtocolTargetRosterWire

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer NativeEvalProgram Steane HonestSourceEval

noncomputable section

theorem embeddedPacketCircuit {roles n core ambient : ℕ} (ops : List (PacketGate roles)) (reads : List (Fin roles))
    (loc : Fin roles × Fin n ↪ Fin core) (e : Fin core ↪ Fin ambient) :
    (packetCliffordEval ops reads (loc.trans e)).circ = embedCircuit e (packetCliffordEval ops reads loc).circ := by
  rw [packetCliffordEval_circuit,packetCliffordEval_circuit]
  simp only [embedCircuit,List.map_flatMap,List.map_ofFn]
  apply List.flatMap_congr
  intro op _
  apply congrArg List.ofFn
  funext i
  generalize op.instruction = instruction
  cases instruction <;> rfl

theorem embeddedPacketOutputs {roles n core ambient : ℕ} (ops : List (PacketGate roles)) (reads : List (Fin roles))
    (loc : Fin roles × Fin n ↪ Fin core) (e : Fin core ↪ Fin ambient) :
    (packetCliffordEval ops reads (loc.trans e)).outW = (packetCliffordEval ops reads loc).outW.map e := by
  simp only [packetCliffordEval,List.map_flatMap,List.map_ofFn,Function.Embedding.trans_apply]
  rfl

theorem rosterWirePlacement_zeroBase (v depth bits base ambient sourceRounds : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length) :
    let core := mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes)
    let small := preparationRosterWirePlacement v depth bits 0 core sourceRounds π jobs tapes keys hLen (by omega) hKeys
    let large := preparationRosterWirePlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys
    large = small.trans (wireOffset base hData) := by
  intro core small large
  apply Function.Embedding.ext
  intro a
  apply Fin.ext
  rcases a with ⟨job,leaf,row⟩
  let plan := preparationRosterPlans v depth bits π jobs tapes
  let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys job
  let L₀ := preparationRosterLeafPlacement v depth bits 0 core sourceRounds π jobs tapes keys hLen (by omega) hKeys job
  let i : Fin L.selected.length := Fin.cast
    (preparationRosterLeafPlacement_count v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys job).symm leaf
  let j : Fin L₀.selected.length := Fin.cast
    (preparationRosterLeafPlacement_count v depth bits 0 core sourceRounds π jobs tapes keys hLen (by omega) hKeys job).symm leaf
  change (L.wire i row).val = base+(L₀.wire j row).val
  let p := (mbqcVerifierCopies 0 0 sourceRounds plan)[L.copyIndex i]
  let p₀ := (mbqcVerifierCopies 0 0 sourceRounds plan)[L₀.copyIndex j]
  have hCopy : p = p₀ := rfl
  change base+p.layout.firstVertex+(p.layout.columns-1)*p.layout.rows+row.val =
    base+(0+p₀.layout.firstVertex+(p₀.layout.columns-1)*p₀.layout.rows+row.val)
  rw [hCopy]
  omega

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The original selected roster expressed using coordinates relative to
its allocated active computation interval. -/
def compact : CCZGlobalPreparationLayout v depth (mbqcPlanVertices P.plans) before after where
  bits := P.bits
  base := 0
  sourceRounds := P.sourceRounds
  π := P.π
  tapes := P.tapes
  keys := P.keys
  tapes_length := P.tapes_length
  dataFits := by change 0+mbqcPlanVertices P.plans ≤ mbqcPlanVertices P.plans; omega
  keysFit := P.keysFit

abbrev activeWires : Fin (mbqcPlanVertices P.plans) ↪ Fin ambient := wireOffset P.base P.dataFits

/-- Every selected packet of every original job occupies its corresponding
position in the compact active chart. -/
theorem place_compact : P.place = P.compact.place.trans P.activeWires := by
  unfold CCZGlobalPreparationLayout.place
  have h := rosterWirePlacement_zeroBase v depth P.bits P.base ambient P.sourceRounds P.π
    (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
  rw [h]
  rfl

/-- Different realizations of the same serialized roster place each
packet on exactly the same physical wires. -/
theorem place_eq_of_roster (Q : CCZGlobalPreparationLayout v depth ambient before after)
    (h : P.roster = Q.roster) : P.place = Q.place := by
  unfold CCZGlobalPreparationLayout.place
  rw [preparationRosterWirePlacement_eq_of_roster v depth ambient (cczGlobalJobs depth before after)
    P.bits P.base P.sourceRounds Q.bits Q.base Q.sourceRounds P.π Q.π P.tapes P.keys Q.tapes Q.keys
    P.tapes_length Q.tapes_length P.dataFits Q.dataFits P.keysFit Q.keysFit h]

/-- Once the common packet addresses are known, the chronological
physical command only depends on the public member selections. -/
theorem roundEval_eq_of_place (Q : CCZGlobalPreparationLayout v depth ambient before after)
    (h : P.place = Q.place) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (k : Fin cczDistillationNodeRounds) :
    P.roundEval split tracks node member k = Q.roundEval split tracks node member k := by
  unfold CCZGlobalPreparationLayout.roundEval
  cases cczDistillationRoundAt k with
  | outerEncoder =>
    change nativeOuterEncoderEval (CCZTreeNode.placePackets (cczEncoderPacket node) P.place) =
      nativeOuterEncoderEval (CCZTreeNode.placePackets (cczEncoderPacket node) Q.place)
    rw [h]
  | use i stage =>
    change packetCliffordEval (cczUseReadGateWord stage) (cczUseReadWord stage) (P.useReadPlace node member split tracks i stage) =
      packetCliffordEval (cczUseReadGateWord stage) (cczUseReadWord stage) (Q.useReadPlace node member split tracks i stage)
    unfold CCZGlobalPreparationLayout.useReadPlace
    rw [h]
  | syndrome =>
    change nativeSyndromeEval (CCZTreeNode.placePackets (node.syndromePacket member) P.place) =
      nativeSyndromeEval (CCZTreeNode.placePackets (node.syndromePacket member) Q.place)
    rw [h]
  | outerDecoder =>
    change nativeOuterDecoderEval (CCZTreeNode.placePackets (node.decoderInputPacket member) P.place) =
      nativeOuterDecoderEval (CCZTreeNode.placePackets (node.decoderInputPacket member) Q.place)
    rw [h]
  | decoderH g =>
    change nativeBellReadEval (pairs := 1) (CCZTreeNode.placePackets (cczDecoderBellPacket node member g) P.place) =
      nativeBellReadEval (pairs := 1) (CCZTreeNode.placePackets (cczDecoderBellPacket node member g) Q.place)
    rw [h]

private def EvalPlaced {core ambient : ℕ} (e : Fin core ↪ Fin ambient) (small large : EvalCircuit) : Prop :=
  ∃ h : small.N = core, large = NativeEvalProgram.fullEval
    (embedCircuit ((finCongr h).toEmbedding.trans e) small.circ)
    (small.outW.map ((finCongr h).toEmbedding.trans e))

private theorem packetEval_placed {roles n core ambient : ℕ} (ops : List (PacketGate roles)) (reads : List (Fin roles))
    (loc : Fin roles × Fin n ↪ Fin core) (e : Fin core ↪ Fin ambient) :
    EvalPlaced e (packetCliffordEval ops reads loc) (packetCliffordEval ops reads (loc.trans e)) := by
  refine ⟨rfl,?_⟩
  change EvalCircuit.mk ambient (packetCliffordEval ops reads (loc.trans e)).circ
    (packetCliffordEval ops reads (loc.trans e)).outW =
    EvalCircuit.mk ambient (embedCircuit e (packetCliffordEval ops reads loc).circ)
      ((packetCliffordEval ops reads loc).outW.map e)
  rw [embeddedPacketCircuit,embeddedPacketOutputs]

/-- All five kinds of native CCZ commands are the same circuits and ordered
readouts on the relative active chart. The other core wires are spectators. -/
theorem roundEval_compact (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (k : Fin cczDistillationNodeRounds) :
    let small := P.compact.roundEval split tracks node member k
    ∃ h : small.N = mbqcPlanVertices P.plans,
      P.roundEval split tracks node member k = NativeEvalProgram.fullEval
        (embedCircuit ((finCongr h).toEmbedding.trans P.activeWires) small.circ)
        (small.outW.map ((finCongr h).toEmbedding.trans P.activeWires)) := by
  intro small
  change EvalPlaced P.activeWires small (P.roundEval split tracks node member k)
  cases h : cczDistillationRoundAt k with
  | outerEncoder =>
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.compact.place
    have hL : small = nativeOuterEncoderEval place := by
      unfold small CCZGlobalPreparationLayout.roundEval
      rw [h]
      rfl
    have hE : P.roundEval split tracks node member k = nativeOuterEncoderEval (place.trans P.activeWires) := by
      unfold CCZGlobalPreparationLayout.roundEval
      rw [h]
      change nativeOuterEncoderEval (CCZTreeNode.placePackets (cczEncoderPacket node) P.place) = _
      rw [P.place_compact]
      rfl
    rw [hL,hE]
    exact packetEval_placed _ _ place P.activeWires
  | use i stage =>
    let place := P.compact.useReadPlace node member split tracks i stage
    have hL : small = packetCliffordEval (cczUseReadGateWord stage) (cczUseReadWord stage) place := by
      unfold small CCZGlobalPreparationLayout.roundEval
      rw [h]
      rfl
    have hp : P.useReadPlace node member split tracks i stage = place.trans P.activeWires := by
      unfold place CCZGlobalPreparationLayout.useReadPlace
      rw [P.place_compact]
      rfl
    have hE : P.roundEval split tracks node member k =
        packetCliffordEval (cczUseReadGateWord stage) (cczUseReadWord stage) (place.trans P.activeWires) := by
      unfold CCZGlobalPreparationLayout.roundEval
      rw [h]
      exact congrArg (packetCliffordEval (cczUseReadGateWord stage) (cczUseReadWord stage)) hp
    rw [hL,hE]
    exact packetEval_placed _ _ place P.activeWires
  | syndrome =>
    let place := CCZTreeNode.placePackets (node.syndromePacket member) P.compact.place
    have hL : small = nativeSyndromeEval place := by
      unfold small CCZGlobalPreparationLayout.roundEval
      rw [h]
      rfl
    have hE : P.roundEval split tracks node member k = nativeSyndromeEval (place.trans P.activeWires) := by
      unfold CCZGlobalPreparationLayout.roundEval
      rw [h]
      change nativeSyndromeEval (CCZTreeNode.placePackets (node.syndromePacket member) P.place) = _
      rw [P.place_compact]
      rfl
    rw [hL,hE]
    exact packetEval_placed _ _ place P.activeWires
  | outerDecoder =>
    let place := CCZTreeNode.placePackets (node.decoderInputPacket member) P.compact.place
    have hL : small = nativeOuterDecoderEval place := by
      unfold small CCZGlobalPreparationLayout.roundEval
      rw [h]
      rfl
    have hE : P.roundEval split tracks node member k = nativeOuterDecoderEval (place.trans P.activeWires) := by
      unfold CCZGlobalPreparationLayout.roundEval
      rw [h]
      change nativeOuterDecoderEval (CCZTreeNode.placePackets (node.decoderInputPacket member) P.place) = _
      rw [P.place_compact]
      rfl
    rw [hL,hE]
    exact packetEval_placed _ _ place P.activeWires
  | decoderH g =>
    let place := CCZTreeNode.placePackets (cczDecoderBellPacket node member g) P.compact.place
    have hL : small = nativeBellReadEval (pairs := 1) place := by
      unfold small CCZGlobalPreparationLayout.roundEval
      rw [h]
      rfl
    have hE : P.roundEval split tracks node member k = nativeBellReadEval (pairs := 1) (place.trans P.activeWires) := by
      unfold CCZGlobalPreparationLayout.roundEval
      rw [h]
      change nativeBellReadEval (pairs := 1)
        (CCZTreeNode.placePackets (cczDecoderBellPacket node member g) P.place) = _
      rw [P.place_compact]
      rfl
    rw [hL,hE]
    exact packetEval_placed _ _ place P.activeWires

/-- A physical node record with its original padded bits is the placement
of a command on the allocated preparation roster alone. -/
theorem roundRecord_compact {gates reports : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (k : Fin cczDistillationNodeRounds)
    (large : SharedEvalRecord ambient gates reports) (hLarge : large.circuit = P.roundEval split tracks node member k)
    (hGates : (P.compact.roundEval split tracks node member k).circ.flatten.length ≤ gates) :
    ∃ small : SharedEvalRecord (mbqcPlanVertices P.plans) gates reports,
      small.circuit = P.compact.roundEval split tracks node member k ∧ small.Placed P.activeWires large := by
  obtain ⟨hN,hEval⟩ := P.roundEval_compact split tracks node member k
  let small : SharedEvalRecord (mbqcPlanVertices P.plans) gates reports := ⟨_,hN.le,hGates,large.reply⟩
  refine ⟨small,rfl,SharedEvalRecord.placed_of_embed P.activeWires small large ?_ rfl⟩
  rw [hLarge,hEval]
  rfl

end CCZGlobalPreparationLayout

end

end QSampVerif.TriorthogonalCCZ
