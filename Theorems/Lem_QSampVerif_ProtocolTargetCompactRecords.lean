import Theorems.Lem_QSampVerif_ProtocolTargetAcceptedLayout
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardGeometry
import Theorems.Lem_QSampVerif_ProtocolTargetCCZTypedReplay
import Theorems.Lem_QSampVerif_ProtocolTargetChartTransport
import Theorems.Lem_QSampVerif_CCZNativeCompactPlacement

set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 10100

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ NativeEvalProgram
  NativeRoundSerializer Steane TrapCode HNTest.NativeMeasurement

namespace TargetAcceptedLayout

variable {v depth ambient lam : ℕ} {C : TargetCircuit} (B : TargetAcceptedLayout v depth ambient lam C)

/-- The active core is exactly the original preparation's reserved MBQC
interval, with the original public roster order. -/
noncomputable def core : ℕ :=
  mbqcPlanVertices (preparationRosterPlans v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes)

noncomputable abbrev activeWires : Fin B.core ↪ Fin ambient := wireOffset B.base B.dataFits

noncomputable def compact : TargetAcceptedLayout v depth B.core lam C where
  bits := B.bits
  base := 0
  sourceRounds := B.sourceRounds
  perm := B.perm
  tapes := B.tapes
  keys := B.keys
  tapesLength := B.tapesLength
  dataFits := by change 0+B.core ≤ B.core; omega
  keysFit := B.keysFit
  keyDigits := B.keyDigits

theorem place_compact : B.place = B.compact.place.trans B.activeWires := by
  exact rosterWirePlacement_zeroBase v depth B.bits B.base ambient B.sourceRounds B.perm
    (protocolPreparationJobs lam C) B.tapes B.keys B.tapesLength B.dataFits B.keysFit

theorem place_inActive (a : PreparedRosterAddress v depth (protocolPreparationJobs lam C)) : B.place a ∈ Set.range B.activeWires :=
  ⟨B.compact.place a,(congrArg (fun f : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient => f a) B.place_compact).symm⟩

end TargetAcceptedLayout

theorem targetPacketCommand_on {roles width core ambient gates : ℕ}
    (ops : List (PacketGate roles)) (reads : List (Fin roles)) (place : Fin roles × Fin width ↪ Fin core)
    (e : Fin core ↪ Fin ambient) (large : SharedEvalCommand ambient gates)
    (hLarge : large.circuit = packetCliffordEval ops reads (place.trans e)) : SharedEvalCommand.PlacedOn e large := by
  have hGates := large.gatesFit
  rw [hLarge,(packetCliffordEval_sizes _ _ _).1] at hGates
  have hSmall : (packetCliffordEval ops reads place).circ.flatten.length ≤ gates := by
    rw [(packetCliffordEval_sizes _ _ _).1]
    exact hGates
  let small : SharedEvalCommand core gates := ⟨packetCliffordEval ops reads place,le_rfl,hSmall⟩
  refine ⟨small,?_⟩
  rw [hLarge]
  change EvalCircuit.mk ambient (packetCliffordEval ops reads (place.trans e)).circ
      (packetCliffordEval ops reads (place.trans e)).outW =
    EvalCircuit.mk ambient (embedCircuit e (packetCliffordEval ops reads place).circ) ((packetCliffordEval ops reads place).outW.map e)
  rw [embeddedPacketCircuit,embeddedPacketOutputs]

/-- Read the same packet Clifford word and original padded report on a
relative core, lifting the record along its physical address embedding. -/
theorem targetPacketRecord_placed {roles width core ambient gates reports : ℕ}
    (ops : List (PacketGate roles)) (reads : List (Fin roles)) (place : Fin roles × Fin width ↪ Fin core)
    (e : Fin core ↪ Fin ambient) (large : SharedEvalRecord ambient gates reports)
    (hLarge : large.circuit = packetCliffordEval ops reads (place.trans e)) :
    ∃ small : SharedEvalRecord core gates reports,
      small.circuit = packetCliffordEval ops reads place ∧ small.Placed e large := by
  have hGates := large.gatesFit
  rw [hLarge,(packetCliffordEval_sizes _ _ _).1] at hGates
  have hSmall : (packetCliffordEval ops reads place).circ.flatten.length ≤ gates := by
    rw [(packetCliffordEval_sizes _ _ _).1]
    exact hGates
  let small : SharedEvalRecord core gates reports := ⟨packetCliffordEval ops reads place,le_rfl,hSmall,large.reply⟩
  refine ⟨small,rfl,SharedEvalRecord.placed_of_embed e small large ?_ rfl⟩
  rw [hLarge]
  change EvalCircuit.mk ambient (packetCliffordEval ops reads (place.trans e)).circ
      (packetCliffordEval ops reads (place.trans e)).outW =
    EvalCircuit.mk ambient (embedCircuit e (packetCliffordEval ops reads place).circ) ((packetCliffordEval ops reads place).outW.map e)
  rw [embeddedPacketCircuit,embeddedPacketOutputs]

/-- Appending the allocated core offset recovers the original H Bell read,
with both original grouped outcomes preserved verbatim. -/
theorem targetHadamardRecord_compact {v depth ambient gates reports lam : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) (i : Fin (compiledTargetWord lam C).length)
    (q : Fin (ambientWidth C.n (targetTicketBits lam C))) (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C)) (large : SharedEvalRecord ambient gates reports)
    (hLarge : large.circuit = nativeBellReadEval (pairs := 1) ((targetHadamardLiveAddress i q hGate chart).trans B.place)) :
    ∃ small : SharedEvalRecord B.core gates reports,
      small.circuit = nativeBellReadEval (pairs := 1) ((targetHadamardLiveAddress i q hGate chart).trans B.compact.place) ∧
      small.Placed B.activeWires large := by
  rw [B.place_compact] at hLarge
  exact targetPacketRecord_placed (nativeBellReadGateWord 1) (List.finRange 2) _ B.activeWires large hLarge

/-- The final Z packet read is placed in the same original allocated core
and retains the complete padded report. -/
theorem targetTerminalRecord_compact {v depth ambient gates reports lam cut : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) (i : Fin (targetTerminalWires lam C).length)
    (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C)) cut (protocolPreparationJobs lam C))
    (large : SharedEvalRecord ambient gates reports)
    (hLarge : large.circuit = nativePacketReadEval .z (targetTerminalLivePlacement i chart B.place)) :
    ∃ small : SharedEvalRecord B.core gates reports,
      small.circuit = nativePacketReadEval .z (targetTerminalLivePlacement i chart B.compact.place) ∧
      small.Placed B.activeWires large := by
  rw [B.place_compact] at hLarge
  exact targetPacketRecord_placed [] [0] _ B.activeWires large hLarge

/-- Every target CCZ bank packet lies in the original allocated core if it
is one of the rooted chart's selected packets. The bank is reindexed once,
independently of the later adaptive read role. -/
theorem targetCCZBank_compact {v depth ambient lam : ℕ} {C : TargetCircuit} {before after : List PreparationTreeKind}
    (B : TargetAcceptedLayout v depth ambient lam C) (P : CCZGlobalPreparationLayout v depth ambient before after)
    (hJobs : protocolPreparationJobs lam C = cczGlobalJobs depth before after) (hRoster : B.roster = P.roster)
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient) :
    let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π (cczGlobalJobs depth before after)
      P.tapes P.keys P.tapes_length P.dataFits P.keysFit
    (∀ a, place a ∈ Set.range global) →
    ∃ small : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin B.core, small.trans B.activeWires = place := by
  intro global hRange
  have hWire : ∀ a, global a = B.place (transportPreparedRosterAddress hJobs.symm a) :=
    preparationRosterWire_transport v depth ambient hJobs.symm P.bits P.base P.sourceRounds B.bits B.base B.sourceRounds P.π B.perm
      P.tapes P.keys B.tapes B.keys P.tapes_length B.tapesLength P.dataFits B.dataFits P.keysFit B.keysFit hRoster.symm
  classical
  have hActive (a : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v)) : place a ∈ Set.range B.activeWires := by
    obtain ⟨b,hb⟩ := hRange a
    rw [← hb,hWire]
    exact B.place_inActive _
  let small : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin B.core :=
    ⟨fun a => (hActive a).choose,fun a b h => place.injective
      ((hActive a).choose_spec.symm.trans ((congrArg B.activeWires h).trans (hActive b).choose_spec))⟩
  exact ⟨small,Function.Embedding.ext fun a => (hActive a).choose_spec⟩

/-- The actual CCZ stage and its immutable padded reply are a placed record
of its read roles on the same original active roster interval. -/
theorem targetCCZRecord_compact {v depth ambient gates reports lam : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C)
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin B.core)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (member : Fin 3 → Bool) (s : Fin 10)
    (large : SharedEvalRecord ambient gates reports)
    (hLarge : large.circuit = packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s)
      (targetCCZReadPlacement split tracks member s (place.trans B.activeWires))) :
    ∃ small : SharedEvalRecord B.core gates reports,
      small.circuit = packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (targetCCZReadPlacement split tracks member s place) ∧
      small.Placed B.activeWires large :=
  targetPacketRecord_placed (cczUseReadGateWord s) (cczUseReadWord s) _ B.activeWires large hLarge

end QSampVerif
