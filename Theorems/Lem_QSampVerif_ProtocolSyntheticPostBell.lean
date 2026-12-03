import Theorems.Lem_QSampVerif_ProtocolPostBellSuffix
import Theorems.Lem_QSampVerif_RSPSyntheticPostBellHistory

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 9500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
attribute [local irreducible] protocolScale

private theorem tag_of_accepted_source (S : QFHEScheme) (κ L bits C₀ d r : ℕ) [NeZero r]
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str)
    (hPass : rspVerifierAccepted S κ L bits C₀ d r modes decode tape raw = true) :
    rspTagReplyAccepted r (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw)
      (raw.getD (2*rspAttemptCount C₀ modes.length d) []) = true := by
  unfold rspVerifierAccepted at hPass
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hPass
  rw [← rspVerifierPrefixLog_takeBeforeTag S κ L bits C₀ d modes decode tape raw (rspAttemptCount C₀ modes.length d)
    hPass.1.1.le]
  exact hPass.2

/-- From the original accepted Bell report onward, the exact verifier
commands and output are computable from the copied retained labels,
independent source advice, and the genuine later private tape and replies.
The hypothesis on the original prefix retains its actual score decision. -/
theorem ProtocolPostBellSuffixCallbacksWith.synthetic_view_eq {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {omitOutgoing : Bool}
    (hSuffix : ProtocolPostBellSuffixCallbacksWith S b V suffix offset family omitOutgoing) (lam : ℕ) (C : TargetCircuit)
    (originalTape : Str) (original : Transcript) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length originalTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let start := 2*N+1
    let cap := V.msgBound x
    let raw := original.map (fun row => row.2.take cap)
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) originalTape raw
    let bell := raw.getD (2*N) []
    let after := V.rounds x-start
    ∀ (A : RSPPreparedSourceAdvice S p.security p.depth cap) (seed : Qubits p.bits)
      (axes : Fin p.modes.length → Fin 9 → Axis) (labels : Fin p.modes.length → Qubits 9),
      p.evalCode = sourceCircuit.code → original.length = start → p.modes.length ≤ N →
      rspChoosePreparation p.calibration p.modes.length p.defect seed = true →
      (∀ i : Fin p.modes.length, ∃ θ : Fin 4, p.modes[i].axis θ = axes i 0) →
      log.retainedLabels = List.ofFn (fun i => (axes i,labels i)) →
      (∀ _ : NeZero p.side, rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) originalTape raw = true) →
      let later := originalTape.drop sourceBits
      let rows := A.attemptRows (N := N) seed p.modes axes labels
      let view (tail : Transcript) := rspSyntheticView x later rows bell
        (tup ((replayTail omitOutgoing tail).flatMap fun row => [row.1.take cap,row.2.take cap]))
      (∀ tail : Transcript, tail.length = after → V.output (V.view x originalTape (original++tail)) = V.output (view tail)) ∧
      (∀ tail : Transcript, tail.length < after →
        (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x originalTape (original++tail++extra))).isSome = true) →
        V.next (V.view x originalTape (original++tail)) = V.next (view tail)) := by
  intro x plans p N sourceBits start cap raw log bell after A seed axes labels hCode hOriginal hK hSeed hMode hLabels hSource later rows view
  let tape := rows.flatMap Prod.fst++later
  let hist := rspSyntheticPrefix rows bell
  let nextRaw := hist.map (fun row => row.2.take cap)
  let newLog := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
    (sourceFirstDecoder p.evalCode) tape nextRaw
  let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
  have hBell : bell.length ≤ cap := by
    unfold bell raw
    rw [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases ht : original[2*N]? with
    | none => exact Nat.zero_le _
    | some row => exact (List.length_take_le _ _)
  obtain ⟨hHist,hTape,hRows,hLabelsNew,hNew⟩ := A.syntheticPrefix_exact (C₀ := p.calibration) (d := p.defect) (r := p.side) seed p.modes axes labels later bell hK hSeed hMode hBell
  have hCong : log.retainedLabels = newLog.retainedLabels := by
    change log.retainedLabels = (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape nextRaw).retainedLabels
    rw [hCode]
    exact hLabels.trans hLabelsNew.symm
  have hNewPass (side : NeZero p.side) : rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape nextRaw = true := by
    let _ := side
    have hTag : rspTagReplyAccepted p.side log bell = true :=
      tag_of_accepted_source S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) originalTape raw (hSource side)
    have hTagNew : rspTagReplyAccepted p.side newLog bell = true :=
      (rspTagReplyAccepted_eq_of_retainedLabels p.side log newLog bell hCong).symm.trans hTag
    have hEquiv : rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) tape nextRaw = rspTagReplyAccepted p.side newLog bell := by
      change rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) tape nextRaw = rspTagReplyAccepted p.side
          (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes (sourceFirstDecoder p.evalCode) tape nextRaw) bell
      rw [hCode]
      exact hNew
    exact hEquiv.trans hTagNew
  have hReplay := hSuffix lam C originalTape tape original hist hOriginal hHist hTape.symm hCong
    (fun side => ⟨hSource side,hNewPass side⟩)
  have hView (tail : Transcript) : view tail = V.view x tape (hist++replayTail omitOutgoing tail) :=
    rspSyntheticView_eq_view V x later rows bell (replayTail omitOutgoing tail) hRows hBell
  exact ⟨fun tail h => (hReplay.1 tail h).trans (congrArg V.output (hView tail)).symm,
    fun tail h live => (hReplay.2 tail h live).trans (congrArg V.next (hView tail)).symm⟩

/-- The same synthetic replay on complete later transcript records. -/
theorem ProtocolPostBellSuffixCallbacks.synthetic_view_eq {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hSuffix : ProtocolPostBellSuffixCallbacks S b V suffix offset family) (lam : ℕ) (C : TargetCircuit)
    (originalTape : Str) (original : Transcript) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length originalTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let start := 2*N+1
    let cap := V.msgBound x
    let raw := original.map (fun row => row.2.take cap)
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) originalTape raw
    let bell := raw.getD (2*N) []
    let after := V.rounds x-start
    ∀ (A : RSPPreparedSourceAdvice S p.security p.depth cap) (seed : Qubits p.bits)
      (axes : Fin p.modes.length → Fin 9 → Axis) (labels : Fin p.modes.length → Qubits 9),
      p.evalCode = sourceCircuit.code → original.length = start → p.modes.length ≤ N →
      rspChoosePreparation p.calibration p.modes.length p.defect seed = true →
      (∀ i : Fin p.modes.length, ∃ θ : Fin 4, p.modes[i].axis θ = axes i 0) →
      log.retainedLabels = List.ofFn (fun i => (axes i,labels i)) →
      (∀ _ : NeZero p.side, rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) originalTape raw = true) →
      let later := originalTape.drop sourceBits
      let rows := A.attemptRows (N := N) seed p.modes axes labels
      let view (tail : Transcript) := rspSyntheticView x later rows bell
        (tup (tail.flatMap fun row => [row.1.take cap,row.2.take cap]))
      (∀ tail : Transcript, tail.length = after → V.output (V.view x originalTape (original++tail)) = V.output (view tail)) ∧
      (∀ tail : Transcript, tail.length < after →
        (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x originalTape (original++tail++extra))).isSome = true) →
        V.next (V.view x originalTape (original++tail)) = V.next (view tail)) :=
  ProtocolPostBellSuffixCallbacksWith.synthetic_view_eq (omitOutgoing := false) hSuffix lam C originalTape original

end QSampVerif.HNTest.NativeMeasurement
