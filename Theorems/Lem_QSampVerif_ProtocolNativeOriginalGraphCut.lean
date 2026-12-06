import Theorems.Lem_QSampVerif_ProtocolGroupedBellGuard
import Theorems.Lem_QSampVerif_NativeSourceTerminalLogRealization
import Theorems.Lem_QSampVerif_NativeMBQCOriginalGraphTerminalPath
import Theorems.Lem_QSampVerif_NativeAdaptivePrefixShift
import Theorems.Lem_QSampVerif_ProtocolFrontProver
import Theorems.Lem_QSampVerif_RSPCompiledBellController

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 13100

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay
open scoped Classical Matrix

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup

/-- After the original Bell branch, the full preparation cut
is exactly the retained graph and terminal controller with its honest
source labels and private graph mask. The same prover raw path and
square physical Kraus product are used on arbitrary incoming density. -/
theorem protocolNativeOriginalGraphCut_of_bell
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape later : Str) (sourceHistory : Transcript)
    (log : RSPAttemptLog) (bellQuestion bellReply : Str) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let count := mbqcPlanEdgeRounds plans+(mbqcOriginalTerminalSizes plans).sum
    let before := sourceHistory++[(bellQuestion,bellReply)]
    let keys := rspMBQCKeyList log m (mbqcKeyTape tape bits m)
    let mask := mbqcMaskTape tape bits m
    let actual tr := (V.next (V.view x tape tr)).take (V.msgBound x)
    let retained := retainedNext plans keys mask front x
    let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,sourceHistory) →
    p.modes.length ≤ log.retained.length →
    let passes := rspAttemptChecks p.calibration p.defect p.modes.length log &&
      rspTagReplyAccepted p.side log (bellReply.take (V.msgBound x))
    front.rounds x = start+count ∧ ∀ a : Path P start count,
      let tail := adaptiveResourceHistory P retained start count a []
      adaptiveResourceHistory P actual start count a before = before++tail ∧
      adaptivePathKraus P actual start count a before = adaptivePathKraus P retained start count a [] ∧
      ((front.output (front.view x tape (before++tail))).isSome = true ↔ (passes && validateCopies plans 0 keys mask front x tail) = true) := by
  intro x plans p N start bits m count before keys mask actual retained inst hReal hKeep passes
  let _ : NeZero p.side := inst
  have hFrontTape := hFront lam C tape
  have hGeo : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C := protocolRosterPlansFromTape_geometry lam C _ tape
  have hCols (i : Fin (dimensions plans).length) : 0 < (dimensions plans)[i].2 := by
    change (plans.map MBQCCopyPlan.dimensions)[i].2 > 0
    have hm : (plans.map MBQCCopyPlan.dimensions)[i] ∈ protocolPreparationGeometry lam C := by
      rw [← hGeo]
      exact List.getElem_mem i.isLt
    exact protocolPreparationGeometry_columns lam C _ hm
  have hLen : before.length = start := by
    have he : sourceHistory.length = 2*N := hReal.1
    simp only [before,List.length_append,List.length_singleton,he,start]
  have hClk : front.rounds x = start+count := by
    have hc := hFrontTape.2.2.2.2.2.2.1
    change front.rounds x = start+mbqcPlanEdgeRounds plans+(List.map MBQCDimensions.terminalRounds (protocolPreparationGeometry lam C)).sum at hc
    rw [← hGeo,← mbqcVerifierCopies_terminalRounds 0 0 start plans,terminal_sizes plans start hCols] at hc
    change front.rounds x = start+mbqcPlanEdgeRounds plans+(mbqcOriginalTerminalSizes plans).sum at hc
    simpa only [count,Nat.add_assoc] using hc
  have hValid : p.Valid := hFrontTape.2.2.2.1
  have hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)) := by
    unfold p protocolPreparationFrontSetup
    rfl
  have hMsg : front.msgBound x = p.messageCap := hFrontTape.2.2.2.2.2.2.2.2.1
  have hCap3 : 3 ≤ front.msgBound x := by
    rw [hMsg]
    unfold p protocolPreparationFrontSetup rspSetupFromModes
    change 3 ≤ protocolPreparationFrontCap (family lam C) b lam C (suffix x).length
    unfold protocolPreparationFrontCap protocolFrontCap rspHonestMessageCap
    dsimp only
    omega
  have hLog := hReal.appendBell_log bellQuestion bellReply
  have hAccepted := hReal.accepted_appendBell bellQuestion bellReply
  have hRaw (r : Transcript) : r.map (fun row => row.2.take (front.msgBound x)) =
      r.map (fun row => row.2.take (V.msgBound x)) := by simp only [hCap]
  have hMessage (tail : Transcript) (hTail : tail.length < count) : actual (before++tail) = retained tail := by
    have ht : (before++tail).length < front.rounds x := by simp only [List.length_append,hLen,hClk]; omega
    have hSent := hNext lam C tape (before++tail) ht
    have hSpec := (hFrontTape.2.2.2.2.2.2.2.2.2 (before++tail)).2.1
    have hSetup := (hFrontTape.2.2.2.2.2.2.2.2.2 before).1
    have hLog' : log = rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
        (sourceFirstDecoder p.evalCode) tape (before.map fun row => row.2.take (front.msgBound x)) := by
      rw [hRaw before]
      exact hLog.symm
    have hh := frontNext_afterBell_clipped S setup front x tape (mbqcKeyTape tape bits m) mask p plans before tail log
      hCols hCap3 hSetup hValid (protocolRosterPlansFromTape_valid lam C _ tape) hModes hLog' hKeep hTail (hLen.symm ▸ hSpec)
    change (V.next (V.view x tape (before++tail))).take (V.msgBound x) = retained tail
    rw [hSent,hCap]
    exact hh
  refine ⟨hClk,fun a => ?_⟩
  intro tail
  obtain ⟨hHist,hK⟩ := adaptiveResourceHistoryKraus_prefixShift P actual retained before count hMessage start a
  refine ⟨hHist,hK,?_⟩
  have ht : tail.length = count := by simp only [tail,adaptiveResourceHistory_length,List.length_nil,Nat.zero_add]
  have hEnd : start+mbqcPlanEdgeRounds plans ≤ (before++tail).length := by
    rw [List.length_append,hLen,ht]
    unfold count
    omega
  have hOut := (hFrontTape.2.2.2.2.2.2.2.2.2 (before++tail)).2.2 hEnd
  have hTake : (before++tail).take start = before := by rw [← hLen,List.take_append_length]
  rw [hTake,← hMsg,hRaw before] at hOut
  let letters := before.map (fun row => row.2.take (V.msgBound x))
  let logNow := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
    (sourceFirstDecoder p.evalCode) tape letters
  let accepts := rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
    (sourceFirstDecoder p.evalCode) tape letters
  change front.output (front.view x tape (before++tail)) =
    if accepts && validateCopies plans start (rspMBQCKeyList logNow m (mbqcKeyTape tape bits m)) mask front x (before++tail)
    then some [] else none at hOut
  have hPhysicalLog : logNow = log := hLog
  have hPhysicalGuard : accepts = passes := hAccepted
  rw [hPhysicalLog,hPhysicalGuard] at hOut
  rw [← hLen,validateCopies_append] at hOut
  rw [hOut]
  cases passes <;> cases validateCopies plans 0 keys mask front x tail <;> decide

end QSampVerif.HNTest.NativeMeasurement
