import Theorems.Lem_QSampVerif_ProtocolPreparedFinishRealization
import Theorems.Lem_QSampVerif_ProtocolPreparedKeepSeed
import Theorems.Lem_QSampVerif_RSPMBQCRetainedController

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 9500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript MBQCSharedRecords RSPMBQCSharedReplay

attribute [local irreducible] protocolScale

/-- The canonical log's retained labels are exactly the chronologically
indexed inputs used by the compact effect. -/
theorem rspTagLabelLog_retainedLabels {r : ℕ} (axes : Fin (r*r) → Fin 9 → Axis) (labels : Fin (r*r) → Qubits 9) :
    (rspTagLabelLog r axes (fun i => List.ofFn (labels i))).retainedLabels =
      List.ofFn (fun i => (axes i,labels i)) := by
  simp only [rspTagLabelLog,RSPAttemptLog.retainedLabels,List.reverse_reverse,List.map_map]
  rw [← List.ofFn_id,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  change (axes i,fun j : Fin 9 => (List.ofFn (labels i)).getD j.val false) = _
  congr 1
  funext j
  rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos j.isLt]
  rfl

/-- An accepted canonical retained transcript supplies a realizing
history for the original finish callback. The subsequent work uses the
original compact coordinates and an empty disclosure reply. -/
theorem protocolCanonicalFinishHistory {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCap : V.msgBound = front.msgBound) (lam : ℕ) (C : TargetCircuit) (referenceTape : Str)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε : ε < (1/512 : ℝ)) (hSmall : protocolPreparationError lam C ε ≤ 1)
    (hCorrect : S.CorrectWithin ((protocolScale lam C.encode.length)^b) protocolSourceDepth sourceCircuit.size ε) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let r := p.side
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let start := 2*N+1
    let later := referenceTape.drop sourceBits
    let m := mbqcPlanVertices plans
    let keyTape := mbqcKeyTape referenceTape sourceBits m
    let maskTape := mbqcMaskTape referenceTape sourceBits m
    letI : NeZero r := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    ∀ (hArea : p.modes.length = r*r) (hM : m ≤ r*r)
      (axes : Fin (r*r) → Fin 9 → Axis) (labels : Fin (r*r) → Qubits 9) (msg bell : Str) (post : Transcript),
      (∀ i : Fin p.modes.length, ∃ θ : Fin 4, p.modes[i].axis θ = axes (Fin.cast hArea i) 0) →
      bell.length ≤ V.msgBound x → start+post.length = front.rounds x →
      (RSPMBQCSharedReplay.mbqcRetainedContinuation plans hM V x keyTape maskTape).accept axes labels ((msg,bell)::post) = true →
      ∃ tape history, ProtocolPreparedFinishHistory S p front V x later (List.ofFn (fun i => (axes i,labels i)))
        (post.map (fun row => row.2.take (V.msgBound x))++[[]]) (tape,history) := by
  intro x plans p r N sourceBits start later m keyTape maskTape
    hArea hM axes labels msg bell post hModes hBell hFull hAccept
  let _ : NeZero r := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
  let log := rspTagLabelLog r axes (fun i => List.ofFn (labels i))
  let keys := rspMBQCKeyList log m keyTape
  let synthAxes (i : Fin p.modes.length) := axes (Fin.cast hArea i)
  let synthLabels (i : Fin p.modes.length) := labels (Fin.cast hArea i)
  have hLog : log.retainedLabels = List.ofFn (fun i => (axes i,labels i)) :=
    rspTagLabelLog_retainedLabels axes labels
  have hLog' : log.retainedLabels = List.ofFn (fun i => (synthAxes i,synthLabels i)) := by
    rw [hLog]
    apply List.ext_getElem
    · simp only [List.length_ofFn,hArea]
    · intro i hi hj
      rw [List.getElem_ofFn,List.getElem_ofFn]
      rfl
  have hGeo : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C :=
    protocolRosterPlansFromTape_geometry lam C (offset x).length referenceTape
  have hSeed : ∃ coin : Qubits p.bits, rspChoosePreparation p.calibration p.modes.length p.defect coin = true :=
    protocolPreparedKeepSeed (family lam C) b lam C (suffix x).length plans hGeo ε hε₀ hSmall
  change (rspTagReplyAccepted r log bell && validateCopies plans 0 keys maskTape V x post) = true at hAccept
  rw [Bool.and_eq_true] at hAccept
  obtain ⟨hTag,hTrap⟩ := hAccept
  let prior := List.replicate start (([],[]) : Str × Str)
  have hRel : validateCopies plans start keys maskTape V x (prior++post) =
      validateCopies plans 0 keys maskTape V x post := by
    simpa only [prior,List.length_replicate] using validateCopies_append plans keys maskTape V x prior post
  have hTrap' : validateCopies plans start keys maskTape V x (prior++post) = true := hRel.trans hTrap
  obtain ⟨tape,history,hHistory⟩ := protocolPreparedFinishHistory_of_correct hFront hCap lam C referenceTape log bell post ε hε hCorrect
    synthAxes synthLabels hLog' hModes hSeed hBell hFull hTag hTrap'
  refine ⟨tape,history,?_⟩
  exact hLog ▸ hHistory

end QSampVerif.HNTest.NativeMeasurement
