import Theorems.Lem_QSampVerif_ProtocolPreparedFinishEffect
import Theorems.Lem_QSampVerif_RSPPreparedSourceHistory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ
attribute [local irreducible] protocolScale

/-- Join a realized source prefix to the original Bell and copy replies.
The resulting native finish history has the literal accepted preparation
and empty disclosure reply at the original absolute clock. -/
theorem protocolPreparedFinishHistory_from_source {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCap : V.msgBound = front.msgBound) (lam : ℕ) (C : TargetCircuit)
    (referenceTape : Str) (labelsLog : RSPAttemptLog) (bell : Str) (post : Transcript) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let start := 2*N+1
    let later := referenceTape.drop sourceBits
    let fake := List.replicate start (([],[]) : Str × Str) ++ post
    let m := mbqcPlanVertices plans
    let keyTape := mbqcKeyTape referenceTape sourceBits m
    let maskTape := mbqcMaskTape referenceTape sourceBits m
    let copies := mbqcVerifierCopies 0 0 start plans
    letI : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    ∀ (tape : Str) (raw : List Str), tape.drop sourceBits = later → raw.length = 2*N →
      (∀ w ∈ raw, w.length ≤ V.msgBound x) → bell.length ≤ V.msgBound x →
      start+post.length = front.rounds x →
      let source := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
        (sourceFirstDecoder p.evalCode) tape raw
      source.retainedLabels = labelsLog.retainedLabels →
      rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) tape (raw++[bell]) = rspTagReplyAccepted p.side source bell →
      rspTagReplyAccepted p.side labelsLog bell = true →
      (copies.map (fun q => (q.layout.replay q.choice (rspMBQCKeyList labelsLog m keyTape) maskTape V x fake).accepts q.layout.columns)).all id = true →
      ∃ history, ProtocolPreparedFinishHistory S p front V x later labelsLog.retainedLabels
        (post.map (fun row => row.2.take (V.msgBound x))++[[]]) (tape,history) := by
  intro x boundary plans p N sourceBits start later fake m keyTape maskTape copies
    tape raw hTape hLen hRaw hBell hFull source hLabel hSrc hTag hTrap
  let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
  have hBound : sourceBits ≤ boundary := hFront.sourceCoins_le_preparationOffset lam C referenceTape
  have hPlan : protocolRosterPlansFromTape lam C boundary tape = plans :=
    protocolRosterPlansFromTape_eq_of_drop lam C sourceBits boundary tape referenceTape hBound hTape
  have hBit (j : ℕ) (hj : sourceBits ≤ j) : tape.getD j false = referenceTape.getD j false := by
    have he := congrArg (fun t : Str => t[j-sourceBits]?) hTape
    simp only [later,List.getElem?_drop,show sourceBits+(j-sourceBits)=j by omega] at he
    exact congrArg (fun a : Option Bool => a.getD false) he
  have hKeys : mbqcKeyTape tape sourceBits m = keyTape := by
    apply congrArg List.ofFn
    funext i
    exact hBit _ (by omega)
  have hMasks : mbqcMaskTape tape sourceBits m = maskTape := by
    apply congrArg List.ofFn
    funext i
    exact hBit _ (by omega)
  let before := (raw++[bell]).map (fun w => (([] : Str),w))
  let original := before++post
  let history := original++[([],[])]
  have hBefore : before.length = start := by simp only [before,List.length_map,List.length_append,hLen,List.length_singleton]; rfl
  have hClock : original.length = front.rounds x := by simpa only [original,List.length_append,hBefore] using hFull
  have hF := hFront lam C tape
  change protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length tape = plans at hPlan
  simp only [hPlan] at hF
  obtain ⟨_,_,_,_,_,_,hFrontClock,_,hFrontCap,hReplay⟩ := hF
  have hFrontClock' : front.rounds x = start+mbqcPlanEdgeRounds plans+
      ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum := hFrontClock
  have hFirst : start+mbqcPlanEdgeRounds plans ≤ original.length := by rw [hClock,hFrontClock']; exact Nat.le_add_right ..
  have hPrefix : original.take start = before := by
    change (before++post).take start = before
    rw [← hBefore,List.take_append_length]
  have hClip : (original.take start).map (fun row => row.2.take (V.msgBound x)) = raw++[bell] := by
    rw [hPrefix]
    change ((raw++[bell]).map (fun w => (([] : Str),w))).map (fun row => row.2.take (V.msgBound x)) = _
    rw [List.map_map, List.map_congr_left (g := id), List.map_id]
    intro w hw
    rcases List.mem_append.mp hw with hr | ht
    · exact List.take_of_length_le (hRaw w hr)
    · obtain rfl := List.mem_singleton.mp ht
      exact List.take_of_length_le hBell
  have hPrefixLog : rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (raw++[bell]) = source := by
    rw [← rspVerifierPrefixLog_takeBeforeTag S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (raw++[bell]) N (by simp only [List.length_append,hLen,List.length_singleton]; omega)]
    rw [← show raw.length = 2*N from hLen,List.take_append_length]
  have hAcceptedSource : rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape (raw++[bell]) = true :=
    hSrc.trans ((rspTagReplyAccepted_eq_of_retainedLabels p.side source labelsLog bell hLabel).trans hTag)
  have hCopied (j : ℕ) (hj : start ≤ j) :
      ((original.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
        ((fake.getD j ([],[])).2.take (V.msgBound x)).getD 0 false := by
    have ho : before.length ≤ j := hBefore.symm ▸ hj
    have hf : (List.replicate start (([],[]) : Str × Str)).length ≤ j := by simpa only [List.length_replicate] using hj
    simp only [original,fake,List.getD_eq_getElem?_getD,List.getElem?_append_right ho,List.getElem?_append_right hf,
      hBefore,List.length_replicate]
  have hChecks := mbqcPreparationChecks_eq_of_sourceLog start plans
    (rspMBQCKeyList labelsLog m keyTape) maskTape V x original fake hCopied
  have hCapEq : V.msgBound x = p.messageCap := (congrFun hCap x).trans hFrontCap
  let clipped := (original.take start).map (fun row => row.2.take p.messageCap)
  let logged := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
    (sourceFirstDecoder p.evalCode) tape clipped
  have hOutput : front.output (front.view x tape original) =
      (if rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) tape clipped &&
        (copies.map (fun q => (q.layout.replay q.choice (rspMBQCKeyList logged m (mbqcKeyTape tape sourceBits m))
          (mbqcMaskTape tape sourceBits m) front x original).accepts q.layout.columns)).all id
      then some [] else none) := (hReplay original).2.2 hFirst
  have hClipped : clipped = raw++[bell] := by
    unfold clipped
    rw [← hCapEq]
    exact hClip
  have hLogged : logged = source := by unfold logged; rw [hClipped]; exact hPrefixLog
  rw [hClipped,hAcceptedSource,hLogged,hKeys,hMasks,
    rspMBQCKeyList_eq_of_retainedLabels source labelsLog m keyTape hLabel,Bool.true_and] at hOutput
  have hChecks' :
    (copies.map fun q => (q.layout.replay q.choice (rspMBQCKeyList labelsLog m keyTape) maskTape front x original).accepts q.layout.columns).all id = true := by
    have h := hChecks.trans hTrap
    unfold MBQCCopyLayout.replay at h ⊢
    simpa only [hCap] using h
  have hPass : (front.output (front.view x tape original)).isSome = true := by
    rw [hOutput,show _ = true from hChecks']
    rfl
  refine ⟨history,?_⟩
  have hLength : history.length = front.rounds x+1 := by simp only [history,List.length_append,hClock,List.length_singleton]
  have hRead : history.take (front.rounds x) = original := by
    change (original++[([],[])]).take (front.rounds x) = original
    rw [← hClock,List.take_append_length]
  have hSrc : history.take start = before := by
    change ((before++post)++[([],[])]).take start = before
    rw [List.append_assoc,← hBefore,List.take_append_length]
  have hPost : history.drop start = post++[([],[])] := by
    change ((before++post)++[([],[])]).drop start = post++[([],[])]
    rw [List.append_assoc,← hBefore,List.drop_left]
  refine ⟨hLength,by rwa [hRead],hTape,?_,?_⟩
  · change (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape ((history.take start).map fun row => row.2.take (V.msgBound x))).retainedLabels = _
    rw [hSrc,← hPrefix,hClip,hPrefixLog]
    exact hLabel
  · rw [hPost,List.map_append]
    simp

/-- Under the native source correctness bound, every accepted canonical
Bell-and-copy branch with the scheduled preparation modes realizes the
original authenticated finish effect's private history. -/
theorem protocolPreparedFinishHistory_of_correct {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCap : V.msgBound = front.msgBound) (lam : ℕ) (C : TargetCircuit)
    (referenceTape : Str) (labelsLog : RSPAttemptLog) (bell : Str) (post : Transcript)
    (ε : ℝ) (hε : ε < (1/512 : ℝ))
    (hCorrect : S.CorrectWithin ((protocolScale lam C.encode.length)^b) protocolSourceDepth sourceCircuit.size ε) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let start := 2*N+1
    let later := referenceTape.drop sourceBits
    let fake := List.replicate start (([],[]) : Str × Str) ++ post
    let m := mbqcPlanVertices plans
    let keyTape := mbqcKeyTape referenceTape sourceBits m
    let maskTape := mbqcMaskTape referenceTape sourceBits m
    let copies := mbqcVerifierCopies 0 0 start plans
    letI : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    ∀ (axes : Fin p.modes.length → Fin 9 → Axis) (labels : Fin p.modes.length → Qubits 9),
      labelsLog.retainedLabels = List.ofFn (fun i => (axes i,labels i)) →
      (∀ i : Fin p.modes.length, ∃ θ : Fin 4, p.modes[i].axis θ = axes i 0) →
      (∃ coin : Qubits p.bits, rspChoosePreparation p.calibration p.modes.length p.defect coin = true) →
      bell.length ≤ V.msgBound x → start+post.length = front.rounds x →
      rspTagReplyAccepted p.side labelsLog bell = true →
      (copies.map (fun q => (q.layout.replay q.choice (rspMBQCKeyList labelsLog m keyTape) maskTape V x fake).accepts q.layout.columns)).all id = true →
      ∃ tape history, ProtocolPreparedFinishHistory S p front V x later labelsLog.retainedLabels
        (post.map (fun row => row.2.take (V.msgBound x))++[[]]) (tape,history) := by
  intro x boundary plans p N sourceBits start later fake m keyTape maskTape copies
    axes labels hLabels hModes hSeed hBell hFull hTag hTrap
  obtain ⟨hSource,hFit,_,hValid,_,_,_,_,hWidth,_⟩ := hFront lam C referenceTape
  let _ : NeZero p.side := ⟨hValid.2.2.2.1.ne'⟩
  let src := family lam C
  have hCode : p.evalCode = sourceCircuit.code := congrArg COCircuit.code hSource
  have hCapBound : src.reports ≤ V.msgBound x := by
    rw [congrFun hCap x,hWidth]
    change src.reports ≤ protocolFrontCap _ src _
    unfold protocolFrontCap rspHonestMessageCap
    omega
  have hEvalCap (W : Fin 9 → Axis) (g : Qubits (S.genCoins p.security p.depth))
      (e : Qubits (S.encCoins p.security (Question.frameWidth 9))) :
      let keys := S.gen p.security p.depth (List.ofFn g)
      let q := (preparationQuestion 9 W).fixedCode (Question.frameWidth 9)
      let ct := S.enc p.security keys.1 q (List.ofFn e)
      (S.eval keys.2 sourceCircuit.code ct).outW.length ≤ V.msgBound x := by
    intro keys q ct
    have hLen : q.length = Question.frameWidth 9 :=
      (preparationQuestion 9 W).fixedCode_length _ ((preparationQuestion 9 W).code_fits_of_jointSize (by change 0 ≤ 3; decide))
    let e' : Qubits (S.encCoins p.security q.length) :=
      fun i => e (Fin.cast (congrArg (S.encCoins p.security) hLen) i)
    have hEnc : List.ofFn e' = List.ofFn e := by
      apply List.ext_getElem
      · simp only [List.length_ofFn,hLen]
      · intro i hi hj
        rw [List.getElem_ofFn,List.getElem_ofFn]
        rfl
    have h := (hFit q hLen g e').2.2.2
    change (S.eval keys.2 sourceCircuit.code (S.enc p.security keys.1 q (List.ofFn e'))).outW.length ≤ src.reports at h
    rw [hEnc] at h
    exact h.trans hCapBound
  have hN : p.modes.length ≤ N := by
    have hKeep := (rspAttemptCount_honest_margins p.calibration p.modes.length p.defect hValid.1 hValid.2.1 hValid.2.2.1).1
    have hQ : rspKeepProbability p.calibration p.modes.length p.defect ≤ 1 := by
      unfold rspKeepProbability
      have hDen := rspCalibrationNumerator_pos p.calibration p.modes.length p.defect hValid.1 hValid.2.1 hValid.2.2.1
      refine (div_le_one (by exact_mod_cast pow_pos hDen 2)).mpr ?_
      exact_mod_cast rspKeepNumerator_le_denominator p.calibration p.modes.length p.defect hValid.1 hValid.2.2.1
    have hReal : (p.modes.length : ℝ) ≤ N := by
      change (4 : ℝ)*p.modes.length ≤ N * rspKeepProbability p.calibration p.modes.length p.defect at hKeep
      have hMul := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) N)
      linarith [Nat.cast_nonneg (α := ℝ) p.modes.length]
    exact_mod_cast hReal
  obtain ⟨tape,raw,hTape,hRawLen,hRawFit,hLog,hSourceBell⟩ := rspPreparedSourceHistory_of_correct
    p.security p.depth p.bits p.calibration p.defect p.side (V.msgBound x) p.modes later axes labels
    sourceCircuit.size ε hCorrect hε le_rfl le_rfl hN hSeed hModes hEvalCap
  let log (code : Str) := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
    (sourceFirstDecoder code) tape raw
  have hLog' : (log p.evalCode).retainedLabels = labelsLog.retainedLabels :=
    (congrArg (fun l => l.retainedLabels) (congrArg log hCode)).trans (hLog.trans hLabels.symm)
  let pass (code : Str) := rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
    (sourceFirstDecoder code) tape (raw++[bell])
  have hTag' : pass p.evalCode = rspTagReplyAccepted p.side (log p.evalCode) bell :=
    (congrArg pass hCode).trans ((hSourceBell bell).trans
      (congrArg (fun w => rspTagReplyAccepted p.side w bell) (congrArg log hCode).symm))
  refine ⟨tape,?_⟩
  exact protocolPreparedFinishHistory_from_source hFront hCap lam C referenceTape labelsLog bell post
    tape raw hTape hRawLen hRawFit hBell hFull hLog' hTag' hTag hTrap

end QSampVerif.HNTest.NativeMeasurement
