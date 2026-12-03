import Theorems.Lem_QSampVerif_ProtocolPreparationTapeSections

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay
open BoundedStackExecution Turing

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private theorem sourcePublic_eq (p : PublicSource) (hCircuit : p.circuit = sourceCircuit) (hData : 11 ≤ p.data) :
    p = sourcePublic p.packetSize p.data p.gates p.reports hData := by
  cases p with
  | mk circuit packetSize data gates reports hFit =>
    change circuit = sourceCircuit at hCircuit
    subst circuit
    rfl

private theorem routedProver_congr {f g : Str → Str}
    (B : TM2ComputableInPolyTime (id : Str → Str) id g) [∀ k, Fintype (B.tm.Γ k)]
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (src tgt : PublicSource) (hSrc : src = tgt) (r r' N N' : ℕ) (hr : r = r') (hN : N = N')
    (cs ds : List MBQCDimensions) (hc : cs = ds) (h₁ : 11 ≤ src.circuit.k) (h₂ : 11 ≤ tgt.circuit.k)
    (hcs : mbqcVertexCount cs ≤ r*r) (hds : mbqcVertexCount ds ≤ r'*r') :
    let d := rspPublicRoutedSchedule B M src r N h₁
    let e := rspPublicRoutedSchedule B M tgt r' N' h₂
    routedSourceMBQCProver M.toTM2ComputableAux d cs (rspPublicRoutedSchedule_data_fit B M src r N h₁ cs hcs) =
      routedSourceMBQCProver M.toTM2ComputableAux e ds (rspPublicRoutedSchedule_data_fit B M tgt r' N' h₂ ds hds) := by
  subst tgt r' N' ds
  rfl

private theorem terminalSum_eq_rows (copies : List MBQCDimensions) (h : ∀ d ∈ copies, 0 < d.2) :
    (copies.map MBQCDimensions.terminalRounds).sum = (copies.map Prod.fst).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  exact if_pos (h q hq)

private theorem round_count_assoc (a b c : ℕ) : a+1+b+c = a+(b+c+1) := by omega

private def frontReplay (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier) (x tape : Str)
    (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan) (key mask : Str) (cap : ℕ) (q : Transcript) : Prop :=
  let start := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
  setup (V.view x tape q) = p.encode ∧
    RSPMBQCFrontNextSpec S setup V x tape key mask q start p plans (V.next (V.view x tape q)) ∧
    (start+mbqcPlanEdgeRounds plans ≤ q.length →
      let raw := (q.take start).map fun row => row.2.take cap
      let decode := sourceFirstDecoder p.evalCode
      let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape raw
      let alive := rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes decode tape raw
      let keys := rspMBQCKeyList log (mbqcPlanVertices plans) key
      V.output (V.view x tape q) = if alive && validateCopies plans start keys mask V x q then some [] else none)

private theorem fairTape_length_lower {a b : ℕ} (h : a = b) (f : Str → ℝ) (p : ℝ)
    (bound : p ≤ rspFairAverage (fun tape : Qubits b => f (List.ofFn tape))) :
    p ≤ rspFairAverage (fun tape : Qubits a => f (List.ofFn tape)) := by
  subst b
  exact bound

noncomputable def protocolPreparationError (lam : ℕ) (C : TargetCircuit) (ε : ℝ) : ℝ :=
  let μ := protocolScale lam C.encode.length
  let pub := protocolPreparationPublicSetup lam C
  let N := protocolPreparationPublicAttempts lam C
  Real.exp (-((8*μ : ℕ) : ℝ)/8) + Real.exp (-(9*(pub.modes.length : ℝ)/8)) +
      N*(ε+2*((2 : ℝ)^protocolCoinPrecision μ)⁻¹) + (pub.side*pub.side : ℕ)*ε

/-- Honest preparation acceptance over the original tape. -/
def ProtocolPreparationCompleteBound (V : ClassicalVerifier) (Pstar : ℕ → TargetCircuit → Prover)
    (lam : ℕ) (C : TargetCircuit) (ε : ℝ) : Prop :=
  let x := commonInput lam C
  let error := protocolPreparationError lam C ε
  (Pstar lam C).steps.length = V.rounds x ∧
  1-error ≤ rspFairAverage (fun tape : Qubits (V.coinLen x) =>
    runParty (V.party x (List.ofFn tape)) (Pstar lam C) (V.rounds x) (some []))

/-- The preparation acceptance bound applies to the original pair inside
the full protocol using its own source and tag compiler witnesses. -/
theorem protocolPreparationFront_complete {S : QFHEScheme} {b : ℕ}
    {V : ClassicalVerifier} {suffix setup offset config encodeSource : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix V setup offset config encodeSource family)
    {sourceFn tagFn : Str → Str}
    (B : TM2ComputableInPolyTime (id : Str → Str) id sourceFn) [∀ k, Fintype (B.tm.Γ k)]
    (M : TM2ComputableInPolyTime (id : Str → Str) id tagFn) [∀ k, Fintype (M.tm.Γ k)]
    (hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit)
    (hCompiler : SourceCompilerCorrect S sourceFn) (hTag : RoutedTagCompilerCorrect tagFn)
    (lam : ℕ) (C : TargetCircuit) (ε : ℝ) (hε : 0 ≤ ε)
    (hCorrect : S.CorrectWithin ((protocolScale lam C.encode.length)^b) protocolSourceDepth sourceCircuit.size ε) :
    ProtocolPreparationCompleteBound V (protocolPreparationFrontProver B M family hCircuit) lam C ε := by
  let Pstar := protocolPreparationFrontProver B M family hCircuit
  change ProtocolPreparationCompleteBound V Pstar lam C ε
  unfold ProtocolPreparationCompleteBound
  intro x error
  let μ := protocolScale lam C.encode.length
  let pub := protocolPreparationPublicSetup lam C
  let N := protocolPreparationPublicAttempts lam C
  let src := family lam C
  let suffixCap := (suffix x).length
  let copies := protocolPreparationGeometry lam C
  let m := mbqcVertexCount copies
  let w := N*rspAttemptCoinWidth S (μ^b) protocolSourceDepth (protocolCoinPrecision μ)
  let pad := 4*m+m
  let extra := pad+(protocolPreparationCoinWidths lam C).sum
  let plans0 := protocolRosterPlansFromTape lam C (offset x).length []
  let p0 := protocolPreparationFrontSetup src b lam C suffixCap plans0
  have hGeo0 : dimensions plans0 = copies := protocolRosterPlansFromTape_geometry lam C (offset x).length []
  have hNums0 := protocolPreparationPublicSetup_sameSizes src b lam C suffixCap plans0 hGeo0
  have hSide0 : pub.side = p0.side := hNums0.1
  have hCount0 : rspAttemptCount p0.calibration p0.modes.length p0.defect = N := hNums0.2.symm
  have hArea0 : mbqcPlanVertices plans0 = m := congrArg mbqcVertexCount hGeo0
  have hOffset0 : (offset x).length = w+pad := by
    have h := congrArg List.length (hFront lam C []).2.2.2.2.1
    change _ = (unary (rspFrontPreparationOffset S p0 plans0)).length at h
    change _ = (List.replicate (rspFrontPreparationOffset S p0 plans0) true).length at h
    rw [List.length_replicate] at h
    rw [h]
    unfold rspFrontPreparationOffset
    rw [hCount0,hArea0]
    change w+4*m+m = w+pad
    exact Nat.add_assoc ..
  have hCoinLen : V.coinLen x = w+extra := by
    have h := (hFront lam C []).2.2.2.2.2.2.2.1
    change V.coinLen x = rspFrontPreparationOffset S p0 plans0 + (protocolPreparationCoinWidths lam C).sum at h
    have hOff := (hFront lam C []).2.2.2.2.1
    change offset x = unary (rspFrontPreparationOffset S p0 plans0) at hOff
    have hOffLen := congrArg List.length hOff
    change (offset x).length = (List.replicate (rspFrontPreparationOffset S p0 plans0) true).length at hOffLen
    rw [List.length_replicate,hOffset0] at hOffLen
    rw [h,← hOffLen]
    exact Nat.add_assoc ..
  have hRounds0 := (hFront lam C []).2.2.2.2.2.2.1
  have hProverRounds := protocolPreparationFrontProver_rounds B M family hCircuit b lam C suffixCap plans0 hGeo0
  have hLength : (Pstar lam C).steps.length = V.rounds x := hProverRounds.trans hRounds0.symm
  refine ⟨hLength,?_⟩
  let physical (tape : Str) := runParty (V.party x tape) (Pstar lam C) (V.rounds x) (some [])
  refine fairTape_length_lower hCoinLen physical (1-error) ?_
  refine rspFairAverage_append_lower (a := w) (b := extra) (fun tape => physical (List.ofFn tape)) (1-error) ?_
  intro tail
  let later := List.ofFn tail
  let plans := protocolRosterPlansFromTape lam C pad later
  let p := protocolPreparationFrontSetup src b lam C suffixCap plans
  let key := mbqcKeyTape later 0 m
  let mask := mbqcMaskTape later 0 m
  have hPlanShift (tape : Str) (ht : tape.length = w) :
      protocolRosterPlansFromTape lam C (offset x).length (tape++later) = plans := by
    rw [hOffset0,← ht]
    exact protocolRosterPlansFromTape_append_shift lam C pad tape later
  have hGeo : dimensions plans = copies := protocolRosterPlansFromTape_geometry lam C pad later
  have hArea : mbqcPlanVertices plans = m := congrArg mbqcVertexCount hGeo
  have hNums := protocolPreparationPublicSetup_sameSizes src b lam C suffixCap plans hGeo
  have hSide : pub.side = p.side := hNums.1
  have hN : rspAttemptCount p.calibration p.modes.length p.defect = N := hNums.2.symm
  have hValid : p.Valid := protocolPreparationFrontSetup_valid src b lam C suffixCap plans
  let _ : NeZero p.side := ⟨hValid.2.2.2.1.ne'⟩
  have hW : rspAttemptCount p.calibration p.modes.length p.defect * rspAttemptCoinWidth S p.security p.depth p.bits = w := by
    rw [hN]
    rfl
  have hKeyMask (tape : Str) (ht : tape.length = w) :
      mbqcKeyTape (tape++later) (rspAttemptCount p.calibration p.modes.length p.defect * rspAttemptCoinWidth S p.security p.depth p.bits)
        (mbqcPlanVertices plans) = key ∧
      mbqcMaskTape (tape++later) (rspAttemptCount p.calibration p.modes.length p.defect * rspAttemptCoinWidth S p.security p.depth p.bits)
        (mbqcPlanVertices plans) = mask := by
    rw [hW,hArea,← ht]
    exact mbqcPrivateTape_append m tape later
  have hCap0 : V.msgBound x = p0.messageCap := (hFront lam C []).2.2.2.2.2.2.2.2.1
  let capPublic := rspHonestMessageCap pub.side N src.packetSize src.reports + suffixCap
  have hCapPublic0 : p0.messageCap = capPublic := by
    have h : p0.messageCap = rspHonestMessageCap p0.side (rspAttemptCount p0.calibration p0.modes.length p0.defect)
        src.packetSize src.reports+suffixCap := protocolPreparationFrontSetup_cap src b lam C suffixCap plans0 hGeo0
    rw [← hSide0,hCount0] at h
    exact h
  have hCapPublic : p.messageCap = capPublic := by
    have h : p.messageCap = rspHonestMessageCap p.side (rspAttemptCount p.calibration p.modes.length p.defect)
        src.packetSize src.reports+suffixCap := protocolPreparationFrontSetup_cap src b lam C suffixCap plans hGeo
    rw [← hSide,hN] at h
    exact h
  have hCapEq : V.msgBound x = p.messageCap := (hCap0.trans hCapPublic0).trans hCapPublic.symm
  have hCap : rspHonestMessageCap p.side (rspAttemptCount p.calibration p.modes.length p.defect) src.packetSize src.reports ≤ V.msgBound x := by
    let needed := rspHonestMessageCap p.side (rspAttemptCount p.calibration p.modes.length p.defect) src.packetSize src.reports
    have h : p.messageCap = needed+suffixCap := protocolPreparationFrontSetup_cap src b lam C suffixCap plans hGeo
    have hv : V.msgBound x = needed+suffixCap := hCapEq.trans h
    change needed ≤ V.msgBound x
    exact (Nat.le_add_right needed suffixCap).trans_eq hv.symm
  have hRounds : V.rounds x = 2*N+(mbqcPlanEdgeRounds plans+((dimensions plans).map Prod.fst).sum+1) := by
    have h := hLength.symm.trans (protocolPreparationFrontProver_rounds B M family hCircuit b lam C suffixCap plans hGeo)
    change V.rounds x = 2*rspAttemptCount p.calibration p.modes.length p.defect+1+mbqcPlanEdgeRounds plans+
      (copies.map MBQCDimensions.terminalRounds).sum at h
    have hTerm : (copies.map MBQCDimensions.terminalRounds).sum = ((dimensions plans).map Prod.fst).sum := by
      rw [hGeo]
      exact terminalSum_eq_rows copies (protocolPreparationGeometry_columns lam C)
    rw [hN,hTerm] at h
    exact h.trans (round_count_assoc (2*N) (mbqcPlanEdgeRounds plans) ((dimensions plans).map Prod.fst).sum)
  have hSourceK : src.circuit.k = 11 := congrArg COCircuit.k (hCircuit lam C)
  have hCode : p.evalCode = sourceCircuit.code := congrArg COCircuit.code (hCircuit lam C)
  have hSourceW : 11 ≤ src.circuit.k := hSourceK.ge
  have hFit : 11 ≤ src.data := hSourceW.trans src.inputFits
  have hPackets : SourcePacketsFit S p.security p.depth src.packetSize src.data src.gates src.reports := (hFront lam C []).2.1
  have hPlans := protocolRosterPlansFromTape_valid lam C pad later
  have hCols (i : Fin (dimensions plans).length) : 0 < ((dimensions plans).get i).2 := by
    have hm : (dimensions plans).get i ∈ dimensions plans := List.get_mem (dimensions plans) i
    have hs : (dimensions plans).get i ∈ copies := hGeo ▸ hm
    exact protocolPreparationGeometry_columns lam C _ hs
  have hM : mbqcPlanVertices plans ≤ p.side*p.side := by
    rw [hArea,← hSide]
    exact protocolPreparationPublic_fits lam C
  have hViews (tape : Str) (ht : tape.length = w) (q : Transcript) :
      frontReplay S setup V x (tape++later) p plans key mask (V.msgBound x) q := by
    let full := tape++later
    let spec (ps : List MBQCCopyPlan) : Prop :=
      let v := protocolPreparationFrontSetup src b lam C suffixCap ps
      let _ : NeZero v.side := ⟨(protocolPreparationFrontSetup_valid src b lam C suffixCap ps).2.2.2.1.ne'⟩
      let n := rspAttemptCount v.calibration v.modes.length v.defect
      let bytes := n*rspAttemptCoinWidth S v.security v.depth v.bits
      frontReplay S setup V x full v ps (mbqcKeyTape full bytes (mbqcPlanVertices ps))
        (mbqcMaskTape full bytes (mbqcPlanVertices ps)) v.messageCap q
    have hOrig : spec (protocolRosterPlansFromTape lam C (offset x).length full) :=
      (hFront lam C full).2.2.2.2.2.2.2.2.2 q
    have h : spec plans := hPlanShift tape ht ▸ hOrig
    let n := rspAttemptCount p.calibration p.modes.length p.defect
    let bytes := n*rspAttemptCoinWidth S p.security p.depth p.bits
    change frontReplay S setup V x (tape++later) p plans (mbqcKeyTape (tape++later) bytes (mbqcPlanVertices plans))
      (mbqcMaskTape (tape++later) bytes (mbqcPlanVertices plans)) p.messageCap q at h
    have hk : mbqcKeyTape (tape++later) bytes (mbqcPlanVertices plans) = key := (hKeyMask tape ht).1
    have hm : mbqcMaskTape (tape++later) bytes (mbqcPlanVertices plans) = mask := (hKeyMask tape ht).2
    rw [hk,hm,← hCapEq] at h
    exact h
  let params := sourcePublic src.packetSize src.data src.gates src.reports hFit
  let d := rspPublicRoutedSchedule B M params p.side (rspAttemptCount p.calibration p.modes.length p.defect) (by exact le_rfl)
  let Q := routedSourceMBQCProver M.toTM2ComputableAux d (dimensions plans)
    (rspPublicRoutedSchedule_data_fit B M params p.side _ (by exact le_rfl) (dimensions plans) hM)
  have hQ : Pstar lam C = Q := by
    have h := routedProver_congr B M src params (sourcePublic_eq src (hCircuit lam C) hFit) pub.side p.side N
      (rspAttemptCount p.calibration p.modes.length p.defect) hNums.1 hNums.2 copies (dimensions plans) hGeo.symm
      hSourceW (by exact le_rfl) (protocolPreparationPublic_fits lam C) hM
    exact h
  have hBound := honestRoutedMBQCFairCompleteness B M src.packetSize src.data src.gates src.reports hFit S hCompiler hTag
    setup V x later key mask p plans hCode hValid hPlans rfl hCols hPackets hCap hM
    sourceCircuit.size ε hε hCorrect le_rfl le_rfl
    (fun tape ht q => (hViews tape (ht.trans hW) q).1)
    (fun tape ht q => (hViews tape (ht.trans hW) q).2.1) (fun tape ht q => (hViews tape (ht.trans hW) q).2.2)
  change _ ≤ rspFairAverage (fun tape : Qubits (rspAttemptCount p.calibration p.modes.length p.defect *
    rspAttemptCoinWidth S p.security p.depth p.bits) => runParty (V.party x (List.ofFn tape++later)) Q
      (2*rspAttemptCount p.calibration p.modes.length p.defect+(mbqcPlanEdgeRounds plans+((dimensions plans).map Prod.fst).sum+1)) (some [])) at hBound
  rw [hW,hN,← hRounds,← hQ] at hBound
  have hPubValid : pub.Valid := protocolPreparationPublicSetup_valid lam C
  have hModesLen : p.modes.length = pub.modes.length := by
    rw [hValid.2.2.2.2,hPubValid.2.2.2.2,hSide]
  have hError : 1 - (Real.exp (-(p.defect : ℝ)/8) + Real.exp (-(9*(p.modes.length : ℝ)/8)) +
      N*(ε+2*((2 : ℝ)^p.bits)⁻¹) + (p.side*p.side : ℕ)*ε) = 1-error := by
    rw [hModesLen,← hSide]
    rfl
  rw [hError] at hBound
  simpa only [physical,List.ofFn_fin_append] using hBound

/-- The same bound for a standalone preparation front. -/
theorem protocolPreparationFrontPair_complete {S : QFHEScheme} (hS : S.Efficient) (b : ℕ)
    {suffix : Str → Str} (hSuffix : PolyTimeComputable suffix) (ε : ℕ → TargetCircuit → ℝ)
    (hε : ∀ lam C, 0 ≤ ε lam C)
    (hCorrect : ∀ lam C, S.CorrectWithin ((protocolScale lam C.encode.length)^b) protocolSourceDepth
      sourceCircuit.size (ε lam C)) :
    ∃ (V : ClassicalVerifier) (Pstar : ℕ → TargetCircuit → Prover),
      V.IsPPT ∧ IsQPTProver Pstar ∧ ∀ lam C, ProtocolPreparationCompleteBound V Pstar lam C (ε lam C) := by
  obtain ⟨V,setup,offset,config,encodeSource,family,hV,_,_,_,hEncode,hFront⟩ :=
    protocolPreparationFrontVerifier hS b hSuffix
  have hCircuit (lam : ℕ) (C : TargetCircuit) : (family lam C).circuit = sourceCircuit := (hFront lam C []).1
  have hSource (lam : ℕ) (C : TargetCircuit) : encodeSource (commonInput lam C) = (family lam C).serialInput :=
    (hFront lam C []).2.2.1
  obtain ⟨sourceFn,tagFn,B,M,A,T,hCompiler,hTag,hProver⟩ := protocolPreparationFrontProver_exists hS family hCircuit hEncode hSource
  let _ : ∀ k, Fintype (B.tm.Γ k) := A
  let _ : ∀ k, Fintype (M.tm.Γ k) := T
  exact ⟨V,protocolPreparationFrontProver B M family hCircuit,hV,hProver,
    fun lam C => protocolPreparationFront_complete hFront B M hCircuit hCompiler hTag lam C (ε lam C) (hε lam C) (hCorrect lam C)⟩

end

end QSampVerif.HNTest.NativeMeasurement
