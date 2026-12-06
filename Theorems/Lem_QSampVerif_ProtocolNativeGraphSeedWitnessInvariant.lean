import Theorems.Lem_QSampVerif_ProtocolNativeGraphCommonSeedKeys
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalGraphCut
import Theorems.Lem_QSampVerif_ProtocolNativeGraphSeedOutput
import Theorems.Lem_QSampVerif_ProtocolSelectedTerminalEffect

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 13700

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord TriorthogonalCCZ
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup
  protocolNativeTargetCutOutput NativeFixedTranscript.Path

private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

/-- Use the realized long-key seed directly for the complete original
post-Bell path and its exact verifier decision. -/
theorem protocolNativeOriginalGraphReplay_of_realizedSeed
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (w : Str × Transcript) (later : Str) (log : RSPAttemptLog)
    (bell : Str × Str) (plans : List MBQCCopyPlan)
    (hPlans : plans = protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length w.1)
    (seed : Seed plans) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let count := mbqcPlanEdgeRounds plans+(mbqcOriginalTerminalSizes plans).sum
    let before := w.2++[bell]
    let keys := List.ofFn seed.1
    let mask := List.ofFn seed.2
    let next := retainedNext plans keys mask front x
    let actual tr := (V.next (V.view x w.1 tr)).take (V.msgBound x)
    let pass := rspAttemptChecks p.calibration p.defect p.modes.length log &&
      rspTagReplyAccepted p.side log (bell.2.take (V.msgBound x))
    ProtocolSourceLogRealized S p (V.msgBound x) later log w →
    p.modes.length ≤ log.retained.length →
    originalRSPGraphSeed plans log w.1 bits = seed →
    front.rounds x = start+count ∧ ∀ path : Path P start count,
      let tail := adaptiveResourceHistory P next start count path []
      adaptiveResourceHistory P actual start count path before = before++tail ∧
      adaptivePathKraus P actual start count path before = adaptivePathKraus P next start count path [] ∧
      ((front.output (front.view x w.1 (before++tail))).isSome = true ↔
        (pass && validateCopies plans 0 keys mask front x tail) = true) := by
  subst plans
  intro x p inst N start bits count before keys mask next actual pass hReal hKeep hSeed
  let _ : NeZero p.side := inst
  obtain ⟨hKeys,hMask⟩ := originalRSPGraphSeed_words_of_realized _ log w.1 bits seed hSeed
  simp only [next,keys,mask,← hKeys,← hMask]
  exact protocolNativeOriginalGraphCut_of_bell hFront hCap hNext P lam C w.1 later w.2 log bell.1 bell.2 hReal hKeep

/-- Changing the source realization of the same original graph seed
preserves the complete physical continuation on both the individual
graph paths and the full post-Bell branch. The verdict compares the
same original source/Bell guard on the two realizing histories. -/
theorem protocolNativeTargetCutOutput_eq_of_realizedGraphSeed {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config source geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hCap : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option O)
    (left right : Str × Transcript) (laterL laterR : Str) (logL logR : RSPAttemptLog) (bell : Str × Str) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary left.1
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let count := mbqcPlanEdgeRounds plans+(mbqcOriginalTerminalSizes plans).sum
    let beforeL := left.2++[bell]
    let beforeR := right.2++[bell]
    let passes (log : RSPAttemptLog) := rspAttemptChecks p.calibration p.defect p.modes.length log &&
      rspTagReplyAccepted p.side log (bell.2.take (V.msgBound x))
    ∀ (seed : Seed plans),
    let next := retainedNext plans (List.ofFn seed.1) (List.ofFn seed.2) front x
    let tail (path : Path P start count) := adaptiveResourceHistory P next start count path []
    left.1.drop boundary = right.1.drop boundary →
    ProtocolSourceLogRealized S p (V.msgBound x) laterL logL left →
    ProtocolSourceLogRealized S p (V.msgBound x) laterR logR right →
    p.modes.length ≤ logL.retained.length → p.modes.length ≤ logR.retained.length →
    originalRSPGraphSeed plans logL left.1 bits = seed →
    originalRSPGraphSeed plans logR right.1 bits = seed →
    passes logL = passes logR →
    (∀ path : Path P start count,
      protocolNativeTargetCutOutput front prior V P lam C left.1 (front.rounds x) (beforeL++tail path) decode =
      protocolNativeTargetCutOutput front prior V P lam C right.1 (front.rounds x) (beforeR++tail path) decode) ∧
    protocolNativeTargetCutOutput front prior V P lam C left.1 start beforeL decode =
      protocolNativeTargetCutOutput front prior V P lam C right.1 start beforeR decode := by
  intro x boundary plans p inst N start bits count beforeL beforeR passes seed next tail
    hSame hRealL hRealR hKeepL hKeepR hSeedL hSeedR hPass
  let _ : NeZero p.side := inst
  have hPlansR : plans = protocolRosterPlansFromTape lam C boundary right.1 :=
    protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary left.1 right.1 le_rfl hSame
  obtain ⟨hClock,replayL⟩ := protocolNativeOriginalGraphReplay_of_realizedSeed hFront hCap hNextFront
    P lam C left laterL logL bell plans rfl seed hRealL hKeepL hSeedL
  obtain ⟨_,replayR⟩ := protocolNativeOriginalGraphReplay_of_realizedSeed hFront hCap hNextFront
    P lam C right laterR logR bell plans hPlansR seed hRealR hKeepR hSeedR
  let check (row : Transcript) := passes logL && validateCopies plans 0 (List.ofFn seed.1) (List.ofFn seed.2) front x row
  have hLenL : beforeL.length = start := by
    simp only [beforeL,List.length_append,List.length_singleton,hRealL.1,start,N]
  have hLenR : beforeR.length = start := by
    simp only [beforeR,List.length_append,List.length_singleton,hRealR.1,start,N]
  have hLogL := hRealL.appendBell_log bell.1 bell.2
  have hLogR := hRealR.appendBell_log bell.1 bell.2
  have hRead (path : Path P start count) :
      protocolNativeTargetCutOutput front prior V P lam C left.1 (front.rounds x) (beforeL++tail path) decode =
        protocolNativeTargetCutOutput front prior V P lam C right.1 (front.rounds x) (beforeR++tail path) decode := by
    let row := tail path
    have hAdmitL : (front.output (front.view x left.1 (beforeL++row))).isSome = true ↔ check row = true :=
      (replayL path).2.2
    have hAdmitR : (front.output (front.view x right.1 (beforeR++row))).isSome = true ↔ check row = true := by
      unfold check
      rw [hPass]
      exact (replayR path).2.2
    by_cases h : check row = true
    · have hRow : row.length = count := by
        simpa only [row,tail,List.length_nil,zero_add] using adaptiveResourceHistory_length P next start count path []
      have hHistL : (beforeL++row).length = front.rounds x := by rw [List.length_append,hLenL,hRow,hClock]
      have hHistR : (beforeR++row).length = front.rounds x := by rw [List.length_append,hLenR,hRow,hClock]
      have hKeys := protocolCCZRecordedKeys_eq_of_realizedGraphSeed S V lam C boundary p left.1 right.1
        beforeL beforeR row logL logR plans rfl hPlansR seed hLenL hLenR
          (by simpa only [beforeL,Prod.eta] using hLogL) (by simpa only [beforeR,Prod.eta] using hLogR) hSeedL hSeedR
      apply protocolNativeTargetCutOutput_of_selectedTerminalKeys hFront hAuth hLayout hRun hFour hCCZ hTarget
        hMsg hCap hClocks hNextPrior hAcceptPrior P decode lam C left.1 right.1
        (beforeL++row) (beforeR++row) hHistL hHistR (hAdmitL.mpr h) (hAdmitR.mpr h) hSame
      rw [hKeys]
      intro i hi j hj
      rfl
    · apply LinearMap.ext
      intro ρ
      funext o
      exact (protocolNativeTargetCutOutput_frontRejected front prior V P lam C left.1 (beforeL++row) decode ρ o
        (Bool.eq_false_of_not_eq_true (fun t => h (hAdmitL.mp t)))).trans
        (protocolNativeTargetCutOutput_frontRejected front prior V P lam C right.1 (beforeR++row) decode ρ o
          (Bool.eq_false_of_not_eq_true (fun t => h (hAdmitR.mp t)))).symm
  refine ⟨hRead,?_⟩
  apply LinearMap.ext
  intro ρ
  funext o
  have hReplayL (path : Path P start count) := replayL path
  have hReplayR (path : Path P start count) := replayR path
  have hAllL := protocolNativeTargetCutOutput_frontFromReplay front prior V P lam C left.1 start count beforeL next check
    decode ρ o hClock (fun path => ⟨(hReplayL path).1,(hReplayL path).2.1,fun hFalse =>
      Bool.eq_false_of_not_eq_true (fun hTrue => Bool.false_ne_true (hFalse.symm.trans ((hReplayL path).2.2.mp hTrue)))⟩)
  have hAllR := protocolNativeTargetCutOutput_frontFromReplay front prior V P lam C right.1 start count beforeR next check
    decode ρ o hClock (fun path => ⟨(hReplayR path).1,(hReplayR path).2.1,fun hFalse =>
      Bool.eq_false_of_not_eq_true (fun hTrue => Bool.false_ne_true
        (hFalse.symm.trans (by unfold check; rw [hPass]; exact (hReplayR path).2.2.mp hTrue)))⟩)
  rw [hAllL,hAllR]
  refine Finset.sum_congr rfl (fun path _ => ?_)
  rw [hRead path]

end

end QSampVerif.HNTest.NativeMeasurement
