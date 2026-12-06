import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourPadFamily
import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourRosterWitness
import Theorems.Lem_QSampVerif_ProtocolNativeGraphObserverGuard
import Theorems.Lem_QSampVerif_ProtocolNativeGraphSeedObserver
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSeedSelectedSupport

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open RSPMBQCSharedReplay MBQCPadWord TriorthogonalCCZ RealCompilerLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationFrontSetup
attribute [local irreducible] protocolPreparationJobs protocolPreparationRunTapes
  FourRosterReplay.originalRosterTerminalByLeaf

private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

private theorem originalGraphSeedHistory_fullLength (P : Prover) (plans : List MBQCCopyPlan)
    (V : ClassicalVerifier) (x : Str) (start : ℕ) (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (keys : List Key) (mask : Str) :
    (originalGraphSeedHistory P plans V x start a b keys mask).length =
      mbqcPlanEdgeRounds plans+(mbqcOriginalTerminalSizes plans).sum := by
  unfold originalGraphSeedHistory
  simp only [adaptiveResourceHistory_length,List.length_nil,zero_add]

/-- The complete analytic seed fiber, represented by genuine accepted
original front histories on a fixed original raw graph path. -/
def ProtocolNativeOriginalGraphFourRepresentativesSpec
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix offset physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (reference : Str) (bell : Str × Str)
    {referenceKeys : List Str} : Prop :=
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let coinBits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let π := protocolPrivatePermutation lam C boundary reference
    let jobs := protocolPreparationJobs lam C
    let tapes := protocolPreparationRunTapes lam C boundary reference
    let plans := protocolRosterPlansFromTape lam C boundary reference
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let e := mbqcPlanEdgeRounds plans
    let t := (mbqcOriginalTerminalSizes plans).sum
    let decode s := nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s)
    ∀ (R : FourRosterReplay v d coinBits (physicalBase x).length (Pprep lam C).n start
        (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes referenceKeys)
      (w : Seed plans → Str × Transcript) (later : Seed plans → Str) (log : Seed plans → RSPAttemptLog)
      (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
      (a : Path P start e) (r : Path P (start+e) t),
    let tail (i : Seed plans) := originalGraphSeedHistory P plans front x start a r (List.ofFn i.1) (List.ofFn i.2)
    let history (i : Seed plans) := (w i).2++[bell]++tail i
    let pad (i : Seed plans) := mbqcOriginalRosterSeedTerminalPads P plans Ref front x start hCols a i ∘
      R.originalRosterTerminalByLeaf
    let pass (i : Seed plans) := validateCopies plans 0 (List.ofFn i.1) (List.ofFn i.2) front x (tail i) = true
    (∀ i, originalRSPGraphSeed plans (log i) (w i).1 bits = i) →
    (∀ i, (w i).1.drop boundary = reference.drop boundary) →
    (∀ i, ProtocolSourceLogRealized S p (V.msgBound x) (later i) (log i) (w i)) →
    (∀ i, p.modes.length ≤ (log i).retained.length) →
    (∀ i, rspAttemptChecks p.calibration p.defect p.modes.length (log i) = true) →
    (∀ i, rspTagReplyAccepted p.side (log i) (bell.2.take (V.msgBound x)) = true) →
    (∃ i, pass i) →
    ∀ (observe : ((Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)) → ZMod 2 × ZMod 2) →
      Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)),
    (∀ i, pass i →
      observe (pad i) = protocolNativeTargetCutOutput front prior V P lam C (w i).1 (front.rounds x) (history i) decode) →
    ProtocolNativeOriginalGraphPadFamily S b front prior V Pprep suffix offset physicalBase family lam C P reference observe

/-- The genuine original seed family realizes every selected pad in
the Four and CCZ average once one original graph path passes. The
representative keeps the exact accepted history of that seed and its
literal terminal key table. -/
theorem protocolNativeOriginalGraph_fourRepresentatives
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank context : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCap : V.msgBound = beforeCCZ.msgBound) (hFrontCap : beforeCCZ.msgBound = front.msgBound)
    (hContext : ProtocolFourRosterContextSpec beforeCCZ offset bank context)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (reference : Str) (bell : Str × Str)
    {referenceKeys : List Str} :
    ProtocolNativeOriginalGraphFourRepresentativesSpec (S := S) (b := b) (front := front) (prior := prior) (V := V)
      (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase) (family := family)
      (Ref := Ref) P lam C reference bell (referenceKeys := referenceKeys) := by
  unfold ProtocolNativeOriginalGraphFourRepresentativesSpec
  intro x μ v d coinBits boundary π jobs tapes plans p inst N start bits e t decode
    R w later log hCols a r tail history pad pass hSeed hSame hReal hKeep hScore hBell hPassing observe hRead
  let _ : NeZero p.side := inst
  obtain ⟨base,hBase⟩ := hPassing
  unfold ProtocolNativeOriginalGraphPadFamily
  intro _x _μ _v _d _bits _boundary _setup _sourceRounds _π _tapes _cut _decode table
  have hWitness : ∃ i : Seed plans, pad i = table ∧ pass i := by
    obtain ⟨i,hPad,_,hI⟩ := mbqcOriginalRosterSeed_replaceSelectedPads P plans Ref front x start hCols a r
      base R.originalRosterTerminalByLeaf table
    exact ⟨i,hPad,hI.mpr hBase⟩
  obtain ⟨i,hPad',hPass⟩ := hWitness
  let tape := (w i).1
  let before := (w i).2++[bell]
  let keys := rspMBQCKeyList (log i) (mbqcPlanVertices plans) (mbqcKeyTape tape bits (mbqcPlanVertices plans))
  let mask := mbqcMaskTape tape bits (mbqcPlanVertices plans)
  let physicalTail := originalGraphSeedHistory P plans front x start a r keys mask
  have hKeys : List.ofFn i.1 = keys := by
    exact (congrArg (fun z : Seed plans => List.ofFn z.1) (hSeed i)).symm.trans
      (originalRSPGraphSeed_keyList plans (log i) tape bits)
  have hMask : List.ofFn i.2 = mask := (congrArg (fun z : Seed plans => List.ofFn z.2) (hSeed i)).symm
  have hTail : tail i = physicalTail := by
    change originalGraphSeedHistory P plans front x start a r (List.ofFn i.1) (List.ofFn i.2) = _
    rw [hKeys,hMask]
  have hHistory : history i = before++physicalTail := congrArg (before++ ·) hTail
  have hPlan : plans = protocolRosterPlansFromTape lam C boundary tape :=
    (protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary tape reference le_rfl (hSame i)).symm
  let witness : Str × Transcript := w i
  have hGuard := protocolNativeOriginalGraphGuard_onPlans hFront (hCap.trans hFrontCap) hNext
    P lam C tape (later i) witness.2 (log i) bell plans hPlan
  have hAccepted :
      front.rounds x = start+(e+t) ∧ (front.output (front.view x tape (before++physicalTail))).isSome = true := by
    obtain ⟨hClock,hPath⟩ := hGuard (hReal i) (hKeep i) (hScore i) (hBell i)
    have hResult := hPath (appendPath P start e t a r)
    change (front.output (front.view x tape (before++physicalTail))).isSome = true ↔
      validateCopies plans 0 keys mask front x physicalTail = true at hResult
    refine ⟨hClock,hResult.mpr ?_⟩
    change validateCopies plans 0 (List.ofFn i.1) (List.ofFn i.2) front x (tail i) = true at hPass
    rwa [hKeys,hMask,hTail] at hPass
  have hBefore : before.length = start := by
    simp only [before,List.length_append,List.length_singleton,(hReal i).1,start,N]
  have hLength : (before++physicalTail).length = front.rounds x := by
    rw [List.length_append,hBefore,hAccepted.1,originalGraphSeedHistory_fullLength]
  have hLog : rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (before.map fun row => row.2.take (V.msgBound x)) = log i := by
    have h := (hReal i).appendBell_log bell.1 bell.2
    simpa only [before,Prod.eta] using h
  obtain ⟨R',hRecord⟩ := protocolNativeOriginalGraph_recordedRoster hFront hAuth hLayout hCap hFrontCap hContext
    lam C tape reference before physicalTail (log i) R (hSame i) hLength hAccepted.2 hBefore hLog hCols
  have hPhysical : mbqcOriginalRosterSeedTerminalPads P plans Ref front x start hCols a i =
      originalGraphBinaryPads plans keys mask front x physicalTail := by
    have h := mbqcOriginalRosterSeed_binaryPads P plans Ref front x start hCols a r i
    dsimp only at h
    rw [hKeys,hMask] at h
    exact h
  refine ⟨tape,before++physicalTail,R',hSame i,hLength,hAccepted.2,?_,?_⟩
  · exact hRecord.trans ((congrArg (fun m => m ∘ R.originalRosterTerminalByLeaf) hPhysical.symm).trans hPad')
  · exact (congrArg observe hPad'.symm).trans ((hRead i hPass).trans
      (congrArg (fun tr => protocolNativeTargetCutOutput front prior V P lam C tape (front.rounds x) tr decode) hHistory))

end

end QSampVerif.HNTest.NativeMeasurement
