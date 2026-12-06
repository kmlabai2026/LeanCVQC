import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceCross
import Theorems.Lem_QSampVerif_ProtocolNativeTargetCutBellOutput
import Theorems.Lem_QSampVerif_ProtocolSourceGroupedTerminalKeys

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 13800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel RSPMBQCSharedReplay TriorthogonalCCZ
open scoped Matrix Kronecker Classical

noncomputable section

attribute [local irreducible] protocolRosterPlansFromTape protocolPreparationFrontSetup

/-- A realized source log that fails the original source score gives
zero signed output at the original source cut. This applies to every
rectangular pairing that will be supplied to the Bell expansion. -/
theorem protocolNativeTargetCutOutput_zero_of_sourceScore {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hCap : V.msgBound = front.msgBound)
    (hAcceptFront : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape later : Str) (history : Transcript)
    (log : RSPAttemptLog) (decode : Str → Option O) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (o : O) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let stop := 2*N
    ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,history) →
    rspAttemptChecks p.calibration p.defect p.modes.length log = false →
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    protocolNativeTargetCutOutput front prior V P lam C tape stop history decode ρ o = 0 := by
  intro x plans p N stop hReal hScore hTime hClock hPrior
  let weight (i : O) : ℝ := if i = o then 1 else 0
  let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
  have hBoundary : sourceBits ≤ (offset x).length := hFront.sourceCoins_le_preparationOffset lam C tape
  have hPlans (w : Str × Transcript) (hw : ProtocolSourceLogRealized S p (V.msgBound x) later log w) :
      plans = protocolRosterPlansFromTape lam C (offset x).length w.1 :=
    protocolRosterPlansFromTape_eq_of_drop lam C sourceBits (offset x).length tape w.1 hBoundary
      (hReal.2.1.trans hw.2.1.symm)
  have hSetup (w : Str × Transcript) (hw : ProtocolSourceLogRealized S p (V.msgBound x) later log w) :
      p = protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
        (protocolRosterPlansFromTape lam C (offset x).length w.1) :=
    congrArg (protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length) (hPlans w hw)
  have hFrontStop : stop ≤ front.rounds x := by
    have h := (hFront lam C tape).2.2.2.2.2.2.1
    change front.rounds x = stop+1+mbqcPlanEdgeRounds plans+
      ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum at h
    omega
  have hRounds : front.rounds x ≤ V.rounds x := by rw [hClock]; omega
  have hZero := protocolGroupedSourceEffect_of_sourceChecks_false hFront hCap P decode weight lam C p later log
    hRounds (hAcceptFront lam C) hSetup hScore
  have hLiteral := hSuffix.groupedEffect_eq_literal P decode weight lam C p later log tape history rfl hReal
  have hCut := protocolNativeWeightedTargetCuts_eq_literal front prior V P lam C tape stop history decode weight
    hReal.1 hFrontStop hTime hClock (hAcceptFront lam C tape) hPrior
  change (protocolNativeWeightedTargetCuts front prior V P lam C tape stop history decode weight * ρ).trace = 0
  rw [← hCut,← hLiteral,hZero,Matrix.zero_mul,Matrix.trace_zero]

/-- The literal Bell and graph replay of a signed sum of original
source arms. Each Bell response is composed into both ciphertext
operators before the original graph starts. The sign and both source
operators still use the same complete original raw record. -/
theorem protocolNativeTargetCutOutput_signedGraphSource {O R B I J T : Type*}
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R] [Fintype I] [Fintype J] [Fintype T]
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCap : V.msgBound = front.msgBound)
    (hAcceptFront : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape later : Str) (sourceHistory : Transcript)
    (log : RSPAttemptLog) (decode : Str → Option O) (o : O) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let stop := 2*N
    let start := stop+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let seed := originalRSPGraphSeed plans log tape bits
    let book := (mbqcOriginalRosterInputKeysEquiv plans).symm seed.1
    let next := retainedNext plans (rspMBQCKeyList log m (mbqcKeyTape tape bits m)) (mbqcMaskTape tape bits m) front x
    ∀ (side : NeZero p.side),
    ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,sourceHistory) →
    rspAttemptChecks p.calibration p.defect p.modes.length log = true →
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    ∀ (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ) (U : Matrix R T ℂ)
      (aux : Matrix R R ℂ) (K L : J → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ)
      (scale : ℂ) (sign : J → ℂ),
    let step := P.steps[stop]?
    let msg := (rspVerifierTagMessage p.side log).take (V.msgBound x)
    let pad := mbqcOriginalRosterPadBank book aux
    let clear := ((Matrix.vecMulVec ψ (star φ)) ⊗ₖ (U * Uᴴ)).submatrix E E
    let density := scale • ∑ j, sign j • nativeSourceCrossLinear (K j) (L j) (pad * clear * padᴴ)
    let bell a := responseKraus step msg a
    protocolNativeTargetCutOutput front prior V P lam C tape stop sourceHistory decode density o =
      ∑ a : Outcome step, if @rspTagReplyAccepted p.side side log ((reply step a).take (V.msgBound x)) then
        scale * ∑ j, sign j * protocolNativeGraphSourceCrossReadout front prior V P lam C tape start
          (sourceHistory++[(msg,reply step a)]) decode o plans next seed E ψ φ U aux
          (fun i => bell a * K j i) (fun i => bell a * L j i)
      else 0 := by
  intro x plans p N stop start bits m seed book next side hReal hScore hTime hClock hPrior
    E ψ φ U aux K L scale sign step msg pad clear density Bell
  have hKeep : p.modes.length ≤ log.retained.length := by
    have h := hScore
    simp only [rspAttemptChecks,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1
  rw [protocolNativeTargetCutOutput_originalBell hFront hCap hAcceptFront hNext P lam C tape later sourceHistory log
    decode density o side hReal hScore hTime hClock hPrior]
  refine Finset.sum_congr rfl fun a _ => if_congr Iff.rfl ?_ rfl
  let read := protocolNativeTargetCutOutput front prior V P lam C tape start
    (sourceHistory++[(msg,reply step a)]) decode
  have hEach (j : J) : Bell a * nativeSourceCrossLinear (K j) (L j) (pad * clear * padᴴ) * (Bell a)ᴴ =
      nativeSourceCrossLinear (fun i => Bell a * K j i) (fun i => Bell a * L j i) (pad * clear * padᴴ) := by
    simpa only [Matrix.submatrix_id_id] using
      nativeSourceCrossLinear_postcompose id (Bell a) (K j) (L j) (pad * clear * padᴴ)
  have hInput : Bell a * density * (Bell a)ᴴ = scale • ∑ j, sign j •
      nativeSourceCrossLinear (fun i => Bell a * K j i) (fun i => Bell a * L j i) (pad * clear * padᴴ) := by
    simp only [density,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,hEach]
  change read (Bell a * density * (Bell a)ᴴ) o = _
  rw [hInput,map_smul,map_sum]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_smul]
  apply congrArg (scale * ·)
  refine Finset.sum_congr rfl fun j _ => congrArg (sign j * ·) ?_
  have hGraph := protocolNativeTargetCutOutput_graphSourceCross_afterBell
    (O := O) (R := R) (B := B) (I := I) (T := T) (prior := prior) hFront hCap hNext P lam C tape later sourceHistory
    log msg (reply step a) decode o hReal hKeep E ψ φ U aux (fun i => Bell a * K j i) (fun i => Bell a * L j i)
  exact hGraph

end

end QSampVerif.HNTest.NativeMeasurement
