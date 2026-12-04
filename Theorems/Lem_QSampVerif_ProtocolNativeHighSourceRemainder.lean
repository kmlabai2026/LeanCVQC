import Theorems.Lem_QSampVerif_NativeSourceOriginalReplayInputs
import Theorems.Lem_QSampVerif_ProtocolOriginalDiagnosticMoment
import Theorems.Lem_QSampVerif_ProtocolGroupedSourceEffect
import Theorems.Lem_QSampVerif_ProtocolSourceGroupedTerminalKeys

set_option autoImplicit false
set_option maxRecDepth 13600
set_option maxHeartbeats 5700000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeLabel.MarkedSourcePrepass NativeFixedTranscript TriorthogonalCCZ
open scoped Classical BigOperators Matrix MatrixOrder ComplexOrder

/-- Every fixed original post-source tape has the same bound on its
private-setup average of the signed high source terms, using the
literal accepted continuation as the terminal test. -/
theorem protocolNativeHighSourceRemainder_eventually
    {S : QFHEScheme} {b : ℕ} {η : ℕ → ℝ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hS : S.Efficient) (hη : ∀ μ, 0 < η μ) (hSecure : QFHEPowerSecurity S b η) (hFrontPPT : front.IsPPT)
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCap : V.msgBound = front.msgBound)
    (reference : Question 9) (hReference : (reference.fixedCode (Question.frameWidth 9)).length = Question.frameWidth 9)
    (q : Polynomial ℕ) :
    ∃ lam₀ : ℕ, ∀ lam C tape, lam₀ ≤ lam →
    ∀ (P : Prover), P.size ≤ q.eval (lam+C.encode.length) →
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length tape)
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let later := tape.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    let Setup := Fin N → RSPAttemptSetupCoins p.bits
    let coins (θ : Setup) := rspSourceSectionCoins (S := S) (κ := p.security) (L := p.depth) θ (fun _ => default)
    let windows (θ : Setup) := rspSourceKeepWindows (rspIndexedChoice p.calibration K p.defect (coins θ)) K N
    let request (θ : Setup) := rspIndexedRequest p.calibration p.defect p.modes (coins θ)
    ∀ (anchor : Fin N → Fin 9) {O : Type} [Fintype O] [DecidableEq O]
      (decode : Str → Option O) (weight : O → ℝ),
    (∀ o, 0 ≤ weight o ∧ weight o ≤ 1) →
    front.rounds x ≤ V.rounds x →
    (∀ seed tr, (V.output (V.view x seed tr)).isSome = true →
      (front.output (front.view x seed (tr.take (front.rounds x)))).isSome = true) →
    let keptAnchor (θ : Setup) := nativeSourceWindowKeptAnchor (windows θ) anchor
    let axes (θ : Setup) := nativeSourceWindowKeptAxes (windows θ) (request θ)
    let choose (θ : Setup) := nativeWindowChoice reference (sourceFirstDecoder p.evalCode) (keptAnchor θ) (axes θ)
    let effect (θ : Setup) (h : List NativeSourcePublicRecord) :=
      protocolGroupedSourceEffect S p V x P decode weight later (nativeSourceGroupedLog K (request θ) h)
    |∑ θ : Setup, (Fintype.card Setup : ℝ)⁻¹ *
      nativeSourceHighWindowValue P S p.security p.depth p.defect (windows θ) (keptAnchor θ) (sourceFirstDecoder p.evalCode)
        (fun i _ => request θ i) (choose θ) (effect θ)| ≤
      Real.exp (-(264/100 : ℝ)*p.defect)+(4*(1+2*canonicalPreparationConstant)+3)*Real.exp (-(μ : ℝ)) := by
  obtain ⟨νL,hLeft⟩ := protocolOriginalDiagnosticMoment_eventually hS hη hSecure hFrontPPT hFront reference false q
  obtain ⟨νR,hRight⟩ := protocolOriginalDiagnosticMoment_eventually hS hη hSecure hFrontPPT hFront reference true q
  refine ⟨max νL νR,?_⟩
  intro lam C tape hLam P hP x μ p K N later Setup coins windows request anchor O _ _ decode weight hWeight hRounds hAccept
    keptAnchor axes choose effect
  let err := (4*(1+2*canonicalPreparationConstant)+3)*Real.exp (-(μ : ℝ))
  let plans := protocolRosterPlansFromTape lam C (offset x).length tape
  let pub := family lam C
  let baseline : Fin N → NativeSourceMarkedAdvice S p.security p.depth := fun _ => (default,fun _ => Z,fun _ => false)
  have hCoins (θ : Setup) : nativeSourceSetupAttemptCoins S p.security p.depth θ baseline = coins θ :=
    nativeSourceSetupAttemptCoins_sections S p.security p.depth θ baseline
  have hNonnegative : 0 ≤ err := by unfold err canonicalPreparationConstant; positivity
  have hD : 0 < p.defect := by
    change 0 < 8*μ
    unfold μ protocolScale
    omega
  have hDK : p.defect ≤ K := (protocolPreparationFrontSetup_valid pub b lam C (suffix x).length plans).2.2.1
  have hRealizes (log : RSPAttemptLog) (w : Str × Transcript)
      (hw : ProtocolSourceLogRealized S p (V.msgBound x) later log w) :
      p = protocolPreparationFrontSetup pub b lam C (suffix x).length
        (protocolRosterPlansFromTape lam C (offset x).length w.1) := by
    have hb : N*rspAttemptCoinWidth S p.security p.depth p.bits ≤ (offset x).length :=
      hFront.sourceCoins_le_preparationOffset lam C tape
    have hPlans := protocolRosterPlansFromTape_eq_of_drop lam C (N*rspAttemptCoinWidth S p.security p.depth p.bits)
      (offset x).length tape w.1 hb hw.2.1.symm
    change protocolPreparationFrontSetup pub b lam C (suffix x).length plans = _
    rw [show plans = protocolRosterPlansFromTape lam C (offset x).length w.1 from hPlans]
  have hEffect (θ : Setup) (h : List NativeSourcePublicRecord) :
      (effect θ h).PosSemidef ∧ (1-effect θ h).PosSemidef := by
    have he := protocolGroupedSourceEffect_isEffect S p V x P decode weight hWeight later (nativeSourceGroupedLog K (request θ) h)
    unfold IndependentEnsembleHybrid.IsEffect at he
    let one₀ : Matrix (Qubits P.n) (Qubits P.n) ℂ :=
      (@Matrix.one (Qubits P.n) ℂ (fun a b => Classical.propDecidable (a = b)) _ _).one
    have hDec : (fun a b : Qubits P.n => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Qubits P.n)) := by
      funext a b
      exact Subsingleton.elim _ _
    have hOne : one₀ = 1 :=
      congrArg (fun dec : DecidableEq (Qubits P.n) => (@Matrix.one (Qubits P.n) ℂ dec _ _).one) hDec
    have hRemain : (one₀-effect θ h).PosSemidef := he.2
    rw [hOne] at hRemain
    exact ⟨he.1,hRemain⟩
  have hReject (θ : Setup) (h : List NativeSourcePublicRecord) :
      rspAttemptChecks p.calibration p.defect K (nativeSourceGroupedLog K (request θ) h) = false → effect θ h = 0 :=
    protocolGroupedSourceEffect_of_sourceChecks_false hFront hCap P decode weight lam C p later
      (nativeSourceGroupedLog K (request θ) h) hRounds hAccept (hRealizes _)
  obtain ⟨hCircuit,hPackets,_,_,_,_,_,_,hMsgCap,_⟩ := hFront lam C tape
  have hCode : p.evalCode = sourceCircuit.code := congrArg (fun c : COCircuit => c.code) hCircuit
  have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length tape
  have hReports : pub.reports ≤ V.msgBound x := by
    rw [hCap,hMsgCap,protocolPreparationFrontSetup_cap pub b lam C (suffix x).length plans hGeo]
    unfold rspHonestMessageCap
    omega
  have hFit (θ : Setup) (t : RSPMarkedTape K) (i : Fin N) (a : NativeSourceMarkedAdvice S p.security p.depth) :
      let msg := (nativeSourceHistoryInputs_ofAdvice S p.security p.depth θ t (fun _ => a)).message S reference
        p.calibration p.defect p.security p.depth p.modes i false
      (S.eval (packetEvaluationKey msg) p.evalCode (packetCiphertext msg)).outW.length ≤ V.msgBound x := by
    intro msg
    rw [hCode]
    exact nativeSourceMarkedMessage_report_fit hPackets hReports reference hReference p.calibration p.defect p.modes _ i
  have hTrial : ∀ test : Qubits (p.bits+120),
      (sourceTrial (sampleSourceCoins (p.bits+120) test)).second.answerBits ≤ V.msgBound x := by
    rw [hCap]
    exact (protocolScheduledSource_report_fit hFront lam C tape).2.1
  let s := 2*Real.log (128*63/((p.defect : ℝ)/K))
  let pay (r : SourceCounters N K p.defect) := if rspMarkedAccepted p.calibration K p.defect r.keeps.val r.tests.val r.wins.val r.aborted then
    Real.exp (s*r.failures.val) else 0
  have hMoment (right : Bool) :
      sourceHistoryExactDiagnosticAverage (original := N*rspAttemptCoinWidth S p.security p.depth p.bits) p.defect
        (nativeSourceHistoryCounterPayoff (bits := p.bits) S reference right P p.calibration p.defect p.security p.depth
          p.modes p.evalCode (V.msgBound x) anchor pay) ≤ Real.exp ((101/100 : ℝ)*p.defect)+err := by
    rw [hCap]
    cases right
    · exact hLeft lam C tape ((le_max_left _ _).trans hLam) P hP anchor
    · exact hRight lam C tape ((le_max_right _ _).trans hLam) P hP anchor
  have hMain := nativeSourceHighSetupCompensator_le (rounds := N) (bits := p.bits) S reference P p.calibration p.defect p.security p.depth p.modes
    p.evalCode (V.msgBound x) anchor baseline hD hDK err hNonnegative
  simp only [hCoins] at hMain
  exact hMain effect hEffect hReject hFit hTrial hMoment

end QSampVerif.HNTest.NativeMeasurement
