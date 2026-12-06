import Theorems.Lem_QSampVerif_ProtocolNativePristineLowComparison
import Theorems.Lem_QSampVerif_NativeSourceLowCanonicalReadout
import Theorems.Lem_QSampVerif_ProtocolOriginalDiagnosticMoment
import Theorems.Lem_QSampVerif_ProtocolSourceGroupedTerminalKeys

set_option autoImplicit false
set_option maxRecDepth 13600
set_option maxHeartbeats 650000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFixedTranscript TriorthogonalCCZ
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] nativeSourceCanonicalLowPayoffs nativeSourceLowFamilyState protocolNativePristineLowValue
  protocolGroupedSourceEffect nativeSourceHistoryObservable protocolPreparationGeometry protocolRosterPlansFromTape protocolScale

/-- The actual original stopped low state, averaged over the original
source tape, is exponentially close to the common consistent-orientation
readout on each fixed original continuation tape. -/
theorem protocolNativePristineLowWindow_eventually
    {S : QFHEScheme} {b : ℕ} {η : ℕ → ℝ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hS : S.Efficient) (hη : ∀ μ, 0 < η μ) (hSecure : QFHEPowerSecurity S b η) (hFrontPPT : front.IsPPT)
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (reference : Question 9) (hReference : (reference.fixedCode (Question.frameWidth 9)).length = Question.frameWidth 9)
    (q : Polynomial ℕ) :
    ∃ threshold : ℕ, ∀ lam C base, threshold ≤ lam →
    ∀ (P : Prover), P.size ≤ q.eval (lam+C.encode.length) →
    let μ := protocolScale lam C.encode.length
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length base
    ∀ (p : RSPPublicSetup) (hp : p = protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans),
    let hValid : p.Valid := hp.symm ▸ protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
    letI : NeZero p.side := ⟨hValid.2.2.2.1.ne'⟩
    let K := p.modes.length
    let hK : K = p.side*p.side := hValid.2.2.2.2
    let N := rspAttemptCount p.calibration K p.defect
    let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    ∀ (_advice : RSPPreparedSourceAdvice S p.security p.depth (V.msgBound x))
      {O : Type*} [Fintype O] [DecidableEq O] (decode : Str → Option O) (weight : O → ℝ),
    (∀ o, 0 ≤ weight o ∧ weight o ≤ 1) → front.rounds x ≤ V.rounds x →
    let Setup := Fin N → RSPAttemptSetupCoins p.bits
    let effect := protocolGroupedSourceEffect S p V x P decode weight later
    let ctx (θ : Setup) := rspSourceSectionCoins (S := S) (κ := p.security) (L := p.depth) θ (fun _ => default)
    let windows (θ : Setup) := rspSourceKeepWindows (rspIndexedChoice p.calibration K p.defect (ctx θ)) K N
    let request (θ : Setup) := rspIndexedRequest p.calibration p.defect p.modes (ctx θ)
    let sourceDecode := sourceFirstDecoder p.evalCode
    let choose (θ : Setup) := nativeWindowChoice reference sourceDecode (fun _ => 0)
      (nativeSourceWindowKeptAxes (windows θ) (request θ))
    let state (θ : Setup) := nativeSourceLowFamilyState P S p.security p.depth
      (Matrix.vecMulVec (zeroState P.n) (star (zeroState P.n))) (windows θ) (fun _ => 0)
      sourceDecode (fun j _ => request θ j) (choose θ) p.defect
    let averaged := (Fintype.card Setup : ℝ)⁻¹ * (∑ θ : Setup,
      nativeSourceHistoryObservable P.n (windows θ).before.length
        (fun h => effect (nativeSourceGroupedLog K (request θ) h)) (state θ))
    let endpoint := protocolNativePristineLowValue (S := S) P p N hK reference (fun _ => 0) (fun _ => default) effect
    let constant := 4*(1+2*canonicalPreparationConstant)+6
    |averaged-endpoint| ≤ constant*Real.exp (-(μ : ℝ)) ∧
      |endpoint| ≤ (constant+1)*(1+63*(K : ℝ))^p.defect ∧
      ∀ (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily),
        T.card < p.defect → ∀ right,
          nativeSourceCanonicalPristineReferenceMass (S := S) P p N hK setupCoins (fun _ => default)
            reference (fun _ => 0) T f right ∈ Set.Icc 0 1 := by
  obtain ⟨νL,hLeft⟩ := protocolOriginalDiagnosticMoment_eventually hS hη hSecure hFrontPPT hFront reference false q
  obtain ⟨νR,hRight⟩ := protocolOriginalDiagnosticMoment_eventually hS hη hSecure hFrontPPT hFront reference true q
  obtain ⟨rate,hRate,hClock⟩ := protocolSourceClock_exp hFrontPPT hFront
  obtain ⟨νP,hPos⟩ := nativeSourceLowEndpointRoundingBudget_eventually rate hRate
  obtain ⟨νS,hSigned⟩ := nativeSourceLowRoundingBudget_eventually rate hRate
  refine ⟨max (max νL νR) (max νP νS),?_⟩
  intro lam C base hlam P hP μ x plans p hp hValid K hK N later advice O _ _ decode weight hWeight hRounds
    Setup effect ctx windows request sourceDecode choose state averaged endpoint constant
  let sideInstance : NeZero p.side := ⟨hValid.2.2.2.1.ne'⟩
  have hμLam : lam ≤ μ := by unfold μ protocolScale; omega
  have hμ : 1 ≤ μ := by unfold μ protocolScale; omega
  have hνP : νP ≤ μ := (le_max_left νP νS).trans ((le_max_right (max νL νR) _).trans (hlam.trans hμLam))
  have hνS : νS ≤ μ := (le_max_right νP νS).trans ((le_max_right (max νL νR) _).trans (hlam.trans hμLam))
  let pub := family lam C
  have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length base
  obtain ⟨hSide',hAttempts'⟩ := protocolPreparationPublicSetup_sameSizes pub b lam C (suffix x).length plans hGeo
  have hSide : (protocolPreparationPublicSetup lam C).side = p.side :=
    hSide'.trans (congrArg RSPPublicSetup.side hp).symm
  have hAttempts : protocolPreparationPublicAttempts lam C = N :=
    hAttempts'.trans (congrArg (fun q : RSPPublicSetup => rspAttemptCount q.calibration q.modes.length q.defect) hp).symm
  have hCount : (protocolPreparationPublicSetup lam C).modes.length = K := by
    rw [(protocolPreparationPublicSetup_valid lam C).2.2.2.2,hSide]
    exact hK.symm
  have hScale := hClock lam C
  rw [hCount,hAttempts] at hScale
  let s := 2*Real.log (128*63/((p.defect : ℝ)/K))
  let δ := Real.exp (-(μ : ℝ))
  let error := (4*(1+2*canonicalPreparationConstant)+3)*δ
  have hDefect : p.defect = 8*μ := (congrArg RSPPublicSetup.defect hp).trans rfl
  have hBits : p.bits = protocolCoinPrecision μ := (congrArg RSPPublicSetup.bits hp).trans rfl
  have hSec : p.security = μ^b := (congrArg RSPPublicSetup.security hp).trans rfl
  have hDepth : p.depth = protocolSourceDepth := (congrArg RSPPublicSetup.depth hp).trans rfl
  have hC : 0 ≤ canonicalPreparationConstant := by
    unfold canonicalPreparationConstant
    exact mul_nonneg (pow_nonneg (by norm_num) _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  have hError : 0 ≤ error := mul_nonneg (by linarith only [hC]) (Real.exp_nonneg _)
  have hd : 0 < p.defect := by rw [hDefect]; omega
  have hdK : p.defect ≤ K := hValid.2.2.1
  let baseline : Fin N → NativeSourceMarkedAdvice S p.security p.depth := fun _ => (default,fun _ => Z,fun _ => false)
  let anchor : Fin N → Fin 9 := fun _ => 0
  let pay (c : SourceCounters N K p.defect) := if rspMarkedAccepted p.calibration K p.defect c.keeps.val c.tests.val c.wins.val c.aborted
    then Real.exp (s*c.failures.val) else 0
  have hMoment (right : Bool) : sourceHistoryExactDiagnosticAverage (original := N*rspAttemptCoinWidth S p.security p.depth p.bits)
      p.defect (nativeSourceHistoryCounterPayoff (bits := p.bits) S reference right P p.calibration p.defect p.security p.depth
        p.modes p.evalCode (V.msgBound x) anchor pay) ≤ Real.exp ((101/100 : ℝ)*p.defect)+error := by
    subst p
    rw [hCap]
    cases right
    · exact hLeft lam C base ((le_max_left νL νR).trans ((le_max_left (max νL νR) _).trans hlam)) P hP anchor
    · exact hRight lam C base ((le_max_right νL νR).trans ((le_max_left (max νL νR) _).trans hlam)) P hP anchor
  have hPosErr : (2*Real.exp (s*p.defect))*(N : ℝ)*((2 : ℝ)^p.bits)⁻¹ ≤ δ := by
    unfold s
    rw [hDefect,hBits]
    exact hPos μ K N hνP hμ hScale.1 hScale.2.1 hScale.2.2
  have hSignedErr : 2*(1+63*(K : ℝ))^p.defect*(N : ℝ)*((2 : ℝ)^p.bits)⁻¹ ≤ δ := by
    have h := hSigned μ K N hνS hμ hScale.2.1 hScale.2.2
    rw [hDefect,hBits,← div_eq_mul_inv,mul_right_comm (2 : ℝ)]
    exact h
  obtain ⟨hCircuit,hPackets,_,_,_,_,hFrontClock,_,hMsgCap,_⟩ := hFront lam C base
  have hStop : 2*N+1 ≤ V.rounds x := by
    apply le_trans _ hRounds
    let original := protocolPreparationFrontSetup pub b lam C (suffix x).length plans
    let count (q : RSPPublicSetup) := rspAttemptCount q.calibration q.modes.length q.defect
    change front.rounds x = (2*count original+1)+_+_ at hFrontClock
    rw [← congrArg count hp] at hFrontClock
    change front.rounds x = (2*N+1)+_+_ at hFrontClock
    omega
  have hVCap := (congrFun hCap x).trans (hMsgCap.trans (protocolPreparationFrontSetup_cap pub b lam C (suffix x).length plans hGeo))
  have hReports : pub.reports ≤ V.msgBound x := by rw [hVCap]; unfold rspHonestMessageCap; omega
  have hNine : 9 ≤ V.msgBound x := by rw [hVCap]; unfold rspHonestMessageCap; omega
  have hCode : p.evalCode = sourceCircuit.code := (congrArg RSPPublicSetup.evalCode hp).trans (congrArg COCircuit.code hCircuit)
  have hPackets' : SourcePacketsFit S p.security p.depth pub.packetSize pub.data pub.gates pub.reports := by
    rw [hSec,hDepth]
    exact hPackets
  have hFit (θ : Setup) (tape : RSPMarkedTape K) (i : Fin N) (a : NativeSourceMarkedAdvice S p.security p.depth) :
      let msg := (nativeSourceHistoryInputs_ofAdvice S p.security p.depth θ tape (fun _ => a)).message S reference
        p.calibration p.defect p.security p.depth p.modes i false
      (S.eval (packetEvaluationKey msg) p.evalCode (packetCiphertext msg)).outW.length ≤ V.msgBound x := by
    intro msg
    rw [hCode]
    exact nativeSourceMarkedMessage_report_fit hPackets' hReports reference hReference p.calibration p.defect p.modes _ i
  have hTrial : ∀ test : Qubits (p.bits+120),
      (sourceTrial (sampleSourceCoins (p.bits+120) test)).second.answerBits ≤ V.msgBound x := by
    rw [hCap,hBits]
    exact (protocolScheduledSource_report_fit hFront lam C base).2.1
  have hRealizes (log : RSPAttemptLog) (w : Str × Transcript)
      (hw : ProtocolSourceLogRealized S p (V.msgBound x) later log w) :
      p = protocolPreparationFrontSetup pub b lam C (suffix x).length
        (protocolRosterPlansFromTape lam C (offset x).length w.1) := by
    have hb : N*rspAttemptCoinWidth S p.security p.depth p.bits ≤ (offset x).length := by
      subst p
      exact hFront.sourceCoins_le_preparationOffset lam C base
    have he := protocolRosterPlansFromTape_eq_of_drop lam C (N*rspAttemptCoinWidth S p.security p.depth p.bits)
      (offset x).length base w.1 hb hw.2.1.symm
    exact hp.trans (congrArg (protocolPreparationFrontSetup pub b lam C (suffix x).length) he)
  have hReject (log : RSPAttemptLog) : rspAttemptChecks p.calibration p.defect K log = false → effect log = 0 :=
    protocolGroupedSourceEffect_of_sourceChecks_false hFront hCap P decode weight lam C p later log
      hRounds (hPrior lam C) (hRealizes log)
  let canonical (θ : Setup) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :=
    nativeSourceCanonicalLowPayoffs S reference P p.calibration p.defect p.security p.depth p.modes p.evalCode anchor
      θ (fun _ => default) T f effect
  let observed (θ : Setup) := nativeSourceHistoryObservable P.n (windows θ).before.length
    (fun h => effect (nativeSourceGroupedLog K (request θ) h)) (state θ)
  let expected (θ : Setup) := ∑ j ∈ Finset.range p.defect, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
    ∑ f : ↥T → SourceDefectFamily, (∏ i : ↥T, sourceDefectCoefficient (f i)) * (canonical θ T f).1
  have hRead (θ : Setup) : observed θ = expected θ :=
    @nativeSourceLowWindowObservable_zeroAnchor N p.bits P S p.security p.depth p.calibration p.defect p.modes hdK
      p.evalCode reference θ (fun _ => default) effect hReject
  have hReadAverage : (∑ θ : Setup, observed θ) = ∑ θ : Setup, expected θ :=
    Finset.sum_congr rfl fun θ _ => hRead θ
  let canonicalEndpoint := @protocolNativePristineLowValue S P p sideInstance N hK reference (fun _ => 0) (fun _ => default) effect
  let difference (x : ℝ) := |(Fintype.card Setup : ℝ)⁻¹*x-canonicalEndpoint|
  have hDifference : difference (∑ θ : Setup, observed θ) = difference (∑ θ : Setup, expected θ) :=
    congrArg difference hReadAverage
  have hBound := @protocolNativePristineLowComparison S b front V suffix setup offset config source family
    hFront hProj hSuffix hPrior hCap hNext O _ _ P decode weight hWeight
    lam C base p hp sideInstance advice pub.packetSize pub.data pub.gates pub.reports hPackets' hReports hNine hStop hRounds hK hd hdK
    reference anchor baseline hFit hTrial error δ δ hError (Real.exp_nonneg _) hMoment hPosErr hSignedErr
  have hErrorScale : Real.exp (-(315/100 : ℝ)*p.defect)+error+δ+δ ≤
      (4*(1+2*canonicalPreparationConstant)+6)*Real.exp (-(μ : ℝ)) := by
    have hdReal : (p.defect : ℝ) = 8*μ := by exact_mod_cast hDefect
    have hDecay : Real.exp (-(315/100 : ℝ)*p.defect) ≤ δ := by
      apply Real.exp_le_exp.mpr
      rw [hdReal]
      linarith only [show (0 : ℝ) ≤ μ from Nat.cast_nonneg _]
    unfold error
    have hf : (4*(1+2*canonicalPreparationConstant)+6)*Real.exp (-(μ : ℝ)) =
        (4*(1+2*canonicalPreparationConstant)+3)*δ+δ+δ+δ := by unfold δ; ring
    rw [hf]
    linarith only [hDecay]
  have hCompare : |averaged-endpoint| ≤ constant*Real.exp (-(μ : ℝ)) :=
    hDifference.trans_le (hBound.1.trans hErrorScale)
  refine ⟨hCompare,?_,hBound.2.2⟩
  have hAve : |averaged| ≤ (1+63*(K : ℝ))^p.defect :=
    (congrArg (fun x : ℝ => |(Fintype.card Setup : ℝ)⁻¹*x|) hReadAverage).trans_le hBound.2.1
  have hConstant : 0 ≤ constant := by
    dsimp only [constant]
    linarith only [hC]
  have hExp : Real.exp (-(μ : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hBase : (1 : ℝ) ≤ (1+63*(K : ℝ))^p.defect :=
    one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
  calc
    _ = |averaged+(endpoint-averaged)| := congrArg abs (by ring)
    _ ≤ |averaged|+|averaged-endpoint| := by
      simpa only [abs_sub_comm endpoint averaged] using abs_add_le averaged (endpoint-averaged)
    _ ≤ (1+63*(K : ℝ))^p.defect+constant := add_le_add hAve
      (hCompare.trans (mul_le_of_le_one_right hConstant hExp))
    _ ≤ (constant+1)*(1+63*(K : ℝ))^p.defect := by
      nlinarith only [mul_nonneg hConstant (sub_nonneg.mpr hBase)]

end QSampVerif.HNTest.NativeMeasurement
