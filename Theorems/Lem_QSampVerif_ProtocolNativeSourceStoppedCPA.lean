import Theorems.Lem_QSampVerif_ProtocolNativeSourceFixedComparison
import Theorems.Lem_QSampVerif_ProtocolNativeSourceComparisonScale
import Theorems.Lem_QSampVerif_NativeSourceRetainedPhaseCPA
import Theorems.Lem_QSampVerif_NativeSourceGroupedStoppedLow
import Theorems.Lem_QSampVerif_ProtocolNativeSourceGroupedWindows
import Theorems.Lem_QSampVerif_NativeSourceHighSetupCompensator
import Theorems.Lem_QSampVerif_SourceLocalStoppedBudget

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval NativePacket NativeFixedTranscript
open MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder
attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape protocolGroupedSourceEffect
  protocolScale nativeSourceWindowPhysicalWordValue NativeSourceGuardedExperiment.cost

/-- The actual grouped signed source differs from its low expression and
signed high compensation by the cryptographic error of the retained switch. -/
theorem protocolNativeSourceStoppedCPA {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hS : S.Efficient) (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPost : ProtocolPostBellSuffixCallbacksWith S b V suffix offset family true)
    (hFrontPPT : front.IsPPT) (hV : V.IsPPT) (hCap : V.msgBound = front.msgBound)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ) (hSecurity : QFHEPowerSecurity S b η) (qP qD : Polynomial ℕ)
    (reference : Question 9) (hRef : reference.jointSize ≤ 3) :
    ∃ threshold : ℕ, ∀ lam C base (P : Prover) (D : QDistinguisher) (outWidth : ℕ),
      let μ := protocolScale lam C.encode.length
      let x := commonInput lam C
      let plans := protocolRosterPlansFromTape lam C (offset x).length base
      let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
      let κ := p.security
      let L := p.depth
      let K := p.modes.length
      let N := rspAttemptCount p.calibration K p.defect
      let cap := V.msgBound x
      let later := base.drop (N*rspAttemptCoinWidth S κ L p.bits)
      threshold ≤ μ → base.length ≤ V.coinLen x → P.size ≤ qP.eval (lam+C.encode.length) →
      D.size ≤ qD.eval (lam+C.encode.length) → D.inW.Nodup → front.rounds x ≤ V.rounds x →
      (∀ (tape : Str) (tr : Transcript), tr.length = V.rounds x → ∀ z,
        V.output (V.view x tape tr) = some z → z.length = outWidth) →
      ∀ (_advice : RSPPreparedSourceAdvice S κ L cap) (privateSetup : Fin N → RSPAttemptSetupCoins p.bits)
        (baseline : Fin N → RSPAttemptCipherCoins S κ L) (anchor : Fin N → Fin 9),
      let coins := rspSourceSectionCoins privateSetup baseline
      let keep := rspIndexedChoice p.calibration K p.defect coins
      let W := rspSourceKeepWindows keep K N
      let request := rspIndexedRequest p.calibration p.defect p.modes coins
      let atAnchor := nativeSourceWindowKeptAnchor W anchor
      let atAxes (k : ℕ) := nativeSourceWindowKeptAxes W request k []
      let decode := sourceFirstDecoder p.evalCode
      let log := nativeSourceGroupedLog K request
      let effect (records : List NativeSourcePublicRecord) := protocolGroupedSourceEffect S p V x P
        (fun s => nativeOutputWord outWidth (some s)) (fun i => D.accept (some (nativeOutputBits outWidth i))) later (log records)
      let ρ := Matrix.vecMulVec (zeroState P.n) (star (zeroState P.n))
      let choose := nativeWindowChoice reference decode atAnchor (fun k _ => atAxes k)
      let model := protocolNativeGroupedReadout S p V x P W.before.length outWidth later log
        (nativeSourceLowFamilyState P S κ L ρ W atAnchor decode (fun k _ => request k) choose p.defect)
      let high := nativeSourceHighWindowValue P S κ L p.defect W atAnchor decode (fun k _ => request k) choose effect
      let actual := nativeGroupedSourceWindowValue P decode p.calibration p.defect p.modes privateSetup baseline atAnchor reference
        (zeroState P.n) effect
      |actual-acceptedExpectation D (finiteNativeOutput (nativeOutputBits outWidth) (fun o => (model o).re))-high| ≤
        Real.exp (-(μ : ℝ)) := by
  obtain ⟨cost,hComparison⟩ := protocolNativeSourceFixedComparison hS hFront hSuffix hPost hV hCap hPrior hNext
  obtain ⟨threshold,hScale⟩ := protocolNativeSourceComparison_scale hS hFront hFrontPPT hV hη hSecurity qP qD cost
  refine ⟨threshold,?_⟩
  intro lam C base P D outWidth μ x plans p κ L K N cap later hμ hBase hP hD hDistinct hRounds hOutput A privateSetup
    baseline anchor coins keep W request atAnchor atAxes decode log effect ρ choose model high actual
  obtain ⟨B,key,cipher,hSource,hExecutor,hPublic,hEncoded,hKey,hCipher,hPacketsCPA,hSecure,hLoss⟩ :=
    hScale lam C base P D hμ hBase hP hD
  let pub := family lam C
  have hGeo : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C :=
    protocolRosterPlansFromTape_geometry lam C (offset x).length base
  obtain ⟨hCircuit,hPackets,_,_,_,_,_,_,hMsgCap,_⟩ := hFront lam C base
  have hCode : p.evalCode = sourceCircuit.code := by
    unfold p protocolPreparationFrontSetup rspSetupFromModes
    exact congrArg (fun c : COCircuit => c.code) hCircuit
  have hTypedPackets : SourcePacketsFit S κ L pub.packetSize pub.data pub.gates pub.reports := by
    unfold κ L p protocolPreparationFrontSetup rspSetupFromModes
    exact hPackets
  have hVCap : V.msgBound x = rspHonestMessageCap p.side N pub.packetSize pub.reports+(suffix x).length := by
    rw [hCap]
    exact hMsgCap.trans (protocolPreparationFrontSetup_cap pub b lam C (suffix x).length plans hGeo)
  have hReports : pub.reports ≤ cap := by change _ ≤ V.msgBound x; rw [hVCap]; unfold rspHonestMessageCap; omega
  have hNine : 9 ≤ cap := by change _ ≤ V.msgBound x; rw [hVCap]; unfold rspHonestMessageCap; omega
  have hEffect (records : List NativeSourcePublicRecord) : (effect records).IsHermitian :=
    (protocolGroupedSourceEffect_isEffect S p V x P (fun s => nativeOutputWord outWidth (some s))
      (fun i => D.accept (some (nativeOutputBits outWidth i)))
      (fun i => D.accept_bounds (some (nativeOutputBits outWidth i))) later (log records)).1.isHermitian
  let σ : ℝ := ((cost.eval B : ℕ) : ℝ)
  have hSecurityAt (P' : Prover) (hValid : P'.Valid) (hSize : (P'.size : ℝ) ≤ σ) :
      indcpaAdvantage S κ L P' ≤ η μ := by
    apply hSecure P' hValid
    exact Nat.cast_le.mp hSize
  have hPhases := nativeSourceRetainedPhaseCPA P S κ L key cipher (zeroState P.n) keep K N atAnchor decode
    (fun k _ => request k) reference atAxes hRef effect hEffect σ (η μ) hPacketsCPA hSecurityAt
  have hTest := hPhases (by
    intro cut hFlag mode
    obtain ⟨T,hSize,hReplay⟩ := hComparison lam C base P D hDistinct outWidth B A hCode hTypedPackets hReports hNine hRounds
      hOutput hSource hExecutor hPublic hEncoded privateSetup baseline anchor reference cut hFlag mode
    refine ⟨T,?_,?_⟩
    · intro a word
      exact Nat.cast_le.mpr (hSize a key cipher hKey hCipher word)
    · intro word q
      exact hReplay word q)
  have hError : 0 ≤ 20*η μ := mul_nonneg (by norm_num) (hη μ).le
  have hRawSwitch := nativeSourceGroupedStoppedLow_compensated_abs_le P S κ L ρ W atAnchor decode (fun k _ => request k)
    reference (fun k _ => atAxes k) V p x later outWidth log D p.defect (20*η μ) hError
    (fun A _ i _ mode => hTest A i (fun j => decide (¬(A.card < p.defect ∨ ∃ j' ∈ A, j < j'))) mode)
  let low := acceptedExpectation D (finiteNativeOutput (nativeOutputBits outWidth) (fun o => (model o).re))
  let finish := nativeSourceHistoryObservable P.n W.before.length effect
  let F := finish.compMultilinearMap (nativeSourceOriginalWindows P S κ L ρ W atAnchor decode (fun k _ => request k))
  let first := nativeOriginalRetainedStep P W false
  let next := nativeOriginalRetainedStep P W true
  let R (i : Fin W.before.length) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := false}) i.val
  let I (i : Fin W.before.length) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) i.val
  let switched := ∑ A ∈ (Finset.univ : Finset (Fin W.before.length)).powersetCard p.defect,
    ∑ f : ↥A → SourceDefectFamily, (∏ i : ↥A, sourceDefectCoefficient (f i)) *
      F (fun i => if h : i ∈ A then nativeSourceFamilyTransform S κ L first next choose i.val (f ⟨i,h⟩) else
        if decide (¬(A.card < p.defect ∨ ∃ j ∈ A, i < j)) then R i else I i)
  have hActual : actual = F R := by unfold actual nativeGroupedSourceWindowValue; rfl
  have hHigh : high = switched :=
    nativeSourceHighWindowValue_eq_switched P S κ L p.defect W atAnchor decode (fun k _ => request k) choose effect
  have hDifference := congrArg₂ (fun a t : ℝ => |a-low-t|) hActual hHigh
  let r := actual-low-high
  have hSwitch := hDifference.trans_le hRawSwitch
  have hBudget := sourceLocalCpaSwitch_combined_le W.before.length p.defect (η μ) (hη μ).le r 0 hSwitch (by
    rw [abs_zero]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) _)) hError)
  have hLength : W.before.length ≤ K := by
    have h := congrArg List.length (rspSourceKeepWindows_spec keep K N).1
    rw [List.length_map,rspKeptIndices,List.length_take] at h
    exact h.le.trans (Nat.min_le_left _ _)
  have hMonotone : sourceCpaSwitchCoefficient W.before.length p.defect ≤ sourceCpaSwitchCoefficient K p.defect := by
    unfold sourceCpaSwitchCoefficient
    refine Finset.sum_le_sum fun j _ => ?_
    have hTerm : (W.before.length.choose j : ℝ) ≤ (K.choose j : ℝ) := Nat.cast_le.mpr (Nat.choose_le_choose j hLength)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTerm (Nat.cast_nonneg _))
      (pow_nonneg (by norm_num) _)) (by norm_num)
  change |r| ≤ _
  rw [abs_zero,add_zero] at hBudget
  exact hBudget.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMonotone (pow_nonneg (by norm_num) _))
    (hη μ).le).trans hLoss)

end QSampVerif.HNTest.NativeLabel
