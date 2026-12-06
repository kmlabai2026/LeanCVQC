import Theorems.Lem_QSampVerif_ProtocolNativePristineSourceReadout
import Theorems.Lem_QSampVerif_ProtocolNativePristineLowEventual
import Theorems.Lem_QSampVerif_ProtocolNativeSourceSetupAverage
import Theorems.Lem_QSampVerif_ProtocolNativeSourceSuffix
import Theorems.Lem_QSampVerif_FinalBounds
import Theorems.Lem_QSampVerif_ProtocolNativeCommonSignedOutput

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFixedTranscript RealCompilerLayout
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

attribute [local irreducible] protocolRosterPlansFromTape protocolScale protocolPreparationGeometry protocolPreparationPublicAttempts
  protocolNativePristineLowValue nativeSourceLowFamilyState protocolGroupedSourceEffect nativeSourceHistoryObservable

private theorem nativeSourceTailAverage_abs_sub_le (n : ℕ) (f g : Qubits n → ℝ) (δ : ℝ)
    (h : ∀ t, |f t-g t| ≤ δ) :
    |((2 : ℝ)^n)⁻¹ * (∑ t, f t)-((2 : ℝ)^n)⁻¹ * (∑ t, g t)| ≤ δ := by
  let p := ((2 : ℝ)^n)⁻¹
  have hP : 0 ≤ p := inv_nonneg.mpr (pow_nonneg (by norm_num) _)
  change |p * (∑ t, f t)-p*(∑ t, g t)| ≤ δ
  rw [← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg hP]
  calc
    _ ≤ p*∑ _ : Qubits n, δ := mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)) hP
    _ = δ := by
      have hCount : (Fintype.card (Qubits n) : ℝ) = (2 : ℝ)^n := by
        simp only [Qubits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hCount,← mul_assoc]
      have hMass : p*(2 : ℝ)^n = 1 := inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
      rw [hMass,one_mul]

set_option cleanup.letToHave false in
/-- The common canonical small-minority output approximates every
bounded terminal test of the actual original verifier. -/
theorem protocolNativePristineSourceTest_eventually {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hS : S.Efficient) (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPost : ProtocolPostBellSuffixCallbacksWith S b V suffix offset family true)
    (hFrontPPT : front.IsPPT) (hV : V.IsPPT) (hCap : V.msgBound = front.msgBound) (hCoin : V.coinLen = front.coinLen)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (reference : Question 9) (hRef : reference.jointSize ≤ 3)
    {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ) (hSecurity : QFHEPowerSecurity S b η) (qP qD : Polynomial ℕ) :
    ∃ lam₀ : ℕ, ∀ lam C (P : Prover) (width : ℕ), lam₀ ≤ lam → P.size ≤ qP.eval (lam+C.encode.length) →
      let x := commonInput lam C
      let μ := protocolScale lam C.encode.length
      front.rounds x ≤ V.rounds x →
      (∀ (tape : Str) (tr : Transcript), tr.length = V.rounds x → ∀ s : Str,
        V.output (V.view x tape tr) = some s → s.length = width) →
      let Y := protocolNativePristineSourceReadout S b V suffix offset family lam C P reference width
      let value := finiteNativeOutput (nativeOutputBits width) (fun o => (Y o).re)
      ∀ D : QDistinguisher, D.inW.Nodup → D.size ≤ qD.eval (lam+C.encode.length) →
        |acceptedExpectation D (fun s => outDist V P lam C (some s)-value s)| ≤
          (8*(1+2*canonicalPreparationConstant)+11)*Real.exp (-(μ : ℝ)) := by
  have hReference := reference.fixedCode_length _ (reference.code_fits_of_jointSize hRef)
  have hSourceAvailable := protocolNativeSourceSetupAverage_eventually (S := S) (b := b) (front := front) (V := V) (family := family)
    hS hFront hSuffix hPost hFrontPPT hV hCap hPrior hNext reference hRef hη hSecurity qP qD
  let sourceThreshold := Classical.choose hSourceAvailable
  have hSource := Classical.choose_spec hSourceAvailable
  have hBellAvailable := protocolNativePristineLowWindow_eventually (S := S) (b := b) (front := front) (V := V) (family := family)
    hS hη hSecurity hFrontPPT hFront hProj hSuffix hPrior hCap hNext reference hReference qP
  let bellThreshold := Classical.choose hBellAvailable
  have hBell := Classical.choose_spec hBellAvailable
  have hCorrectAvailable := protocolPreparationError_eventually_with_finish (S := S) (b := b) (V := front) (family := family)
    η (fun μ => (hη μ).le)
    (fun budget loss => by
      obtain ⟨threshold,hSecure⟩ := hSecurity budget loss
      exact ⟨threshold,fun μ hμ => (hSecure μ hμ).2⟩) hFrontPPT hFront
  let correctThreshold := Classical.choose hCorrectAvailable
  have hCorrect := Classical.choose_spec hCorrectAvailable
  refine ⟨max sourceThreshold (max bellThreshold correctThreshold),?_⟩
  intro lam C P width hLam hP x μ hRounds hOutput Y value D hDistinct hD
  let sourceWidth := protocolNativeSourceCoinWidth S b lam C
  let tailWidth := V.coinLen x-sourceWidth
  let Tail := Qubits tailWidth
  let κ := μ^b
  let L := protocolSourceDepth
  let bits := protocolCoinPrecision μ
  let N := protocolPreparationPublicAttempts lam C
  let Setup := Fin N → RSPAttemptSetupCoins bits
  let tape (extra : Tail) := List.replicate sourceWidth false++List.ofFn extra
  let plans (extra : Tail) := protocolRosterPlansFromTape lam C (offset x).length (tape extra)
  let p (extra : Tail) := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length (plans extra)
  let count (extra : Tail) := rspAttemptCount (p extra).calibration (p extra).modes.length (p extra).defect
  let after (extra : Tail) := (tape extra).drop (count extra*rspAttemptCoinWidth S (p extra).security (p extra).depth (p extra).bits)
  let setupWidth := bits+(bits+120)+tagSampleBits bits+2
  let postWeight := ((2 : ℝ)^tailWidth)⁻¹
  let setupWeight := ((2 : ℝ)^(N*setupWidth))⁻¹
  let decoder (s : Str) := nativeOutputWord width (some s)
  let tester (o : Qubits width) := D.accept (some (nativeOutputBits width o))
  let ε := Real.exp (-(μ : ℝ))
  let bellError := (4*(1+2*canonicalPreparationConstant)+6)*ε
  let srcError := (2+(4*(1+2*canonicalPreparationConstant)+3))*ε
  have hTape : V.coinLen x = sourceWidth+tailWidth :=
    (Nat.add_sub_of_le (protocolNativeSourceCoinWidth_le hFront hCoin lam C)).symm
  have hCounts (extra : Tail) : count extra = N := by
    have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length (tape extra)
    exact (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length (plans extra) hGeo).2.symm
  have hDrop (extra : Tail) : after extra = List.ofFn extra := by
    unfold after
    rw [hCounts extra]
    let blank : Str := List.replicate sourceWidth false
    have hBlank : blank.length = sourceWidth := List.length_replicate
    exact (congrArg (fun j => (blank++List.ofFn extra).drop j) hBlank.symm).trans (List.drop_left ..)
  have hSourceTime : sourceThreshold ≤ lam := (le_max_left _ _).trans hLam
  have hBellTime : bellThreshold ≤ lam := (le_max_left _ _).trans ((le_max_right sourceThreshold _).trans hLam)
  have hCorrectTime : correctThreshold ≤ lam := (le_max_right _ _).trans ((le_max_right sourceThreshold _).trans hLam)
  have hCorrectAt := hCorrect lam C hCorrectTime
  obtain ⟨advice⟩ := protocolNativeSourcePreparedAdvice hFront hCap lam C (η μ) hCorrectAt.2.1 hCorrectAt.1
  let observed (extra : Tail) {n : ℕ} (θ : Fin n → RSPAttemptSetupCoins bits) (post : Str) :=
    let W := nativeSourceLowSetupWindows S (p extra) θ
    let log := nativeSourceGroupedLog (p extra).modes.length (nativeSourceLowSetupRequest S (p extra) θ)
    nativeSourceHistoryObservable P.n W.before.length
      (fun h => protocolGroupedSourceEffect S (p extra) V x P decoder tester post (log h))
      (nativeSourceLowSetupState S (p extra) P θ reference)
  let low (extra : Tail) {n : ℕ} (post : Str) := (Fintype.card (Fin n → RSPAttemptSetupCoins bits) : ℝ)⁻¹ *
    ∑ θ : Fin n → RSPAttemptSetupCoins bits, observed extra θ post
  let pristine (extra : Tail) := protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference width (List.ofFn extra) tester
  have hLocal (extra : Tail) (n : ℕ) (hCount : count extra = n) :
      |low extra (n := n) (List.ofFn extra)-pristine extra| ≤ bellError := by
    subst n
    let q := p extra
    let hValid : q.Valid := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length (plans extra)
    let _ : NeZero q.side := ⟨hValid.2.2.2.1.ne'⟩
    let canonical (post : Str) := protocolNativePristineLowValue (S := S) P q (count extra) hValid.2.2.2.2 reference
      (fun _ => 0) (fun _ => default) (protocolGroupedSourceEffect S q V x P decoder tester post)
    let difference (post : Str) := |low extra (n := count extra) post-canonical post|
    have hLiteral := hBell lam C (tape extra) hBellTime P hP q rfl advice (O := Qubits width) decoder tester
      (fun o => D.accept_bounds (some (nativeOutputBits width o))) hRounds
    have hLocal : difference (after extra) ≤ bellError := hLiteral.1
    exact (congrArg difference (hDrop extra).symm).trans_le hLocal
  let realTest := acceptedExpectation D (fun s => outDist V P lam C (some s))
  let lowTest := postWeight*setupWeight * ∑ extra : Tail, ∑ θ : Setup, observed extra θ (List.ofFn extra)
  let idealTest := acceptedExpectation D value
  have hFirst : |realTest-lowTest| ≤ srcError :=
    (hSource lam C P width tailWidth hSourceTime hP hTape hRounds hOutput).2 D hDistinct hD
  have hMass : (Fintype.card (Fin N → RSPAttemptSetupCoins bits) : ℝ)⁻¹ = setupWeight := by
    unfold setupWeight
    have hCard : (Fintype.card (Fin N → RSPAttemptSetupCoins bits) : ℝ) = (2 : ℝ)^(N*setupWidth) := by
      exact_mod_cast rspAttemptSetupCoins_card N bits
    rw [hCard]
  have hLow : postWeight * (∑ extra : Tail, low extra (n := N) (List.ofFn extra)) = lowTest := by
    simp only [low,lowTest,hMass,← Finset.mul_sum,mul_assoc]
    rfl
  have hPristine : postWeight * (∑ extra : Tail, pristine extra) = idealTest :=
    (acceptedExpectation_protocolNativePristineSourceReadout S b V suffix offset family lam C P reference width D).symm
  have hSecond : |lowTest-idealTest| ≤ bellError := by
    have h := nativeSourceTailAverage_abs_sub_le tailWidth (fun extra => low extra (n := N) (List.ofFn extra)) pristine
      bellError (fun extra => hLocal extra N (hCounts extra))
    exact (congrArg₂ (fun a b : ℝ => |a-b|) hLow.symm hPristine.symm).trans_le h
  have hReal : Summable (fun s : Str => outDist V P lam C (some s)) :=
    (outDist_hasSum V P lam C).summable.comp_injective (Option.some_injective Str)
  have hIdeal : Summable value := (finiteNativeOutput_hasSum (nativeOutputBits width) (fun o => (Y o).re)).summable
  rw [acceptedExpectation_sub D hReal hIdeal]
  change |realTest-idealTest| ≤ _
  rw [show realTest-idealTest = (realTest-lowTest)+(lowTest-idealTest) by ring]
  have h := (abs_add_le _ _).trans (add_le_add hFirst hSecond)
  exact h.trans_eq (by dsimp only [srcError,bellError,ε]; ring)

set_option cleanup.letToHave false in
/-- The centered physical estimate for the common canonical readout
supplies the signed-output hypothesis of the original soundness theorem. -/
theorem protocolNativeSignedOutputBound_of_pristineCentered {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hS : S.Efficient) (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPost : ProtocolPostBellSuffixCallbacksWith S b V suffix offset family true)
    (hFrontPPT : front.IsPPT) (hV : V.IsPPT) (hCap : V.msgBound = front.msgBound) (hCoin : V.coinLen = front.coinLen)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hClock : ∀ lam C, let x := commonInput lam C
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hWidth : ∀ lam C tape tr z, V.output (V.view (commonInput lam C) tape tr) = some z →
      z.length = (targetTerminalWires lam C).length)
    (reference : Question 9) (hRef : reference.jointSize ≤ 3)
    {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ) (hSecurity : QFHEPowerSecurity S b η)
    (hCentered : ∀ q : Polynomial ℕ, ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam → C.Valid →
      ∀ P : Prover, P.size ≤ q.eval (lam+C.encode.length) →
      let μ := protocolScale lam C.encode.length
      let p := protocolPreparationPublicSetup lam C
      let K := p.side*p.side
      let J := (protocolPreparationJobs lam C).length
      let M := protocolNativeCheckedBitCap lam C
      let d := 8*μ
      let t := 256*d
      let compiled := compiledTargetCircuit lam C
      let Y := protocolNativePristineSourceReadout S b V suffix offset family lam C P reference compiled.outW.length
      acceptedL1 (centerAccepted (fun o => (compiled.outputDist o : ℂ)) Y) ≤
        4*(16 : ℝ)^d*((2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j)) *
          nativeFactorizableError J M (3^Nat.clog 3 (μ^3)) (μ^3 : ℕ)) :
    ProtocolNativeSignedOutputBound V (8*(1+2*canonicalPreparationConstant)+11) := by
  refine protocolNativeSignedOutputBound_of_commonResidual V (8*(1+2*canonicalPreparationConstant)+11) ?_
  intro q
  have hSourceAvailable := protocolNativePristineSourceTest_eventually hS hFront hProj hSuffix hPost hFrontPPT hV hCap hCoin
    hPrior hNext reference hRef hη hSecurity q q
  let sourceThreshold := Classical.choose hSourceAvailable
  have hSource := Classical.choose_spec hSourceAvailable
  obtain ⟨centerThreshold,hCenter⟩ := hCentered q
  refine ⟨max sourceThreshold centerThreshold,?_⟩
  intro lam C hLam hC P hP μ p K J M d t compiled actual εsrc
  let x := commonInput lam C
  let Y := protocolNativePristineSourceReadout S b V suffix offset family lam C P reference compiled.outW.length
  have hClockAt : V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C := hClock lam C
  have hRounds : front.rounds x ≤ V.rounds x :=
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans_eq hClockAt.symm
  have hOut (tape : Str) (tr : Transcript) (_hLength : tr.length = V.rounds x) (z : Str)
      (hz : V.output (V.view x tape tr) = some z) : z.length = compiled.outW.length :=
    protocolNativeAcceptedOutput_compiledWidth V hWidth lam C tape tr z hz
  refine ⟨Y,hCenter lam C ((le_max_right _ _).trans hLam) hC P hP,?_⟩
  intro D hD hSize
  exact hSource lam C P compiled.outW.length ((le_max_left _ _).trans hLam) hP hRounds hOut D hD.1 hSize

end QSampVerif.HNTest.NativeMeasurement
