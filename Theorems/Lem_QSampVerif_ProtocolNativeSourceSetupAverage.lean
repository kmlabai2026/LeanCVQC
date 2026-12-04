import Theorems.Lem_QSampVerif_ProtocolNativeSourceStoppedCPA
import Theorems.Lem_QSampVerif_ProtocolNativeHighSourceRemainder
import Theorems.Lem_QSampVerif_NativeGroupedSourceAverage
import Theorems.Lem_QSampVerif_ProtocolNativeGroupedCompiledOutput

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical BigOperators Matrix

attribute [local irreducible] protocolRosterPlansFromTape protocolScale preparationQuestion Question.fixedCode
  protocolPreparationGeometry protocolPreparationPublicAttempts rspPaddedModes
  nativeGroupedSourceWindowValue nativeSourceHighWindowValue nativeSourceLowFamilyState

/-- Correctness supplies the finite source advice for the actual common
input, using the verifier's existing message cap. -/
theorem protocolNativeSourcePreparedAdvice {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCap : V.msgBound = front.msgBound) (lam : ℕ) (C : TargetCircuit) (ε : ℝ) (hSmall : ε < (1/512 : ℝ))
    (hCorrect : S.CorrectWithin ((protocolScale lam C.encode.length)^b) protocolSourceDepth sourceCircuit.size ε) :
    Nonempty (RSPPreparedSourceAdvice S ((protocolScale lam C.encode.length)^b) protocolSourceDepth (V.msgBound (commonInput lam C))) := by
  let x := commonInput lam C
  let κ := (protocolScale lam C.encode.length)^b
  let L := protocolSourceDepth
  let pub := family lam C
  obtain ⟨_,hFit,_,_,_,_,_,_,hWidth,_⟩ := hFront lam C []
  have hReports : pub.reports ≤ V.msgBound x := by
    rw [congrFun hCap x,hWidth]
    change pub.reports ≤ protocolFrontCap _ pub _
    unfold protocolFrontCap rspHonestMessageCap
    omega
  apply exists_rspPreparedSourceAdvice κ L (V.msgBound x) sourceCircuit.size ε hCorrect hSmall le_rfl le_rfl
  intro axes g e keys question ciphertext
  have hFrame : question.length = Question.frameWidth 9 := sourcePrepare_code_length axes
  let e' : Qubits (S.encCoins κ question.length) := e ∘ Fin.cast (congrArg (S.encCoins κ) hFrame)
  have hEnc : List.ofFn e' = List.ofFn e := (List.ofFn_congr (congrArg (S.encCoins κ) hFrame.symm) e).symm
  obtain ⟨_,_,_,hReport⟩ := hFit question hFrame g e'
  rw [hEnc] at hReport
  exact hReport.trans hReports

/-- The public retained chart for one original private setup. -/
def nativeSourceLowSetupWindows (S : QFHEScheme) (p : RSPPublicSetup) {N : ℕ}
    (θ : Fin N → RSPAttemptSetupCoins p.bits) : RSPKeepWindows :=
  let coins := rspSourceSectionCoins (S := S) (κ := p.security) (L := p.depth) θ (fun _ => default)
  rspSourceKeepWindows (rspIndexedChoice p.calibration p.modes.length p.defect coins) p.modes.length N

/-- The exact original source requests on that same private setup. -/
def nativeSourceLowSetupRequest (S : QFHEScheme) (p : RSPPublicSetup) {N : ℕ}
    (θ : Fin N → RSPAttemptSetupCoins p.bits) : ℕ → RSPAttemptRequest :=
  rspIndexedRequest p.calibration p.defect p.modes
    (rspSourceSectionCoins (S := S) (κ := p.security) (L := p.depth) θ (fun _ => default))

/-- The exact low source state on a fixed original setup, with the
constant extraction anchor used by the original grouped test. -/
noncomputable def nativeSourceLowSetupState (S : QFHEScheme) (p : RSPPublicSetup) (P : Prover) {N : ℕ}
    (θ : Fin N → RSPAttemptSetupCoins p.bits) (reference : Question 9) :
    NativeSourcePublicState P.n (nativeSourceLowSetupWindows S p θ).before.length :=
  let W := nativeSourceLowSetupWindows S p θ
  let request := nativeSourceLowSetupRequest S p θ
  let decode := sourceFirstDecoder p.evalCode
  let anchor : ℕ → Fin 9 := fun _ => 0
  nativeSourceLowFamilyState P S p.security p.depth (Matrix.vecMulVec (zeroState P.n) (star (zeroState P.n)))
    W anchor decode (fun i _ => request i)
    (nativeWindowChoice reference decode anchor (nativeSourceWindowKeptAxes W request)) p.defect

private theorem nativeSourceLowAnchor_zero {N : ℕ} (W : RSPKeepWindows) :
    nativeSourceWindowKeptAnchor W (fun _ : Fin N => (0 : Fin 9)) = (fun _ => 0) := by
  funext k
  unfold nativeSourceWindowKeptAnchor
  split <;> rfl

set_option cleanup.letToHave false in
/-- The actual accepted law has a common finite low-source comparison.
Each cell keeps its original post-source tape and exact low signed state. -/
theorem protocolNativeSourceSetupAverage_eventually {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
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
    (reference : Question 9) (hRef : reference.jointSize ≤ 3)
    {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ) (hSecurity : QFHEPowerSecurity S b η) (qP qD : Polynomial ℕ) :
    ∃ lam₀ : ℕ, ∀ lam C (P : Prover) (width tailWidth : ℕ), lam₀ ≤ lam → P.size ≤ qP.eval (lam+C.encode.length) →
      let x := commonInput lam C
      let μ := protocolScale lam C.encode.length
      let κ := μ^b
      let L := protocolSourceDepth
      let bits := protocolCoinPrecision μ
      let N := protocolPreparationPublicAttempts lam C
      let sourceWidth := N*rspAttemptCoinWidth S κ L bits
      V.coinLen x = sourceWidth+tailWidth → front.rounds x ≤ V.rounds x →
      (∀ (tape : Str) (tr : Transcript), tr.length = V.rounds x → ∀ s : Str,
        V.output (V.view x tape tr) = some s → s.length = width) →
      let Tail := Qubits tailWidth
      let Setup := Fin N → RSPAttemptSetupCoins bits
      let tape (extra : Tail) := List.replicate sourceWidth false++List.ofFn extra
      let p (extra : Tail) := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
        (protocolRosterPlansFromTape lam C (offset x).length (tape extra))
      let setupWidth := bits+(bits+120)+tagSampleBits bits+2
      let probability := ((2 : ℝ)^tailWidth)⁻¹ * ((2 : ℝ)^(N*setupWidth))⁻¹
      let k (i : Tail × Setup) := (nativeSourceLowSetupWindows S (p i.1) i.2).before.length
      let log (i : Tail × Setup) := nativeSourceGroupedLog (p i.1).modes.length (nativeSourceLowSetupRequest S (p i.1) i.2)
      let state (i : Tail × Setup) : NativeSourcePublicState P.n (k i) := nativeSourceLowSetupState S (p i.1) P i.2 reference
      let readout := protocolNativeGroupedReadoutAverage S V x P width (fun _ : Tail × Setup => probability)
        (fun i => p i.1) k (fun i => List.ofFn i.1) log state
      let observe (D : QDistinguisher) := probability * ∑ extra : Tail, ∑ θ : Setup,
        nativeSourceHistoryObservable P.n (k (extra,θ))
          (fun records => protocolGroupedSourceEffect S (p extra) V x P (fun s => nativeOutputWord width (some s))
            (fun o => D.accept (some (nativeOutputBits width o))) (List.ofFn extra) (log (extra,θ) records)) (state (extra,θ))
      (∀ D, acceptedExpectation D (finiteNativeOutput (nativeOutputBits width) (fun o => (readout o).re)) = observe D) ∧
      ∀ D : QDistinguisher, D.inW.Nodup → D.size ≤ qD.eval (lam+C.encode.length) →
        |acceptedExpectation D (fun s => outDist V P lam C (some s))-observe D| ≤
          (2+(4*(1+2*canonicalPreparationConstant)+3))*Real.exp (-(μ : ℝ)) := by
  have hReference := reference.fixedCode_length _ (reference.code_fits_of_jointSize hRef)
  have hCpaAvailable := protocolNativeSourceStoppedCPA (S := S) (b := b) (front := front) (V := V) (family := family)
    hS hFront hSuffix hPost hFrontPPT hV hCap hPrior hNext hη hSecurity qP qD reference hRef
  let cpa := Classical.choose hCpaAvailable
  have hCPA := Classical.choose_spec hCpaAvailable
  have hHighAvailable := protocolNativeHighSourceRemainder_eventually (S := S) (b := b) (front := front) (V := V) (family := family)
    hS hη hSecurity hFrontPPT hFront hCap reference hReference qP
  let large := Classical.choose hHighAvailable
  have hHigh := Classical.choose_spec hHighAvailable
  have hCorrectAvailable := protocolPreparationError_eventually_with_finish (S := S) (b := b) (V := front) (family := family)
    η (fun μ => (hη μ).le)
    (fun budget loss => by
      obtain ⟨threshold,hSecure⟩ := hSecurity budget loss
      exact ⟨threshold,fun μ hμ => (hSecure μ hμ).2⟩) hFrontPPT hFront
  let correct := Classical.choose hCorrectAvailable
  have hCorrect := Classical.choose_spec hCorrectAvailable
  refine ⟨max cpa (max large correct),?_⟩
  intro lam C P width tailWidth hLam hP x μ κ L bits N sourceWidth hTape hRounds hOutput Tail Setup tape p setupWidth probability
    k log state readout observe
  constructor
  · intro D
    have h := acceptedExpectation_protocolNativeGroupedReadoutAverage S V x P width
      (fun _ : Tail × Setup => probability) (fun i => p i.1) k (fun i => List.ofFn i.1) log state D
    exact h.trans (by simp only [observe,Fintype.sum_prod_type,Finset.mul_sum])
  intro D hDistinct hD
  let ε := Real.exp (-(μ : ℝ))
  let δ := (1+(4*(1+2*canonicalPreparationConstant)+3))*ε
  have hCpaLarge : cpa ≤ μ := ((le_max_left _ _).trans hLam).trans (by unfold μ protocolScale; omega)
  have hHighLarge : large ≤ lam := (le_max_left large correct).trans ((le_max_right cpa _).trans hLam)
  have hCorrectLarge : correct ≤ lam := (le_max_right large correct).trans ((le_max_right cpa _).trans hLam)
  obtain ⟨hCorrectAt,hSmall,_,_⟩ := hCorrect lam C hCorrectLarge
  obtain ⟨advice⟩ := protocolNativeSourcePreparedAdvice hFront hCap lam C (η μ) hSmall hCorrectAt
  let count (extra : Tail) := rspAttemptCount (p extra).calibration (p extra).modes.length (p extra).defect
  let plans (extra : Tail) := protocolRosterPlansFromTape lam C (offset x).length (tape extra)
  have hCounts (extra : Tail) : count extra = N := by
    have hGeometry : (plans extra).map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C :=
      protocolRosterPlansFromTape_geometry lam C (offset x).length (tape extra)
    exact (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length (plans extra) hGeometry).2.symm
  have hLater (extra : Tail) : (tape extra).drop (count extra*rspAttemptCoinWidth S (p extra).security
      (p extra).depth (p extra).bits) = List.ofFn extra := by
    rw [hCounts extra]
    let blank : Str := List.replicate sourceWidth false
    have hBlank : blank.length = sourceWidth := List.length_replicate
    exact (congrArg (fun n => (blank++List.ofFn extra).drop n) hBlank.symm).trans (List.drop_left ..)
  have hLength (extra : Tail) : (tape extra).length ≤ V.coinLen x := by
    rw [hTape]
    exact Eq.le (by simp only [tape,List.length_append,List.length_replicate,List.length_ofFn])
  let window (extra : Tail) {n : ℕ} (θ : Fin n → RSPAttemptSetupCoins bits) := nativeSourceLowSetupWindows S (p extra) θ
  let req (extra : Tail) {n : ℕ} (θ : Fin n → RSPAttemptSetupCoins bits) := nativeSourceLowSetupRequest S (p extra) θ
  let effectAt (extra : Tail) {n : ℕ} (θ : Fin n → RSPAttemptSetupCoins bits) (post : Str) (h : List NativeSourcePublicRecord) :=
    protocolGroupedSourceEffect S (p extra) V x P (fun s => nativeOutputWord width (some s))
      (fun o => D.accept (some (nativeOutputBits width o))) post (nativeSourceGroupedLog (p extra).modes.length (req extra θ) h)
  let eff (extra : Tail) {n : ℕ} (θ : Fin n → RSPAttemptSetupCoins bits) := effectAt extra θ (List.ofFn extra)
  let low (extra : Tail) {n : ℕ} (θ : Fin n → RSPAttemptSetupCoins bits) := nativeSourceHistoryObservable P.n
    (window extra θ).before.length (eff extra θ) (nativeSourceLowSetupState S (p extra) P θ reference)
  let actualAt (extra : Tail) {n : ℕ} (θ : Fin n → RSPAttemptSetupCoins bits) (anchor : ℕ → Fin 9) (post : Str) :=
    nativeGroupedSourceWindowValue (S := S) (κ := κ) (L := L) P (sourceFirstDecoder (p extra).evalCode)
      (p extra).calibration (p extra).defect (p extra).modes θ (fun _ => default) anchor reference (zeroState P.n) (effectAt extra θ post)
  let actual (extra : Tail) {n : ℕ} (θ : Fin n → RSPAttemptSetupCoins bits) := actualAt extra θ (fun _ => 0) (List.ofFn extra)
  let highAt (extra : Tail) {n : ℕ} (θ : Fin n → RSPAttemptSetupCoins bits) (anchor : ℕ → Fin 9) (post : Str) :=
    nativeSourceHighWindowValue P S κ L (p extra).defect (window extra θ) anchor
      (sourceFirstDecoder (p extra).evalCode) (fun i _ => req extra θ i)
      (nativeWindowChoice reference (sourceFirstDecoder (p extra).evalCode) anchor
        (nativeSourceWindowKeptAxes (window extra θ) (req extra θ))) (effectAt extra θ post)
  let high (extra : Tail) {n : ℕ} (θ : Fin n → RSPAttemptSetupCoins bits) := highAt extra θ (fun _ => 0) (List.ofFn extra)
  have hTail (extra : Tail) (n : ℕ) (hN : count extra = n) :
      (∀ θ : Fin n → RSPAttemptSetupCoins bits, |actual extra θ-low extra θ-high extra θ| ≤ ε) ∧
      |∑ θ : Fin n → RSPAttemptSetupCoins bits, (Fintype.card (Fin n → RSPAttemptSetupCoins bits) : ℝ)⁻¹ * high extra θ| ≤ δ := by
    subst n
    let q := p extra
    let PrivateSetup := Fin (count extra) → RSPAttemptSetupCoins bits
    let later := (tape extra).drop (count extra*rspAttemptCoinWidth S q.security q.depth q.bits)
    have hFixed := hCPA lam C (tape extra) P D width hCpaLarge (hLength extra) hP hD hDistinct hRounds hOutput advice
    have hLiteralHigh := hHigh lam C (tape extra) hHighLarge P hP (fun _ => 0)
      (fun s => nativeOutputWord width (some s)) (fun o => D.accept (some (nativeOutputBits width o)))
      (fun o => D.accept_bounds (some (nativeOutputBits width o))) hRounds (hPrior lam C)
    let keptAnchor (θ : PrivateSetup) : ℕ → Fin 9 := nativeSourceWindowKeptAnchor (window extra θ) (fun _ : Fin (count extra) => 0)
    have hAnchor (θ : PrivateSetup) : keptAnchor θ = (fun _ => 0) := nativeSourceLowAnchor_zero (window extra θ)
    have hDrop : later = List.ofFn extra := hLater extra
    constructor
    · intro θ
      let W := window extra θ
      let request := req extra θ
      let decode := sourceFirstDecoder q.evalCode
      let lowState (anchor : ℕ → Fin 9) := nativeSourceLowFamilyState P S κ L
        (Matrix.vecMulVec (zeroState P.n) (star (zeroState P.n))) W anchor decode (fun i _ => request i)
        (nativeWindowChoice reference decode anchor (nativeSourceWindowKeptAxes W request)) q.defect
      let readout (anchor : ℕ → Fin 9) (post : Str) := protocolNativeGroupedReadout S q V x P W.before.length width post
        (nativeSourceGroupedLog q.modes.length request) (lowState anchor)
      let test (anchor : ℕ → Fin 9) (post : Str) := acceptedExpectation D
        (finiteNativeOutput (nativeOutputBits width) (fun o => (readout anchor post o).re))
      let compare (anchor : ℕ → Fin 9) (post : Str) := |actualAt extra θ anchor post-test anchor post-highAt extra θ anchor post|
      have hCell : compare (keptAnchor θ) later ≤ ε := hFixed θ (fun _ => default) (fun _ => 0)
      have hMove : compare (fun _ => 0) (List.ofFn extra) = compare (keptAnchor θ) later :=
        congrArg₂ compare (hAnchor θ).symm hDrop.symm
      have hRead : test (fun _ => 0) (List.ofFn extra) = low extra θ :=
        acceptedExpectation_protocolNativeGroupedReadout S q V x P W.before.length width (List.ofFn extra)
          (nativeSourceGroupedLog q.modes.length request) (lowState (fun _ => 0)) D
      exact (congrArg (fun test => |actual extra θ-test-high extra θ|) hRead.symm).trans_le (hMove.trans_le hCell)
    · have hTailDecay : Real.exp (-(264/100 : ℝ)*q.defect) ≤ ε := by
        apply Real.exp_le_exp.mpr
        change -(264/100 : ℝ)*((8*μ : ℕ) : ℝ) ≤ -(μ : ℝ)
        push_cast
        nlinarith only [Nat.cast_nonneg (α := ℝ) μ]
      let observeHigh (a : PrivateSetup → ℕ → Fin 9) (post : Str) :=
        |∑ θ : PrivateSetup, (Fintype.card PrivateSetup : ℝ)⁻¹ * highAt extra θ (a θ) post|
      have hRaw : observeHigh keptAnchor later ≤ Real.exp (-(264/100 : ℝ)*q.defect)+(4*(1+2*canonicalPreparationConstant)+3)*ε :=
        hLiteralHigh
      have hMove : observeHigh (fun _ _ => 0) (List.ofFn extra) = observeHigh keptAnchor later :=
        congrArg₂ observeHigh (funext hAnchor).symm hDrop.symm
      have hLiteral := hMove.trans_le (hRaw.trans (add_le_add hTailDecay le_rfl))
      simpa only [δ,add_mul,one_mul] using hLiteral
  have hActual := acceptedExpectation_protocolNativeSource_groupedWindows hFront hSuffix hCap D P lam C width tailWidth
    (fun _ => 0) reference hRounds (hNext lam C) (fun seed tr => hOutput (List.ofFn seed) tr) hTape
  have hGrouped : acceptedExpectation D (fun s => outDist V P lam C (some s)) = probability * ∑ extra : Tail, ∑ θ : Setup, actual extra θ := by
    refine hActual.trans (congrArg (probability * ·) (Finset.sum_congr rfl fun extra _ => Finset.sum_congr rfl fun θ _ => ?_))
    have hCode : (p extra).evalCode = sourceCircuit.code := congrArg (fun c : COCircuit => c.code) (hFront lam C (tape extra)).1
    exact congrArg (fun code => nativeGroupedSourceWindowValue P (sourceFirstDecoder code) (p extra).calibration (p extra).defect
      (p extra).modes θ (fun _ => (default : RSPAttemptCipherCoins S κ L)) (fun _ => 0) reference (zeroState P.n) (eff extra θ)) hCode.symm
  have h := nativeSourceSetupAverage_compensated_le tailWidth N bits (fun extra θ => actual extra θ) (fun extra θ => low extra θ)
    (fun extra θ => high extra θ) ε δ
    (fun extra => (hTail extra N (hCounts extra)).1) (fun extra => (hTail extra N (hCounts extra)).2)
  have hLoss : ε+δ = (2+(4*(1+2*canonicalPreparationConstant)+3))*ε := by dsimp only [δ]; ring
  rw [hLoss] at h
  exact (congrArg (fun t : ℝ => |t-observe D|) hGrouped).trans_le h

end QSampVerif.HNTest.NativeMeasurement
