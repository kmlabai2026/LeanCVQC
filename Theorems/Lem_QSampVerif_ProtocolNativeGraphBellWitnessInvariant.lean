import Theorems.Lem_QSampVerif_ProtocolNativeGraphSeedWitnessInvariant
import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceCross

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

private theorem protocolNativeGraphSourceCrossReadout_congr {O R B I T : Type*}
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R] [Fintype I] [Fintype T]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (leftTape rightTape : Str) (start : ℕ) (left right : Transcript) (decode : Str → Option O) (o : O)
    (plans : List MBQCCopyPlan) (next : Transcript → Str) (seed : Seed plans)
    (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ) (U : Matrix R T ℂ)
    (aux : Matrix R R ℂ) (K L : I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ) :
    let e := mbqcPlanEdgeRounds plans
    let t := (mbqcOriginalTerminalSizes plans).sum
    (∀ path : Path P start (e+t),
      let h := adaptiveResourceHistory P next start (e+t) path []
      protocolNativeTargetCutOutput front prior V P lam C leftTape (front.rounds (commonInput lam C)) (left++h) decode =
      protocolNativeTargetCutOutput front prior V P lam C rightTape (front.rounds (commonInput lam C)) (right++h) decode) →
    protocolNativeGraphSourceCrossReadout front prior V P lam C leftTape start left decode o plans next seed E ψ φ U aux K L =
    protocolNativeGraphSourceCrossReadout front prior V P lam C rightTape start right decode o plans next seed E ψ φ U aux K L := by
  intro e t hRead
  unfold protocolNativeGraphSourceCrossReadout
  dsimp only
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun c _ =>
    Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun d _ => ?_))))
  rw [hRead (appendPath P start e t a d)]

private theorem protocolNativeGraphSourceCrossReadout_eq_zero {O R B I T : Type*}
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R] [Fintype I] [Fintype T]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (start : ℕ) (history : Transcript) (decode : Str → Option O) (o : O)
    (plans : List MBQCCopyPlan) (next : Transcript → Str) (seed : Seed plans)
    (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ) (U : Matrix R T ℂ)
    (aux : Matrix R R ℂ) (K L : I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ) :
    let e := mbqcPlanEdgeRounds plans
    let t := (mbqcOriginalTerminalSizes plans).sum
    (∀ path : Path P start (e+t),
      let h := adaptiveResourceHistory P next start (e+t) path []
      (front.output (front.view (commonInput lam C) tape (history++h))).isSome = false) →
    protocolNativeGraphSourceCrossReadout front prior V P lam C tape start history decode o plans next seed E ψ φ U aux K L = 0 := by
  intro e t hReject
  unfold protocolNativeGraphSourceCrossReadout
  dsimp only
  refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun c _ =>
    Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun d _ => ?_))))
  exact protocolNativeTargetCutOutput_frontRejected front prior V P lam C tape _ decode _ o
    (hReject (appendPath P start e t a d))

/-- Two original source witnesses of the same graph seed have the same
complete Bell and graph readout on a shared pair of source operators and
spectator. The common clipped Bell message fixes the physical response;
the common joint score and Bell verdict also covers rejected paths. -/
theorem protocolNativeGraphSourceBellReadout_eq_of_realizedGraphSeed {O R B I T : Type*}
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R] [Fintype I] [Fintype T]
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
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option O) (o : O)
    (left right : Str × Transcript) (laterL laterR : Str) (logL logR : RSPAttemptLog)
    (plans : List MBQCCopyPlan) (hPlans : plans = protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length left.1)
    (seed : Seed plans) (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ) (U : Matrix R T ℂ)
    (aux : Matrix R R ℂ) (K L : I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let stop := 2*N
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let cap := V.msgBound x
    let next (w : Str × Transcript) (log : RSPAttemptLog) :=
      retainedNext plans (rspMBQCKeyList log m (mbqcKeyTape w.1 bits m)) (mbqcMaskTape w.1 bits m) front x
    let score (log : RSPAttemptLog) := rspAttemptChecks p.calibration p.defect p.modes.length log
    let bellPass (log : RSPAttemptLog) (raw : Str) := rspTagReplyAccepted p.side log (raw.take cap)
    left.1.drop boundary = right.1.drop boundary →
    ProtocolSourceLogRealized S p cap laterL logL left → ProtocolSourceLogRealized S p cap laterR logR right →
    p.modes.length ≤ logL.retained.length → p.modes.length ≤ logR.retained.length →
    originalRSPGraphSeed plans logL left.1 bits = seed → originalRSPGraphSeed plans logR right.1 bits = seed →
    (rspVerifierTagMessage p.side logL).take cap = (rspVerifierTagMessage p.side logR).take cap →
    (∀ a : Outcome P.steps[stop]?, (score logL && bellPass logL (reply P.steps[stop]? a)) =
      (score logR && bellPass logR (reply P.steps[stop]? a))) →
    protocolNativeGraphSourceBellReadout front prior V P lam C left.1 stop p.side left.2 logL decode o plans
      (next left logL) (originalRSPGraphSeed plans logL left.1 bits) E ψ φ U aux K L =
    protocolNativeGraphSourceBellReadout front prior V P lam C right.1 stop p.side right.2 logR decode o plans
      (next right logR) (originalRSPGraphSeed plans logR right.1 bits) E ψ φ U aux K L := by
  subst plans
  intro x boundary p inst N stop bits m cap next score bellPass hSame hRealL hRealR hKeepL hKeepR hSeedL hSeedR hBell hGuard
  let _ : NeZero p.side := inst
  let plans := protocolRosterPlansFromTape lam C boundary left.1
  have hPlansR : plans = protocolRosterPlansFromTape lam C boundary right.1 :=
    protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary left.1 right.1 le_rfl hSame
  obtain ⟨hKeysL,hMaskL⟩ := originalRSPGraphSeed_words_of_realized plans logL left.1 bits seed hSeedL
  obtain ⟨hKeysR,hMaskR⟩ := originalRSPGraphSeed_words_of_realized plans logR right.1 bits seed hSeedR
  let commonNext := retainedNext plans (List.ofFn seed.1) (List.ofFn seed.2) front x
  have hNextL : next left logL = commonNext := by
    unfold next commonNext
    rw [hKeysL,hMaskL]
  have hNextR : next right logR = commonNext := by
    unfold next commonNext
    rw [hKeysR,hMaskR]
  rw [hNextL,hNextR,hSeedL,hSeedR]
  unfold protocolNativeGraphSourceBellReadout
  dsimp only
  rw [← hBell]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  let raw := reply P.steps[stop]? a
  let msg := (rspVerifierTagMessage p.side logL).take cap
  let bell : Str × Str := (msg,raw)
  let A := responseKraus P.steps[stop]? msg a
  let term (w : Str × Transcript) := protocolNativeGraphSourceCrossReadout front prior V P lam C w.1
    (stop+1) (w.2++[bell]) decode o plans commonNext seed E ψ φ U aux (fun i => A*K i) (fun i => A*L i)
  change (if bellPass logL raw then term left else 0) = (if bellPass logR raw then term right else 0)
  have hPass : (score logL && bellPass logL raw) = (score logR && bellPass logR raw) := hGuard a
  by_cases h : (score logL && bellPass logL raw) = true
  · have hBL : bellPass logL raw = true := (Bool.and_eq_true_iff.mp h).2
    have hBR : bellPass logR raw = true := (Bool.and_eq_true_iff.mp (hPass.symm.trans h)).2
    rw [if_pos hBL,if_pos hBR]
    apply protocolNativeGraphSourceCrossReadout_congr
    exact (protocolNativeTargetCutOutput_eq_of_realizedGraphSeed hFront hAuth hLayout hRun hFour hCCZ hTarget
      hMsg hCap hClocks hNextFront hNextPrior hAcceptPrior P lam C decode left right laterL laterR logL logR bell
      seed hSame hRealL hRealR hKeepL hKeepR hSeedL hSeedR hPass).1
  · have hFailL : (score logL && bellPass logL raw) = false := Bool.eq_false_of_not_eq_true h
    have hFailR : (score logR && bellPass logR raw) = false := hPass.symm.trans hFailL
    have hZeroL : term left = 0 := by
      apply protocolNativeGraphSourceCrossReadout_eq_zero
      intro path row
      have replay := (protocolNativeOriginalGraphReplay_of_realizedSeed hFront hCap hNextFront
        P lam C left laterL logL bell plans rfl seed hRealL hKeepL hSeedL).2 path
      apply Bool.eq_false_of_not_eq_true
      intro accepted
      have incompatible := replay.2.2.mp accepted
      rw [hFailL,Bool.false_and] at incompatible
      cases incompatible
    have hZeroR : term right = 0 := by
      apply protocolNativeGraphSourceCrossReadout_eq_zero
      intro path row
      have replay := (protocolNativeOriginalGraphReplay_of_realizedSeed hFront hCap hNextFront
        P lam C right laterR logR bell plans hPlansR seed hRealR hKeepR hSeedR).2 path
      apply Bool.eq_false_of_not_eq_true
      intro accepted
      have incompatible := replay.2.2.mp accepted
      rw [hFailR,Bool.false_and] at incompatible
      cases incompatible
    rw [hZeroL,hZeroR]
    simp only [ite_self]

end

end QSampVerif.HNTest.NativeMeasurement
