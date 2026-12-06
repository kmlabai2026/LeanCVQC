import Theorems.Lem_QSampVerif_ProtocolNativeTargetShortReply
import Theorems.Lem_QSampVerif_ProtocolNativePristineRankAverage
import Theorems.Lem_QSampVerif_ProtocolNativePristineLowComparison

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open NativeLabel NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup

private theorem protocolNativePristineLowValue_zeroEffect {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (reference : Question 9) (anchor : Fin N → Fin 9) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth) :
    protocolNativePristineLowValue P p N hK reference anchor cipher (fun _ => 0) = 0 := by
  have hTerm (setup : Fin N → NativeSourceSetupWithoutTags p.bits) (T : Finset (Fin p.modes.length))
      (f : ↥T → SourceDefectFamily) :
      nativeSourceCanonicalPristineLowReadout P p N hK setup cipher reference anchor (256*p.defect) T f
        (fun _ _ _ _ _ _ _ _ _ _ _ => (0 : ℂ)) = 0 := by
    unfold nativeSourceCanonicalPristineLowReadout withNativeSourceCanonicalPristineChart
    dsimp only
    split
    · simp only [nativeSourcePristineLowFold,NativeSourceLowFixedPath.smallOrientationFold,
        Finset.sum_const_zero,smul_zero]
    · rfl
  rw [protocolNativePristineLowValue_re]
  simp only [Matrix.zero_mul,Matrix.trace_zero,protocolNativePristineLowAmplitude,hTerm,
    Finset.sum_const_zero,smul_zero,Complex.zero_re]

/-- The common exact-rank signed output has every component zero if an
original target round always receives fewer report bits than required. -/
theorem protocolNativePristineRankReadout_zero_of_shortTargetReply
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained context seed : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : prior.msgBound = front.msgBound)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (reference : Question 9) :
    let x := commonInput lam C
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    let entry := prior.rounds x
    let count := (targetReadRounds lam C).length
    let width := (compiledTargetCircuit lam C).outW.length
    entry = front.rounds x+1+protocolThroughCCZRounds lam C → V.rounds x = entry+count →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true) →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take entry))).isSome = true) →
    (¬ ∀ j < count, targetReadPadWidth v lam C j ≤ min (V.msgBound x) (nativePacketProverStep P (entry+j)).outW.length) →
    protocolNativePristineRankReadout S b V suffix offset family lam C P reference width = 0 := by
  intro x v entry count width hPrior hTarget hFrontGuard hPriorGuard hShort
  have hTail (later : Str) (weight : Qubits width → ℝ) :
      protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference width later weight = 0 := by
    let sourceWidth := protocolNativeSourceCoinWidth S b lam C
    let base := List.replicate sourceWidth false ++ later
    let plans := protocolRosterPlansFromTape lam C (offset x).length base
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
    let _ : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let decode (s : Str) := nativeOutputWord width (some s)
    have hN : N = protocolPreparationPublicAttempts lam C :=
      (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans
        (protocolRosterPlansFromTape_geometry lam C (offset x).length base)).2.symm
    have hWidth : N*rspAttemptCoinWidth S p.security p.depth p.bits = sourceWidth := by
      rw [hN]
      unfold p protocolPreparationFrontSetup sourceWidth protocolNativeSourceCoinWidth
      rfl
    have hLater : base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits) = later := by
      change ((List.replicate sourceWidth false)++later).drop _ = later
      have hBlank : (List.replicate sourceWidth false).length = sourceWidth := List.length_replicate
      exact (congrArg (fun n => ((List.replicate sourceWidth false)++later).drop n)
        (hWidth.trans hBlank.symm)).trans List.drop_left
    have hEffect : protocolGroupedSourceEffect S p V x P decode weight later = 0 := by
      funext log
      rw [← hLater]
      exact protocolGroupedSourceEffect_zero_of_shortTargetReply hFront hAuth hLayout hRun hMsg hFrontMsg
        hContext hSeed hRuntime hSuffix P lam C hOut base weight log hPrior hTarget hFrontGuard hPriorGuard hShort
    change protocolNativePristineLowValue (S := S) P p N h.2.2.2.2 reference (fun _ => 0) (fun _ => default)
      (protocolGroupedSourceEffect S p V x P decode weight later) = 0
    rw [hEffect]
    exact protocolNativePristineLowValue_zeroEffect P p N h.2.2.2.2 reference (fun _ => 0) (fun _ => default)
  funext o
  unfold protocolNativePristineRankReadout
  rw [show (fun tape => protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference width tape
      (fun i => if i = o then 1 else 0)) = 0 from funext fun tape => hTail tape _,
    map_zero,Complex.ofReal_zero]
  rfl

end QSampVerif.HNTest.NativeMeasurement
