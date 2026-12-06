import Theorems.Lem_QSampVerif_ProtocolNativeLiteralTargetReadout

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open scoped Classical Matrix

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup

/-- One target round with an insufficient clipped reply makes every
literal accepted target word vanish, even on a signed input at the
actual grouped source boundary. -/
theorem protocolNativeWeightedTargetCuts_trace_zero_of_shortReply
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
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (tape : Str)
    (start : ℕ) (history : Transcript) (weight : Qubits (compiledTargetCircuit lam C).outW.length → ℝ)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let cap := V.msgBound x
    let entry := prior.rounds x
    let count := (targetReadRounds lam C).length
    let width := (compiledTargetCircuit lam C).outW.length
    history.length = start → start ≤ front.rounds x → entry = front.rounds x+1+protocolThroughCCZRounds lam C →
    (¬ ∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (entry+j)).outW.length) →
    (protocolNativeWeightedTargetCuts front prior V P lam C tape start history
      (fun s => nativeOutputWord width (some s)) weight * ρ).trace = 0 := by
  intro x μ v cap entry count width hHistory hStart hPrior hShort
  rw [protocolNativeWeightedTargetCuts_trace_nativeOutput]
  refine Finset.sum_eq_zero fun a _ => ?_
  dsimp only
  split
  · refine Finset.sum_eq_zero fun c _ => ?_
    split
    · rename_i hAccepted
      obtain ⟨hLast,B,R,hJobs,hDepth,state,initial,hPerm,hRoster,hOffset,_,hView,_⟩ :=
        protocolNativeWeightedTargetCuts_initializedBank hFront hAuth hLayout hRun hMsg hFrontMsg
          hContext hSeed P lam C tape start history hHistory hStart hPrior a c hAccepted
      refine Finset.sum_eq_zero fun z _ => ?_
      let next (tr : Transcript) := (V.next (V.view x tape tr)).take cap
      let out (tr : Transcript) := V.output (V.view x tape tr)
      let middle := adaptiveResourceHistory P next start (front.rounds x-start) a history
      let last := adaptiveResourceHistory P next (front.rounds x) (entry-front.rounds x) c middle
      let K := adaptivePathKraus P next start (front.rounds x-start) a history
      let J := adaptivePathKraus P next (front.rounds x) (entry-front.rounds x) c middle
      let input := J * (K * ρ * Kᴴ) * Jᴴ
      have hDecode := targetNativeAcceptedOutput_compiled_decode lam C P next out entry count last input z
      have hZero := protocolNativeLiteralTargetReadout_guardedPaths V beforeCCZ prior Pprep hContext hSeed
        split tracks hRuntime lam C hOut tape last P input z B R hJobs hDepth state initial hPerm hRoster hLast hOffset hView
      rw [if_neg hShort,hDecode] at hZero
      change (_ : ℂ) * nativeAcceptedOutput P next out entry count last input (List.ofFn z) = 0
      rw [hZero,mul_zero]
    · rfl
  · rfl

/-- Short target replies make the original grouped effect zero for
every source log, including the chosen realizing transcript of each
retained record. -/
theorem protocolGroupedSourceEffect_zero_of_shortTargetReply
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
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (base : Str)
    (weight : Qubits (compiledTargetCircuit lam C).outW.length → ℝ) (log : RSPAttemptLog) :
    let x := commonInput lam C
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    let entry := prior.rounds x
    let count := (targetReadRounds lam C).length
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length base)
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    let decode (s : Str) := nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s)
    entry = front.rounds x+1+protocolThroughCCZRounds lam C → V.rounds x = entry+count →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true) →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take entry))).isSome = true) →
    (¬ ∀ j < count, targetReadPadWidth v lam C j ≤ min (V.msgBound x) (nativePacketProverStep P (entry+j)).outW.length) →
    protocolGroupedSourceEffect S p V x P decode weight later log = 0 := by
  intro x v entry count p N later decode hPrior hTarget hFrontGuard hPriorGuard hShort
  have hTime : front.rounds x ≤ entry := by rw [hPrior]; omega
  have hCut := protocolGroupedSourceEffect_weightedTargetCuts (prior := prior) hFront hSuffix
    P lam C base decode weight log hTime hTarget hFrontGuard hPriorGuard
  change protocolGroupedSourceEffect S p V x P decode weight later log =
    if h : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w then
      let w := h.choose
      protocolNativeWeightedTargetCuts front prior V P lam C w.1 (2*N) w.2 decode weight
    else 0 at hCut
  rw [hCut]
  split
  · rename_i hReal
    let w := hReal.choose
    have hw := hReal.choose_spec
    have hFrontTime : 2*N ≤ front.rounds x := by
      let plans := protocolRosterPlansFromTape lam C (offset x).length base
      have hPre := (hFront lam C base).2.2.2.2.2.2.1
      change front.rounds x = (2*N+1)+mbqcPlanEdgeRounds plans+
        ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum at hPre
      omega
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro ρ
    rw [Matrix.zero_mul, Matrix.trace_zero]
    exact protocolNativeWeightedTargetCuts_trace_zero_of_shortReply hFront hAuth hLayout hRun hMsg hFrontMsg
      hContext hSeed hRuntime P lam C hOut w.1 (2*N) w.2 weight ρ hw.1 hFrontTime hPrior hShort
  · rfl

end QSampVerif.HNTest.NativeMeasurement
