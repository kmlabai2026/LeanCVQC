import Theorems.Lem_QSampVerif_ProtocolSyntheticPostBell
import Theorems.Lem_QSampVerif_RSPProtectedSyntheticCallbacks
import Theorems.Lem_QSampVerif_RSPRetainedModeCompatibility
import Theorems.Lem_QSampVerif_ProtocolPreparedKeepSeed

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9200

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
attribute [local irreducible] protocolScale

/-- A real post-Bell verifier callback is polynomial time on the opened
retained labels, private later tape, and chronological later records.
Independent advice supplies the encrypted history needed internally by
the original verifier. The source score and actual Bell command are
certified before entering this callback. -/
theorem protocolSyntheticPostBellCallbacksWith_polytime {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    {omitOutgoing : Bool}
    (hSuffix : ProtocolPostBellSuffixCallbacksWith S b V suffix offset family omitOutgoing) (hV : V.IsPPT) :
    ∃ next output : Str → Str, PolyTimeComputable next ∧ PolyTimeComputable output ∧
      ∀ (lam : ℕ) (C : TargetCircuit) (originalTape : Str) (original : Transcript) (measured : RSPAttemptLog),
        let x := commonInput lam C
        let plans := protocolRosterPlansFromTape lam C (offset x).length originalTape
        let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
        let N := rspAttemptCount p.calibration p.modes.length p.defect
        let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
        let start := 2*N+1
        let cap := V.msgBound x
        let raw := original.map (fun row => row.2.take cap)
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) originalTape raw
        let bell := raw.getD (2*N) []
        let after := V.rounds x-start
        ∀ (A : RSPPreparedSourceAdvice S p.security p.depth cap) (seed : Qubits p.bits),
          original.length = start → measured.retainedLabels = log.retainedLabels →
          rspChoosePreparation p.calibration p.modes.length p.defect seed = true →
          (∀ _ : NeZero p.side, rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
            (sourceFirstDecoder p.evalCode) originalTape raw = true) →
          let later := originalTape.drop sourceBits
          let request (tail : Transcript) := rspProtectedSyntheticRequest x later (A.attemptRow seed)
            measured.retained.reverse (A.attemptPadding seed (N-p.modes.length)) bell
            (tup ((replayTail omitOutgoing tail).flatMap fun row => [row.1.take cap,row.2.take cap]))
          (∀ tail : Transcript, tail.length = after → output (request tail) = encOpt (V.output (V.view x originalTape (original++tail)))) ∧
          (∀ tail : Transcript, tail.length < after →
            (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x originalTape (original++tail++extra))).isSome = true) →
            next (request tail) = V.next (V.view x originalTape (original++tail))) := by
  obtain ⟨next,output,hNext,hOutput,hCallbacks⟩ := rspProtectedSyntheticCallbacks_polytime V hV
  refine ⟨next,output,hNext,hOutput,?_⟩
  intro lam C originalTape original measured x plans p N sourceBits start cap raw log bell after A seed hOriginal hMeasured hSeed hPass later request
  have hCode : p.evalCode = sourceCircuit.code := congrArg COCircuit.code (hFront lam C originalTape).1
  have hValid : p.Valid := (hFront lam C originalTape).2.2.2.1
  let side : NeZero p.side := ⟨hValid.2.2.2.1.ne'⟩
  have hK : p.modes.length ≤ N := by
    have hKeep := (rspAttemptCount_honest_margins p.calibration p.modes.length p.defect hValid.1 hValid.2.1 hValid.2.2.1).1
    have hQ : rspKeepProbability p.calibration p.modes.length p.defect ≤ 1 := by
      unfold rspKeepProbability
      have hDen := rspCalibrationNumerator_pos p.calibration p.modes.length p.defect hValid.1 hValid.2.1 hValid.2.2.1
      refine (div_le_one (by exact_mod_cast pow_pos hDen 2)).mpr ?_
      exact_mod_cast rspKeepNumerator_le_denominator p.calibration p.modes.length p.defect hValid.1 hValid.2.2.1
    have hReal : (p.modes.length : ℝ) ≤ N := by
      change (4 : ℝ)*p.modes.length ≤ N*rspKeepProbability p.calibration p.modes.length p.defect at hKeep
      have hBound := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) N)
      linarith [Nat.cast_nonneg (α := ℝ) p.modes.length]
    exact_mod_cast hReal
  obtain ⟨axes,labels,hLabels,hMode⟩ := @rspVerifierAccepted_retainedLabels_mode S p.security p.depth p.bits p.calibration
    p.defect p.side side p.modes (sourceFirstDecoder p.evalCode) originalTape raw (hPass side)
  have hReplay := hSuffix.synthetic_view_eq lam C originalTape original A seed axes labels hCode hOriginal hK hSeed hMode hLabels hPass
  have hRows := A.attemptRows_eq_lookup seed p.modes axes labels measured hK (hMeasured.trans hLabels)
  have hCallback (tail : Transcript) := hCallbacks x later (A.attemptRow seed) measured.retained.reverse
    (A.attemptPadding seed (N-p.modes.length)) bell (tup ((replayTail omitOutgoing tail).flatMap fun row => [row.1.take cap,row.2.take cap]))
  have hCallbackAt (tail : Transcript) :
      next (request tail) = V.next (rspSyntheticView x later (A.attemptRows (N := N) seed p.modes axes labels) bell
        (tup ((replayTail omitOutgoing tail).flatMap fun row => [row.1.take cap,row.2.take cap]))) ∧
      output (request tail) = encOpt (V.output (rspSyntheticView x later (A.attemptRows (N := N) seed p.modes axes labels) bell
        (tup ((replayTail omitOutgoing tail).flatMap fun row => [row.1.take cap,row.2.take cap])))) := by
    rw [hRows]
    exact hCallback tail
  exact ⟨fun tail h => (hCallbackAt tail).2.trans (congrArg encOpt (hReplay.1 tail h)).symm,
    fun tail h hLive => (hCallbackAt tail).1.trans (hReplay.2 tail h hLive).symm⟩

/-- Compile the synthetic verifier with the complete later transcript. -/
theorem protocolSyntheticPostBellCallbacks_polytime {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolPostBellSuffixCallbacks S b V suffix offset family) (hV : V.IsPPT) :
    ∃ next output : Str → Str, PolyTimeComputable next ∧ PolyTimeComputable output ∧
      ∀ (lam : ℕ) (C : TargetCircuit) (originalTape : Str) (original : Transcript) (measured : RSPAttemptLog),
        let x := commonInput lam C
        let plans := protocolRosterPlansFromTape lam C (offset x).length originalTape
        let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
        let N := rspAttemptCount p.calibration p.modes.length p.defect
        let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
        let start := 2*N+1
        let cap := V.msgBound x
        let raw := original.map (fun row => row.2.take cap)
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) originalTape raw
        let bell := raw.getD (2*N) []
        let after := V.rounds x-start
        ∀ (A : RSPPreparedSourceAdvice S p.security p.depth cap) (seed : Qubits p.bits),
          original.length = start → measured.retainedLabels = log.retainedLabels →
          rspChoosePreparation p.calibration p.modes.length p.defect seed = true →
          (∀ _ : NeZero p.side, rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
            (sourceFirstDecoder p.evalCode) originalTape raw = true) →
          let later := originalTape.drop sourceBits
          let request (tail : Transcript) := rspProtectedSyntheticRequest x later (A.attemptRow seed)
            measured.retained.reverse (A.attemptPadding seed (N-p.modes.length)) bell
            (tup (tail.flatMap fun row => [row.1.take cap,row.2.take cap]))
          (∀ tail : Transcript, tail.length = after → output (request tail) = encOpt (V.output (V.view x originalTape (original++tail)))) ∧
          (∀ tail : Transcript, tail.length < after →
            (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x originalTape (original++tail++extra))).isSome = true) →
            next (request tail) = V.next (V.view x originalTape (original++tail))) :=
  protocolSyntheticPostBellCallbacksWith_polytime hFront (omitOutgoing := false) hSuffix hV

end QSampVerif.HNTest.NativeMeasurement
