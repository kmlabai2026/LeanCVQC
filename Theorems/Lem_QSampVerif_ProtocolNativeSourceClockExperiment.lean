import Theorems.Lem_QSampVerif_ProtocolNativeSourceChallengeUpdate
import Theorems.Lem_QSampVerif_NativeSourcePlacedClockResources
import Theorems.Lem_QSampVerif_NativeSourceClockLabelDensity

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 11200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval NativePacket NativeFixedTranscript IndependentEnsembleHybrid
open scoped Classical Matrix
attribute [local irreducible] protocolGroupedSourceEffect

/-- Use the actual grouped original verifier terminal in the native
selected ciphertext experiment. The terminal reads only the genuine
protected label log, including the original votes at other slots. -/
theorem protocolNativeSourceClockExperiment_exact
    {S : QFHEScheme} (p : RSPPublicSetup) (V : ClassicalVerifier) (x : Str) (P : Prover)
    (D : QDistinguisher) (outWidth : ℕ) (later : Str)
    (A : RSPPreparedSourceAdvice S p.security p.depth (V.msgBound x)) (hCode : p.evalCode = sourceCircuit.code)
    {packetSize data gates reports : ℕ} (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hCap : reports ≤ V.msgBound x) (hNine : 9 ≤ V.msgBound x)
    (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits)
    (W : RSPKeepWindows) (hN : W.tagged.length = rspAttemptCount p.calibration p.modes.length p.defect)
    (width : Fin W.tagged.length → ℕ)
    (T : ∀ j : Fin W.tagged.length, NativeSourceLoggedCall (nativeSourceWidth P.n (nativeSourceAttemptRank W j.val))
      (nativeSourceWidth P.n (nativeSourceAttemptRank W (j.val+1))) (width j))
    (cut : Fin W.tagged.length) (hTag : (W.tagged.get cut).2 = true)
    (first next : RoundStep (nativeSourceWidth P.n (nativeSourceAttemptRank W cut.val)))
    (anchor : Fin 9) (axes : SourceAxisRequest) (work : ℕ) :
    let N := W.tagged.length
    let rank := nativeSourceAttemptRank W
    let live j := nativeSourceWidth P.n (rank j)
    let hOut : regularTagWidth (live cut.val) = live (cut.val+1) :=
      congrArg (nativeSourceWidth P.n) (show rank cut.val+1 = rank (cut.val+1) by
        unfold rank
        rw [nativeSourceAttemptRank_succ,hTag]
        rfl)
    let K := p.modes.length
    let request := rspIndexedRequest p.calibration p.defect p.modes coins
    let tape := Fintype.card (NativeSourceTapeCells width)
    let slot := nativeSourceTapeSlice width
    let effect (log : RSPAttemptLog) := protocolGroupedSourceEffect S p V x P (fun z => nativeOutputWord outWidth (some z))
      (fun o => D.accept (some (nativeOutputBits outWidth o))) later log
    let E (records : List (Qubits 9)) := effect
      (nativeSourceProtectedLog K records.length request (fun i => records.getD i (fun _ => false)))
    ∀ (hTape : nativeSourceAttemptTapeWidth first.outW.length (reentryResponseStep next anchor []).outW.length work = width cut)
      (label : ℕ → Fin 9 → Fin tape) {endWidth : ℕ} (C : Layered endWidth)
      (entry : Fin (P.n+tape) ↪ Fin endWidth) (checks : List (Fin endWidth × Bool)),
      (∀ record : Qubits tape,
        let log := nativeSourceProtectedLog K (rspAttemptCount p.calibration K p.defect) request (fun i j => record (label i j))
        (∃ witness, ProtocolSourceLogRealized S p (V.msgBound x) later log witness) →
        ∀ ψ : QState P.n, (∑ y : Qubits endWidth, if checks.all (fun t => y t.1 == t.2) then
          ‖runLayered C (Steane.onRegister entry (withPacket ψ record)) y‖^2 else 0) = (quad (effect log) ψ).re) →
      (∀ j, (T j).call.input.trans (nativeSourceAttemptChart P.n W (j.val+1)) = nativeSourceAttemptChart P.n W j.val) →
      T cut = nativeSourceSelectedClockCall first next [] anchor [] work hOut hTape →
      (∀ i : Fin N, ∀ j, label i.val j = slot i ((T i).ports j)) →
      (∃ V, request cut.val = .prepare V) →
      (∀ (i : Fin N) (trial : Trial 9), i ≠ cut → request i.val = .test trial →
        ∃ r s : ℕ, ∃ e : (Qubits r × Qubits s) ≃ (T i).call.Report,
          ∀ a b, (T i).label ((T i).call.record (e (a,b))) 0 =
            trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder sourceCircuit.code) (.test trial)
              (coins i.val) (List.ofFn a)) (List.ofFn b)) →
      let U (word : PublicSourceResidualWord) (msg : Str) :=
        nativeSourceSelectedClockCall first next msg anchor (word.circuit (live cut.val) axes) work hOut hTape
      let finish := nativeSourceLabelObservable P.n (rank N) E
      let state := NativeSourceLabelState P.n
      let initial : state (rank 0) := Finsupp.single [] (Matrix.vecMulVec (zeroState (live 0)) (star (zeroState (live 0))))
      ∃ experiment : NativeSourceGuardedExperiment,
        (∀ key cipher M : ℕ,
          (∀ j, numInstr (T j).call.circuit ≤ M) → N ≤ M → nativeSourceWidth P.n W.before.length ≤ M →
          endWidth ≤ M → checks.length ≤ 2 → (∀ i, width i ≤ M) → (∀ i, (T i).tests.length ≤ 2) →
          first.inW.length+numInstr first.circ+first.outW.length ≤ M →
          numInstr (nativeMarkedExtraction next anchor)+regularTagWidth (live cut.val)+
            numInstr (reentryResponseStep next anchor []).circ+(reentryResponseStep next anchor []).outW.length ≤ M →
          numInstr C ≤ M → key ≤ M → cipher ≤ M →
          ∀ word, experiment.cost key cipher word ≤ (nativeSourceClockChallengeBudget.comp nativeSourcePlacedClockBudget).eval M) ∧
        ∀ (word : PublicSourceResidualWord) (q : Question 9),
          experiment.value S p.security p.depth word q =
            ∑ cipher : RSPAttemptCipherCoins S p.security p.depth,
              nativeSourceCipherWeight S p.security p.depth * finish (dependentChronologicalApply
                (fun j => state (rank j)) initial N
                (fun i => ((Function.update T cut (U word (nativeSourceSelectedMessage S p.security p.depth q cipher))) i).labelStep)) := by
  intro N rank live hOut K request tape slot effect E hTape label endWidth C entry checks hRun hChart hBase hPorts hCut hTests U finish state initial
  let core := nativeSourceLiveCore P.n (rank N)
  have hFinish (log : List (Qubits 9)) (ρ : Matrix (Qubits (live N)) (Qubits (live N)) ℂ) :
      finish (Finsupp.single log ρ) = (E log * referenceMarginal core ρ).trace.re :=
    nativeSourceLabelObservable_single P.n (rank N) E log ρ
  let score (record : Qubits tape) (ψ : QState P.n) :=
    ∑ y : Qubits endWidth, if checks.all (fun t => y t.1 == t.2) then
      ‖runLayered C (Steane.onRegister entry (withPacket ψ record)) y‖^2 else 0
  have hTerminal (word : PublicSourceResidualWord) (msg : Str) (record : Qubits tape)
      (supported : ∀ i, ∃ raw : ((Function.update T cut (U word msg)) i).call.Report,
        record ∘ slot i = ((Function.update T cut (U word msg)) i).call.record raw) (ψ : QState P.n) :
      score record ψ = (quad (E (nativeSourceTapeHistoryPrefix slot (fun i => (T i).label) N record)) ψ).re := by
    have hFreeze : (U word msg).ports = (T cut).ports := by
      rw [hBase]
      exact (nativeSourceSelectedClockCall_static first next msg [] anchor (word.circuit (live cut.val) axes) []
        work hOut hTape).2.2.1
    exact protocolNativeSourceChallengeUpdate_read p V x P D outWidth later A hCode hPackets hCap hNine coins
      label C entry checks hRun N hN live width T slot cut (U word msg) hPorts hFreeze hCut hTests record supported ψ
  obtain ⟨experiment,hCost,hReplay⟩ := nativeSourceClockChallengeExperiment_exact S p.security p.depth W width T
    cut hTag first next anchor axes work core hTape entry C checks E finish hChart hBase hFinish hTerminal
  refine ⟨experiment,?_,hReplay⟩
  intro key cipher M hLocal hCount hLive hEnd hChecks hWidth hFlags hFirst hNext hCircuit hKey hCipher word
  obtain ⟨hIn,hSpace,hGuard,hTerm⟩ := nativeSourcePlacedClockResources live width T C checks
    (nativeSourceWidth P.n W.before.length) M hCount hLive hEnd hCircuit hChecks hWidth hFlags
  rw [Polynomial.eval_comp]
  exact hCost key cipher _ (fun j => (hLocal j).trans hIn) (hCount.trans hIn) hSpace hGuard
    (hFirst.trans hIn) (hNext.trans hIn) hTerm (hKey.trans hIn) (hCipher.trans hIn) word

end QSampVerif.HNTest.NativeLabel
