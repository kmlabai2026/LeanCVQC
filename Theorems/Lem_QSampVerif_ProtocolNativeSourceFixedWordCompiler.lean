import Theorems.Lem_QSampVerif_NativeSourceTerminalResources
import Theorems.Lem_QSampVerif_ProtocolNativeSourceClockExperiment
import Theorems.Lem_QSampVerif_NativeSourceClockTestReport

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 10000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval NativePacket NativeFixedTranscript
open scoped Classical Matrix
attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape protocolGroupedSourceEffect

/-- Attach the actual Bell check and post-Bell verifier to a fixed
original source clock. The selected word uses one genuine QFHE ciphertext;
its guarded probability is the exact terminal observable of this clock. -/
theorem protocolNativeSourceFixedWordCompiler {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPost : ProtocolPostBellSuffixCallbacksWith S b V suffix offset family true) (hV : V.IsPPT)
    (hCap : V.msgBound = front.msgBound)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr)) :
    ∃ cost : Polynomial ℕ, ∀ (lam : ℕ) (C : TargetCircuit) (base : Str) (P : Prover)
      (D : QDistinguisher) (_hD : D.inW.Nodup) (outWidth B : ℕ),
      let x := commonInput lam C
      let plans := protocolRosterPlansFromTape lam C (offset x).length base
      let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
      let K := p.modes.length
      let N := rspAttemptCount p.calibration K p.defect
      let cap := V.msgBound x
      let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
      let after := V.rounds x-(2*N+1)
      let _side : NeZero p.side := ⟨(hFront lam C base).2.2.2.1.2.2.2.1.ne'⟩
      ∀ (_A : RSPPreparedSourceAdvice S p.security p.depth cap) (seed : Qubits p.bits)
        (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits)
        (_hCode : p.evalCode = sourceCircuit.code) {packetSize data gates reports : ℕ}
        (_hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
        reports ≤ cap → 9 ≤ cap →
        rspChoosePreparation p.calibration K p.defect seed = true → front.rounds x ≤ V.rounds x →
        (∀ (tape : Str) (tr : Transcript), tr.length = V.rounds x → ∀ z,
          V.output (V.view x tape tr) = some z → z.length = outWidth) →
        max (max (max p.calibration p.defect) (max K N)) p.side ≤ B →
        max (max x.length later.length) (rspAttemptCoinWidth S p.security p.depth p.bits) ≤ B →
        ∀ (W : RSPKeepWindows) (_hN : W.tagged.length = N) (size : Fin W.tagged.length → ℕ),
        let rank := nativeSourceAttemptRank W
        let live j := nativeSourceWidth P.n (rank j)
        let tape := Fintype.card (NativeSourceTapeCells size)
        let request := rspIndexedRequest p.calibration p.defect p.modes coins
        max (max (max (max P.size D.size) cap) after) tape ≤ B →
        ∀ (T : ∀ i : Fin W.tagged.length, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (size i))
          (cut : Fin W.tagged.length) (hTag : (W.tagged.get cut).2 = true)
          (first next : RoundStep (live cut.val)) (anchor : Fin 9) (axes : SourceAxisRequest) (work : ℕ)
          (hTape : nativeSourceAttemptTapeWidth first.outW.length (reentryResponseStep next anchor []).outW.length work = size cut),
        let hOut : regularTagWidth (live cut.val) = live (cut.val+1) :=
          congrArg (nativeSourceWidth P.n) (show rank cut.val+1 = rank (cut.val+1) by
            dsimp only [rank]; rw [nativeSourceAttemptRank_succ,hTag]; rfl)
        (∀ i, (T i).call.input.trans (nativeSourceAttemptChart P.n W (i.val+1)) = nativeSourceAttemptChart P.n W i.val) →
        T cut = nativeSourceSelectedClockCall first next [] anchor [] work hOut hTape →
        (∃ W, request cut.val = .prepare W) →
        (∀ (i : Fin W.tagged.length) (trial : Trial 9), i ≠ cut → request i.val = .test trial →
          NativeSourceClockTestReport sourceCircuit.code trial (coins i.val) (T i)) →
        (∀ i, numInstr (T i).call.circuit ≤ B) → (∀ i, (T i).tests.length ≤ 2) → (∀ i, size i ≤ B) →
        nativeSourceWidth P.n W.before.length ≤ B →
        first.inW.length+numInstr first.circ+first.outW.length ≤ B →
        numInstr (nativeMarkedExtraction next anchor)+regularTagWidth (live cut.val)+
          numInstr (reentryResponseStep next anchor []).circ+(reentryResponseStep next anchor []).outW.length ≤ B →
        let effect (records : List (Qubits 9)) := protocolGroupedSourceEffect S p V x P
          (fun z => nativeOutputWord outWidth (some z)) (fun o => D.accept (some (nativeOutputBits outWidth o))) later
          (nativeSourceProtectedLog K records.length request (fun i => records.getD i (fun _ => false)))
        let finish := nativeSourceLabelObservable P.n (rank W.tagged.length) effect
        let state := NativeSourceLabelState P.n
        let initial : state (rank 0) := Finsupp.single [] (Matrix.vecMulVec (zeroState (live 0)) (star (zeroState (live 0))))
        let chosen (word : PublicSourceResidualWord) (q : Question 9) (a : RSPAttemptCipherCoins S p.security p.depth) :=
          nativeSourceSelectedClockCall first next (nativeSourceSelectedMessage S p.security p.depth q a) anchor
            (word.circuit (live cut.val) axes) work hOut hTape
        ∃ experiment : NativeSourceGuardedExperiment,
          (∀ key cipher : ℕ, key ≤ B → cipher ≤ B → ∀ word, experiment.cost key cipher word ≤ cost.eval B) ∧
          ∀ word q, experiment.value S p.security p.depth word q =
            ∑ cipher : RSPAttemptCipherCoins S p.security p.depth, nativeSourceCipherWeight S p.security p.depth *
              finish (dependentChronologicalApply (fun j => state (rank j)) initial W.tagged.length
                (fun i => ((Function.update T cut (chosen word q cipher)) i).labelStep)) := by
  obtain ⟨inputBound,hInputs⟩ := nativeSourceTerminalInputs_polynomial
  obtain ⟨wires,gates,hTerminal⟩ := protocolNativeSourceTerminal_placedCircuit hFront hSuffix hPost hV hCap hPrior hNext
  let total := Polynomial.X+(wires+gates).comp inputBound
  refine ⟨(nativeSourceClockChallengeBudget.comp nativeSourcePlacedClockBudget).comp total,?_⟩
  intro lam C base P D hD outWidth B x plans p K N cap later after side A seed coins hCode packetSize data gates' reports hPackets
    hReports hNine hSeed hRounds hOutput hPublic hEncoded W hN size rank live tape request hExecutor T cut hTag first next
    anchor axes work hTape hOut hChart hBase hPrep hVote hStages hFlags hSizes hLive hFirst hSecond effect finish state initial chosen
  let _ : NeZero p.side := side
  let slots := nativeSourceTapeSlice size
  let label (i : ℕ) (j : Fin 9) : Fin tape := if h : i < W.tagged.length then slots ⟨i,h⟩ ((T ⟨i,h⟩).ports j)
    else slots cut ((T cut).ports j)
  have hPorts (i : Fin W.tagged.length) (j : Fin 9) : label i.val j = slots i ((T i).ports j) := by
    simp only [label,dif_pos i.isLt]
  let budget := inputBound.eval B
  obtain ⟨_,hGuard,hArea,hStep,hQ,hDSize,hAfter,hCapSize,hInput⟩ :=
    hInputs A seed P D x later p.calibration p.defect K N p.side (2*N) after B request label hExecutor hPublic hEncoded
  obtain ⟨endWidth,Circuit,entry,checks,hWidth,hCost,hChecks,_,hRun⟩ :=
    hTerminal lam C base P D hD outWidth budget label A seed coins hGuard hArea hStep hQ hDSize hAfter hCapSize
      hInput hSeed hRounds hOutput
  obtain ⟨experiment,hResource,hReplay⟩ := protocolNativeSourceClockExperiment_exact p V x P D outWidth later A hCode
    hPackets hReports hNine coins W hN size T cut hTag first next anchor axes work hTape label Circuit entry checks
    hRun hChart hBase hPorts hPrep hVote
  refine ⟨experiment,?_,hReplay⟩
  intro key cipher hKey hCipher word
  let M := total.eval B
  have hTotal : M = B+wires.eval budget+gates.eval budget := by
    simp only [M,total,budget,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_X,add_assoc]
  have hB : B ≤ M := by rw [hTotal]; omega
  have hNBound : W.tagged.length ≤ B := by rw [hN]; omega
  have hCWidth : endWidth ≤ M := hWidth.trans (by rw [hTotal]; omega)
  have hCSize : numInstr Circuit ≤ M := hCost.trans (by rw [hTotal]; omega)
  rw [Polynomial.eval_comp]
  exact hResource key cipher M (fun i => (hStages i).trans hB) (hNBound.trans hB) (hLive.trans hB)
    hCWidth hChecks.le (fun i => (hSizes i).trans hB) hFlags (hFirst.trans hB) (hSecond.trans hB)
    hCSize (hKey.trans hB) (hCipher.trans hB) word

end QSampVerif.HNTest.NativeLabel
