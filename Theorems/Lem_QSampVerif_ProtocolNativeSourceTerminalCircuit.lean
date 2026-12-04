import Theorems.Lem_QSampVerif_ProtocolNativeSourceTerminalReplay
import Theorems.Lem_QSampVerif_NativeSourceSuffixInputLength

set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 11200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval NativePacket NativeFixedTranscript
open NativeTapeTemplate IndependentEnsembleHybrid
open scoped Classical Matrix
attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- One native terminal circuit handles every realized protected record
at the fixed source setup, with a polynomial bound in the physical
inputs and the original encoded continuation advice. -/
theorem protocolNativeSourceTerminal_placedCircuit
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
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
    ∃ wires gates : Polynomial ℕ, ∀ (lam : ℕ) (C : TargetCircuit) (base : Str) (P : Prover)
      (D : QDistinguisher) (_hD : D.inW.Nodup) (width budget : ℕ) {size : ℕ} (label : ℕ → Fin 9 → Fin size),
      let x := commonInput lam C
      let plans := protocolRosterPlansFromTape lam C (offset x).length base
      let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
      let K := p.modes.length
      let N := rspAttemptCount p.calibration K p.defect
      let cap := V.msgBound x
      let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
      let stop := 2*N
      let after := V.rounds x-(stop+1)
      let Q := boundedRelativeProver P (stop+1) after
      let step := markedOriginalStep P stop
      let side : NeZero p.side := ⟨(hFront lam C base).2.2.2.1.2.2.2.1.ne'⟩
      ∀ (A : RSPPreparedSourceAdvice S p.security p.depth cap) (seed : Qubits p.bits)
        (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits),
        let request := rspIndexedRequest p.calibration p.defect p.modes coins
        let raw := nativeSourceBellRawTemplate (packetWire size step.outW.length) cap
        let w := @nativeSourceLoggedBellGuardTemplate _ p.calibration p.defect K p.side N side request
          (fun i j => coreWire size step.outW.length (label i j)) raw
        w.length ≤ budget → size+step.outW.length ≤ budget →
        P.n+numInstr step.circ+step.outW.length ≤ budget →
        Q.size ≤ budget → D.size ≤ budget → after ≤ budget → cap ≤ budget →
        nativeSourceSuffixInputLength A seed x later K N request Q step.outW.length ≤ budget →
        rspChoosePreparation p.calibration K p.defect seed = true →
        front.rounds x ≤ V.rounds x →
        (∀ (tape : Str) (tr : Transcript), tr.length = V.rounds x → ∀ z,
          V.output (V.view x tape tr) = some z → z.length = width) →
        ∃ u, ∃ circuit : Layered u, ∃ entry : Fin (P.n+size) ↪ Fin u, ∃ checks : List (Fin u × Bool),
          u ≤ wires.eval budget ∧ numInstr circuit ≤ gates.eval budget ∧ checks.length = 2 ∧
          (∀ l ∈ circuit, LayerOk l) ∧
          ∀ record : Qubits size, let log := nativeSourceProtectedLog K N request (fun i j => record (label i j))
            (∃ witness, ProtocolSourceLogRealized S p cap later log witness) →
            ∀ ψ : QState P.n,
              let E := protocolGroupedSourceEffect S p V x P (fun z => nativeOutputWord width (some z))
                (fun o => D.accept (some (nativeOutputBits width o))) later log
              (∑ y : Qubits u, if checks.all (fun t => y t.1 == t.2) then
                ‖runLayered circuit (Steane.onRegister entry (withPacket ψ record)) y‖^2 else 0) = (quad E ψ).re := by
  obtain ⟨BW,BG,hBellCompile⟩ := nativeSourceCanonicalBell_placedCircuit
  obtain ⟨SW,SG,hSuffixCompile⟩ := protocolNativeProtectedPostBell_realizedCircuit hFront hPost hV
  let X : Polynomial ℕ := Polynomial.X
  let combined := X+BW
  refine ⟨X+SW.comp combined+BW,BG+BW+SG.comp combined,?_⟩
  intro lam C base P D hD width budget size label x plans p K N cap later stop after Q step side A seed coins
    request raw w hW hSize hFirst hQ hDSize hAfter hCapSize hInput hSeed hRounds hWidth
  let _ : NeZero p.side := side
  let msg := (rspFixedBellRequest p.calibration K p.defect p.side N coins).take cap
  obtain ⟨tape,B,sourceSlot,dst,ok,hTape,hBG,hBValid,hReplay⟩ := hBellCompile p.calibration p.defect K p.side N cap
    request label step msg budget hW hSize hFirst
  let ports := fun i j => sourceSlot (label i j)
  let bellRaw := nativeSourceBellRawTemplate dst cap
  let budget' := combined.eval budget
  have hBudget : budget' = budget+BW.eval budget := by simp only [budget',combined,X,Polynomial.eval_add,Polynomial.eval_X]
  have hBase : budget ≤ budget' := by rw [hBudget]; omega
  have hTape' : tape ≤ budget' := by rw [hBudget]; omega
  have hStage := (nativeSourceSuffixInputLength_eq A seed x later K N request Q ports dst).le.trans (hInput.trans hBase)
  obtain ⟨m,W,answer,place,hM,hG,hValid,hRun⟩ :=
    hSuffixCompile lam C base P D hD width budget' A seed coins ports bellRaw hSeed hTape'
      (hQ.trans hBase) (hDSize.trans hBase) (hAfter.trans hBase) (hCapSize.trans hBase) hStage
  let entry := (nativeSourceTapeSlicePlacement P.n sourceSlot).trans (sourceTapeChartPlacement (coreWire P.n m) tape)
  let bell := Steane.embedCircuit (sourceTapeChartPlacement (coreWire P.n m) tape) B
  let ending := nativeSourceOrderedCopiedTerminal (Function.Embedding.refl (Fin P.n)) place W
  let e := (nativeSourceTerminalPlacement (coreWire P.n tape) ((coreWire P.n tape).trans place)).trans
    (nativeSourceTerminalOrder P.n tape m).toEmbedding
  let checks : List (Fin (P.n+m+tape) × Bool) := [(packetWire (P.n+m) tape ok,true),(e answer,true)]
  refine ⟨P.n+m+tape,bell++ending,entry,checks,?_,?_,rfl,?_,?_⟩
  · simp only [X,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_comp]
    have hN : P.n ≤ budget := by omega
    exact Nat.add_le_add (Nat.add_le_add hN hM) hTape
  · have hAppend (U Z : Layered (P.n+m+tape)) : numInstr (U++Z) = numInstr U+numInstr Z := by simp [numInstr]
    have hEnd := nativeSourceOrderedCopiedTerminal_size (Function.Embedding.refl (Fin P.n)) place W
    rw [hAppend]
    dsimp only [bell]
    rw [NativeRoutedLookup.embedCircuit_numInstr]
    simp only [Polynomial.eval_add,Polynomial.eval_comp]
    change numInstr B+numInstr ending ≤ BG.eval budget+BW.eval budget+SG.eval budget'
    change numInstr ending ≤ tape+numInstr W at hEnd
    omega
  · intro l hl
    rcases List.mem_append.mp hl with h | h
    · exact NativeRoutedLookup.embedCircuit_valid _ _ hBValid l h
    · exact nativeSourceOrderedCopiedTerminal_valid _ _ _ hValid l h
  · intro record log hWitness ψ E
    obtain ⟨⟨actualTape,history⟩,hReal⟩ := hWitness
    obtain ⟨write,hInjective,hRecord,hBell⟩ := hReplay record
    have hPost (u : Qubits step.outW.length)
        (hPass : (rspAttemptChecks p.calibration p.defect K log &&
          rspTagReplyAccepted p.side log ((List.ofFn u).take cap)) = true) (φ : QState P.n) :
        (∑ y : Qubits m, if y answer then ‖runLayered W (Steane.onRegister place (withPacket φ (write u))) y‖^2 else 0) =
          acceptedExpectation D (fun z => (verifierAcceptedSuffix V P x actualTape (stop+1) after
            (history++[(msg,List.ofFn u)]) (Matrix.vecMulVec φ (star φ)) z).re) := by
      have hPorts : (fun i j => write u (ports i j)) = fun i j => record (label i j) := by
        funext i j
        exact congrFun (hRecord u).2.1 (label i j)
      have h := hRun (write u) actualTape history msg (List.ofFn u) φ
      dsimp only at h
      rw [hPorts] at h
      have hReport := nativeSourceBellRawTemplate_read dst cap (write u) u (hRecord u).1
      apply h hReal hReport hPass
      intro tail hTail z hz
      apply hWidth actualTape _ _ z hz
      have hLen : history.length = stop := hReal.1
      have hFrontRounds := (hFront lam C base).2.2.2.2.2.2.1
      change front.rounds x = stop+1+mbqcPlanEdgeRounds plans+
        ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum at hFrontRounds
      have hContains : stop+1 ≤ V.rounds x := by omega
      change tail.length = after at hTail
      simp only [List.length_append,List.length_singleton,hLen,hTail]
      exact Nat.add_sub_cancel' hContains
    exact protocolNativeSourceTerminal_groupedReplay hFront hSuffix hCap hPrior hNext lam C base P D width hRounds
      hWidth sourceSlot label B ok place W answer coins record actualTape history hReal write hInjective
      (fun u => (hRecord u).2.2) hBell hPost ψ

end QSampVerif.HNTest.NativeLabel
