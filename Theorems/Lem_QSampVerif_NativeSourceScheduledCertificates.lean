import Theorems.Lem_QSampVerif_NativeSourceScheduledObservedLaws
import Theorems.Lem_QSampVerif_NativeSourceCompiledMomentFlag

set_option autoImplicit false
set_option maxRecDepth 15500
set_option maxHeartbeats 4900000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout MarkedReplyPorts MarkedRuntimeAttempt HonestSourceEval
open NativeIndependentPrefixes Turing BoundedStackExecution E261Clock
open scoped BigOperators Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The literal scheduled trajectory has lawful transitions, exact
branch totals, and a circuit certificate at every positive-mass counter. -/
theorem scheduledFormatted_certificates {S : QFHEScheme} {rounds cap time : ℕ} {f f₀ f₁ f₂ fCount : Str → Str}
    (reference : Question 9) (right : Bool) (P : Prover)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (B : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (B.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (Count : TM2ComputableInPolyTime (id : Str → Str) id fCount) [∀ j, Fintype (Count.tm.Γ j)]
    (capCount tCount : ℕ) (input : Str) (V : ClassicalVerifier)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ) (hClip : V.msgBound input = clip)
    (anchor : Fin rounds → Fin 9) (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ modes.length) :
    let original := rounds*rspAttemptCoinWidth S κ L bits
    let K := modes.length
    let w₀ := Padded.width D.toTM2ComputableAux cap₀ t₀
    let w₁ := Padded.width C.toTM2ComputableAux cap₁ t₁
    let w₂ := Padded.width B.toTM2ComputableAux cap₂ t₂
    let base := baseWidth original rounds K bits w₀ w₁ w₂
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let place := initialPlace P.n original rounds K bits w₀ w₁ w₂ reserved
    let message := scheduledHistoryMessage (original := original) S reference bits C₀ d κ L modes
    let A := fun i => scheduledFormattedAttempt (original := original) (time := time) P M hWidth D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
      hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip (anchor i)
    let word₀ := fun i : Fin rounds => diagnosisWord (original := original) (rawWidth := (A i).first.outW.length) bits C₀ d κ L modes i code clip
    let word₁ := fun i : Fin rounds => continuationWord (original := original) bits C₀ d κ L modes i
    let word₂ := fun i : Fin rounds => policyWord (original := original) bits C₀ d κ L modes i
    let words := scheduledWords original rounds bits w₀ w₁ w₂ C₀ d κ L modes
    (∀ i, M.time.eval (words i).length ≤ time) → (∀ i, (words i).length + time * pushMax M.tm.m ≤ cap) →
    (∀ i, D.time.eval (word₀ i).length ≤ t₀) → (∀ i, C.time.eval (word₁ i).length ≤ t₁) → (∀ i, B.time.eval (word₂ i).length ≤ t₂) →
    (∀ i, (word₀ i).length + t₀ * pushMax D.tm.m ≤ cap₀) → (∀ i, (word₁ i).length + t₁ * pushMax C.tm.m ≤ cap₁) →
    (∀ i, (word₂ i).length + t₂ * pushMax B.tm.m ≤ cap₂) →
    (∀ i, FormatWordSpec (original := original) (rawWidth := (A i).first.outW.length) S reference right f₀ f₁ f₂ bits C₀ d κ L modes i code clip) →
    let prepass := scheduledCircuit (time := time) P original rounds bits w₀ w₁ w₂ C₀ d κ L modes M hWidth
    (∀ x : Qubits area, runLayered prepass (zeroState area) x ≠ 0 → ∀ (i : Fin rounds) (b : Bool),
      let ports := scheduledPorts (time := time) P base M hWidth i b
      ∀ j, x (arenaTail P.n rounds extra (ports.tape (ports.bank.input j))) = (padEnc (message (x ∘ place) i b)).getD j.val false) →
    (∀ coin : RSPAttemptCoins S κ L bits,
      let trial := sourceTrial (sampleSourceCoins (bits+120) coin.test)
      let msg := rspAttemptFirstPacket (.test trial) coin
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip) →
    (∀ test : Qubits (bits+120), (sourceTrial (sampleSourceCoins (bits+120) test)).second.answerBits ≤ clip) →
    (∀ (coin : RSPAttemptCoins S κ L bits) (axes : Fin 9 → Axis),
      let msg := rspAttemptFirstPacket (.prepare axes) coin
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip) →
    let X := scheduledFormattedTrajectory (S := S) (time := time) P original rounds M hWidth D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
      hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes code clip anchor
    let q := (rspKeepThreshold C₀ K d bits : ℝ)/(2 : ℝ)^bits
    let seed := ((originalCoins original rounds K bits).trans (initialInBase original rounds K bits w₀ w₁ w₂)).trans
      (coreWire base reserved)
    let tape := fun x : Qubits area => (tapeLayout original rounds K bits).read (x ∘ place)
    let marksInArena := fun j => coreWire base reserved (initialInBase original rounds K bits w₀ w₁ w₂
      (marks original rounds K bits j))
    let zeroInArena := coreWire base reserved (initialInBase original rounds K bits w₀ w₁ w₂ (zeroWire original rounds K bits))
    let counterWord := fun i => markedPrefixCounterWord A i C₀ d κ L bits clip modes seed marksInArena zeroInArena code input
    q ∈ Set.Ioo 0 1 →
    (∀ i < rounds, Count.time.eval (counterWord i).length ≤ tCount) →
    (∀ i < rounds, (counterWord i).length + tCount * pushMax Count.tm.m ≤ capCount) →
    (∀ i < rounds, 12*i + 2*(K+d) + 12 ≤ capCount) →
    (∀ i < rounds, ∀ y, X.state i y ≠ 0 →
      fCount (instantiate y (counterWord i)) =
        rspMarkedCounterWord (min K (X.counts i y).keeps.val) (X.counts i y).tests.val (X.counts i y).wins.val
          (X.counts i y).marks.val (X.counts i y).failures.val (X.counts i y).aborted) →
    bornWeight (X.state 0) = 1 ∧
      (∀ y, (X.counts 0 y).failures.val = 0) ∧
      (∀ i < rounds, ∀ y, (X.prior i y).Lawful (X.attempt i y) (X.counts (i+1) y)) ∧
      (∀ i < rounds, ∀ c, X.tagMass i c .keep + X.tagMass i c .keepFailure = X.mass i c * q) ∧
      (∀ i < rounds, ∀ c, X.tagMass i c .testLoss + X.tagMass i c .testWin = X.mass i c * (1-q)) ∧
      (∀ i (hi : i < rounds), ∀ c, 0 < X.mass i c →
        ∃ cert : SourceCounterEventMixtureCircuit S κ L bits ((d : ℝ)/(2*K)) (X.mass i c) (X.winRate q i c) (X.failureRate q i c),
          sourcePrefixBudget cert.base.first cert.base.second cert.base.program ≤
            sourcePrefixBudget (A ⟨i, hi⟩).first (A ⟨i, hi⟩).second (prefixCircuit A prepass i) +
              (Padded.width Count.toTM2ComputableAux capCount tCount + (3+(2*capCount+2))) +
              (4*capCount + numInstr (Padded.circuit Count.toTM2ComputableAux capCount tCount) +
                (2 + 35*(126*(2*capCount+1)+92)))) := by
  intro original K w₀ w₁ w₂ base reserved extra area place message A word₀ word₁ word₂ words
    hMsgTime hMsgCap hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ hWord prepass hMessage hTestWidth hSecondWidth hPrepWidth
    X q seed tape marksInArena zeroInArena counterWord hq hCountTime hCountCap hCountBound hCount
  have hObs := scheduledFormatted_observedLaws (S := S) (time := time) reference right P M hWidth D C B
    cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes code clip anchor hC hd hdK
    hMsgTime hMsgCap hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ hWord hMessage hTestWidth hSecondWidth hPrepWidth
  have hInitial := nativeMarkedRunTrajectory_initial (S := S) A prepass (sourceFirstDecoder code) C₀ d κ L bits clip modes seed tape
  refine ⟨hInitial.1,hInitial.2,fun i _ y => nativeMarkedRunTrajectory_lawful (S := S) A prepass (sourceFirstDecoder code)
    C₀ d κ L bits clip modes seed tape i y,fun i hi c => (hObs ⟨i,hi⟩ c).1,fun i hi c => (hObs ⟨i,hi⟩ c).2.1,?_⟩
  intro i hi c hc
  let j : Fin rounds := ⟨i,hi⟩
  obtain ⟨_,_,hWin,hFailure⟩ := hObs j c
  exact nativeSourceCompiledMomentFlag (S := S) (bits := bits) P A prepass j C₀ d κ L clip modes seed marksInArena zeroInArena code input
    V hClip tape c Count capCount tCount anchor rfl rfl hq (hCountTime i hi) (hCountCap i hi) (hCountBound i hi) hc
    (hCount i hi) hWin hFailure

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
