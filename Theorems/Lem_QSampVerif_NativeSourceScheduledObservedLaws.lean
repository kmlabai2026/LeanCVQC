import Theorems.Lem_QSampVerif_NativeSourceScheduledObservations
import Theorems.Lem_QSampVerif_NativeSourceHistoryMomentCertificate
import Theorems.Lem_QSampVerif_NativeSourceScheduledSeedLaw

set_option autoImplicit false
set_option maxRecDepth 15400
set_option maxHeartbeats 4700000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout MarkedReplyPorts MarkedRuntimeAttempt HonestSourceEval
open Turing BoundedStackExecution E261Clock
open scoped BigOperators Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The bounded literal source compiler gives the exact original branch
marginals and the two conditional effect laws on every prefix counter. -/
theorem scheduledFormatted_observedLaws {S : QFHEScheme} {rounds cap time : ℕ} {f f₀ f₁ f₂ : Str → Str}
    (reference : Question 9) (right : Bool) (P : Prover)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (B : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (B.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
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
    let fair := placedFairCoins P.n original rounds K bits w₀ w₁ w₂ reserved
    let fairWidth := protectedWidth original rounds bits + K*(bits+bits)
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
    let core := arenaCore P.n rounds extra
    let q := (rspKeepThreshold C₀ K d bits : ℝ)/(2 : ℝ)^bits
    let mark := FiniteDyadicRounding.law (2^bits) (sourceMarkCoin ((d : ℝ)/(2*K))) false true
    ∀ (i : Fin rounds) (c : SourceCounters i.val K d),
      X.tagMass i.val c .keep + X.tagMass i.val c .keepFailure = X.mass i.val c * q ∧
      X.tagMass i.val c .testLoss + X.tagMass i.val c .testWin = X.mass i.val c * (1-q) ∧
      X.tagMass i.val c .testWin = (1-q) * (X.counterEffect i.val c core (sampledSourceWinEffect S κ L (bits+120)
        (markedOriginalStep P (2*i.val)) (markedOriginalStep P (2*i.val+1)) (sourceFirstDecoder code))).re ∧
      X.tagMass i.val c .keepFailure = q * ∑ a : SourceFailureChoice bits, sourceFailureChoiceWeight bits a *
        (if sourceFailureChoiceActive c a then mark * (X.counterEffect i.val c core
          (sourceFailureChoiceEffect S P d κ L modes code anchor i c a)).re else 0) := by
  intro original K w₀ w₁ w₂ base reserved extra area place fair fairWidth message A word₀ word₁ word₂ words
    hMsgTime hMsgCap hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ hWord prepass hMessage hTestWidth hSecondWidth hPrepWidth X core q mark
  obtain ⟨ready,log,hFair,hPrepared,hSeed,hKeepFair,hPath,hExpected,hStates⟩ :=
    scheduledFormattedPrefix_fairReplay (original := original) (time := time) reference right P M hWidth D C B
      cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes code clip anchor message hdK
      hMsgTime hMsgCap hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ hWord hMessage
  let format (j : Fin rounds) := scheduledReplyFormat (original := original) (time := time) P M hWidth D C B
    cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes j code clip
  let selectFair := ((fairCoins original rounds K bits).trans (initialInBase original rounds K bits w₀ w₁ w₂)).trans (coreWire base reserved)
  let localSeed (s : Qubits fairWidth) := ready s ∘ place
  let seed (s : Qubits fairWidth) := nativeSourceHistoryInputs (original := original) (localSeed s)
  let a := uniformFactor^fairWidth
  let weight := ‖a‖^2
  have hState (t : ℕ) (ht : t ≤ rounds) : X.state t = ∑ s : Qubits fairWidth, ∑ p : NativeArenaHistory (ScheduledHistoryReport P) t,
      Steane.spectatorAmplitude (nativeArenaPrefixChart P.n rounds extra t ht).live (log t ht s p)
        (a • nativeArenaHistoryKet ((seed s).step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) t p) :=
    hStates t ht
  have hAverage := scheduledFairInputs_average (time := time) P original rounds bits w₀ w₁ w₂ C₀ d κ L modes M hWidth hdK ready hFair hPrepared
  intro i c
  have hObs := scheduledRecorded_observations (S := S) (time := time) reference right P M hWidth w₀ w₁ w₂
    bits C₀ d κ L modes code clip format anchor prepass localSeed selectFair log a hSeed hKeepFair hPath hExpected hState i c
  obtain ⟨hEffects,hTags,hBranch,hMass⟩ := hObs
  have hWin := nativeSourceRecordedTestWin_eq_effect S reference right P C₀ d κ L modes code clip hC hd hdK anchor i c X core seed weight
    hTestWidth hSecondWidth hAverage (hTags .testWin) (hEffects _)
  have hFailure := nativeSourceRecordedFailure_eq_effect S reference right P C₀ d κ L modes code clip hC hd hdK anchor i c X core seed weight
    hPrepWidth hAverage (hTags .keepFailure) hEffects
  have hChoose (b : Bool) := nativeSourceRecordedBranch_eq_mass S reference right P C₀ d κ L modes (sourceFirstDecoder code) code clip
    hC hd hdK anchor i c X seed weight b hAverage (hBranch b) hMass
  exact ⟨hChoose true,hChoose false,hWin,hFailure⟩

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
