import Theorems.Lem_QSampVerif_NativeSourceLoggedTestAverage
import Theorems.Lem_QSampVerif_NativeSourceLocalCosts

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical Matrix
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

theorem nativeSourceIndexedRequest_trial {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (i : ℕ) (trial : Trial 9) (h : rspIndexedRequest C₀ d modes coins i = .test trial) :
    trial = sourceTrial (sampleSourceCoins (bits+120) (coins i).test) := by
  unfold rspIndexedRequest rspAttemptRequestAtCount at h
  split at h
  · cases h
  · exact (RSPAttemptRequest.test.inj h).symm

/-- A test or surplus preparation uses the two original prover
responses, with exactly the literal test vote on its protected port. -/
theorem nativeSourceUnretainedClockCall_compile {κ L bits : ℕ} {S : QFHEScheme}
    (P : Prover) (k i : ℕ) (code : Str) (setup : RSPAttemptSetupCoins bits) (request : RSPAttemptRequest)
    (hTrial : ∀ trial, request = .test trial → trial = sourceTrial (sampleSourceCoins (bits+120) setup.1.1.2))
    {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hDecode : ∀ {tape : ℕ} (coins : RSPAttemptCoins S κ L bits) (u v : Template tape) (a : Qubits tape),
      let trial := sourceTrial (sampleSourceCoins (bits+120) coins.test)
      let secret := (S.gen κ L (List.ofFn coins.keygen)).1
      let message := rspAttemptFirstPacket (.test trial) coins
      f (instantiate a (nativeSourceFixedVoteTemplate (List.ofFn coins.test) secret code message u v)) =
        [trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder code) (.test trial) coins (instantiate a u))
          (instantiate a v)])
    (budget : ℕ) :
    let n := nativeSourceWidth P.n k
    let first := nativeOriginalSourceStep P k i false
    let next := nativeOriginalSourceStep P k i true
    let template (a : RSPAttemptCipherCoins S κ L) := nativeSourceCanonicalVoteTemplate first.outW.length next.outW.length
      (rspAttemptCoinsFromSections setup a) code
    let time := M.time.eval budget
    let cap := nativeSourceFormatterCapacity M budget
    let work := Padded.width M.toTM2ComputableAux cap time
    let tape := nativeSourceAttemptTapeWidth first.outW.length next.outW.length work
    let cost := 2*n+numInstr first.circ+first.outW.length+numInstr next.circ+next.outW.length+
      (4*cap+numInstr (Padded.circuit M.toTM2ComputableAux cap time))
    (∀ a, (template a).length ≤ budget) →
    ∃ T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall n n tape,
      (∀ a, (T a).call.input = Function.Embedding.refl _) ∧ (∀ a, numInstr (T a).call.circuit ≤ cost) ∧
      (∀ a, (T a).tests = []) ∧
      ∃ e : ∀ a, (Qubits first.outW.length × Qubits next.outW.length) ≃ (T a).call.Report,
        (∀ a u v, (T a).label ((T a).call.record (e a (u,v))) =
          (nativeUnretainedPublicRecord S κ L first next (sourceFirstDecoder code) request ((a.1,a.2,u),v)).2.2) ∧
        (∀ a u v ψ, (T a).call.ket (e a (u,v)) ψ = nativeSourceFixedAttemptKet first next
          (rspAttemptFirstPacket request (rspAttemptCoinsFromSections setup a)) request.secondMessage (u,v) ψ) ∧
        (∀ a u v trial, request = .test trial →
          (T a).label ((T a).call.record (e a (u,v))) 0 =
            trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder code) (.test trial)
              (rspAttemptCoinsFromSections setup a) (List.ofFn u)) (List.ofFn v)) := by
  intro n first next template time cap work tape cost hTemplate
  have hAppend (U W : Layered (n+tape)) : numInstr (U++W) = numInstr U+numInstr W := by simp [numInstr]
  cases request with
  | test trial =>
    have hTrialEq := hTrial trial rfl
    subst trial
    obtain ⟨T,hInput,_,hTests,hCircuit,e,hLabel,hKet⟩ := nativeSourceLoggedTest_calls P k i code setup M hDecode budget hTemplate
    refine ⟨T,hInput,?_,hTests,e,hLabel,hKet,?_⟩
    · intro a
      rw [hCircuit a,hAppend,NativeRoutedLookup.embedCircuit_numInstr]
      exact Nat.add_le_add (nativeSourceFixedAttempt_size P k i _ _ _ _) (programCircuit_numInstr_le M cap time _ (template a))
    · intro a u v trial h
      cases h
      rw [hLabel a u v,rspAttemptDecode_eq_original]
      rfl
  | prepare axes =>
    let T (a : RSPAttemptCipherCoins S κ L) :=
      nativeSourceSurplusLoggedCall P k i axes (rspAttemptCoinsFromSections setup a) work
    have hReplay (a : RSPAttemptCipherCoins S κ L) := nativeSourceLoggedSurplus_replay P k i code setup a axes work
    choose e hLabel hKet using fun a => (hReplay a).2
    refine ⟨T,fun a => (hReplay a).1,?_,fun _ => rfl,e,hLabel,hKet,?_⟩
    · intro a
      have hSize := nativeSourceFixedAttempt_size P k i (.prepare axes) (rspAttemptCoinsFromSections setup a)
        (nativeSourceAttemptFirstRaw first.outW.length next.outW.length work)
        (nativeSourceAttemptSecondRaw first.outW.length next.outW.length work)
      exact hSize.trans (Nat.le_add_right _ _)
    · intro a u v trial h
      nomatch h

end QSampVerif.HNTest.NativeLabel
