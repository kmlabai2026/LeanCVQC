import Theorems.Lem_QSampVerif_NativeSourceOrdinaryLoggedPaths
import Theorems.Lem_QSampVerif_NativeSourceOrdinaryLoggedCalls
import Theorems.Lem_QSampVerif_NativeSourceFormatterBudget

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 6800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical Matrix
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem nativeSourceCompiledTest_label {n κ L bits : ℕ} {S : QFHEScheme}
    (first next : RoundStep n) (code : Str) (setup : RSPAttemptSetupCoins bits) (a : RSPAttemptCipherCoins S κ L)
    (u : Qubits first.outW.length) (v : Qubits next.outW.length) :
    let c := rspAttemptCoinsFromSections setup a
    let trial := sourceTrial (sampleSourceCoins (bits+120) c.test)
    (fun j : Fin 9 => decide (j.val = 0) && trial.acceptsReport
      (rspAttemptDecode (sourceFirstDecoder code) (.test trial) c (List.ofFn u)) (List.ofFn v)) =
      (nativeUnretainedPublicRecord S κ L first next (sourceFirstDecoder code) (.test trial) ((a.1,a.2,u),v)).2.2 := by
  intro c trial
  rw [rspAttemptDecode_eq_original]
  rfl

/-- The finite original test formatter produces one actual logged
native call per independently chosen ciphertext and keeps its vote
and both original responses in the complete unretained label update. -/
theorem nativeSourceLoggedTest_calls {κ L bits : ℕ} {S : QFHEScheme}
    (P : Prover) (k i : ℕ) (code : Str) (setup : RSPAttemptSetupCoins bits)
    {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ j, Fintype (M.tm.Γ j)]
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
    let choice := rspAttemptCoinsFromSections setup (default : RSPAttemptCipherCoins S κ L)
    let trial := sourceTrial (sampleSourceCoins (bits+120) choice.test)
    let request := RSPAttemptRequest.test trial
    let F := nativeSourceAttemptFirstRaw first.outW.length next.outW.length work
    let B := nativeSourceAttemptSecondRaw first.outW.length next.outW.length work
    let layout := nativeSourceAttemptProgramLayout first.outW.length next.outW.length work
    (∀ a, (template a).length ≤ budget) →
    ∃ T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall n n tape,
      (∀ a, (T a).call.input = Function.Embedding.refl _) ∧
      (∀ a, (T a).call.seed = nativeSourceAttemptSeed first.outW.length next.outW.length work) ∧
      (∀ a, (T a).tests = []) ∧
      (∀ a, (T a).call.circuit =
        nativeSourceFixedAttempt P k i request (rspAttemptCoinsFromSections setup a) F B ++
          Steane.embedCircuit (packetWire n tape) (programCircuit M cap time layout (template a))) ∧
      ∃ e : ∀ a, (Qubits first.outW.length × Qubits next.outW.length) ≃ (T a).call.Report,
        (∀ a u v, (T a).label ((T a).call.record (e a (u,v))) =
          (nativeUnretainedPublicRecord S κ L first next (sourceFirstDecoder code) request ((a.1,a.2,u),v)).2.2) ∧
        (∀ a u v ψ, (T a).call.ket (e a (u,v)) ψ = nativeSourceFixedAttemptKet first next
          (rspAttemptFirstPacket request (rspAttemptCoinsFromSections setup a)) request.secondMessage (u,v) ψ) := by
  intro n first next template time cap work tape choice trial request F B layout hTemplate
  have hCompile (a : RSPAttemptCipherCoins S κ L) := by
    let c := rspAttemptCoinsFromSections setup a
    have hGuard := nativeSourceFormatterCapacity_guard M (template a) (hTemplate a)
    have hFit : 1 ≤ cap := le_trans (by decide : 1 ≤ 36) hGuard.2.2
    exact nativeSourceFixedTestLoggedCall (cap := cap) (t := time) P k i c code M (hDecode c) hGuard.1 hGuard.2.1 hFit
  choose T e hCircuit hSeed hInput hTests hLabel hKet using hCompile
  refine ⟨T,hInput,hSeed,hTests,hCircuit,e,?_,?_⟩
  · intro a u v
    exact (hLabel a u v).trans (nativeSourceCompiledTest_label first next code setup a u v)
  · exact hKet

/-- Surplus preparations use the same two original replies with no
vote or retained label recorded for the terminal. -/
theorem nativeSourceLoggedSurplus_replay {κ L bits : ℕ} {S : QFHEScheme} (P : Prover) (k i : ℕ)
    (code : Str) (setup : RSPAttemptSetupCoins bits) (a : RSPAttemptCipherCoins S κ L)
    (axes : SourceAxisRequest) (work : ℕ) :
    let first := nativeOriginalSourceStep P k i false
    let next := nativeOriginalSourceStep P k i true
    let c := rspAttemptCoinsFromSections setup a
    let T := nativeSourceSurplusLoggedCall P k i axes c work
    (T.call.input = Function.Embedding.refl _) ∧
    ∃ e : (Qubits first.outW.length × Qubits next.outW.length) ≃ T.call.Report,
      (∀ u v, T.label (T.call.record (e (u,v))) =
        (nativeUnretainedPublicRecord S κ L first next (sourceFirstDecoder code) (.prepare axes) ((a.1,a.2,u),v)).2.2) ∧
      (∀ u v ψ, T.call.ket (e (u,v)) ψ = nativeSourceFixedAttemptKet first next
        (rspAttemptFirstPacket (.prepare axes) c) (.prepare axes : RSPAttemptRequest).secondMessage (u,v) ψ) := by
  intro first next c T
  let e : (Qubits first.outW.length × Qubits next.outW.length) ≃ T.call.Report := Equiv.refl _
  refine ⟨rfl,e,?_,fun _ _ _ => rfl⟩
  intro u v
  funext j
  change nativeSourceAttemptRawPair work u v (nativeSourceAttemptAnswer first.outW.length next.outW.length work j) =
    (decide (j.val = 0) && false)
  rw [Bool.and_false]
  exact (nativeSourceAttemptRawPair_outside work u v 2 (by decide) (by decide) j).trans
    (nativeSourceAttemptSeed_blank first.outW.length next.outW.length work 2 (by decide) j)

end QSampVerif.HNTest.NativeLabel
