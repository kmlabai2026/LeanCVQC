import Theorems.Lem_QSampVerif_NativeSourceUnretainedClockCall
import Theorems.Lem_QSampVerif_NativeSourceClockLabelDensity

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7600

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical Matrix
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The actual unretained compiler supplies both the vote checked by
the original verifier and the complete averaged local label density. -/
theorem nativeSourceUnretainedClockCall_density {κ L bits : ℕ} {S : QFHEScheme}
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
        (∀ a u v trial, request = .test trial →
          (T a).label ((T a).call.record (e a (u,v))) 0 =
            trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder code) (.test trial)
              (rspAttemptCoinsFromSections setup a) (List.ofFn u)) (List.ofFn v)) ∧
        ∀ (history : List NativeSourcePublicRecord) (ψ : QState n),
          let K := nativeUnretainedKetStep k S κ L first next (sourceFirstDecoder code) (fun _ => request)
          let x := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
          nativeSourceLabelKetDensity P.n k (K (Finsupp.single (history,ψ) 1)) =
            ∑ a, nativeSourceCipherWeight S κ L • (T a).labelStep x := by
  intro n first next template time cap work tape cost hTemplate
  obtain ⟨T,hInput,hCost,hGuards,e,hLabel,hKet,hVote⟩ :=
    nativeSourceUnretainedClockCall_compile P k i code setup request hTrial M hDecode budget hTemplate
  refine ⟨T,hInput,hCost,hGuards,e,hVote,?_⟩
  intro history ψ K x
  exact nativeSourceUnretainedLogged_labelPaths k S κ L first next (sourceFirstDecoder code) request setup history ψ
    T e hLabel (fun a u v => hKet a u v ψ)

end QSampVerif.HNTest.NativeLabel
