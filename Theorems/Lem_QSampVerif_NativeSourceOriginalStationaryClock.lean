import Theorems.Lem_QSampVerif_NativeSourceClockTestReport
import Theorems.Lem_QSampVerif_NativeSourceStationaryClockStage

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 7800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical Matrix
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin
attribute [local irreducible] nativeUnretainedKetStep nativeSourceLabelKetDensity NativeSourceLoggedCall.labelStep

/-- Compile an original stationary row using its own fixed setup and
one uniform tape and gate budget. Its genuine test statistic is available
to the terminal together with the exact averaged label channel. -/
theorem nativeSourceOriginalStationaryClock_compile {N κ L bits : ℕ} {S : QFHEScheme}
    (P : Prover) (W : RSPKeepWindows) (hLength : W.tagged.length = N)
    (i : Fin W.tagged.length) (hFlag : (W.tagged.get i).2 = false)
    (code : Str) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (setup : Fin N → RSPAttemptSetupCoins bits) (baseline : Fin N → RSPAttemptCipherCoins S κ L)
    {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hDecode : ∀ {tape : ℕ} (coins : RSPAttemptCoins S κ L bits) (u v : Template tape) (a : Qubits tape),
      let trial := sourceTrial (sampleSourceCoins (bits+120) coins.test)
      let secret := (S.gen κ L (List.ofFn coins.keygen)).1
      let message := rspAttemptFirstPacket (.test trial) coins
      f (instantiate a (nativeSourceFixedVoteTemplate (List.ofFn coins.test) secret code message u v)) =
        [trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder code) (.test trial) coins (instantiate a u))
          (instantiate a v)]) (budget bound : ℕ) :
    let j := Fin.cast hLength i
    let request := rspIndexedRequest C₀ d modes (rspSourceSectionCoins setup baseline) i.val
    let k := nativeSourceAttemptRank W i.val
    let m := nativeSourceWidth P.n k
    let first := nativeOriginalSourceStep P k i.val false
    let next := nativeOriginalSourceStep P k i.val true
    let r := first.outW.length
    let s := next.outW.length
    let cap := nativeSourceFormatterCapacity M budget
    let time := M.time.eval budget
    let work := Padded.width M.toTM2ComputableAux cap time
    let cost := 2*m+numInstr first.circ+r+numInstr next.circ+s+
      (4*cap+numInstr (Padded.circuit M.toTM2ComputableAux cap time))
    let hOut : k = nativeSourceAttemptRank W (i.val+1) := by
      rw [nativeSourceAttemptRank_succ,hFlag]
      rfl
    let A := RSPAttemptCipherCoins S κ L
    (∀ a : A, (nativeSourceCanonicalVoteTemplate r s (rspAttemptCoinsFromSections (setup j) a) code).length ≤ budget) →
    nativeSourceAttemptTapeWidth r s work ≤ bound → cost ≤ bound →
    ∃ T : NativeSourceClockStageFamily P.n W i A bound, T.width ≤ bound ∧
      (∀ (a : A) (trial : Trial 9), request = .test trial →
        NativeSourceClockTestReport code trial (rspAttemptCoinsFromSections (setup j) a) (T.run a)) ∧
      ∀ (history : List NativeSourcePublicRecord) (ψ : QState m),
        let U := nativeUnretainedKetStep k S κ L first next (sourceFirstDecoder code) (fun _ => request)
        let ρ := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
        cast (congrArg (NativeSourceLabelState P.n) hOut)
          (nativeSourceLabelKetDensity P.n k (U (Finsupp.single (history,ψ) 1))) =
          ∑ a : A, nativeSourceCipherWeight S κ L • (T.run a).labelStep ρ := by
  intro j request k m first next r s cap time work cost hOut A hInput hTape hCost
  let coins := rspSourceSectionCoins setup baseline
  have hCoin : coins i.val = rspAttemptCoinsFromSections (setup j) (baseline j) :=
    rspSourceSectionCoins_fin setup baseline j
  have hSample : (coins i.val).test = (setup j).1.1.2 := congrArg RSPAttemptCoins.test hCoin
  have hTrial (trial : Trial 9) (h : request = .test trial) :
      trial = sourceTrial (sampleSourceCoins (bits+120) (setup j).1.1.2) :=
    (nativeSourceClockTestTrial_at C₀ d modes coins i.val trial h).trans
      (congrArg (fun sample => sourceTrial (sampleSourceCoins (bits+120) sample)) hSample)
  obtain ⟨U,hWidth,_,hVote,hReplay⟩ := nativeSourceStationaryClockStage_compile (S := S) (κ := κ) (L := L)
    (bits := bits) P W i hFlag code (setup j) request hTrial M hDecode budget hInput
  let T : NativeSourceClockStageFamily P.n W i A bound := U.withGateBound hCost
  have hSame : T.width = U.width := U.withGateBound_width hCost
  have hLocal : U.width = nativeSourceAttemptTapeWidth r s work := hWidth
  have hBound : T.width ≤ bound := (hSame.trans hLocal).le.trans hTape
  have hReport (a : A) (trial : Trial 9) (h : request = .test trial) :
      NativeSourceClockTestReport code trial (rspAttemptCoinsFromSections (setup j) a) (T.run a) := by
    obtain ⟨e,hReport⟩ := hVote a trial h
    exact ⟨r,s,e,hReport⟩
  exact ⟨T,hBound,hReport,hReplay⟩

end QSampVerif.HNTest.NativeLabel
