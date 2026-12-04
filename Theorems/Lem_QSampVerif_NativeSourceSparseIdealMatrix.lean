import Theorems.Lem_QSampVerif_NativeSourceSparseIdealDensity
import Theorems.Lem_QSampVerif_NativeSourceIdealPhysicalWord

set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 3500000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical Matrix
attribute [local irreducible] nativeSourceOriginalPacket nativeMarkedRoundBranch nativeMarkedSecondLinear

/-- The fixed ideal sparse stage is the full public-record density of
its normalized raw ciphertext and twirl word. -/
theorem NativeSourceHistoryInputs.sparseIdealDensity_fixedCipherMatrix {rounds bits : ℕ}
    (S : QFHEScheme) (reference : Question 9) (right : Bool) (P : Prover)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (x : NativeSourceHistoryInputs rounds modes.length bits)
    (i : Fin rounds) (axes : SourceAxisRequest)
    (hRequest : rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i = .prepare axes)
    (hSub : x.tape.substitution d
      (rspIndexedMarkedKept C₀ modes.length d (fun j => rspAttemptCoinsAt S κ L bits j x.original) i) = .ideal)
    (hKeep : x.retain S C₀ κ L d modes i.val = true)
    (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth P.n (nativeSparseChartCount (x.retain S C₀ κ L d modes) i.val))) :
    let keep := x.retain S C₀ κ L d modes
    let k := nativeSparseChartCount keep i.val
    let hRank : k+1 = nativeSparseChartCount keep (i.val+1) := by simp [k,keep,nativeSparseChartCount,hKeep]
    let first := nativeOriginalSourceStep P k i.val false
    let next := nativeOriginalSourceStep P k i.val true
    let seed := rspAttemptCoinsAt S κ L bits i.val x.original
    let choose : NativeSourceChoice := ⟨true,anchor i,axes,reference,sourceFirstDecoder code⟩
    let q : IdealTwirlCoins := (x.phase i,nativeTwirlTapePrefix (18 : Fin 19) (x.twirl i))
    (∑ p : ScheduledHistoryReport P i, nativeSourceRecordDyad (n := P.n)
        (history ++ [x.publicRecordAt S reference C₀ d κ L modes code clip i p])
        (x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ)) =
      cast (congrArg (NativeSourcePublicState P.n) hRank) (∑ u : Qubits first.outW.length, ∑ label : Qubits 9,
        ∑ v : Qubits next.outW.length,
          let r : SourceRecord S κ L first := (seed.keygen,seed.encrypt,u)
          let log := nativeSourceIdealFixedRawRecord S κ L first choose label r (List.ofFn v)
          let φ := (nativeMarkedSecondLinear next (anchor i) [] v).toMatrix' *ᵥ
            nativeSourceIdealRecordedWord S κ L first next (anchor i) axes reference r q label ψ
          nativeSourceRecordDyad (n := P.n) (history ++ [log]) φ) := by
  intro keep k hRank first next seed choose q
  refine (x.sparseIdealDensity_fixedCipherTwirl S reference right P C₀ d κ L modes code clip anchor i axes hRequest hSub hKeep
    history ψ).trans ?_
  apply congrArg (cast (congrArg (NativeSourcePublicState P.n) hRank))
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro label _
  apply Finset.sum_congr rfl
  intro v _
  let r : SourceRecord S κ L first := (seed.keygen,seed.encrypt,u)
  let log := nativeSourceIdealFixedRawRecord S κ L first choose label r (List.ofFn v)
  let diagnosed := independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i.val modes x.original x.tape (x.diagnostic i)
    reference code ((List.ofFn u).take clip)
  let before := nativeSourceIdealRecordedWord S κ L first next (anchor i) axes reference r q label ψ
  have hKet := nativeSourceIdealPhysicalWord_matrix S κ L first next (anchor i) axes reference diagnosed r (x.twirl i)
    (x.phase i) label v ψ before rfl
  exact congrArg (nativeSourceRecordDyad (n := P.n) (history ++ [log])) hKet.symm

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
