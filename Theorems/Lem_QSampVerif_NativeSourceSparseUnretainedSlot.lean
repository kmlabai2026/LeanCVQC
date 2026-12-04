import Theorems.Lem_QSampVerif_NativeSourceSparseUnretainedDensity
import Theorems.Lem_QSampVerif_NativeSourceSparseAdviceSchedule

set_option autoImplicit false
set_option maxRecDepth 12300
set_option maxHeartbeats 4400000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical BigOperators Matrix

attribute [local irreducible] nativeUnretainedPublicTransform nativeSourceFixedAttemptKet nativeSourceOriginalPacket

/-- At an unretained original slot, the chronological window operator
has the literal fixed-setup raw density with one independent advice draw.
Both complete raw replies and the original test verdict are preserved. -/
theorem nativeSourceSparseUnretainedSlot_average {rounds bits : ℕ}
    (S : QFHEScheme) (reference : Question 9) (right : Bool) (P : Prover)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (setup : Fin rounds → RSPAttemptSetupCoins bits) (tape : RSPMarkedTape modes.length)
    (baseline : Fin rounds → NativeSourceMarkedAdvice S κ L) (i : Fin rounds)
    (history : List NativeSourcePublicRecord) :
    let fixed := nativeSourceHistoryInputs_ofAdvice S κ L setup tape baseline
    let A := NativeSourceMarkedAdvice S κ L
    let draw (a : A) := nativeSourceHistoryInputs_ofAdvice S κ L setup tape (fun _ => a)
    let keep := fixed.retain S C₀ κ L d modes
    let coins := fun j => rspAttemptCoinsAt S κ L bits j fixed.original
    let req := rspIndexedRequest C₀ d modes coins i.val
    let k := nativeSparseChartCount keep i.val
    let first := nativeOriginalSourceStep P k i.val false
    let next := nativeOriginalSourceStep P k i.val true
    ∀ (hKeep : keep i.val = false)
      (_hFit : ∀ a : A, let msg := (draw a).message S reference C₀ d κ L modes i false
        (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip)
      (_hSecond : match req with
        | .test trial => trial.second.answerBits ≤ clip
        | .prepare _ => True)
      (ψ : QState (nativeSourceWidth P.n k)),
    let hRank : k = nativeSparseChartCount keep (i.val+1) := by simp [k,nativeSparseChartCount,hKeep]
    cast (congrArg (NativeSourcePublicState P.n) hRank)
      (nativeUnretainedPublicTransform k S κ L first next (sourceFirstDecoder code) (fun _ => req)
        (nativeSourceRecordDyad (n := P.n) history ψ)) =
      ∑ a : A, nativeSourceMarkedAdviceWeight S κ L a • ∑ p : ScheduledHistoryReport P i,
        nativeSourceRecordDyad (n := P.n) (history ++ [(draw a).publicRecordAt S reference C₀ d κ L modes code clip i p])
          ((draw a).sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ) := by
  intro fixed A draw keep coins req k first next hKeep hFit hSecond ψ hRank
  let decode := sourceFirstDecoder code
  let F (cipher : RSPAttemptCipherCoins S κ L) : NativeSourcePublicState P.n k :=
    ∑ u : Qubits first.outW.length, ∑ v : Qubits next.outW.length,
      let seed := rspAttemptCoinsFromSections (setup i) cipher
      let χ := nativeSourceFixedAttemptKet first next (rspAttemptFirstPacket req seed) req.secondMessage (u,v) ψ
      let p := nativeUnretainedPublicRecord S κ L first next decode req ((cipher.1,cipher.2,u),v)
      nativeSourceRecordDyad (n := P.n) (history++[p]) χ
  let transport := cast (congrArg (NativeSourcePublicState P.n) hRank)
  let raw (a : A) := ∑ p : ScheduledHistoryReport P i,
    nativeSourceRecordDyad (n := P.n) (history ++ [(draw a).publicRecordAt S reference C₀ d κ L modes code clip i p])
      ((draw a).sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ)
  have hRaw (a : A) : raw a = transport (F a.1) := by
    let x := draw a
    let cx := fun j => rspAttemptCoinsAt S κ L bits j x.original
    let req' := rspIndexedRequest C₀ d modes cx i.val
    let seed := rspAttemptCoinsFromSections (setup i) a.1
    have hControls := nativeSourceAdviceControls_eq S C₀ d κ L modes setup tape baseline (fun _ => a)
    have hChart : keep = x.retain S C₀ κ L d modes := hControls.2.2.2
    have hReq : req' = req := (congrFun hControls.2.1 i.val).symm
    have hCoin : cx i.val = seed := sourceAdviceCoins_fin S κ L setup tape (fun _ => a) i
    let secondFits : RSPAttemptRequest → Prop
      | .test trial => trial.second.answerBits ≤ clip
      | .prepare _ => True
    have hs : secondFits req' := Eq.mpr (congrArg secondFits hReq) hSecond
    have hLocal := x.sparseUnretainedDensity_onChart S reference right P C₀ d κ L modes code clip anchor i keep hChart hKeep
      (hFit a) hs history ψ
    let fixedDensity (request : RSPAttemptRequest) (coin : RSPAttemptCoins S κ L bits) : NativeSourcePublicState P.n k :=
      ∑ u : Qubits first.outW.length, ∑ v : Qubits next.outW.length,
        let χ := nativeSourceFixedAttemptKet first next (rspAttemptFirstPacket request coin) request.secondMessage (u,v) ψ
        let p := nativeUnretainedPublicRecord S κ L first next decode request ((coin.keygen,coin.encrypt,u),v)
        nativeSourceRecordDyad (n := P.n) (history++[p]) χ
    have hd : raw a = transport (fixedDensity req' (cx i.val)) := hLocal
    exact hd.trans (congrArg transport (congrArg₂ fixedDensity hReq hCoin))
  have hWindow : nativeUnretainedPublicTransform k S κ L first next decode (fun _ => req)
      (nativeSourceRecordDyad (n := P.n) history ψ) = ∑ cipher, nativeSourceCipherWeight S κ L • F cipher :=
    nativeSourceRealWindow_unretained_fixedCipher k S κ L first next decode (fun _ => req) history (setup i) ψ
  calc
    _ = transport (∑ cipher, nativeSourceCipherWeight S κ L • F cipher) := congrArg transport hWindow
    _ = ∑ cipher, nativeSourceCipherWeight S κ L • transport (F cipher) :=
      (nativeSourcePublicState_cast_weightedSum hRank (fun _ => nativeSourceCipherWeight S κ L) F).symm
    _ = ∑ a : A, nativeSourceMarkedAdviceWeight S κ L a • transport (F a.1) :=
      (nativeSourceMarkedAdvice_realAverage S κ L (transport ∘ F)).symm
    _ = _ := Finset.sum_congr rfl (fun a _ => congrArg (fun x => nativeSourceMarkedAdviceWeight S κ L a • x) (hRaw a).symm)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
