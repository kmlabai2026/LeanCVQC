import Theorems.Lem_QSampVerif_NativeSourceSparseIdealMatrix
import Theorems.Lem_QSampVerif_NativeSourceSparseAdviceSchedule
import Theorems.Lem_QSampVerif_NativeSourceIdealAdviceAverage
import Theorems.Lem_QSampVerif_NativeSourceIdealWindowCipherRecords
import Theorems.Lem_QSampVerif_NativeSourceRecordedDyadCast

set_option autoImplicit false
set_option maxRecDepth 12300
set_option maxHeartbeats 4400000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativePacket
open scoped Classical BigOperators Matrix
attribute [local irreducible] nativeSourceOriginalPacket nativeCompleteSourceCall nativeMarkedSecondLinear

private noncomputable def sourceIdealRecordedSum {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9)
    (c : NativeSourceChoice) (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (a : RSPAttemptCipherCoins S κ L) (q : IdealTwirlCoins) : NativeSourcePublicState n (k+1) :=
  ∑ u : Qubits first.outW.length, ∑ label : Qubits 9, ∑ v : Qubits next.outW.length,
    let r : SourceRecord S κ L first := (a.1,a.2,u)
    let log := nativeSourceIdealFixedRawRecord S κ L first c label r (List.ofFn v)
    let φ := (nativeMarkedSecondLinear next anchor [] v).toMatrix' *ᵥ
      nativeSourceIdealRecordedWord S κ L first next anchor axes reference r q label ψ
    nativeSourceRecordDyad (n := n) (k := k+1) (history ++ [log]) φ

/-- Changing the proof of the common growing chart transports the
fixed ideal raw density to the other advice draws on that chart. -/
theorem NativeSourceHistoryInputs.sparseIdealDensity_onChart {rounds bits : ℕ}
    (S : QFHEScheme) (reference : Question 9) (right : Bool) (P : Prover)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (x : NativeSourceHistoryInputs rounds modes.length bits)
    (i : Fin rounds) (axes : SourceAxisRequest) (keep : ℕ → Bool)
    (hChart : keep = x.retain S C₀ κ L d modes) (hKeep : keep i.val = true)
    (hRequest : rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i = .prepare axes)
    (hPolicy : rspIndexedMarkedPolicy C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) x.tape i = .ideal)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth P.n (nativeSparseChartCount keep i.val))) :
    let k := nativeSparseChartCount keep i.val
    let hRank : k+1 = nativeSparseChartCount keep (i.val+1) := by simp [k,nativeSparseChartCount,hKeep]
    let first := nativeOriginalSourceStep P k i.val false
    let next := nativeOriginalSourceStep P k i.val true
    let seed := rspAttemptCoinsAt S κ L bits i.val x.original
    let c : NativeSourceChoice := ⟨true,anchor i,axes,reference,sourceFirstDecoder code⟩
    let q : IdealTwirlCoins := (x.phase i,nativeTwirlTapePrefix (18 : Fin 19) (x.twirl i))
    (∑ p : ScheduledHistoryReport P i, nativeSourceRecordDyad (n := P.n)
      (history ++ [x.publicRecordAt S reference C₀ d κ L modes code clip i p])
      (x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ)) =
      cast (congrArg (NativeSourcePublicState P.n) hRank)
        (sourceIdealRecordedSum (n := P.n) k S κ L first next (anchor i) axes reference c history ψ (seed.keygen,seed.encrypt) q) := by
  subst keep
  let coins j := rspAttemptCoinsAt S κ L bits j x.original
  have hChoice : rspIndexedChoice C₀ modes.length d coins i = true := (Bool.and_eq_true_iff.mp hKeep).1
  have hSub : x.tape.substitution d (rspIndexedMarkedKept C₀ modes.length d coins i) = .ideal := by
    have h := hPolicy
    change (if rspIndexedChoice C₀ modes.length d coins i then
      x.tape.substitution d (rspIndexedMarkedKept C₀ modes.length d coins i) else .real) = .ideal at h
    exact (if_pos hChoice).symm.trans h
  exact x.sparseIdealDensity_fixedCipherMatrix S reference right P C₀ d κ L modes code clip anchor i axes
    hRequest hSub hKeep history ψ

private theorem sourceIdealFixedRows_eq {n k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    (log : U → Qubits 9 → V → List NativeSourcePublicRecord) (ket : U → Qubits 9 → V → QState (nativeSourceWidth n k)) :
    (∑ u, ∑ l : Qubits 9, ∑ v, nativeSourceRecordDyad (n := n) (k := k) (log u l v) (ket u l v)) =
      ∑ u, ∑ l : Qubits 9, ∑ v, Finsupp.single (log u l v) (Matrix.vecMulVec (ket u l v) (star (ket u l v))) := rfl

private theorem sourceIdealFixedDensity_canonical {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9)
    (c : NativeSourceChoice)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (a : RSPAttemptCipherCoins S κ L) (q : IdealTwirlCoins) :
    sourceIdealRecordedSum (n := n) k S κ L first next anchor axes reference c history ψ a q =
      nativeSourceIdealFixedDensityFor (n := n) k S κ L first next anchor axes reference c history ψ a q := by
  let log (u : Qubits first.outW.length) (label : Qubits 9) (v : Qubits next.outW.length) :=
    history ++ [nativeSourceIdealFixedRawRecord S κ L first c label (a.1,a.2,u) (List.ofFn v)]
  let ket (u : Qubits first.outW.length) (label : Qubits 9) (v : Qubits next.outW.length) : QState (nativeSourceWidth n (k+1)) :=
    (nativeMarkedSecondLinear next anchor [] v).toMatrix' *ᵥ
      nativeSourceIdealRecordedWord S κ L first next anchor axes reference (a.1,a.2,u) q label ψ
  exact sourceIdealFixedRows_eq log ket

private theorem nativeSourceSparseIdealSlot_ofAdvice {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (setup : Fin rounds → RSPAttemptSetupCoins bits) (tape : RSPMarkedTape modes.length)
    (baseline : Fin rounds → NativeSourceMarkedAdvice S κ L) (i : Fin rounds) (axes : SourceAxisRequest)
    (history : List NativeSourcePublicRecord) :
    let fixed := nativeSourceHistoryInputs_ofAdvice S κ L setup tape baseline
    let A := NativeSourceMarkedAdvice S κ L
    let draw (a : A) := nativeSourceHistoryInputs_ofAdvice S κ L setup tape (fun _ => a)
    let keep := fixed.retain S C₀ κ L d modes
    let coins := fun j => rspAttemptCoinsAt S κ L bits j fixed.original
    let req := rspIndexedRequest C₀ d modes coins i.val
    let policy := rspIndexedMarkedPolicy C₀ d modes coins tape i.val
    let k := nativeSparseChartCount keep i.val
    let first := nativeOriginalSourceStep P k i.val false
    let next := nativeOriginalSourceStep P k i.val true
    let c : NativeSourceChoice := ⟨true,anchor i,axes,reference,sourceFirstDecoder code⟩
    ∀ (hKeep : keep i.val = true), req = .prepare axes → policy = .ideal →
      ∀ (ψ : QState (nativeSourceWidth P.n k)),
      let hRank : k+1 = nativeSparseChartCount keep (i.val+1) := by simp [k,nativeSparseChartCount,hKeep]
      ∀ a : A,
        let twirl : IdealTwirlCoins := (a.2.2 (packetWire 19 1 0),nativeTwirlTapePrefix (18 : Fin 19) (a.2.2 ∘ coreWire 19 1))
        (∑ p : ScheduledHistoryReport P i,
          nativeSourceRecordDyad (n := P.n) (history ++ [(draw a).publicRecordAt S reference C₀ d κ L modes code clip i p])
            ((draw a).sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ)) =
          cast (congrArg (NativeSourcePublicState P.n) hRank)
            (nativeSourceIdealFixedDensity (n := P.n) k S κ L first next c history ψ a.1 twirl) := by
  intro fixed A draw keep coins req policy k first next c hKeep hReq hPolicy ψ hRank a twirl
  let F := nativeSourceIdealFixedDensity (n := P.n) k S κ L first next c history ψ
  let transport := cast (congrArg (NativeSourcePublicState P.n) hRank)
  let x := draw a
  let cx j := rspAttemptCoinsAt S κ L bits j x.original
  let cipher (coin : RSPAttemptCoins S κ L bits) : RSPAttemptCipherCoins S κ L := (coin.keygen,coin.encrypt)
  have hControls := nativeSourceAdviceControls_eq S C₀ d κ L modes setup tape baseline (fun _ => a)
  have hChart : keep = x.retain S C₀ κ L d modes := hControls.2.2.2
  have hReq' : rspIndexedRequest C₀ d modes cx i = .prepare axes := (congrFun hControls.2.1 i.val).symm.trans hReq
  have hPolicy' : rspIndexedMarkedPolicy C₀ d modes cx x.tape i = .ideal := (congrFun hControls.2.2.1 i.val).symm.trans hPolicy
  have hCoin : cx i = rspAttemptCoinsFromSections (setup i) a.1 := sourceAdviceCoins_fin S κ L setup tape (fun _ => a) i
  have hCipher : cipher (cx i) = a.1 := congrArg cipher hCoin
  let q : IdealTwirlCoins := (x.phase i,nativeTwirlTapePrefix (18 : Fin 19) (x.twirl i))
  have hTwirl : q = twirl := rfl
  have hLocal := x.sparseIdealDensity_onChart S reference right P C₀ d κ L modes code clip anchor i axes keep hChart hKeep hReq' hPolicy' history ψ
  have hDensity := sourceIdealFixedDensity_canonical (n := P.n) k S κ L first next (anchor i) axes reference c history ψ (cipher (cx i)) q
  exact hLocal.trans ((congrArg transport hDensity).trans (congrArg transport (congrArg₂ F hCipher hTwirl)))

/-- One ideal retained original slot uses its independent cipher and
ideal word draws with exactly the original advice average. -/
theorem nativeSourceSparseIdealSlot_average {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (setup : Fin rounds → RSPAttemptSetupCoins bits) (tape : RSPMarkedTape modes.length)
    (baseline : Fin rounds → NativeSourceMarkedAdvice S κ L) (i : Fin rounds) (axes : SourceAxisRequest)
    (history : List NativeSourcePublicRecord) :
    let fixed := nativeSourceHistoryInputs_ofAdvice S κ L setup tape baseline
    let A := NativeSourceMarkedAdvice S κ L
    let draw (a : A) := nativeSourceHistoryInputs_ofAdvice S κ L setup tape (fun _ => a)
    let keep := fixed.retain S C₀ κ L d modes
    let coins := fun j => rspAttemptCoinsAt S κ L bits j fixed.original
    let req := rspIndexedRequest C₀ d modes coins i.val
    let policy := rspIndexedMarkedPolicy C₀ d modes coins tape i.val
    let k := nativeSparseChartCount keep i.val
    let first := nativeOriginalSourceStep P k i.val false
    let next := nativeOriginalSourceStep P k i.val true
    let c : NativeSourceChoice := ⟨true,anchor i,axes,reference,sourceFirstDecoder code⟩
    ∀ (hKeep : keep i.val = true), req = .prepare axes → policy = .ideal →
      ∀ (ψ : QState (nativeSourceWidth P.n k)),
      let hRank : k+1 = nativeSparseChartCount keep (i.val+1) := by simp [k,nativeSparseChartCount,hKeep]
      cast (congrArg (NativeSourcePublicState P.n) hRank)
        (nativeSourceIdealDrawAverage (n := P.n) k S κ L first next c history ψ) =
      ∑ a : A, nativeSourceMarkedAdviceWeight S κ L a • ∑ p : ScheduledHistoryReport P i,
        nativeSourceRecordDyad (n := P.n) (history ++ [(draw a).publicRecordAt S reference C₀ d κ L modes code clip i p])
          ((draw a).sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ) := by
  intro fixed A draw keep coins req policy k first next c hKeep hReq hPolicy ψ hRank
  let F := nativeSourceIdealFixedDensity (n := P.n) k S κ L first next c history ψ
  let transport := cast (congrArg (NativeSourcePublicState P.n) hRank)
  let weight := nativeSourceRetainedAdviceWeight S κ L (.inl false)
  let twirl (z : Qubits 20) := (z (packetWire 19 1 0),nativeTwirlTapePrefix (18 : Fin 19) (z ∘ coreWire 19 1))
  let raw (a : A) := ∑ p : ScheduledHistoryReport P i,
    nativeSourceRecordDyad (n := P.n) (history ++ [(draw a).publicRecordAt S reference C₀ d κ L modes code clip i p])
      ((draw a).sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ)
  have hRaw (a : A) : raw a = transport (F a.1 (twirl a.2.2)) :=
    nativeSourceSparseIdealSlot_ofAdvice S reference right P C₀ d κ L modes code clip anchor setup tape baseline i axes history
      hKeep hReq hPolicy ψ a
  have hCast : transport (∑ a : RSPAttemptCipherCoins S κ L, ∑ q : IdealTwirlCoins, weight • F a q) =
      ∑ a : RSPAttemptCipherCoins S κ L, ∑ q : IdealTwirlCoins, weight • transport (F a q) := by
    exact (nativeSourcePublicState_cast_sum hRank (fun a => ∑ q : IdealTwirlCoins, weight • F a q)).symm.trans
      (Finset.sum_congr rfl (fun a _ => (nativeSourcePublicState_cast_weightedSum hRank (fun _ => weight) (F a)).symm))
  exact hCast.trans ((nativeSourceMarkedAdvice_idealAverage S κ L (fun a q => transport (F a q))).symm.trans
    (Finset.sum_congr rfl (fun a _ => congrArg (nativeSourceMarkedAdviceWeight S κ L a • ·) (hRaw a).symm)))

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
