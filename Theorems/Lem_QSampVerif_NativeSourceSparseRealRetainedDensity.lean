import Theorems.Lem_QSampVerif_NativeSourceSparseUnretainedDensity

set_option autoImplicit false
set_option maxRecDepth 12500
set_option maxHeartbeats 4400000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical BigOperators Matrix

attribute [local irreducible] nativeSourceFixedAttemptKet nativeSourceOriginalPacket oldSourceLabel

/-- Sum the complete original pair of replies at a real retained
preparation. Its saved old label and growing blank chart are exactly
those of the original fixed-cipher experiment. -/
theorem NativeSourceHistoryInputs.sparseRealRetainedDensity_fixedCipher {rounds bits : ℕ}
    (S : QFHEScheme) (reference : Question 9) (right : Bool) (P : Prover)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (x : NativeSourceHistoryInputs rounds modes.length bits)
    (i : Fin rounds) (W : SourceAxisRequest) (hKeep : x.retain S C₀ κ L d modes i.val = true)
    (hRequest : rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i.val = .prepare W)
    (hReal : rspIndexedMarkedPolicy C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) x.tape i.val = .real)
    (hFit : let msg := x.message S reference C₀ d κ L modes i false
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip)
    (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth P.n (nativeSparseChartCount (x.retain S C₀ κ L d modes) i.val))) :
    let keep := x.retain S C₀ κ L d modes
    let k := nativeSparseChartCount keep i.val
    let hRank : k+1 = nativeSparseChartCount keep (i.val+1) := by
      have h : keep i.val = true := hKeep
      simp [k,nativeSparseChartCount,h]
    let first := nativeOriginalSourceStep P k i.val false
    let next := nativeOriginalSourceStep P k i.val true
    let seed := rspAttemptCoinsAt S κ L bits i.val x.original
    (∑ p : ScheduledHistoryReport P i, nativeSourceRecordDyad (n := P.n)
      (history ++ [x.publicRecordAt S reference C₀ d κ L modes code clip i p])
      (x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ)) =
      cast (congrArg (NativeSourcePublicState P.n) hRank) (∑ u : Qubits first.outW.length, ∑ v : Qubits next.outW.length,
        let r : SourceRecord S κ L first := (seed.keygen,seed.encrypt,u)
        let packet := nativeSourceOriginalPacket S κ L first (preparationQuestion 9 W) r
        let φ := Steane.onRegister (regularTagInputWire (nativeSourceWidth P.n k))
          (nativeSourceFixedAttemptKet first next packet.1 [] (u,v) ψ)
        let label := preparationBits (oldSourceLabel S κ L first W (sourceFirstDecoder code) r)
        nativeSourceRecordDyad (n := P.n) (history ++ [(packet.1,tup [packet.2,List.ofFn v],label)]) φ) := by
  intro keep k hRank first next seed
  let core := nativeSourceLiveCore P.n k
  let first₀ := markedOriginalStep P (2*i.val)
  let next₀ := markedOriginalStep P (2*i.val+1)
  let e := (finCongr (congrArg (nativeSourceWidth P.n) hRank)).toEmbedding
  let place := regularTagInputWire (nativeSourceWidth P.n k)
  let R := Qubits first.outW.length × Qubits next.outW.length
  let r (p : R) : SourceRecord S κ L first := (seed.keygen,seed.encrypt,p.1)
  let packet (p : R) := nativeSourceOriginalPacket S κ L first (preparationQuestion 9 W) (r p)
  let label (p : R) := preparationBits (oldSourceLabel S κ L first W (sourceFirstDecoder code) (r p))
  let log (p : R) := history ++ [((packet p).1,tup [(packet p).2,List.ofFn p.2],label p)]
  let φ (p : R) := Steane.onRegister place (nativeSourceFixedAttemptKet first next (packet p).1 [] p ψ)
  let density (p : R) := nativeSourceRecordDyad (n := P.n) (log p) (Steane.onRegister e (φ p))
  let blank : Bool × Qubits 9 := (false,fun _ => false)
  let U (p : ScheduledHistoryReport P i) := p.1 ∘ Fin.cast (placeSourceRound_report_length core first₀)
  let V (p : ScheduledHistoryReport P i) := p.2.2 ∘ Fin.cast (placeSourceRound_report_length core next₀)
  let F (u : Qubits first.outW.length) (a : Bool × Qubits 9) (v : Qubits next.outW.length) :=
    if a = blank then density (u,v) else 0
  have hPoint (p : ScheduledHistoryReport P i) : nativeSourceRecordDyad (n := P.n)
      (history ++ [x.publicRecordAt S reference C₀ d κ L modes code clip i p])
      (x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ) = F (U p) p.2.1 (V p) := by
    let log₀ := x.publicRecordAt S reference C₀ d κ L modes code clip i p
    have hRecord : history ++ [log₀] = log (U p,V p) := by
      apply congrArg (fun s => history ++ [s])
      exact (x.publicRecordAt_real S reference C₀ d κ L modes code clip i p W hRequest hReal hKeep hFit).trans
        (nativeRetainedPublicRecord_place core S κ L first₀ next₀ W (sourceFirstDecoder code)
          (seed.keygen,seed.encrypt,p.1) p.2.2).symm
    let guard := p.2.1.1 = false ∧ p.2.1.2 = (fun _ => false)
    have hGuard : guard ↔ p.2.1 = blank := ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩
    let coins := fun j => rspAttemptCoinsAt S κ L bits j x.original
    let req := rspIndexedRequest C₀ d modes coins i.val
    have hReq : req = .prepare W := hRequest
    have hMsg₁ : req.secondMessage = [] := by rw [hReq]; rfl
    have hMsg₀ : rspAttemptFirstPacket req seed = (packet (U p,V p)).1 := by
      rw [hReq]
      unfold packet nativeSourceOriginalPacket
      rfl
    have hPlace : keep i.val = true := hKeep
    have hBranch := x.sparseStep_real S reference right P C₀ d κ L modes code clip anchor i p hReal ψ
    let ket := nativeSourceFixedAttemptKet first next (rspAttemptFirstPacket req seed) req.secondMessage (U p,V p) ψ
    let chart : Fin (nativeSourceWidth P.n k) ↪ Fin (nativeSourceWidth P.n (nativeSparseChartCount keep (i.val+1))) :=
      if h : keep i.val = true then place.trans (finCongr (congrArg (nativeSourceWidth P.n)
        (show k+1 = nativeSparseChartCount keep (i.val+1) by simp [k,nativeSparseChartCount,h]))).toEmbedding
      else (finCongr (congrArg (nativeSourceWidth P.n)
        (show k = nativeSparseChartCount keep (i.val+1) by simp [k,nativeSparseChartCount,h]))).toEmbedding
    have hChart : chart = place.trans e := dif_pos hPlace
    have hStep : x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ =
        if guard then Steane.onRegister chart ket else 0 := hBranch
    change nativeSourceRecordDyad (n := P.n) (history ++ [log₀]) _ = _
    rw [hRecord,hStep]
    by_cases h : p.2.1 = blank
    · rw [if_pos (hGuard.mpr h),hChart,← Steane.onRegister_comp]
      have hKet : ket = nativeSourceFixedAttemptKet first next (packet (U p,V p)).1 [] (U p,V p) ψ :=
        congrArg₂ (fun a b => nativeSourceFixedAttemptKet first next a b (U p,V p) ψ) hMsg₀ hMsg₁
      exact (congrArg (fun t => nativeSourceRecordDyad (n := P.n) (log (U p,V p))
        (Steane.onRegister e (Steane.onRegister place t))) hKet).trans (if_pos h).symm
    · rw [if_neg (fun hG => h (hGuard.mp hG)),nativeSourceRecordDyad_zero]
      exact (if_neg h).symm
  calc
    _ = ∑ p : ScheduledHistoryReport P i, F (U p) p.2.1 (V p) := Finset.sum_congr rfl (fun p _ => hPoint p)
    _ = ∑ u, ∑ a, ∑ v, F u a v := nativeSourceScheduledReplySum i.val core F
    _ = ∑ u, ∑ v, density (u,v) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_eq_single blank]
      · exact if_pos rfl
      · intro a _ ha
        exact if_neg ha
      · simp
    _ = _ := by
      change (∑ u : Qubits first.outW.length, ∑ v : Qubits next.outW.length, density (u,v)) =
        cast (congrArg (NativeSourcePublicState P.n) hRank) (∑ u : Qubits first.outW.length, ∑ v : Qubits next.outW.length,
          nativeSourceRecordDyad (n := P.n) (log (u,v)) (φ (u,v)))
      have h := nativeSourceRecordedDyads_cast_sum hRank log (fun _ => 1) φ
      change (∑ p : Qubits first.outW.length × Qubits next.outW.length, (1 : ℝ) • density p) =
        cast (congrArg (NativeSourcePublicState P.n) hRank)
          (∑ p : Qubits first.outW.length × Qubits next.outW.length, (1 : ℝ) • nativeSourceRecordDyad (n := P.n) (log p) (φ p)) at h
      simpa only [one_smul,Fintype.sum_prod_type] using h

/-- Retype the real retained formula to the common chart shared by all
original advice choices at the same setup. -/
theorem NativeSourceHistoryInputs.sparseRealRetainedDensity_onChart {rounds bits : ℕ}
    (S : QFHEScheme) (reference : Question 9) (right : Bool) (P : Prover)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (x : NativeSourceHistoryInputs rounds modes.length bits)
    (i : Fin rounds) (W : SourceAxisRequest) (keep : ℕ → Bool)
    (hChart : keep = x.retain S C₀ κ L d modes) (hKeep : keep i.val = true)
    (hRequest : rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i.val = .prepare W)
    (hReal : rspIndexedMarkedPolicy C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) x.tape i.val = .real)
    (hFit : let msg := x.message S reference C₀ d κ L modes i false
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip)
    (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth P.n (nativeSparseChartCount keep i.val))) :
    let k := nativeSparseChartCount keep i.val
    let hRank : k+1 = nativeSparseChartCount keep (i.val+1) := by
      have h : keep i.val = true := hKeep
      simp [k,nativeSparseChartCount,h]
    let first := nativeOriginalSourceStep P k i.val false
    let next := nativeOriginalSourceStep P k i.val true
    let seed := rspAttemptCoinsAt S κ L bits i.val x.original
    (∑ p : ScheduledHistoryReport P i, nativeSourceRecordDyad (n := P.n)
      (history ++ [x.publicRecordAt S reference C₀ d κ L modes code clip i p])
      (x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ)) =
      cast (congrArg (NativeSourcePublicState P.n) hRank) (∑ u : Qubits first.outW.length, ∑ v : Qubits next.outW.length,
        let r : SourceRecord S κ L first := (seed.keygen,seed.encrypt,u)
        let packet := nativeSourceOriginalPacket S κ L first (preparationQuestion 9 W) r
        let φ := Steane.onRegister (regularTagInputWire (nativeSourceWidth P.n k))
          (nativeSourceFixedAttemptKet first next packet.1 [] (u,v) ψ)
        let label := preparationBits (oldSourceLabel S κ L first W (sourceFirstDecoder code) r)
        nativeSourceRecordDyad (n := P.n) (history ++ [(packet.1,tup [packet.2,List.ofFn v],label)]) φ) := by
  subst keep
  exact x.sparseRealRetainedDensity_fixedCipher S reference right P C₀ d κ L modes code clip anchor i W hKeep
    hRequest hReal hFit history ψ

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
