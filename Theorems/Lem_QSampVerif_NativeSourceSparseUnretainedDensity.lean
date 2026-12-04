import Theorems.Lem_QSampVerif_NativeSourceSparseOriginalReplies
import Theorems.Lem_QSampVerif_NativeSourcePhysicalRecordsPlacement
import Theorems.Lem_QSampVerif_NativeSourceScheduledReplySum
import Theorems.Lem_QSampVerif_NativeSourceRecordedDyadCast

set_option autoImplicit false
set_option maxRecDepth 12200
set_option maxHeartbeats 4200000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical BigOperators Matrix

attribute [local irreducible] nativeSourceFixedAttemptKet nativeSourceOriginalPacket oldSourceLabel

/-- Sum the two original raw replies at a fixed unretained attempt with
the actual source test vote, zero auxiliary report, and fixed cipher. -/
theorem NativeSourceHistoryInputs.sparseUnretainedDensity_fixedCipher {rounds bits : ℕ}
    (S : QFHEScheme) (reference : Question 9) (right : Bool) (P : Prover)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (x : NativeSourceHistoryInputs rounds modes.length bits)
    (i : Fin rounds) (hKeep : x.retain S C₀ κ L d modes i.val = false)
    (hFit : let msg := x.message S reference C₀ d κ L modes i false
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip)
    (hSecond : match rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i.val with
      | .test trial => trial.second.answerBits ≤ clip
      | .prepare _ => True)
    (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth P.n (nativeSparseChartCount (x.retain S C₀ κ L d modes) i.val))) :
    let keep := x.retain S C₀ κ L d modes
    let k := nativeSparseChartCount keep i.val
    let hRank : k = nativeSparseChartCount keep (i.val+1) := by
      have h : keep i.val = false := hKeep
      simp [k,nativeSparseChartCount,h]
    let first := nativeOriginalSourceStep P k i.val false
    let next := nativeOriginalSourceStep P k i.val true
    let coins := fun j => rspAttemptCoinsAt S κ L bits j x.original
    let req := rspIndexedRequest C₀ d modes coins i.val
    let seed := coins i.val
    (∑ p : ScheduledHistoryReport P i, nativeSourceRecordDyad (n := P.n)
      (history ++ [x.publicRecordAt S reference C₀ d κ L modes code clip i p])
      (x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ)) =
      cast (congrArg (NativeSourcePublicState P.n) hRank) (∑ u : Qubits first.outW.length, ∑ v : Qubits next.outW.length,
        let p := nativeUnretainedPublicRecord S κ L first next (sourceFirstDecoder code) req ((seed.keygen,seed.encrypt,u),v)
        let φ := nativeSourceFixedAttemptKet first next (rspAttemptFirstPacket req seed) req.secondMessage (u,v) ψ
        nativeSourceRecordDyad (n := P.n) (history ++ [p]) φ) := by
  intro keep k hRank first next coins req seed
  let core := nativeSourceLiveCore P.n k
  let first₀ := markedOriginalStep P (2*i.val)
  let next₀ := markedOriginalStep P (2*i.val+1)
  let e := (finCongr (congrArg (nativeSourceWidth P.n) hRank)).toEmbedding
  let h₀ : rspIndexedMarkedPolicy C₀ d modes coins x.tape i.val = .real :=
    x.retain_false_policy S C₀ κ L d modes i.val (fun eq => Bool.noConfusion (hKeep.symm.trans eq))
  let R := Qubits first.outW.length × Qubits next.outW.length
  let log (p : R) := history ++ [nativeUnretainedPublicRecord S κ L first next (sourceFirstDecoder code) req ((seed.keygen,seed.encrypt,p.1),p.2)]
  let φ (p : R) := nativeSourceFixedAttemptKet first next (rspAttemptFirstPacket req seed) req.secondMessage p ψ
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
      apply congrArg (fun r => history ++ [r])
      exact (x.publicRecordAt_unretained S reference C₀ d κ L modes code clip i p hKeep hFit hSecond).trans
        (nativeUnretainedPublicRecord_place core S κ L first₀ next₀ (sourceFirstDecoder code) req ((seed.keygen,seed.encrypt,p.1),p.2.2)).symm
    let guard := p.2.1.1 = false ∧ p.2.1.2 = (fun _ => false)
    have hGuard : guard ↔ p.2.1 = blank := ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩
    have hStep : x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ =
        if guard then Steane.onRegister e (φ (U p,V p)) else 0 :=
      (x.sparseStep_real S reference right P C₀ d κ L modes code clip anchor i p h₀ ψ).trans
        (congrArg (fun E => if guard then Steane.onRegister E (φ (U p,V p)) else 0) (dif_neg (by simp [hKeep])))
    change nativeSourceRecordDyad (n := P.n) (history ++ [log₀]) _ = _
    rw [hStep,hRecord]
    by_cases h : p.2.1 = blank
    · exact congrArg (nativeSourceRecordDyad (n := P.n) (log (U p,V p))) (if_pos (hGuard.mpr h)) |>.trans (if_pos h).symm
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

/-- This fixed-cipher local formula also holds on the common sparse
chart shared by all original cipher choices for the same setup. -/
theorem NativeSourceHistoryInputs.sparseUnretainedDensity_onChart {rounds bits : ℕ}
    (S : QFHEScheme) (reference : Question 9) (right : Bool) (P : Prover)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (x : NativeSourceHistoryInputs rounds modes.length bits)
    (i : Fin rounds) (keep : ℕ → Bool) (hChart : keep = x.retain S C₀ κ L d modes) (hKeep : keep i.val = false)
    (hFit : let msg := x.message S reference C₀ d κ L modes i false
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip)
    (hSecond : match rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i.val with
      | .test trial => trial.second.answerBits ≤ clip
      | .prepare _ => True)
    (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth P.n (nativeSparseChartCount keep i.val))) :
    let k := nativeSparseChartCount keep i.val
    let hRank : k = nativeSparseChartCount keep (i.val+1) := by simp [k,nativeSparseChartCount,hKeep]
    let first := nativeOriginalSourceStep P k i.val false
    let next := nativeOriginalSourceStep P k i.val true
    let coins := fun j => rspAttemptCoinsAt S κ L bits j x.original
    let req := rspIndexedRequest C₀ d modes coins i.val
    let seed := coins i.val
    (∑ p : ScheduledHistoryReport P i, nativeSourceRecordDyad (n := P.n)
      (history ++ [x.publicRecordAt S reference C₀ d κ L modes code clip i p])
      (x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ)) =
      cast (congrArg (NativeSourcePublicState P.n) hRank) (∑ u : Qubits first.outW.length, ∑ v : Qubits next.outW.length,
        let p := nativeUnretainedPublicRecord S κ L first next (sourceFirstDecoder code) req ((seed.keygen,seed.encrypt,u),v)
        let φ := nativeSourceFixedAttemptKet first next (rspAttemptFirstPacket req seed) req.secondMessage (u,v) ψ
        nativeSourceRecordDyad (n := P.n) (history ++ [p]) φ) := by
  subst keep
  exact x.sparseUnretainedDensity_fixedCipher S reference right P C₀ d κ L modes code clip anchor i hKeep hFit hSecond history ψ

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
