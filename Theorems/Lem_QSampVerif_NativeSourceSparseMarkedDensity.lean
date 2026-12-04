import Theorems.Lem_QSampVerif_NativeSourceSparseMarkedMatrix
import Theorems.Lem_QSampVerif_NativeSourceSparseSelectedMass
import Theorems.Lem_QSampVerif_NativeSourceMarkedReportSum

set_option autoImplicit false
set_option maxRecDepth 12900
set_option maxHeartbeats 4800000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical BigOperators Matrix

attribute [local irreducible] nativeSourceMarkedReportRawDensity nativeSourceMarkedReportDensity
  nativeSourceOriginalPacket nativeMarkedRoundBranch nativeMarkedSecondLinear nativeSourceRecordDyad
  NativeSourceHistoryInputs.sparseStep NativeSourceHistoryInputs.publicRecordAt oldSourceLabel
  nativeSourceMarkedMatrixRow

/-- The positive marked original slot with fixed private advice sums
its exact reserved raw-reply densities. A saved label keeps only the
blank replacement report. -/
theorem NativeSourceHistoryInputs.sparseMarkedDensity_fixedAdvice {rounds bits : ℕ}
    (S : QFHEScheme) (reference : Question 9) (right : Bool) (P : Prover)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (x : NativeSourceHistoryInputs rounds modes.length bits)
    (i : Fin rounds) (W : SourceAxisRequest) (f : SourceDefectFamily)
    (hRequest : rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i = .prepare W)
    (hSub : x.tape.substitution d
      (rspIndexedMarkedKept C₀ modes.length d (fun j => rspAttemptCoinsAt S κ L bits j x.original) i) = .paired f)
    (hFit : let msg := x.message S reference C₀ d κ L modes i false
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip)
    (hKeep : x.retain S C₀ κ L d modes i.val = true) (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth P.n (nativeSparseChartCount (x.retain S C₀ κ L d modes) i.val))) :
    let keep := x.retain S C₀ κ L d modes
    let k := nativeSparseChartCount keep i.val
    let hrank : k+1 = nativeSparseChartCount keep (i.val+1) := by
      have h : keep i.val = true := hKeep
      simp [k,nativeSparseChartCount,h]
    let first := nativeOriginalSourceStep P k i.val false
    let next := nativeOriginalSourceStep P k i.val true
    let seed := rspAttemptCoinsAt S κ L bits i.val x.original
    let a := f.1.1.elim W (fun j => independentForcedAxes j (sampleRSPTagAxes bits (x.diagnostic i)))
    let c : NativeSourceChoice := ⟨false,anchor i,W,reference,sourceFirstDecoder code⟩
    let good := if right then (sourceDefectPair f.2).2 else (sourceDefectPair f.2).1
    let report (u : Qubits first.outW.length) := nativeSourceMarkedReportDensity k S κ L first next c f right (x.phase i) history ψ
      a (seed.keygen,seed.encrypt,u) (x.twirl i)
    let old (u : Qubits first.outW.length) := preparationBits (oldSourceLabel S κ L first a c.decode (seed.keygen,seed.encrypt,u))
    (∑ p : ScheduledHistoryReport P i, if p.2.1.1 = good then nativeSourceRecordDyad (n := P.n)
      (history ++ [x.publicRecordAt S reference C₀ d κ L modes code clip i p])
      (x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ) else 0) =
      cast (congrArg (NativeSourcePublicState P.n) hrank) (∑ u : Qubits first.outW.length,
        if markedReconstructsLabel (.paired f) then ∑ label : Qubits 9, report u label label else report u (fun _ => false) (old u)) := by
  intro keep k hrank first next seed a c good report old
  let core := nativeSourceLiveCore P.n k
  let first₀ := markedOriginalStep P (2*i.val)
  let next₀ := markedOriginalStep P (2*i.val+1)
  let U (p : ScheduledHistoryReport P i) := p.1 ∘ Fin.cast (placeSourceRound_report_length core first₀)
  let V (p : ScheduledHistoryReport P i) := p.2.2 ∘ Fin.cast (placeSourceRound_report_length core next₀)
  let transport := cast (congrArg (NativeSourcePublicState P.n) hrank)
  let selected (u : Qubits first.outW.length) (v : Qubits 9) := if markedReconstructsLabel (.paired f) then v else old u
  let D (u : Qubits first.outW.length) (v : Qubits 9) (z : Qubits next.outW.length) :=
    let r : SourceRecord S κ L first := (seed.keygen,seed.encrypt,u)
    let packet := nativeSourceOriginalPacket S κ L first (preparationQuestion 9 a) r
    let firstKet := response (some first) packet.1 ψ (show Outcome (some first) from u)
    let t : MarkedContinuationSetting := ⟨.paired f,W,x.twirl i,x.phase i⟩
    let before := resetMarkedReport (n := nativeSourceWidth P.n k) v (runLayered (t.word (nativeSourceWidth P.n k))
      (MarkedKeepLayout.signedBranch next (anchor i) (a,old u) true good firstKet))
    nativeSourceMarkedMatrixRow k next (anchor i) history packet (selected u v) z before
  have hRawDensity (u : Qubits first.outW.length) (v : Qubits 9) (z : Qubits next.outW.length) :
      D u v z = nativeSourceMarkedReportRawDensity k S κ L first next c f right (x.phase i) history ψ
        a (seed.keygen,seed.encrypt,u) (x.twirl i) v (selected u v) z := by
    unfold D nativeSourceMarkedReportRawDensity nativeSourceMarkedReportInput
    rfl
  let F (u : Qubits first.outW.length) (vb : Bool × Qubits 9) (z : Qubits next.outW.length) :=
    if vb.1 = good then transport (D u vb.2 z) else 0
  have hPoint (p : ScheduledHistoryReport P i) :
      (if p.2.1.1 = good then nativeSourceRecordDyad (n := P.n)
        (history ++ [x.publicRecordAt S reference C₀ d κ L modes code clip i p])
        (x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ) else 0) =
      F (U p) p.2.1 (V p) := by
    by_cases h : p.2.1.1 = good
    · simp only [F,if_pos h]
      exact x.sparseMarkedMatrix_record_expanded S reference right P C₀ d κ L modes code clip anchor i p W f hRequest hSub hFit hKeep h history ψ
    · simp only [F,if_neg h]
  have hReport (u : Qubits first.outW.length) (v : Qubits 9) : (∑ z : Qubits next.outW.length, D u v z) = report u v (selected u v) :=
    (Finset.sum_congr rfl fun z _ => hRawDensity u v z).trans
      (nativeSourceMarkedReportDensity_eq_rawSum k S κ L first next c f right (x.phase i) history ψ
        a (seed.keygen,seed.encrypt,u) (x.twirl i) v (selected u v)).symm
  calc
    _ = ∑ p : ScheduledHistoryReport P i, F (U p) p.2.1 (V p) := Finset.sum_congr rfl (fun p _ => hPoint p)
    _ = ∑ u, ∑ vb, ∑ z, F u vb z := nativeSourceScheduledReplySum i.val core F
    _ = _ := by
      have hZero (hb : markedReconstructsLabel (.paired f) = false) (u v z) (hv : v ≠ fun _ => false) :
          D u v z = 0 :=
        (hRawDensity u v z).trans (nativeSourceMarkedReportRawDensity_saved_zero k S κ L first next c f right (x.phase i)
          history ψ a (seed.keygen,seed.encrypt,u) (x.twirl i) v (selected u v) z hb hv)
      have he := nativeSourceMarkedReportSum hrank good (markedReconstructsLabel (.paired f)) D
        (fun u v => report u v (selected u v)) hReport hZero
      refine he.trans ?_
      apply congrArg transport
      apply Finset.sum_congr rfl
      intro u _
      by_cases hb : markedReconstructsLabel (.paired f) = true
      · rw [if_pos hb,if_pos hb]
        exact Finset.sum_congr rfl fun v _ => congrArg (report u v) (if_pos hb)
      · rw [if_neg hb,if_neg hb]
        exact congrArg (report u (fun _ => false)) (if_neg hb)

/-- Run the same marked fixed-advice channel on the common sparse chart
shared by every advice choice for the original setup. -/
theorem NativeSourceHistoryInputs.sparseMarkedDensity_onChart {rounds bits : ℕ}
    (S : QFHEScheme) (reference : Question 9) (right : Bool) (P : Prover)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (x : NativeSourceHistoryInputs rounds modes.length bits)
    (i : Fin rounds) (W : SourceAxisRequest) (f : SourceDefectFamily)
    (hRequest : rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i = .prepare W)
    (hSub : x.tape.substitution d
      (rspIndexedMarkedKept C₀ modes.length d (fun j => rspAttemptCoinsAt S κ L bits j x.original) i) = .paired f)
    (hFit : let msg := x.message S reference C₀ d κ L modes i false
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip)
    (keep : ℕ → Bool) (hChart : keep = x.retain S C₀ κ L d modes) (hKeep : keep i.val = true)
    (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth P.n (nativeSparseChartCount keep i.val))) :
    let k := nativeSparseChartCount keep i.val
    let hrank : k+1 = nativeSparseChartCount keep (i.val+1) := by
      have h : keep i.val = true := hKeep
      simp [k,nativeSparseChartCount,h]
    let first := nativeOriginalSourceStep P k i.val false
    let next := nativeOriginalSourceStep P k i.val true
    let seed := rspAttemptCoinsAt S κ L bits i.val x.original
    let a := f.1.1.elim W (fun j => independentForcedAxes j (sampleRSPTagAxes bits (x.diagnostic i)))
    let c : NativeSourceChoice := ⟨false,anchor i,W,reference,sourceFirstDecoder code⟩
    let good := if right then (sourceDefectPair f.2).2 else (sourceDefectPair f.2).1
    let report (u : Qubits first.outW.length) := nativeSourceMarkedReportDensity k S κ L first next c f right (x.phase i) history ψ
      a (seed.keygen,seed.encrypt,u) (x.twirl i)
    let old (u : Qubits first.outW.length) := preparationBits (oldSourceLabel S κ L first a c.decode (seed.keygen,seed.encrypt,u))
    (∑ p : ScheduledHistoryReport P i, if p.2.1.1 = good then nativeSourceRecordDyad (n := P.n)
      (history ++ [x.publicRecordAt S reference C₀ d κ L modes code clip i p])
      (x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ) else 0) =
      cast (congrArg (NativeSourcePublicState P.n) hrank) (∑ u : Qubits first.outW.length,
        if markedReconstructsLabel (.paired f) then ∑ label : Qubits 9, report u label label else report u (fun _ => false) (old u)) := by
  subst keep
  exact x.sparseMarkedDensity_fixedAdvice S reference right P C₀ d κ L modes code clip anchor i W f
    hRequest hSub hFit hKeep history ψ

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
