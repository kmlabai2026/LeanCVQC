import Theorems.Lem_QSampVerif_NativeSourceMarkedMatrixReply
import Theorems.Lem_QSampVerif_NativeSourceSparseMarkedReplay
import Theorems.Lem_QSampVerif_NativeSourcePlacedPublicRecord
import Theorems.Lem_QSampVerif_NativeSourceSparseProtectedLog
import Theorems.Lem_QSampVerif_NativeSourceRecordedDyadCast

set_option autoImplicit false
set_option maxRecDepth 12500
set_option maxHeartbeats 4500000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] nativeMarkedRoundBranch nativeMarkedSecondLinear nativeSourceOriginalPacket oldSourceLabel

/-- The original reserved response applied to one recorded marked ket. -/
noncomputable def nativeSourceMarkedMatrixRow {n : ℕ} (k : ℕ) (next : RoundStep (nativeSourceWidth n k))
    (anchor : Fin 9) (history : List NativeSourcePublicRecord) (packet : Str × Str)
    (label : Qubits 9) (raw : Qubits next.outW.length) (before : QState (regularTagWidth (nativeSourceWidth n k))) :
    NativeSourcePublicState n (k+1) :=
  let φ := (nativeMarkedSecondLinear next anchor [] raw).toMatrix' *ᵥ before
  nativeSourceRecordDyad (n := n) (k := k+1) (history ++ [(packet.1,tup [packet.2,List.ofFn raw],label)]) φ

/-- One fully measured original marked term conditional on its cipher,
diagnosis axes, continuation bits and both raw replies. -/
noncomputable def nativeSourceMarkedReportRawDensity {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice) (f : SourceDefectFamily)
    (right phase : Bool) (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (a : SourceAxisRequest) (r : SourceRecord S κ L first) (w : Qubits 19) (report label : Qubits 9)
    (raw : Qubits next.outW.length) : NativeSourcePublicState n (k+1) :=
  let input := nativeSourceMarkedReportInput k S κ L first next c f right phase ψ a r w report
  nativeSourceMarkedMatrixRow k next c.anchor history input.1 label raw input.2

theorem nativeSourceMarkedReportDensity_eq_rawSum {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice) (f : SourceDefectFamily)
    (right phase : Bool) (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (a : SourceAxisRequest) (r : SourceRecord S κ L first) (w : Qubits 19) (report label : Qubits 9) :
    nativeSourceMarkedReportDensity k S κ L first next c f right phase history ψ a r w report label =
      ∑ raw : Qubits next.outW.length, nativeSourceMarkedReportRawDensity k S κ L first next c f right phase history ψ a r w report label raw := by
  let input := nativeSourceMarkedReportInput k S κ L first next c f right phase ψ a r w report
  exact nativeRetainedSecondTransform_dyad k next c.anchor history (input.1.1,input.1.2,label) input.2

/-- Saving the original label leaves no probability on a nonblank new
report even after the original reserved reply. -/
theorem nativeSourceMarkedReportRawDensity_saved_zero {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice) (f : SourceDefectFamily)
    (right phase : Bool) (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (a : SourceAxisRequest) (r : SourceRecord S κ L first) (w : Qubits 19) (report label : Qubits 9)
    (raw : Qubits next.outW.length) (hSaved : markedReconstructsLabel (.paired f) = false)
    (hReport : report ≠ fun _ => false) :
    nativeSourceMarkedReportRawDensity k S κ L first next c f right phase history ψ a r w report label raw = 0 := by
  let packet := nativeSourceOriginalPacket S κ L first (preparationQuestion 9 a) r
  let firstKet := response (some first) packet.1 ψ (show Outcome (some first) from r.2.2)
  let decoded := (a,preparationBits (oldSourceLabel S κ L first a c.decode r))
  let good := if right then (sourceDefectPair f.2).2 else (sourceDefectPair f.2).1
  let t : MarkedContinuationSetting := ⟨.paired f,c.axes,w,phase⟩
  let before := resetMarkedReport (n := nativeSourceWidth n k) report
    (runLayered (t.word (nativeSourceWidth n k)) (MarkedKeepLayout.signedBranch next c.anchor decoded true good firstKet))
  have hb : before = 0 := nativeMarkedReset_savedLabel_zero next c.anchor decoded good t f rfl hSaved report hReport firstKet
  let φ := (nativeMarkedSecondLinear next c.anchor [] raw).toMatrix' *ᵥ before
  change Finsupp.single (history ++ [(packet.1,tup [packet.2,List.ofFn raw],label)]) (Matrix.vecMulVec φ (star φ)) = _
  have hφ : φ = 0 := by rw [show φ = (nativeMarkedSecondLinear next c.anchor [] raw).toMatrix' *ᵥ before from rfl,hb,Matrix.mulVec_zero]
  rw [hφ,Matrix.zero_vecMulVec,Finsupp.single_zero]

/-- The selected original marked outcome is exactly the corresponding
normalized marked-window matrix term and record, on its sparse chart. -/
theorem NativeSourceHistoryInputs.sparseMarkedMatrix_record_expanded {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (x : NativeSourceHistoryInputs rounds modes.length bits)
    (i : Fin rounds) (p : ScheduledHistoryReport P i) (W : SourceAxisRequest) (f : SourceDefectFamily)
    (hRequest : rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i = .prepare W)
    (hSub : x.tape.substitution d
      (rspIndexedMarkedKept C₀ modes.length d (fun j => rspAttemptCoinsAt S κ L bits j x.original) i) = .paired f)
    (hFit : let msg := x.message S reference C₀ d κ L modes i false
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip)
    (hKeep : x.retain S C₀ κ L d modes i = true)
    (hGood : p.2.1.1 = (if right then (sourceDefectPair f.2).2 else (sourceDefectPair f.2).1))
    (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth P.n (nativeSparseChartCount (x.retain S C₀ κ L d modes) i.val))) :
    let keep := x.retain S C₀ κ L d modes
    let k := nativeSparseChartCount keep i.val
    let core := nativeSourceLiveCore P.n k
    let first := markedOriginalStep P (2*i.val)
    let second := markedOriginalStep P (2*i.val+1)
    let A := placeSourceRound core first
    let B := placeSourceRound core second
    let u := p.1 ∘ Fin.cast (placeSourceRound_report_length core first)
    let v := p.2.2 ∘ Fin.cast (placeSourceRound_report_length core second)
    let seed := rspAttemptCoinsAt S κ L bits i x.original
    let r : SourceRecord S κ L A := (seed.keygen,seed.encrypt,u)
    let axes := f.1.1.elim W (fun j => independentForcedAxes j (sampleRSPTagAxes bits (x.diagnostic i)))
    let c : NativeSourceChoice := ⟨false,anchor i,W,reference,sourceFirstDecoder code⟩
    let label := if markedReconstructsLabel (.paired f) then p.2.1.2 else
      preparationBits (oldSourceLabel S κ L A axes c.decode r)
    let hRank : k+1 = nativeSparseChartCount keep (i.val+1) := by
      have h : keep i.val = true := hKeep
      simp [k,nativeSparseChartCount,h]
    nativeSourceRecordDyad (n := P.n) (history ++ [x.publicRecordAt S reference C₀ d κ L modes code clip i p])
      (x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ) =
    cast (congrArg (NativeSourcePublicState P.n) hRank)
      (let packet := nativeSourceOriginalPacket S κ L A (preparationQuestion 9 axes) r
       let firstKet := response (some A) packet.1 ψ (show Outcome (some A) from u)
       let t : MarkedContinuationSetting := ⟨.paired f,W,x.twirl i,x.phase i⟩
       let before := resetMarkedReport (n := nativeSourceWidth P.n k) p.2.1.2 (runLayered (t.word (nativeSourceWidth P.n k))
         (MarkedKeepLayout.signedBranch B (anchor i) (axes,preparationBits (oldSourceLabel S κ L A axes c.decode r)) true
           (if right then (sourceDefectPair f.2).2 else (sourceDefectPair f.2).1) firstKet))
       nativeSourceMarkedMatrixRow k B (anchor i) history packet label v before) := by
  intro keep k core first second A B u v seed r axes c label hRank
  let packet := nativeSourceOriginalPacket S κ L A (preparationQuestion 9 axes) r
  let old := preparationBits (oldSourceLabel S κ L A axes (sourceFirstDecoder code) r)
  let t : MarkedContinuationSetting := ⟨.paired f,W,x.twirl i,x.phase i⟩
  let firstKet := response (some A) packet.1 ψ (show Outcome (some A) from u)
  let before := resetMarkedReport (n := nativeSourceWidth P.n k) p.2.1.2 (runLayered (t.word (nativeSourceWidth P.n k))
    (MarkedKeepLayout.signedBranch B (anchor i) (axes,old) true
      (if right then (sourceDefectPair f.2).2 else (sourceDefectPair f.2).1) firstKet))
  let φ := (nativeMarkedSecondLinear B (anchor i) [] v).toMatrix' *ᵥ before
  let coins := fun j => rspAttemptCoinsAt S κ L bits j x.original
  have hChoice : rspIndexedChoice C₀ modes.length d coins i = true := (Bool.and_eq_true_iff.mp hKeep).1
  have hPolicy : rspIndexedMarkedPolicy C₀ d modes coins x.tape i = .paired f := by
    rw [rspIndexedMarkedPolicy,if_pos hChoice]
    exact hSub
  let r₀ : SourceRecord S κ L first := (seed.keygen,seed.encrypt,p.1)
  let packet₀ := nativeSourceOriginalPacket S κ L first (preparationQuestion 9 axes) r₀
  let old₀ := preparationBits (oldSourceLabel S κ L first axes (sourceFirstDecoder code) r₀)
  have hOld : old = old₀ := congrArg preparationBits (oldSourceLabel_place S κ L core first axes (sourceFirstDecoder code) r₀)
  have hLabel : label = (if markedReconstructsLabel (.paired f) then p.2.1.2 else old₀) := by
    change (if markedReconstructsLabel (.paired f) then p.2.1.2 else old) = _
    rw [hOld]
  have hPublic : x.publicRecordAt S reference C₀ d κ L modes code clip i p =
      (packet.1,tup [packet.2,List.ofFn v],label) := by
    have h := x.publicRecordAt_paired S reference C₀ d κ L modes code clip i p W f hRequest hPolicy hKeep hSub hFit
    change x.publicRecordAt S reference C₀ d κ L modes code clip i p =
      (packet₀.1,tup [packet₀.2,List.ofFn p.2.2],if markedReconstructsLabel (.paired f) then p.2.1.2 else old₀) at h
    exact h.trans ((nativeSourceRawPacket_place S κ L core first second (preparationQuestion 9 axes) r₀ p.2.2 label).trans
      (congrArg (fun ℓ => (packet₀.1,tup [packet₀.2,List.ofFn p.2.2],ℓ)) hLabel)).symm
  let e := (finCongr (congrArg (nativeSourceWidth P.n) hRank)).toEmbedding
  let K (good : Bool) := nativeMarkedRoundBranch B (anchor i) (axes,old) true good t [] p.2.1.2 v firstKet
  have hKet : x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ = Steane.onRegister e (K p.2.1.1) :=
    x.sparseStep_marked S reference right P C₀ d κ L modes code clip anchor i p W f hRequest hSub hFit hKeep ψ
  have hMatrix : K (if right then (sourceDefectPair f.2).2 else (sourceDefectPair f.2).1) = φ :=
    (nativeMarkedSecondMatrix_eq_roundBranch B (anchor i) (axes,old) true
      (if right then (sourceDefectPair f.2).2 else (sourceDefectPair f.2).1) t [] p.2.1.2 v firstKet before rfl).symm
  rw [hPublic,hKet,congrArg K hGood,hMatrix]
  unfold nativeSourceMarkedMatrixRow
  exact nativeSourceRecordDyad_cast hRank _ φ

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
