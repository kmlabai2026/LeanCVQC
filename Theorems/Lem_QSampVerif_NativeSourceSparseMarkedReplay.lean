import Theorems.Lem_QSampVerif_NativeSourceOriginalRecordPlacement
import Theorems.Lem_QSampVerif_NativeSourceSparseReplay

set_option autoImplicit false
set_option maxRecDepth 12500
set_option maxHeartbeats 4450000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical

attribute [local irreducible] nativeMarkedRoundBranch nativeChartResponse nativeSourceOriginalPacket oldSourceLabel

/-- On a marked retained attempt, replay the exact original raw branch
directly on its retained chart using the equation for the indexed source
record and the original reserved empty-message response. -/
theorem NativeSourceHistoryInputs.sparseStep_marked {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (x : NativeSourceHistoryInputs rounds modes.length bits)
    (i : Fin rounds) (p : ScheduledHistoryReport P i) (W : SourceAxisRequest) (f : SourceDefectFamily)
    (hRequest : rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i = .prepare W)
    (hSub : x.tape.substitution d
      (rspIndexedMarkedKept C₀ modes.length d (fun j => rspAttemptCoinsAt S κ L bits j x.original) i) = .paired f)
    (hFit : let msg := x.message S reference C₀ d κ L modes i false
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip)
    (hRetain : x.retain S C₀ κ L d modes i = true)
    (ψ : QState (nativeSourceWidth P.n (nativeSparseChartCount (x.retain S C₀ κ L d modes) i.val))) :
    let keep := x.retain S C₀ κ L d modes
    let k := nativeSparseChartCount keep i.val
    let core := nativeSourceLiveCore P.n k
    let first := markedOriginalStep P (2*i.val)
    let second := markedOriginalStep P (2*i.val+1)
    let A := placeSourceRound core first
    let B := placeSourceRound core second
    let firstRaw := p.1 ∘ Fin.cast (placeSourceRound_report_length core first)
    let secondRaw := p.2.2 ∘ Fin.cast (placeSourceRound_report_length core second)
    let seed := rspAttemptCoinsAt S κ L bits i x.original
    let record : SourceRecord S κ L A := (seed.keygen,seed.encrypt,firstRaw)
    let axes := f.1.1.elim W (fun j => independentForcedAxes j (sampleRSPTagAxes bits (x.diagnostic i)))
    let packet := (nativeSourceOriginalPacket S κ L A (preparationQuestion 9 axes) record).1
    let decoded := (axes,preparationBits (oldSourceLabel S κ L A axes (sourceFirstDecoder code) record))
    let continuation : MarkedContinuationSetting := ⟨.paired f,W,x.twirl i,x.phase i⟩
    let hk : k+1 = nativeSparseChartCount keep (i.val+1) := by simp [k,keep,nativeSparseChartCount,hRetain]
    let place := (finCongr (congrArg (nativeSourceWidth P.n) hk)).toEmbedding
    x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ =
      Steane.onRegister place (nativeMarkedRoundBranch B (anchor i) decoded true p.2.1.1 continuation [] p.2.1.2 secondRaw
        (response (some A) packet ψ (show Outcome (some A) from firstRaw))) := by
  intro keep k core first second A B firstRaw secondRaw seed record axes packet decoded continuation hk place
  let coins := fun j => rspAttemptCoinsAt S κ L bits j x.original
  have hChoice : rspIndexedChoice C₀ modes.length d coins i.val = true := (Bool.and_eq_true_iff.mp hRetain).1
  have hPolicy : rspIndexedMarkedPolicy C₀ d modes coins x.tape i.val = .paired f := by
    unfold rspIndexedMarkedPolicy
    rw [if_pos hChoice]
    exact hSub
  have hCont : independentMarkedStaticContinuationSetting C₀ d i.val modes coins x.tape (x.twirl i) (x.phase i) = continuation := by
    have hAxes := independentMarkedStaticContinuation_axes C₀ d i.val modes coins x.tape (x.twirl i) (x.phase i) W hRequest
    simp only [independentMarkedStaticContinuationSetting] at hAxes ⊢
    rw [hPolicy,hAxes]
  let unplaced : SourceRecord S κ L first := (seed.keygen,seed.encrypt,p.1)
  have hPacket : x.message S reference C₀ d κ L modes i false = packet := by
    have h := x.marked_messages reference C₀ d κ L modes i first p.1 W f hRequest hSub
    exact h.1.trans (congrArg Prod.fst (nativeSourceOriginalPacket_place S κ L core first (preparationQuestion 9 axes) unplaced)).symm
  have hSecond : x.message S reference C₀ d κ L modes i true = [] :=
    (x.marked_messages reference C₀ d κ L modes i first p.1 W f hRequest hSub).2
  let physicalDiagnosis := independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i.val modes x.original x.tape
    (x.diagnostic i) reference code ((List.ofFn p.1).take clip)
  have hDecode : physicalDiagnosis = decoded :=
    (x.marked_diagnosis reference C₀ d κ L modes i first p.1 W f code clip hRequest hSub hFit).trans
      (congrArg (fun lab => (axes,preparationBits lab)) (oldSourceLabel_place S κ L core first axes (sourceFirstDecoder code) unplaced)).symm
  let incoming := nativeChartResponse core first (x.message S reference C₀ d κ L modes i false) ψ p.1
  let afterFirst := response (some A) packet ψ (show Outcome (some A) from firstRaw)
  have hFirst : incoming = afterFirst := by
    change nativeChartResponse core first (x.message S reference C₀ d κ L modes i false) ψ p.1 = _
    rw [hPacket]
    exact nativeChartResponse_eq_placedResponse core (nativeSourceLiveCore_strictMono P.n k) first packet ψ p.1
  have hKeep : keep i.val = true := hRetain
  simp only [NativeSourceHistoryInputs.sparseStep,dif_pos i.isLt,dif_pos hKeep]
  let run (args : DefectSetting × Bool × MarkedContinuationSetting × Str × QState (nativeSourceWidth P.n k)) :=
    Steane.onRegister place (nativeMarkedRoundBranch B (anchor i) args.1 args.2.1 p.2.1.1 args.2.2.1
      args.2.2.2.1 p.2.1.2 secondRaw args.2.2.2.2)
  let live := markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins x.tape i.val) 0
  have hLive : live = true := by rw [show live = markedPolicyRecord right _ 0 from rfl,hPolicy]; rfl
  let t := independentMarkedStaticContinuationSetting C₀ d i.val modes coins x.tape (x.twirl i) (x.phase i)
  change run (physicalDiagnosis,live,t,x.message S reference C₀ d κ L modes i true,incoming) =
    run (decoded,true,continuation,[],afterFirst)
  exact congrArg run (Prod.ext hDecode (Prod.ext hLive (Prod.ext hCont (Prod.ext hSecond hFirst))))

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
