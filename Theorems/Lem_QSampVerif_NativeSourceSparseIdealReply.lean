import Theorems.Lem_QSampVerif_NativeSourceSparseProtectedLog
import Theorems.Lem_QSampVerif_NativeSourceMarkedAuxiliaryAverage
import Theorems.Lem_QSampVerif_NativeSourceIdealFixedCipher
import Theorems.Lem_QSampVerif_NativeSourceOriginalRecordPlacement

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4300000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical Matrix

/-- An unmarked ideal retained call asks the exact fixed reference
question with the genuine original key and encryption randomness. -/
theorem NativeSourceHistoryInputs.ideal_messages {rounds n bits : ℕ} {S : QFHEScheme}
    (reference : Question 9) (C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (i : Fin rounds) (first : RoundStep n)
    (raw : Qubits first.outW.length) (W : SourceAxisRequest)
    (hRequest : rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i = .prepare W)
    (hSub : x.tape.substitution d
      (rspIndexedMarkedKept C₀ modes.length d (fun j => rspAttemptCoinsAt S κ L bits j x.original) i) = .ideal) :
    let seed := rspAttemptCoinsAt S κ L bits i x.original
    x.message S reference C₀ d κ L modes i false =
        (nativeSourceOriginalPacket S κ L first reference (seed.keygen,seed.encrypt,raw)).1 ∧
      x.message S reference C₀ d κ L modes i true = [] := by
  intro seed
  have hlo : (2*i.val+false.toNat)/2 = i.val := by simp
  have hhi : (2*i.val+true.toNat)/2 = i.val := by simp; omega
  have hEven : (2*i.val+false.toNat)%2 = 0 := by simp
  have hOdd : ¬ (2*i.val+true.toNat)%2 = 0 := by simp
  constructor
  · simp only [NativeSourceHistoryInputs.message,independentMarkedStaticMessage,hlo,hEven,if_true,hRequest,hSub]
    unfold independentMarkedFirstPacket
    rw [independentMarkedFirstQuestion_ideal]
    rfl
  · simp only [NativeSourceHistoryInputs.message,independentMarkedStaticMessage,hhi,hOdd,if_false,hRequest,RSPAttemptRequest.secondMessage]

/-- The ideal continuation in a sparse marked history uses the same
reference ket and selected original ideal word in each raw branch. The
inactive G/B report has only its blank value. -/
theorem nativeMarkedRoundBranch_ideal_raw {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (axes : SourceAxisRequest) (w : Qubits 19) (phase good : Bool)
    (label : Qubits 9) (raw : Qubits B.outW.length) (ψ : QState n) :
    let selected : MarkedContinuationSetting := ⟨.ideal,axes,w,phase⟩
    let word := nativeIdealTwirlWord n (phase,nativeTwirlTapePrefix (18 : Fin 19) w) ++
      reconstructionCircuit (retainedLabelLayout n) axes
    nativeMarkedRoundBranch B anchor decoded false good selected [] label raw ψ =
      if good = false then nativeMarkedSecondLinear B anchor [] raw (resetMarkedReport label
        (runLayered word (retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ ψ)))) else 0 := by
  intro selected word
  let after (h : QState (regularTagWidth n)) := nativeMarkedSecondLinear B anchor [] raw
    (resetMarkedReport label (runLayered word h))
  have hWord : selected.word n = word := by
    change nativeMarkedContinuationWord n .ideal axes w phase = _
    simp only [nativeMarkedContinuationWord,nativeMarkedMemoryWord,markedReconstructsLabel,if_true,
      nativeIdealMarkedMemoryWord_eq_nativeIdealTwirlWord,word]
  have hBranch := nativeMarkedRoundBranch_eq_second B anchor decoded false good selected [] label raw ψ
  rw [hBranch,hWord]
  change after (MarkedKeepLayout.signedBranch B anchor decoded false good ψ) = _
  cases good with
  | false =>
    rw [if_pos rfl]
    exact congrArg after (signedBranch_inactive_blank B anchor decoded ψ)
  | true =>
    have hZero : MarkedKeepLayout.signedBranch B anchor decoded false true ψ = 0 := by
      funext y
      simp only [MarkedKeepLayout.signedBranch,Bool.false_eq_true,if_false,if_true,ite_self,Pi.zero_apply]
    have hAfter : after 0 = 0 := by
      unfold after
      rw [show runLayered word (0 : QState (regularTagWidth n)) = 0 from Steane.runLayered_zero word]
      have h : resetMarkedReport label (0 : QState (regularTagWidth n)) = 0 := by
        funext y
        simp [resetMarkedReport,reportSlice]
      rw [h,map_zero]
    rw [if_neg Bool.noConfusion,hZero,hAfter]

attribute [local irreducible] nativeMarkedRoundBranch nativeChartResponse nativeSourceOriginalPacket

/-- Replay an ideal original preparation on the sparse retained chart
with its fixed reference packet and actual original reserved reply. -/
theorem NativeSourceHistoryInputs.sparseStep_ideal {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (x : NativeSourceHistoryInputs rounds modes.length bits)
    (i : Fin rounds) (p : ScheduledHistoryReport P i) (W : SourceAxisRequest)
    (hRequest : rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i = .prepare W)
    (hSub : x.tape.substitution d
      (rspIndexedMarkedKept C₀ modes.length d (fun j => rspAttemptCoinsAt S κ L bits j x.original) i) = .ideal)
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
    let r : SourceRecord S κ L A := (seed.keygen,seed.encrypt,firstRaw)
    let packet := (nativeSourceOriginalPacket S κ L A reference r).1
    let decoded := independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i.val modes x.original x.tape (x.diagnostic i)
      reference code ((List.ofFn p.1).take clip)
    let selected : MarkedContinuationSetting := ⟨.ideal,W,x.twirl i,x.phase i⟩
    let hk : k+1 = nativeSparseChartCount keep (i.val+1) := by simp [k,keep,nativeSparseChartCount,hRetain]
    let place := (finCongr (congrArg (nativeSourceWidth P.n) hk)).toEmbedding
    x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ =
      Steane.onRegister place (nativeMarkedRoundBranch B (anchor i) decoded false p.2.1.1 selected [] p.2.1.2 secondRaw
        (response (some A) packet ψ (show Outcome (some A) from firstRaw))) := by
  intro keep k core first second A B firstRaw secondRaw seed r packet decoded selected hk place
  let coins := fun j => rspAttemptCoinsAt S κ L bits j x.original
  have hKeep : keep i.val = true := hRetain
  have hChoice : rspIndexedChoice C₀ modes.length d coins i.val = true := (Bool.and_eq_true_iff.mp hRetain).1
  have hPolicy : rspIndexedMarkedPolicy C₀ d modes coins x.tape i.val = .ideal := by
    unfold rspIndexedMarkedPolicy
    rw [if_pos hChoice]
    exact hSub
  let t := independentMarkedStaticContinuationSetting C₀ d i.val modes coins x.tape (x.twirl i) (x.phase i)
  have hSelected : t = selected := by
    have hAxes := independentMarkedStaticContinuation_axes C₀ d i.val modes coins x.tape (x.twirl i) (x.phase i) W hRequest
    simp only [t,selected,independentMarkedStaticContinuationSetting] at hAxes ⊢
    rw [hPolicy,hAxes]
  have hActive : markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins x.tape i.val) 0 = false := by
    rw [hPolicy]
    rfl
  have hMsg := x.ideal_messages reference C₀ d κ L modes i first p.1 W hRequest hSub
  let unplaced : SourceRecord S κ L first := (seed.keygen,seed.encrypt,p.1)
  have hPacket : x.message S reference C₀ d κ L modes i false = packet :=
    hMsg.1.trans (congrArg Prod.fst (nativeSourceOriginalPacket_place S κ L core first reference unplaced)).symm
  have hSecond : x.message S reference C₀ d κ L modes i true = [] := hMsg.2
  let incoming := nativeChartResponse core first (x.message S reference C₀ d κ L modes i false) ψ p.1
  let afterFirst := response (some A) packet ψ (show Outcome (some A) from firstRaw)
  have hFirst : incoming = afterFirst := by
    change nativeChartResponse core first (x.message S reference C₀ d κ L modes i false) ψ p.1 = _
    rw [hPacket]
    exact nativeChartResponse_eq_placedResponse core (nativeSourceLiveCore_strictMono P.n k) first packet ψ p.1
  simp only [NativeSourceHistoryInputs.sparseStep,dif_pos i.isLt,dif_pos hKeep]
  let live := markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins x.tape i.val) 0
  let run (args : Bool × MarkedContinuationSetting × Str × QState (nativeSourceWidth P.n k)) :=
    Steane.onRegister place (nativeMarkedRoundBranch B (anchor i) decoded args.1 p.2.1.1 args.2.1 args.2.2.1 p.2.1.2 secondRaw args.2.2.2)
  change run (live,t,x.message S reference C₀ d κ L modes i true,incoming) = run (false,selected,[],afterFirst)
  exact congrArg run (Prod.ext hActive (Prod.ext hSelected (Prod.ext hSecond hFirst)))

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
