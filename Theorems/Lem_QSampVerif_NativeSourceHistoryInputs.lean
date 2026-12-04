import Theorems.Lem_QSampVerif_NativeSourceScheduledKetCausality
import Theorems.Lem_QSampVerif_NativeSourceScheduledCounterReadPath

set_option autoImplicit false
set_option maxRecDepth 9300
set_option maxHeartbeats 2200000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript

/-- The original private inputs read by the scheduled source, including
the independent per-attempt diagnosis and continuation coins. -/
structure NativeSourceHistoryInputs (rounds K bits : ℕ) where
  original : Str
  tape : RSPMarkedTape K
  diagnostic : Fin rounds → Qubits (tagSampleBits bits)
  twirl : Fin rounds → Qubits 19
  phase : Fin rounds → Bool

noncomputable def nativeSourceHistoryInputs {original rounds K bits : ℕ}
    (seed : Qubits (width original rounds K bits)) : NativeSourceHistoryInputs rounds K bits where
  original := List.ofFn (seed ∘ originalCoins original rounds K bits)
  tape := (tapeLayout original rounds K bits).read seed
  diagnostic i := seed ∘ diagnosisCoins original rounds K bits i
  twirl i := seed ∘ twirlCoins original rounds K bits i
  phase i := seed (phaseCoin original rounds K bits i)

def NativeSourceHistoryInputs.message {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (x : NativeSourceHistoryInputs rounds modes.length bits)
    (i : Fin rounds) (b : Bool) : Str :=
  independentMarkedStaticMessage S κ L bits C₀ d (2*i.val+b.toNat) modes x.original reference x.tape (x.diagnostic i)

noncomputable def NativeSourceHistoryInputs.step {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ) (anchor : Fin rounds → Fin 9)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (j : ℕ) (p : ScheduledHistoryReport P j)
    (ψ : QState (nativeSourceWidth P.n j)) : QState (nativeSourceWidth P.n (j+1)) :=
  if hj : j < rounds then
    let i : Fin rounds := ⟨j,hj⟩
    let first := markedOriginalStep P (2*j)
    let second := markedOriginalStep P (2*j+1)
    let core := nativeSourceLiveCore P.n j
    let coins := fun k => rspAttemptCoinsAt S κ L bits k x.original
    let decoded := independentMarkedStaticDiagnosisSetting S κ L bits C₀ d j modes x.original x.tape (x.diagnostic i) reference code
      ((List.ofFn p.1).take clip)
    let selected := independentMarkedStaticContinuationSetting C₀ d j modes coins x.tape (x.twirl i) (x.phase i)
    let active := markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins x.tape j) 0
    nativeMarkedRoundBranch (placeSourceRound core second) (anchor i) decoded active p.2.1.1 selected
      (x.message S reference C₀ d κ L modes i true) p.2.1.2 (p.2.2 ∘ Fin.cast (placeSourceRound_report_length core second))
      (nativeChartResponse core first (x.message S reference C₀ d κ L modes i false) ψ p.1)
  else 0

theorem scheduledHistoryKetStep_logical {original rounds : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ) (anchor : Fin rounds → Fin 9)
    (x : Qubits (width original rounds modes.length bits)) :
    scheduledHistoryKetStep (original := original) S reference right P bits C₀ d κ L modes code clip anchor
      (scheduledHistoryMessage S reference bits C₀ d κ L modes x) x =
    (nativeSourceHistoryInputs (original := original) x).step S reference right P C₀ d κ L modes code clip anchor := rfl

noncomputable def NativeSourceHistoryInputs.expected {rounds bits : ℕ} (S : QFHEScheme) (right : Bool) (C₀ d κ L : ℕ)
    (modes : List RSPComputationMode) (x : NativeSourceHistoryInputs rounds modes.length bits) (j : ℕ) : Bool :=
  if _ : j < rounds then markedPolicyRecord right
    (rspIndexedMarkedPolicy C₀ d modes (fun i => rspAttemptCoinsAt S κ L bits i x.original) x.tape j) 2 else false

noncomputable def NativeSourceHistoryInputs.counters {rounds bits t : ℕ} {P : Prover} (S : QFHEScheme) (right : Bool)
    (decode : RSPFirstDecoder) (C₀ d κ L clip : ℕ) (modes : List RSPComputationMode)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (p : NativeArenaHistory (ScheduledHistoryReport P) t) :
    SourceCounters t modes.length d :=
  rspIndexedMarkedCounters decode C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original)
    (scheduledHistoryReplies clip p) x.tape (scheduledHistoryBad p) (x.expected S right C₀ d κ L modes) t

theorem scheduledHistoryCounters_logical {original rounds t : ℕ} {P : Prover} (S : QFHEScheme) (right : Bool)
    (decode : RSPFirstDecoder) (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode)
    (x : Qubits (width original rounds modes.length bits)) (p : NativeArenaHistory (ScheduledHistoryReport P) t) :
    scheduledHistoryCounters S right decode C₀ d κ L bits clip modes x p =
      (nativeSourceHistoryInputs (original := original) x).counters S right decode C₀ d κ L clip modes p := rfl

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
