import Theorems.Lem_QSampVerif_NativeSourceSparseOrdinaryRecord

set_option autoImplicit false
set_option maxRecDepth 12300
set_option maxHeartbeats 4300000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical

/-- A real sparse attempt executes only the original two replies. A
retained real attempt inserts one blank chart in the precise next rank. -/
theorem NativeSourceHistoryInputs.sparseStep_real {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (x : NativeSourceHistoryInputs rounds modes.length bits)
    (i : Fin rounds) (p : ScheduledHistoryReport P i)
    (hReal : rspIndexedMarkedPolicy C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) x.tape i.val = .real)
    (ψ : QState (nativeSourceWidth P.n (nativeSparseChartCount (x.retain S C₀ κ L d modes) i.val))) :
    let keep := x.retain S C₀ κ L d modes
    let k := nativeSparseChartCount keep i.val
    let core := nativeSourceLiveCore P.n k
    let first := markedOriginalStep P (2*i.val)
    let second := markedOriginalStep P (2*i.val+1)
    let A := placeSourceRound core first
    let B := placeSourceRound core second
    let coins := fun j => rspAttemptCoinsAt S κ L bits j x.original
    let request := rspIndexedRequest C₀ d modes coins i.val
    let firstRaw := p.1 ∘ Fin.cast (placeSourceRound_report_length core first)
    let secondRaw := p.2.2 ∘ Fin.cast (placeSourceRound_report_length core second)
    let chart : Fin (nativeSourceWidth P.n k) ↪ Fin (nativeSourceWidth P.n (nativeSparseChartCount keep (i.val+1))) :=
      if h : keep i.val = true then
        (regularTagInputWire (nativeSourceWidth P.n k)).trans (finCongr (congrArg (nativeSourceWidth P.n)
          (show k+1 = nativeSparseChartCount keep (i.val+1) by simp [k,nativeSparseChartCount,h]))).toEmbedding
      else (finCongr (congrArg (nativeSourceWidth P.n)
        (show k = nativeSparseChartCount keep (i.val+1) by simp [k,nativeSparseChartCount,h]))).toEmbedding
    let ket := nativeSourceFixedAttemptKet A B (rspAttemptFirstPacket request (coins i.val)) request.secondMessage (firstRaw,secondRaw) ψ
    x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep i.val p ψ =
      if p.2.1.1 = false ∧ p.2.1.2 = (fun _ => false) then Steane.onRegister chart ket else 0 := by
  intro keep k core first second A B coins request firstRaw secondRaw chart ket
  let msg₀ := x.message S reference C₀ d κ L modes i false
  let msg₁ := x.message S reference C₀ d κ L modes i true
  let afterFirst := nativeChartResponse core first msg₀ ψ p.1
  have hMsg₀ : msg₀ = rspAttemptFirstPacket request (coins i.val) := (x.real_messages S reference C₀ d κ L modes i hReal).1
  have hMsg₁ : msg₁ = request.secondMessage := (x.real_messages S reference C₀ d κ L modes i hReal).2
  have hCore : StrictMono core := nativeSourceLiveCore_strictMono P.n k
  have hFirst : afterFirst = response (some A) (rspAttemptFirstPacket request (coins i.val)) ψ
      (show Outcome (some A) from firstRaw) := by
    change nativeChartResponse core first msg₀ ψ p.1 = _
    rw [hMsg₀]
    exact nativeChartResponse_eq_placedResponse core hCore first _ ψ p.1
  have hSecond : nativeChartResponse core second msg₁ afterFirst p.2.2 = ket := by
    have h : nativeChartResponse core second msg₁ afterFirst p.2.2 =
        response (some B) msg₁ afterFirst (show Outcome (some B) from secondRaw) :=
      nativeChartResponse_eq_placedResponse core hCore second msg₁ afterFirst p.2.2
    rw [h,hMsg₁,hFirst]
    rfl
  by_cases hKeep : keep i.val = true
  · let hRank : k+1 = nativeSparseChartCount keep (i.val+1) := by simp [k,nativeSparseChartCount,hKeep]
    let e := (finCongr (congrArg (nativeSourceWidth P.n) hRank)).toEmbedding
    let selected := independentMarkedStaticContinuationSetting C₀ d i.val modes coins x.tape (x.twirl i) (x.phase i)
    let decoded := independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i.val modes x.original x.tape (x.diagnostic i)
      reference code ((List.ofFn p.1).take clip)
    have hSelected : selected.policy = .real := hReal
    have hActive : markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins x.tape i.val) 0 = false := by rw [hReal]; rfl
    let b := p.2.1.1
    let label := p.2.1.2
    let guard := b = false ∧ label = (fun _ => false)
    simp only [NativeSourceHistoryInputs.sparseStep,dif_pos i.isLt,dif_pos hKeep]
    change Steane.onRegister e (nativeMarkedRoundBranch B (anchor i) decoded
      (markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins x.tape i.val) 0) b selected msg₁ label secondRaw afterFirst) =
      if guard then Steane.onRegister chart ket else 0
    rw [hActive,nativeMarkedRoundBranch_of_real B (anchor i) decoded selected hSelected msg₁ afterFirst b label secondRaw]
    have hChart : chart = (regularTagInputWire (nativeSourceWidth P.n k)).trans e := dif_pos hKeep
    by_cases h : guard
    · rw [if_pos h,if_pos h,Steane.onRegister_comp,hChart,hMsg₁,hFirst]
      rfl
    · rw [if_neg h,if_neg h]
      funext j
      simp [Steane.onRegister]
  · simp only [NativeSourceHistoryInputs.sparseStep,dif_pos i.isLt,dif_neg hKeep]
    let hRank : k = nativeSparseChartCount keep (i.val+1) := by simp [k,nativeSparseChartCount,hKeep]
    let e := (finCongr (congrArg (nativeSourceWidth P.n) hRank)).toEmbedding
    have hChart : chart = e := dif_neg hKeep
    change (if p.2.1.1 = false ∧ p.2.1.2 = (fun _ => false) then Steane.onRegister e
      (nativeChartResponse core second msg₁ afterFirst p.2.2) else 0) = _
    rw [hChart,hSecond]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
