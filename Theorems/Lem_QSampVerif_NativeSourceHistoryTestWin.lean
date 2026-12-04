import Theorems.Lem_QSampVerif_NativeSourceScheduledTestMass
import Theorems.Lem_QSampVerif_NativeSourceHistoryCurrentAverage

set_option autoImplicit false
set_option maxRecDepth 11600
set_option maxHeartbeats 3200000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript HonestSourceEval
open scoped BigOperators Classical

noncomputable def NativeSourceHistoryInputs.tag {rounds bits t : ℕ} {P : Prover} (S : QFHEScheme) (right : Bool)
    (decode : RSPFirstDecoder) (C₀ d κ L clip : ℕ) (modes : List RSPComputationMode)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (p : NativeArenaHistory (ScheduledHistoryReport P) (t+1)) : SourceAttempt :=
  let c := x.counters S right decode C₀ d κ L clip modes p.1
  (rspIndexedMarkedCounterReport decode C₀ d modes (x.coins S κ L) (scheduledHistoryReplies clip p)
    x.tape (scheduledHistoryBad p) (x.expected S right C₀ d κ L modes) t c.keeps.val).attempt c

theorem scheduledHistoryTag_logical {original rounds bits t : ℕ} {P : Prover} (S : QFHEScheme) (right : Bool)
    (decode : RSPFirstDecoder) (C₀ d κ L clip : ℕ) (modes : List RSPComputationMode)
    (seed : Qubits (width original rounds modes.length bits)) (p : NativeArenaHistory (ScheduledHistoryReport P) (t+1)) :
    scheduledHistoryTag S right decode C₀ d κ L bits clip modes seed p =
      (nativeSourceHistoryInputs (original := original) seed).tag S right decode C₀ d κ L clip modes p := rfl

private theorem sourceRequest_test {S : QFHEScheme} {κ L bits : ℕ} (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (t : ℕ) (h : rspIndexedChoice C₀ modes.length d coins t = false) :
    rspIndexedRequest C₀ d modes coins t = .test (sourceTrial (sampleSourceCoins (bits+120) (coins t).test)) := by
  have hChoice : rspChoosePreparation C₀ modes.length d (coins t).keep = false := h
  simp [rspIndexedRequest,rspAttemptRequestAtCount,hChoice]

theorem NativeSourceHistoryInputs.testStep {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ) (anchor : Fin rounds → Fin 9)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (i : Fin rounds) (r : ScheduledHistoryReport P i.val)
    (φ : QState (nativeSourceWidth P.n i.val)) (h : rspIndexedChoice C₀ modes.length d (x.coins S κ L) i.val = false) :
    let core := nativeSourceLiveCore P.n i.val
    let first := markedOriginalStep P (2*i.val)
    let second := markedOriginalStep P (2*i.val+1)
    let coin := x.coins S κ L i.val
    let req := RSPAttemptRequest.test (sourceTrial (sampleSourceCoins (bits+120) coin.test))
    x.step S reference right P C₀ d κ L modes code clip anchor i.val r φ =
      if r.2.1.1 = false ∧ r.2.1.2 = (fun _ => false) then
        Steane.onRegister (regularTagInputWire (nativeSourceWidth P.n i.val))
          (nativeChartResponse core second req.secondMessage (nativeChartResponse core first (rspAttemptFirstPacket req coin) φ r.1) r.2.2) else 0 := by
  intro core first second coin req
  have hReq : rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i.val = req :=
    sourceRequest_test C₀ d modes (x.coins S κ L) i.val h
  have hHalf (b : Bool) : (2*i.val+b.toNat)/2 = i.val := by cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  have hMsg₀ : x.message S reference C₀ d κ L modes i false = rspAttemptFirstPacket req coin := by
    unfold NativeSourceHistoryInputs.message independentMarkedStaticMessage
    have hParity : (2*i.val+false.toNat)%2 = 0 := by simp
    simp only [hHalf,hParity,if_true,hReq]
    rfl
  have hMsg₁ : x.message S reference C₀ d κ L modes i true = req.secondMessage := by
    unfold NativeSourceHistoryInputs.message independentMarkedStaticMessage
    have hParity : ¬(2*i.val+true.toNat)%2 = 0 := by simp
    simp only [hHalf,hParity,if_false,hReq]
  let selected := independentMarkedStaticContinuationSetting C₀ d i.val modes (x.coins S κ L) x.tape (x.twirl i) (x.phase i)
  let decoded : DefectSetting := independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i.val modes x.original x.tape
    (x.diagnostic i) reference code ((List.ofFn r.1).take clip)
  have hPolicy : rspIndexedMarkedPolicy C₀ d modes (x.coins S κ L) x.tape i.val = .real := by simp [rspIndexedMarkedPolicy,h]
  have hCont : selected.policy = .real := hPolicy
  have hActive : markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes (x.coins S κ L) x.tape i.val) 0 = false := by rw [hPolicy]; rfl
  have hUnfold : x.step S reference right P C₀ d κ L modes code clip anchor i.val r φ =
      nativeMarkedRoundBranch (placeSourceRound core second) (anchor i) decoded
        (markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes (x.coins S κ L) x.tape i.val) 0)
        r.2.1.1 selected (x.message S reference C₀ d κ L modes i true) r.2.1.2
        (r.2.2 ∘ Fin.cast (placeSourceRound_report_length core second))
        (nativeChartResponse core first (x.message S reference C₀ d κ L modes i false) φ r.1) := dif_pos i.isLt
  rw [hUnfold,hActive,hMsg₀,hMsg₁,nativeMarkedRoundBranch_of_real _ _ _ _ hCont]
  exact if_congr Iff.rfl (congrArg (Steane.onRegister (regularTagInputWire (nativeSourceWidth P.n i.val)))
    (nativeChartResponse_eq_placedResponse core (nativeSourceLiveCore_strictMono P.n i.val) second _ _ r.2.2).symm) rfl

theorem NativeSourceHistoryInputs.tag_testWin {rounds bits t : ℕ} {P : Prover} (S : QFHEScheme) (right : Bool)
    (decode : RSPFirstDecoder) (C₀ d κ L clip : ℕ) (modes : List RSPComputationMode)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (p : NativeArenaHistory (ScheduledHistoryReport P) (t+1)) :
    let coin := x.coins S κ L t
    let trial := sourceTrial (sampleSourceCoins (bits+120) coin.test)
    x.tag S right decode C₀ d κ L clip modes p = .testWin ↔ rspIndexedChoice C₀ modes.length d (x.coins S κ L) t = false ∧
      trial.acceptsReport (rspAttemptDecode decode (.test trial) coin ((List.ofFn p.2.1).take clip)) ((List.ofFn p.2.2.2).take clip) = true := by
  intro coin trial
  cases h : rspIndexedChoice C₀ modes.length d (x.coins S κ L) t
  · have hReq := sourceRequest_test C₀ d modes (x.coins S κ L) t h
    have hWin : rspIndexedWin decode C₀ d modes (x.coins S κ L) (scheduledHistoryReplies clip p) t =
        trial.acceptsReport (rspAttemptDecode decode (.test trial) coin ((List.ofFn p.2.1).take clip)) ((List.ofFn p.2.2.2).take clip) := by
      unfold rspIndexedWin
      rw [hReq]
      simp only [scheduledHistoryReplies,dif_pos (Nat.lt_succ_self t),nativeArenaHistoryGet]
      rfl
    simp only [tag,rspIndexedMarkedCounterReport,h,Bool.false_eq_true,if_false,true_and,hWin,SourceMarkedReport.attempt]
    split <;> simp_all
  · simp only [tag,rspIndexedMarkedCounterReport,h,if_true,SourceMarkedReport.attempt,Bool.true_eq_false,false_and,iff_false]
    split <;> simp

/-- The next literal test-win mass is a function of the strict prefix
ket and the current original coin block alone. -/
theorem NativeSourceHistoryInputs.testWinMass {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ) (anchor : Fin rounds → Fin 9)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (i : Fin rounds)
    (p : NativeArenaHistory (ScheduledHistoryReport P) i.val) (φ : QState (nativeSourceWidth P.n i.val)) :
    let coin := x.coins S κ L i.val
    let trial := sourceTrial (sampleSourceCoins (bits+120) coin.test)
    (let msg := rspAttemptFirstPacket (.test trial) coin;
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip) →
    trial.second.answerBits ≤ clip →
    (∑ r : ScheduledHistoryReport P i.val,
      if x.tag S right (sourceFirstDecoder code) C₀ d κ L clip modes (p,r) = .testWin then
        bornWeight (x.step S reference right P C₀ d κ L modes code clip anchor i.val r φ) else 0) =
      if rspChoosePreparation C₀ modes.length d coin.keep then 0 else
        nativeTestWinMassAtKeys S κ L (nativeOriginalSourceStep P i.val i.val false) (nativeOriginalSourceStep P i.val i.val true)
          (sourceFirstDecoder code) trial φ coin.keygen coin.encrypt := by
  intro coin trial hFit₀ hFit₁
  cases h : rspIndexedChoice C₀ modes.length d (x.coins S κ L) i.val
  · have hKeep : rspChoosePreparation C₀ modes.length d coin.keep = false := h
    rw [if_neg (by rw [hKeep]; decide)]
    have hChart := nativeTestWinMass_of_recordedStep S P i.val κ L code clip trial coin φ
      (fun r => x.step S reference right P C₀ d κ L modes code clip anchor i.val r φ)
      (fun r => x.testStep S reference right P C₀ d κ L modes code clip anchor i r φ h) hFit₀ hFit₁
    refine Eq.trans (Finset.sum_congr rfl (fun r _ => ?_)) hChart
    exact if_congr (by simpa only [h,true_and] using x.tag_testWin S right (sourceFirstDecoder code) C₀ d κ L clip modes (p,r)) rfl rfl
  · have hKeep : rspChoosePreparation C₀ modes.length d coin.keep = true := h
    rw [if_pos hKeep]
    apply Finset.sum_eq_zero
    intro r _
    exact if_neg (fun he => Bool.noConfusion (h.symm.trans
      ((x.tag_testWin S right (sourceFirstDecoder code) C₀ d κ L clip modes (p,r)).mp he).1))

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
