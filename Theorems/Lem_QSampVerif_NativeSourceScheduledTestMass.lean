import Theorems.Lem_QSampVerif_NativeSourceHistoryInputs
import Theorems.Lem_QSampVerif_NativeSourceTestCoinAverage
import Theorems.Lem_QSampVerif_RSPMarkedClippedReplay

set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 2450000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript HonestSourceEval
open scoped BigOperators Classical

private theorem firstTestPacket {S : QFHEScheme} {κ L bits : ℕ} (trial : Trial 9)
    (reference : Question 9) (policy : SourceSubstitution SourceDefectFamily)
    (fresh : Fin 8 → Axis) (coins : RSPAttemptCoins S κ L bits) :
    independentMarkedFirstPacket (.test trial) reference policy fresh coins = rspAttemptFirstPacket (.test trial) coins := rfl

/-- The messages for an original test are its literal encrypted first
question and literal second question, on every saved tape assignment. -/
theorem scheduledHistoryMessage_test {original rounds : ℕ} (S : QFHEScheme) (reference : Question 9)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (seed : Qubits (width original rounds modes.length bits))
    (i : Fin rounds) (trial : Trial 9)
    (hTest : rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j
      (List.ofFn (seed ∘ originalCoins original rounds modes.length bits))) i.val = .test trial) :
    let coins := rspAttemptCoinsAt S κ L bits i.val (List.ofFn (seed ∘ originalCoins original rounds modes.length bits))
    scheduledHistoryMessage S reference bits C₀ d κ L modes seed i false = rspAttemptFirstPacket (.test trial) coins ∧
      scheduledHistoryMessage S reference bits C₀ d κ L modes seed i true = (RSPAttemptRequest.test trial).secondMessage := by
  intro coins
  unfold scheduledHistoryMessage independentMarkedStaticMessage
  have hEven : (2*i.val+false.toNat)/2 = i.val := by simp
  have hOdd : (2*i.val+true.toNat)/2 = i.val := by simp only [Bool.toNat_true]; omega
  have h₀ : (2*i.val+false.toNat)%2 = 0 := by simp
  have h₁ : ¬(2*i.val+true.toNat)%2 = 0 := by simp
  simp only [hEven,hOdd,h₀,h₁,if_true,if_false,hTest,firstTestPacket,coins,and_self]

private theorem castReply_word {a b : ℕ} (h : b = a) (raw : Qubits a) : List.ofFn (raw ∘ Fin.cast h) = List.ofFn raw := by
  subst b
  rfl

private theorem chartTestWin_eq_keys {n k bits : ℕ} (S : QFHEScheme) (κ L cap : ℕ)
    (core : Fin n ↪ Fin k) (hCore : StrictMono core) (first second : RoundStep n) (code : Str)
    (trial : Trial 9) (coin : RSPAttemptCoins S κ L bits) (φ : QState k)
    (hFirst : let msg := rspAttemptFirstPacket (.test trial) coin
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ cap)
    (hSecond : trial.second.answerBits ≤ cap) :
    let req := RSPAttemptRequest.test trial
    (∑ u : Qubits first.outW.length, ∑ v : Qubits second.outW.length,
      if trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder code) req coin ((List.ofFn u).take cap))
        ((List.ofFn v).take cap) then bornWeight (nativeChartResponse core second req.secondMessage
          (nativeChartResponse core first (rspAttemptFirstPacket req coin) φ u) v) else 0) =
      nativeTestWinMassAtKeys S κ L (placeSourceRound core first) (placeSourceRound core second)
        (sourceFirstDecoder code) trial φ coin.keygen coin.encrypt := by
  intro req
  let e₀ : Qubits first.outW.length ≃ Qubits (placeSourceRound core first).outW.length :=
    (finCongr (placeSourceRound_report_length core first).symm).arrowCongr (Equiv.refl Bool)
  let e₁ : Qubits second.outW.length ≃ Qubits (placeSourceRound core second).outW.length :=
    (finCongr (placeSourceRound_report_length core second).symm).arrowCongr (Equiv.refl Bool)
  unfold nativeTestWinMassAtKeys
  rw [← e₀.sum_comp]
  apply Finset.sum_congr rfl
  intro u _
  rw [← e₁.sum_comp]
  apply Finset.sum_congr rfl
  intro v _
  have hLabel : rspAttemptDecode (sourceFirstDecoder code) req coin ((List.ofFn u).take cap) =
      compiledCHSHFirstLabel S κ L (Question.frameWidth 9) (coin.keygen,coin.encrypt,e₀ u)
        (req.first.fixedCode (Question.frameWidth 9)) (sourceFirstDecoder code) := by
    have hClip : rspAttemptDecode (sourceFirstDecoder code) req coin ((List.ofFn u).take cap) =
        rspAttemptDecode (sourceFirstDecoder code) req coin (List.ofFn u) :=
      sourceFirstDecoder_take cap _ code (req.first.fixedCode (Question.frameWidth 9)) (rspAttemptFirstPacket req coin) _ hFirst
    exact hClip.trans ((congrArg (rspAttemptDecode (sourceFirstDecoder code) req coin)
      (castReply_word (placeSourceRound_report_length core first) u).symm).trans
      (rspAttemptDecode_eq_original (sourceFirstDecoder code) req coin (e₀ u)))
  rw [hLabel,Trial.acceptsReport_second_take trial cap _ _ hSecond,← castReply_word (placeSourceRound_report_length core second) v]
  rw [nativeChartResponse_eq_placedResponse core hCore second,nativeChartResponse_eq_placedResponse core hCore first]
  rfl

/-- On a real test only the two raw replies carry any Born weight.
The sign and answer fields have a unique blank value. -/
theorem nativeTestWinMass_of_recordedStep {bits : ℕ} (S : QFHEScheme) (P : Prover) (t κ L : ℕ)
    (code : Str) (cap : ℕ) (trial : Trial 9) (coin : RSPAttemptCoins S κ L bits) (φ : QState (nativeSourceWidth P.n t))
    (update : ScheduledHistoryReport P t → QState (nativeSourceWidth P.n (t+1))) :
    let req := RSPAttemptRequest.test trial
    let first := markedOriginalStep P (2*t)
    let second := markedOriginalStep P (2*t+1)
    let core := nativeSourceLiveCore P.n t
    (∀ r, update r = if r.2.1.1 = false ∧ r.2.1.2 = (fun _ => false) then
      Steane.onRegister (regularTagInputWire (nativeSourceWidth P.n t))
        (nativeChartResponse core second req.secondMessage
          (nativeChartResponse core first (rspAttemptFirstPacket req coin) φ r.1) r.2.2) else 0) →
    (let msg := rspAttemptFirstPacket req coin;
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ cap) →
    trial.second.answerBits ≤ cap →
    (∑ r : ScheduledHistoryReport P t, if trial.acceptsReport
        (rspAttemptDecode (sourceFirstDecoder code) req coin ((List.ofFn r.1).take cap)) ((List.ofFn r.2.2).take cap) then
      bornWeight (update r) else 0) =
      nativeTestWinMassAtKeys S κ L (nativeOriginalSourceStep P t t false) (nativeOriginalSourceStep P t t true)
        (sourceFirstDecoder code) trial φ coin.keygen coin.encrypt := by
  intro req first second core hRewrite hFirst hSecond
  simp_rw [hRewrite]
  let pass (u : Qubits first.outW.length) (v : Qubits second.outW.length) :=
    trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder code) req coin ((List.ofFn u).take cap)) ((List.ofFn v).take cap)
  let mass (u : Qubits first.outW.length) (v : Qubits second.outW.length) :=
    bornWeight (nativeChartResponse core second req.secondMessage (nativeChartResponse core first (rspAttemptFirstPacket req coin) φ u) v)
  have hPoint (r : ScheduledHistoryReport P t) :
      (if pass r.1 r.2.2 then bornWeight (if r.2.1.1 = false ∧ r.2.1.2 = (fun _ => false) then
        Steane.onRegister (regularTagInputWire (nativeSourceWidth P.n t))
          (nativeChartResponse core second req.secondMessage (nativeChartResponse core first (rspAttemptFirstPacket req coin) φ r.1) r.2.2) else 0) else 0) =
      if r.2.1 = (false,fun _ => false) then (if pass r.1 r.2.2 then mass r.1 r.2.2 else 0) else 0 := by
    have hEq : r.2.1.1 = false ∧ r.2.1.2 = (fun _ => false) ↔ r.2.1 = (false,fun _ => false) :=
      ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩
    by_cases hr : r.2.1 = (false,fun _ => false)
    · rw [if_pos (hEq.mpr hr),if_pos hr,bornWeight_onRegister]
    · rw [if_neg (fun h => hr (hEq.mp h)),if_neg hr]
      simp [bornWeight]
  have hLabels (u : Qubits first.outW.length) :
      (∑ a : Bool × Qubits 9, ∑ v : Qubits second.outW.length,
        if a = (false,fun _ => false) then (if pass u v then mass u v else 0) else 0) =
        ∑ v : Qubits second.outW.length, if pass u v then mass u v else 0 := by
    rw [Finset.sum_comm]
    simp
  calc
    _ = ∑ r : ScheduledHistoryReport P t,
        if r.2.1 = (false,fun _ => false) then (if pass r.1 r.2.2 then mass r.1 r.2.2 else 0) else 0 :=
      Finset.sum_congr rfl (fun r _ => hPoint r)
    _ = ∑ u : Qubits first.outW.length, ∑ v : Qubits second.outW.length, if pass u v then mass u v else 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u _
      rw [Fintype.sum_prod_type]
      exact hLabels u
    _ = _ := by
      dsimp only [mass,pass]
      exact chartTestWin_eq_keys S κ L cap core (nativeSourceLiveCore_strictMono P.n t) first second code trial coin φ hFirst hSecond

/-- With the current seed fixed, summing the literal test branch over
its recorded outcomes gives the unnormalized original test at its two
cryptographic coin blocks. The added extractor chart is blank. -/
theorem scheduledHistoryTestWinMass_keys {original rounds : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (cap : ℕ)
    (anchor : Fin rounds → Fin 9) (seed : Qubits (width original rounds modes.length bits))
    (i : Fin rounds) (trial : Trial 9) (φ : QState (nativeSourceWidth P.n i.val)) :
    let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (seed ∘ originalCoins original rounds modes.length bits))
    let req := RSPAttemptRequest.test trial
    let message := scheduledHistoryMessage S reference bits C₀ d κ L modes seed
    rspIndexedRequest C₀ d modes coins i.val = req →
    readPolicy (original := original) S bits C₀ d κ L modes i seed = .real →
    (let msg := rspAttemptFirstPacket req (coins i.val);
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ cap) →
    trial.second.answerBits ≤ cap →
    (∑ r : ScheduledHistoryReport P i.val, if trial.acceptsReport
        (rspAttemptDecode (sourceFirstDecoder code) req (coins i.val) ((List.ofFn r.1).take cap)) ((List.ofFn r.2.2).take cap) then
      bornWeight (scheduledHistoryKetStep (original := original) S reference right P bits C₀ d κ L modes code cap anchor message seed i.val r φ)
      else 0) =
      nativeTestWinMassAtKeys S κ L (nativeOriginalSourceStep P i.val i.val false) (nativeOriginalSourceStep P i.val i.val true)
        (sourceFirstDecoder code) trial φ (coins i.val).keygen (coins i.val).encrypt := by
  intro coins req message hTest hReal hFirst hSecond
  obtain ⟨hMsg₀,hMsg₁⟩ := scheduledHistoryMessage_test S reference bits C₀ d κ L modes seed i trial hTest
  have hRewrite (r : ScheduledHistoryReport P i.val) :=
    scheduledHistoryKetStep_of_real S reference right P bits C₀ d κ L modes code cap anchor message seed i r φ hReal
  dsimp only at hRewrite
  have h₀ : message i false = rspAttemptFirstPacket req (coins i.val) := hMsg₀
  have h₁ : message i true = req.secondMessage := hMsg₁
  simp only [h₀,h₁] at hRewrite
  exact nativeTestWinMass_of_recordedStep S P i.val κ L code cap trial (coins i.val) φ _ hRewrite hFirst hSecond

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
