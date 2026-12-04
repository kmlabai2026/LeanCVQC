import Theorems.Lem_QSampVerif_NativeSourceSparseProtectedLog
import Theorems.Lem_QSampVerif_NativeSourceFixedCipherAverage

set_option autoImplicit false
set_option maxRecDepth 11700
set_option maxHeartbeats 4200000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical

/-- A real attempt uses the original two messages, with the same request
and cipher fields even in a marked execution. -/
theorem NativeSourceHistoryInputs.real_messages {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (x : NativeSourceHistoryInputs rounds modes.length bits)
    (i : Fin rounds)
    (hReal : rspIndexedMarkedPolicy C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) x.tape i.val = .real) :
    let coins := fun j => rspAttemptCoinsAt S κ L bits j x.original
    let A := rspIndexedRequest C₀ d modes coins i.val
    x.message S reference C₀ d κ L modes i false = rspAttemptFirstPacket A (coins i.val) ∧
      x.message S reference C₀ d κ L modes i true = A.secondMessage := by
  intro coins A
  let policy := x.tape.substitution d (rspIndexedMarkedKept C₀ modes.length d coins i.val)
  let fresh := sampleRSPTagAxes bits (x.diagnostic i)
  have hFirst : x.message S reference C₀ d κ L modes i false = independentMarkedFirstPacket A reference policy fresh (coins i.val) := by
    have hTime : (2*i.val+false.toNat)/2 = i.val := by simp
    have hEven : (2*i.val+false.toNat)%2 = 0 := by simp
    simp only [NativeSourceHistoryInputs.message,independentMarkedStaticMessage,hTime,hEven,if_true,policy,fresh]
    rfl
  have hSecond : x.message S reference C₀ d κ L modes i true = A.secondMessage := by
    have hTime : (2*i.val+true.toNat)/2 = i.val := by simp; omega
    have hOdd : ¬(2*i.val+true.toNat)%2 = 0 := by simp
    simp only [NativeSourceHistoryInputs.message,independentMarkedStaticMessage,hTime,hOdd,if_false]
    rfl
  refine ⟨hFirst.trans ?_,hSecond⟩
  cases h : A with
  | test trial => rfl
  | prepare axes =>
    have hChoice : rspIndexedChoice C₀ modes.length d coins i.val = true := by
      by_contra hTest
      have he : A = .test (sourceTrial (sampleSourceCoins (bits+120) (coins i.val).test)) := by
        change (if rspIndexedChoice C₀ modes.length d coins i.val then _ else _) = _
        rw [if_neg hTest]
      cases h.symm.trans he
    change rspIndexedMarkedPolicy C₀ d modes coins x.tape i.val = .real at hReal
    rw [rspIndexedMarkedPolicy,if_pos hChoice] at hReal
    change policy = .real at hReal
    rw [hReal,independentMarkedFirstPacket_real]

/-- Tests and surplus preparations use the original messages. -/
theorem NativeSourceHistoryInputs.unretained_messages {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (x : NativeSourceHistoryInputs rounds modes.length bits)
    (i : Fin rounds) (hUnretained : x.retain S C₀ κ L d modes i.val = false) :
    let coins := fun j => rspAttemptCoinsAt S κ L bits j x.original
    let A := rspIndexedRequest C₀ d modes coins i.val
    x.message S reference C₀ d κ L modes i false = rspAttemptFirstPacket A (coins i.val) ∧
      x.message S reference C₀ d κ L modes i true = A.secondMessage :=
  x.real_messages S reference C₀ d κ L modes i
    (x.retain_false_policy S C₀ κ L d modes i.val (fun e => Bool.noConfusion (hUnretained.symm.trans e)))

/-- A retained real call saves the old label from the same ciphertext
and raw word seen in the native window. -/
theorem NativeSourceHistoryInputs.publicRecordAt_real {rounds bits : ℕ} {P : Prover} (S : QFHEScheme)
    (reference : Question 9) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (i : Fin rounds) (p : ScheduledHistoryReport P i)
    (W : SourceAxisRequest)
    (hRequest : rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i = .prepare W)
    (hReal : rspIndexedMarkedPolicy C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) x.tape i = .real)
    (hKeep : x.retain S C₀ κ L d modes i.val = true)
    (hFit : let msg := x.message S reference C₀ d κ L modes i false
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip) :
    let first := markedOriginalStep P (2*i.val)
    let seed := rspAttemptCoinsAt S κ L bits i x.original
    let record : SourceRecord S κ L first := (seed.keygen,seed.encrypt,p.1)
    let packet := nativeSourceOriginalPacket S κ L first (preparationQuestion 9 W) record
    x.publicRecordAt S reference C₀ d κ L modes code clip i p =
      (packet.1,tup [packet.2,List.ofFn p.2.2],preparationBits (oldSourceLabel S κ L first W (sourceFirstDecoder code) record)) := by
  intro first seed record packet
  have hMsg : x.message S reference C₀ d κ L modes i false = packet.1 := by
    have h := (x.real_messages S reference C₀ d κ L modes i hReal).1
    rw [hRequest] at h
    exact h
  have hLabel : x.protectedLabelAt S reference C₀ d κ L modes code clip i p =
      preparationBits (oldSourceLabel S κ L first W (sourceFirstDecoder code) record) := by
    simp only [NativeSourceHistoryInputs.protectedLabelAt,hRequest,hReal,hKeep,Bool.true_eq_false,if_false,
      markedReconstructsLabel,hMsg]
    change (S.eval (packetEvaluationKey (x.message S reference C₀ d κ L modes i false)) code
      (packetCiphertext (x.message S reference C₀ d κ L modes i false))).outW.length ≤ clip at hFit
    rw [hMsg] at hFit
    let sk := (S.gen κ L (List.ofFn seed.keygen)).1
    let plaintext := (preparationQuestion 9 W).fixedCode (Question.frameWidth 9)
    have hTrim := sourceFirstDecoder_take clip sk code plaintext packet.1 (List.ofFn p.1) hFit
    exact congrArg preparationBits hTrim
  unfold NativeSourceHistoryInputs.publicRecordAt
  rw [hMsg,hLabel]
  rfl

/-- The unretained public record computed from the original sparse raw
path contains the same ciphertext, two replies and test vote as the
original unretained window operator. -/
theorem NativeSourceHistoryInputs.publicRecordAt_unretained {rounds bits : ℕ} {P : Prover} (S : QFHEScheme)
    (reference : Question 9) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (i : Fin rounds) (p : ScheduledHistoryReport P i)
    (hUnretained : x.retain S C₀ κ L d modes i.val = false)
    (hFit : let msg := x.message S reference C₀ d κ L modes i false
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip)
    (hSecond : match rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i.val with
      | .test trial => trial.second.answerBits ≤ clip
      | .prepare _ => True) :
    let first := markedOriginalStep P (2*i.val)
    let second := markedOriginalStep P (2*i.val+1)
    let coins := fun j => rspAttemptCoinsAt S κ L bits j x.original
    let A := rspIndexedRequest C₀ d modes coins i.val
    let seed := coins i.val
    x.publicRecordAt S reference C₀ d κ L modes code clip i p =
      nativeUnretainedPublicRecord S κ L first second (sourceFirstDecoder code) A ((seed.keygen,seed.encrypt,p.1),p.2.2) := by
  intro first second coins A seed
  let r : SourceRecord S κ L first := (seed.keygen,seed.encrypt,p.1)
  let firstPacket := rspAttemptFirstPacket A seed
  have hMsg : x.message S reference C₀ d κ L modes i false = firstPacket :=
    (x.unretained_messages S reference C₀ d κ L modes i hUnretained).1
  have hPacket : (nativeSourceOriginalPacket S κ L first A.first r).1 = firstPacket := rfl
  let firstRaw := List.ofFn p.1
  let secondRaw := List.ofFn p.2.2
  let vote := match A with
    | .test trial => trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder code) A seed firstRaw) secondRaw
    | .prepare _ => false
  have hLabel : x.protectedLabelAt S reference C₀ d κ L modes code clip i p = fun k => decide (k.val = 0) && vote := by
    change (S.eval (packetEvaluationKey (x.message S reference C₀ d κ L modes i false)) code
      (packetCiphertext (x.message S reference C₀ d κ L modes i false))).outW.length ≤ clip at hFit
    rw [hMsg] at hFit
    cases hA : A with
    | test trial =>
      have hRequest : rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i.val = .test trial := hA
      have hBound : trial.second.answerBits ≤ clip := by simpa only [hRequest] using hSecond
      have hRaw : rspAttemptDecode (sourceFirstDecoder code) A seed (firstRaw.take clip) =
          rspAttemptDecode (sourceFirstDecoder code) A seed firstRaw :=
        sourceFirstDecoder_take clip (S.gen κ L (List.ofFn seed.keygen)).1 code
          (A.first.fixedCode (Question.frameWidth 9)) firstPacket firstRaw hFit
      have hTrim : trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder code) A seed (firstRaw.take clip)) (secondRaw.take clip) =
          trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder code) A seed firstRaw) secondRaw := by
        rw [hRaw,Trial.acceptsReport_second_take trial clip _ _ hBound]
      simp only [NativeSourceHistoryInputs.protectedLabelAt,hRequest,vote,hA]
      rw [hA] at hTrim
      change (fun k : Fin 9 => decide (k.val = 0) && trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder code) (.test trial) seed
        (firstRaw.take clip)) (secondRaw.take clip)) = _
      rw [hTrim]
    | prepare axes =>
      have hRequest : rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i.val = .prepare axes := hA
      simp only [NativeSourceHistoryInputs.protectedLabelAt,hRequest,hUnretained,if_true,vote,hA,Bool.and_false]
  unfold NativeSourceHistoryInputs.publicRecordAt nativeUnretainedPublicRecord
  rw [hMsg,← hPacket,hLabel]
  rfl

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
