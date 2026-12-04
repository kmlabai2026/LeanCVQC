import Theorems.Lem_QSampVerif_NativeSourceMarkedSideGuard
import Theorems.Lem_QSampVerif_NativeSourceProtectedLog
import Theorems.Lem_QSampVerif_NativeSourceMarkedHistoryInputs

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3150000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical

/-- On each original attempt the protected label contains its actual
test verdict, reconstructed retained report, or saved decoded label. -/
noncomputable def NativeSourceHistoryInputs.protectedLabelAt {rounds bits : ℕ} {P : Prover} (S : QFHEScheme) (reference : Question 9)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (i : Fin rounds) (observed : ScheduledHistoryReport P i) : Qubits 9 :=
  let coins := fun k => rspAttemptCoinsAt S κ L bits k x.original
  let request := rspIndexedRequest C₀ d modes coins i.val
  let first := (List.ofFn observed.1).take clip
  let second := (List.ofFn observed.2.2).take clip
  match request with
  | .test trial => fun k => decide (k.val = 0) &&
      trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder code) request (coins i.val) first) second
  | .prepare _ =>
    if x.retain S C₀ κ L d modes i.val = false then fun _ => false
    else if markedReconstructsLabel (rspIndexedMarkedPolicy C₀ d modes coins x.tape i.val) then observed.2.1.2
    else
      let packet := x.message S reference C₀ d κ L modes i false
      let sk := (S.gen κ L (List.ofFn (coins i.val).keygen)).1
      preparationBits (decodeFirstReply S sk code packet first)

noncomputable def NativeSourceHistoryInputs.protectedLabel {rounds bits : ℕ} {P : Prover} (S : QFHEScheme) (reference : Question 9)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (p : NativeArenaHistory (ScheduledHistoryReport P) rounds)
    (j : ℕ) : Qubits 9 :=
  if hj : j < rounds then
    x.protectedLabelAt S reference C₀ d κ L modes code clip ⟨j,hj⟩ (nativeArenaHistoryGet rounds p j hj)
  else fun _ => false

/-- Keep the original sent ciphertext and both measured raw words beside
the label used by the original score and Bell checks. -/
noncomputable def NativeSourceHistoryInputs.publicRecordAt {rounds bits : ℕ} {P : Prover} (S : QFHEScheme) (reference : Question 9)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (i : Fin rounds)
    (p : ScheduledHistoryReport P i) : NativeSourcePublicRecord :=
  (x.message S reference C₀ d κ L modes i false,tup [List.ofFn p.1,List.ofFn p.2.2],
    x.protectedLabelAt S reference C₀ d κ L modes code clip i p)

/-- The original saved label or its measured replacement is the label
in the marked recorded public packet on every raw branch. -/
theorem NativeSourceHistoryInputs.publicRecordAt_paired {rounds bits : ℕ} {P : Prover} (S : QFHEScheme) (reference : Question 9)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (i : Fin rounds) (p : ScheduledHistoryReport P i)
    (W : SourceAxisRequest) (f : SourceDefectFamily)
    (hRequest : rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i = .prepare W)
    (hPolicy : rspIndexedMarkedPolicy C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) x.tape i = .paired f)
    (hKeep : x.retain S C₀ κ L d modes i.val = true)
    (hSub : x.tape.substitution d
      (rspIndexedMarkedKept C₀ modes.length d (fun j => rspAttemptCoinsAt S κ L bits j x.original) i) = .paired f)
    (hFit : let msg := x.message S reference C₀ d κ L modes i false
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip) :
    let first := markedOriginalStep P (2*i.val)
    let seed := rspAttemptCoinsAt S κ L bits i x.original
    let record : SourceRecord S κ L first := (seed.keygen,seed.encrypt,p.1)
    let a := f.1.1.elim W (fun j => independentForcedAxes j (sampleRSPTagAxes bits (x.diagnostic i)))
    let packet := nativeSourceOriginalPacket S κ L first (preparationQuestion 9 a) record
    x.publicRecordAt S reference C₀ d κ L modes code clip i p =
      (packet.1,tup [packet.2,List.ofFn p.2.2],if markedReconstructsLabel (.paired f) then p.2.1.2
        else preparationBits (oldSourceLabel S κ L first a (sourceFirstDecoder code) record)) := by
  intro first seed record a packet
  let coins := fun j => rspAttemptCoinsAt S κ L bits j x.original
  let firstLabel := preparationBits (oldSourceLabel S κ L first a (sourceFirstDecoder code) record)
  have hMsg : x.message S reference C₀ d κ L modes i false = packet.1 :=
    (x.marked_messages reference C₀ d κ L modes i first p.1 W f hRequest hSub).1
  have hRaw : List.ofFn p.1 = packet.2 := rfl
  have hDecoded : markedDefectLabels (decodeFirstReply S (S.gen κ L (List.ofFn seed.keygen)).1 code
      (x.message S reference C₀ d κ L modes i false) ((List.ofFn p.1).take clip)) = firstLabel := by
    have h := congrArg Prod.snd (x.marked_diagnosis reference C₀ d κ L modes i first p.1 W f code clip hRequest hSub hFit)
    have hPacket : independentMarkedFirstPacket (.prepare W) reference (.paired f)
        (sampleRSPTagAxes bits (x.diagnostic i)) seed = packet.1 :=
      independentMarkedFirstPacket_paired_record first reference f W (sampleRSPTagAxes bits (x.diagnostic i)) seed p.1
    simp only [independentMarkedStaticDiagnosisSetting,hRequest,hSub] at h
    change markedDefectLabels (decodeFirstReply S (S.gen κ L (List.ofFn seed.keygen)).1 code
      (independentMarkedFirstPacket (.prepare W) reference (.paired f) (sampleRSPTagAxes bits (x.diagnostic i)) seed)
      ((List.ofFn p.1).take clip)) = firstLabel at h
    rw [hPacket] at h
    rwa [hMsg]
  have hLabel : x.protectedLabelAt S reference C₀ d κ L modes code clip i p =
      if markedReconstructsLabel (.paired f) then p.2.1.2 else firstLabel := by
    simp only [NativeSourceHistoryInputs.protectedLabelAt,hRequest,hPolicy,hKeep,Bool.true_eq_false,if_false]
    change (if markedReconstructsLabel (.paired f) then p.2.1.2 else
      markedDefectLabels (decodeFirstReply S (S.gen κ L (List.ofFn seed.keygen)).1 code
        (x.message S reference C₀ d κ L modes i false) ((List.ofFn p.1).take clip))) = _
    rw [hDecoded]
  exact Prod.ext hMsg (Prod.ext (congrArg (fun raw => tup [raw,List.ofFn p.2.2]) hRaw) hLabel)

/-- The source verifier's score and shortage checks on the physical
protected labels give exactly the guard used for the stopped positive
moment, with its additional local side selection. -/
theorem NativeSourceHistoryInputs.accepted_eq_protectedLog {rounds bits : ℕ} {P : Prover} (S : QFHEScheme)
    (reference : Question 9) (right : Bool) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (p : NativeArenaHistory (ScheduledHistoryReport P) rounds) :
    let coins := fun j => rspAttemptCoinsAt S κ L bits j x.original
    let c := x.counters S right (sourceFirstDecoder code) C₀ d κ L clip modes p
    let log := nativeSourceProtectedLog modes.length rounds (rspIndexedRequest C₀ d modes coins)
      (x.protectedLabel S reference C₀ d κ L modes code clip p)
    rspMarkedAccepted C₀ modes.length d c.keeps.val c.tests.val c.wins.val c.aborted =
      (!c.aborted && rspAttemptChecks C₀ d modes.length log) := by
  intro coins c log
  let request := rspIndexedRequest C₀ d modes coins
  let reply := scheduledHistoryReplies clip p
  let labels := x.protectedLabel S reference C₀ d κ L modes code clip p
  let decode := sourceFirstDecoder code
  let old := rspIndexedLog decode C₀ d modes coins reply rounds
  have hVote (i : ℕ) (hi : i < rounds) (hTest : sourceRequestPrepares request i = false) :
      labels i 0 = rspIndexedWin decode C₀ d modes coins reply i := by
    have hRead : labels i = x.protectedLabelAt S reference C₀ d κ L modes code clip ⟨i,hi⟩
        (nativeArenaHistoryGet rounds p i hi) := dif_pos hi
    cases h : request i with
    | test trial =>
      have hReq : rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j x.original) i = .test trial := h
      rw [hRead]
      simp only [NativeSourceHistoryInputs.protectedLabelAt,rspIndexedWin,coins,hReq,Fin.val_zero,decide_true,Bool.true_and,
        reply,scheduledHistoryReplies,dif_pos hi,decode]
    | prepare a =>
      have he : sourceRequestPrepares request i = true := by simp only [sourceRequestPrepares,h]
      have bad : true = false := he.symm.trans hTest
      cases bad
  have hLog : log = {old with retained := old.retained.map (fun r => {r with label := labels r.attempt})} :=
    nativeSourceProtectedLog_eq_indexed_replace C₀ d rounds modes decode coins reply labels hVote
  have hScore : rspAttemptChecks C₀ d modes.length old = rspAttemptChecks C₀ d modes.length log := by
    rw [hLog]
    simp only [rspAttemptChecks,List.length_map]
  have hAccept : rspMarkedAccepted C₀ modes.length d c.keeps.val c.tests.val c.wins.val c.aborted =
      (!c.aborted && rspAttemptChecks C₀ d modes.length old) :=
    rspIndexedMarkedCounters_accept decode C₀ d modes coins reply x.tape (scheduledHistoryBad p)
      (x.expected S right C₀ d κ L modes) rounds
  rw [hAccept,hScore]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
