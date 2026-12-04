import Theorems.Lem_QSampVerif_NativeSourceMarkedSideGuard
import Theorems.Lem_QSampVerif_NativeSourceProtectedLog

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3150000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical

/-- On each original attempt the protected label contains its actual
test verdict, reconstructed retained report, or saved decoded label. -/
noncomputable def NativeSourceHistoryInputs.protectedLabel {rounds bits : ℕ} {P : Prover} (S : QFHEScheme) (reference : Question 9)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (p : NativeArenaHistory (ScheduledHistoryReport P) rounds)
    (j : ℕ) : Qubits 9 :=
  if hj : j < rounds then
    let i : Fin rounds := ⟨j,hj⟩
    let observed := nativeArenaHistoryGet rounds p j hj
    let coins := fun k => rspAttemptCoinsAt S κ L bits k x.original
    let request := rspIndexedRequest C₀ d modes coins
    let reply := scheduledHistoryReplies clip p
    match request j with
    | .test _ => fun k => decide (k.val = 0) && rspIndexedWin (sourceFirstDecoder code) C₀ d modes coins reply j
    | .prepare _ =>
      if markedReconstructsLabel (rspIndexedMarkedPolicy C₀ d modes coins x.tape j) then observed.2.1.2
      else
        let packet := x.message S reference C₀ d κ L modes i false
        let sk := (S.gen κ L (List.ofFn (coins j).keygen)).1
        preparationBits (decodeFirstReply S sk code packet (reply j).1)
  else fun _ => false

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
    change sourceRequestPrepares (rspIndexedRequest C₀ d modes coins) i = false at hTest
    have hRead : labels i = if h : i < rounds then
        (match request i with
        | .test _ => fun k => decide (k.val = 0) && rspIndexedWin decode C₀ d modes coins reply i
        | .prepare _ => if markedReconstructsLabel (rspIndexedMarkedPolicy C₀ d modes coins x.tape i) then
            (nativeArenaHistoryGet rounds p i h).2.1.2
          else preparationBits (decodeFirstReply S (S.gen κ L (List.ofFn (coins i).keygen)).1 code
            (x.message S reference C₀ d κ L modes ⟨i,h⟩ false) (reply i).1))
      else fun _ => false := rfl
    rw [hRead,dif_pos hi]
    change (match request i with
      | .test _ => fun k : Fin 9 => decide (k.val = 0) && rspIndexedWin decode C₀ d modes coins reply i
      | .prepare _ => _) 0 = _
    cases h : request i with
    | test trial => rfl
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
