import Theorems.Lem_QSampVerif_RSPMarkedLabelHistory
import Theorems.Lem_QSampVerif_RSPHonestTagSelection

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7800

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

/-- An opaque retained ciphertext affects neither the test score nor the
chronological Bell addresses. The verifier can evaluate both controls
using the actual request chart and only the known test decodings. -/
theorem rspIndexedLog_controlView_of_opaque_keeps {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (leftCoins rightCoins : ℕ → RSPAttemptCoins S κ L bits) (leftRaw rightRaw : ℕ → Str × Str)
    (hChoose : ∀ i < N, rspIndexedChoice C₀ modes.length d leftCoins i = rspIndexedChoice C₀ modes.length d rightCoins i)
    (hRequest : ∀ i < N, rspIndexedRequest C₀ d modes leftCoins i = rspIndexedRequest C₀ d modes rightCoins i)
    (hTests : ∀ i < N, ∀ trial, rspIndexedRequest C₀ d modes leftCoins i = .test trial →
      rspAttemptDecode decode (.test trial) (leftCoins i) (leftRaw i).1 =
        rspAttemptDecode decode (.test trial) (rightCoins i) (rightRaw i).1 ∧ (leftRaw i).2 = (rightRaw i).2) :
    (rspIndexedLog decode C₀ d modes leftCoins leftRaw N).controlView =
      (rspIndexedLog decode C₀ d modes rightCoins rightRaw N).controlView := by
  let l := rspIndexedChoice C₀ modes.length d leftCoins
  let r := rspIndexedChoice C₀ modes.length d rightCoins
  have hKept : rspKeptIndices l modes.length N = rspKeptIndices r modes.length N := rspKeptIndices_congr l r _ _ hChoose
  have hTestsEqual : ((List.range N).filter fun i => !(l i)).length = ((List.range N).filter fun i => !(r i)).length := by
    refine congrArg List.length (List.filter_congr ?_)
    intro i hi
    exact congrArg Bool.not (hChoose i (List.mem_range.mp hi))
  have hWinsEqual : ((List.range N).filter (rspIndexedWin decode C₀ d modes leftCoins leftRaw)).length =
      ((List.range N).filter (rspIndexedWin decode C₀ d modes rightCoins rightRaw)).length := by
    refine congrArg List.length (List.filter_congr ?_)
    intro i hi
    have hi' := List.mem_range.mp hi
    unfold rspIndexedWin
    rw [← hRequest i hi']
    cases h : rspIndexedRequest C₀ d modes leftCoins i with
    | test t =>
      change t.acceptsReport (rspAttemptDecode decode (.test t) (leftCoins i) (leftRaw i).1) (leftRaw i).2 =
        t.acceptsReport (rspAttemptDecode decode (.test t) (rightCoins i) (rightRaw i).1) (rightRaw i).2
      rw [(hTests i hi' t h).1,(hTests i hi' t h).2]
    | prepare axes => rfl
  let observe (q : RSPRetainedPreparation) := (q.attempt,q.axes)
  have hRows (i : ℕ) (hi : i ∈ rspKeptIndices l modes.length N) :
      observe (rspIndexedRetained decode C₀ d modes leftCoins leftRaw i) =
        observe (rspIndexedRetained decode C₀ d modes rightCoins rightRaw i) := by
    have hi' : i < N := List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take hi)).1
    unfold observe rspIndexedRetained
    rw [hRequest i hi']
  have hRows' : (rspKeptIndices l modes.length N).map (observe ∘ rspIndexedRetained decode C₀ d modes leftCoins leftRaw) =
      (rspKeptIndices r modes.length N).map (observe ∘ rspIndexedRetained decode C₀ d modes rightCoins rightRaw) := by
    rw [← hKept]
    exact List.map_congr_left hRows
  simp only [RSPAttemptLog.controlView,rspIndexedLog,List.map_reverse,List.map_map]
  change (N,_,_,((rspKeptIndices l modes.length N).map (observe ∘ rspIndexedRetained decode C₀ d modes leftCoins leftRaw)).reverse) =
    (N,_,_,((rspKeptIndices r modes.length N).map (observe ∘ rspIndexedRetained decode C₀ d modes rightCoins rightRaw)).reverse)
  rw [hTestsEqual,hWinsEqual,hRows']

theorem RSPAttemptLog.attemptChecks_eq_of_controlView (C₀ d K : ℕ) {left right : RSPAttemptLog}
    (h : left.controlView = right.controlView) : rspAttemptChecks C₀ d K left = rspAttemptChecks C₀ d K right := by
  have hTests := congrArg (fun q => q.2.1) h
  have hWins := congrArg (fun q => q.2.2.1) h
  have hKept := congrArg (fun q => q.2.2.2.length) h
  simp only [RSPAttemptLog.controlView,List.length_map] at hTests hWins hKept
  simp only [rspAttemptChecks,hTests,hWins,hKept]

theorem RSPAttemptLog.tagMessage_eq_of_controlView (r : ℕ) {left right : RSPAttemptLog}
    (h : left.controlView = right.controlView) : rspVerifierTagMessage r left = rspVerifierTagMessage r right := by
  have he := congrArg (fun q => (q.2.2.2.reverse.map (unary ∘ Prod.fst))) h
  simp only [RSPAttemptLog.controlView,List.map_reverse,List.map_map,Function.comp_def] at he
  unfold rspVerifierTagMessage
  rw [List.map_reverse,List.map_reverse,he]

/-- The public Bell command of the complete original clock may be
computed from an alternate log with opaque retained challenges. -/
theorem rspVerifierNext_after_attempts_of_controlView (S : QFHEScheme) (κ L bits C₀ d r : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str)
    (log : RSPAttemptLog) (hLen : raw.length = 2*rspAttemptCount C₀ modes.length d)
    (h : (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw).controlView = log.controlView) :
    rspVerifierNext S κ L bits C₀ d r modes decode tape raw =
      (if rspAttemptChecks C₀ d modes.length log then rspVerifierTagMessage r log else []) := by
  let old := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw
  let N := rspAttemptCount C₀ modes.length d
  have hCount : old.attempts = N := by
    rw [show old.attempts = raw.length/2 from rspVerifierPrefixLog_count S κ L bits C₀ d modes decode tape raw,hLen]
    change (2*N)/2=N
    omega
  unfold rspVerifierNext
  change (if old.attempts < N then _ else if raw.length = 2*N ∧ rspAttemptChecks C₀ d modes.length old then rspVerifierTagMessage r old else []) = _
  simp only [hCount,lt_self_iff_false,if_false,show raw.length = 2*N from hLen,true_and]
  have hScore := RSPAttemptLog.attemptChecks_eq_of_controlView C₀ d modes.length (left := old) h
  have hBell := RSPAttemptLog.tagMessage_eq_of_controlView r (left := old) h
  rw [hScore,hBell]

end QSampVerif.HNTest
