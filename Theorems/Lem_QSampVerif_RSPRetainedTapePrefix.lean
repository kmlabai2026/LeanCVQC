import Theorems.Lem_QSampVerif_RSPRetainedMassAveraging

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

private theorem rspIndexedRequest_coins_congr {S : QFHEScheme} {κ L bits : ℕ} (C₀ depth : ℕ)
    (modes : List RSPComputationMode) (coins other : ℕ → RSPAttemptCoins S κ L bits) (i : ℕ)
    (h : ∀ j ≤ i, coins j = other j) : rspIndexedRequest C₀ depth modes coins i = rspIndexedRequest C₀ depth modes other i := by
  have hKeep := rspKeptIndices_congr (rspIndexedChoice C₀ modes.length depth coins) (rspIndexedChoice C₀ modes.length depth other)
    modes.length i (fun j hj => by unfold rspIndexedChoice; rw [h j hj.le])
  unfold rspIndexedRequest
  rw [hKeep,h i le_rfl]

private theorem rspIndexedLog_coins_congr {S : QFHEScheme} {κ L bits : ℕ} (C₀ depth : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (coins other : ℕ → RSPAttemptCoins S κ L bits)
    (reply : ℕ → Str × Str) (N : ℕ) (h : ∀ i < N, coins i = other i) :
    rspIndexedLog decode C₀ depth modes coins reply N = rspIndexedLog decode C₀ depth modes other reply N := by
  let left := rspIndexedChoice C₀ modes.length depth coins
  let right := rspIndexedChoice C₀ modes.length depth other
  have hChoice (i : ℕ) (hi : i < N) : left i = right i := by unfold left right rspIndexedChoice; rw [h i hi]
  have hKept := rspKeptIndices_congr left right modes.length N hChoice
  have hReq (i : ℕ) (hi : i < N) : rspIndexedRequest C₀ depth modes coins i = rspIndexedRequest C₀ depth modes other i :=
    rspIndexedRequest_coins_congr C₀ depth modes coins other i (fun j hj => h j (hj.trans_lt hi))
  have hTests : ((List.range N).filter fun i => !(left i)) = (List.range N).filter fun i => !(right i) := by
    apply List.filter_congr
    intro i hi
    rw [hChoice i (List.mem_range.mp hi)]
  have hWins : (List.range N).filter (rspIndexedWin decode C₀ depth modes coins reply) =
      (List.range N).filter (rspIndexedWin decode C₀ depth modes other reply) := by
    apply List.filter_congr
    intro i hi
    have hB := List.mem_range.mp hi
    unfold rspIndexedWin
    rw [hReq i hB,h i hB]
  have hRows : (rspKeptIndices left modes.length N).map (rspIndexedRetained decode C₀ depth modes coins reply) =
      (rspKeptIndices right modes.length N).map (rspIndexedRetained decode C₀ depth modes other reply) := by
    rw [hKept]
    apply List.map_congr_left
    intro i hi
    have hB : i < N := by
      unfold rspKeptIndices at hi
      exact List.mem_range.mp ((List.mem_filter.mp (List.take_subset _ _ hi)).1)
    unfold rspIndexedRetained
    rw [hReq i hB,h i hB]
  unfold rspIndexedLog
  change (RSPAttemptLog.mk N ((List.range N).filter (fun i => !(left i))).length _ _) = _
  change (RSPAttemptLog.mk N ((List.range N).filter (fun i => !(left i))).length _
    ((rspKeptIndices left modes.length N).map (rspIndexedRetained decode C₀ depth modes coins reply)).reverse) = _
  rw [hTests,hWins,hRows]

/-- Appending later verifier coins leaves all tape-indexed source and tag
messages before the tag unchanged. -/
theorem rspIndexedMessage_append (S : QFHEScheme) (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode)
    (N : ℕ) (tape suffix : Str) (hTape : tape.length = N*rspAttemptCoinWidth S κ L bits) (i : ℕ) (hi : i < 2*N) :
    rspIndexedMessage S κ L bits C₀ depth modes (tape ++ suffix) i = rspIndexedMessage S κ L bits C₀ depth modes tape i := by
  let coins := fun j => rspAttemptCoinsAt S κ L bits j (tape ++ suffix)
  let other := fun j => rspAttemptCoinsAt S κ L bits j tape
  have hCoin (j : ℕ) (hj : j ≤ i/2) : coins j = other j := rspAttemptCoinsAt_append S κ L bits N j tape suffix hTape (by omega)
  have hReq := rspIndexedRequest_coins_congr C₀ depth modes coins other (i/2) hCoin
  unfold rspIndexedMessage
  change (if i % 2 = 0 then rspAttemptFirstPacket (rspIndexedRequest C₀ depth modes coins (i/2)) (coins (i/2))
    else (rspIndexedRequest C₀ depth modes coins (i/2)).secondMessage) = _
  rw [hReq,hCoin _ le_rfl]

namespace NativeMeasurement

open NativeFixedTranscript IndependentEnsembleHybrid HonestSourceEval
open scoped Matrix Classical

noncomputable section

/-- The honest physical retained mass uses only the active source coins.
The appended private tape may independently choose the effect, but does
not alter any of the states or attempts to which a fixed effect is applied. -/
theorem HonestRSPSchedule.retainedTapeMass_append {r : ℕ} [NeZero r] (d : HonestRSPSchedule r)
    {S : QFHEScheme} {κ L bits : ℕ} (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (hGrid : r*r ≤ modes.length) (effect : RSPAttemptLog → Matrix (Qubits (r*r*9)) (Qubits (r*r*9)) ℂ)
    (tape suffix : Str) (hTape : tape.length = d.attempts*rspAttemptCoinWidth S κ L bits) :
    d.retainedTapeMass (S := S) (κ := κ) (L := L) (bits := bits) C₀ depth modes hGrid effect (tape++suffix) =
      d.retainedTapeMass (S := S) (κ := κ) (L := L) (bits := bits) C₀ depth modes hGrid effect tape := by
  let left := fun j => rspAttemptCoinsAt S κ L bits j (tape ++ suffix)
  let right := fun j => rspAttemptCoinsAt S κ L bits j tape
  let msg := rspIndexedMessage S κ L bits C₀ depth modes (tape ++ suffix)
  let msg' := rspIndexedMessage S κ L bits C₀ depth modes tape
  let decode := sourceFirstDecoder sourceCircuit.code
  have hCoin (j : ℕ) (hj : j < d.attempts) : left j = right j :=
    rspAttemptCoinsAt_append S κ L bits d.attempts j tape suffix hTape hj
  have hMsg (i : ℕ) (hi : i < 2*d.attempts) : msg i = msg' i :=
    rspIndexedMessage_append S κ L bits C₀ depth modes d.attempts tape suffix hTape i hi
  unfold HonestRSPSchedule.retainedTapeMass
  apply Finset.sum_congr rfl
  intro a _
  let reply := fun j => (rawAttemptReplies d a).getD j ([],[])
  let log := rspIndexedLog decode C₀ depth modes left reply d.attempts
  let other := rspIndexedLog decode C₀ depth modes right reply d.attempts
  let states := fun i => d.attemptState msg a i (zeroState d.attempt.n)
  let states' := fun i => d.attemptState msg' a i (zeroState d.attempt.n)
  have hStates : states = states' := by
    funext i
    have hi := i.isLt
    unfold states states' HonestRSPSchedule.attemptState
    rw [hMsg _ (by omega),hMsg _ (by omega)]
  have hLog : log = other := rspIndexedLog_coins_congr C₀ depth modes decode left right reply d.attempts hCoin
  let mass (l : RSPAttemptLog) (hAttempts : l.attempts = d.attempts) (hb : ∀ q ∈ l.retained, q.attempt < l.attempts)
      (hn : (l.retained.map RSPRetainedPreparation.attempt).Nodup) (u : Fin d.attempts → QState d.attempt.n) :=
    if h : rspAttemptChecks C₀ depth modes.length l = true then
      let hKeep := hGrid.trans (rspAttemptChecks_kept_size h)
      let chosen := (rspTagChosenAttempts r l hKeep hb hn).trans (Fin.castLEEmb hAttempts.le)
      (∏ i : Outside chosen, bornWeight (u i.val)) * ∑ s : RSPTagVertex r → d.AttemptSpectator,
        (quad (effect l) (d.retainedProduct chosen u s)).re
    else 0
  let hb := rspIndexedLog_retained_banks C₀ depth modes decode left reply d.attempts
  let hn := rspIndexedLog_retained_banks C₀ depth modes decode right reply d.attempts
  change mass log rfl hb.1 hb.2 states = mass other rfl hn.1 hn.2 states'
  rw [hStates]
  congr

end

end NativeMeasurement

end QSampVerif.HNTest
