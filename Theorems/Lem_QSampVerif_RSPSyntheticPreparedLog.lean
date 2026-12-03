import Theorems.Lem_QSampVerif_RSPAttemptCoinSplit
import Theorems.Lem_QSampVerif_RSPLoggedLabelCongruence
import Theorems.Lem_QSampVerif_RSPIndexedReplay

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement

/-- The verifier's original tape representation can realize any finite
array of chosen attempt coins while retaining the later private suffix. -/
theorem exists_rspAttemptTape {S : QFHEScheme} {κ L bits N : ℕ}
    (coins : Fin N → RSPAttemptCoins S κ L bits) (later : Str) :
    ∃ tape : Str, tape.drop (N*rspAttemptCoinWidth S κ L bits) = later ∧
      ∀ i : Fin N, rspAttemptCoinsAt S κ L bits i.val tape = coins i := by
  let setup (i : Fin N) : RSPAttemptSetupCoins bits :=
    Prod.mk (((coins i).keep,(coins i).test),(coins i).tags) (coins i).equatorial
  let cipher (i : Fin N) : RSPAttemptCipherCoins S κ L := ((coins i).keygen,(coins i).encrypt)
  let chart := rspCoinTapeSections S κ L bits N
  let block := chart.symm (setup,cipher)
  let pre := List.ofFn block
  have hSize : pre.length = N*rspAttemptCoinWidth S κ L bits := List.length_ofFn
  refine ⟨pre++later,by rw [← hSize,List.drop_left],?_⟩
  intro i
  rw [rspAttemptCoinsAt_append S κ L bits N i.val pre later hSize i.isLt]
  change rspAttemptCoinsAt S κ L bits i.val (List.ofFn block) = coins i
  rw [← rspCoinTapeSections_parse S κ L bits N block i]
  change rspAttemptCoinsFromSections ((chart block).1 i) ((chart block).2 i) = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem sampleRSPTagAxes_surjective (bits : ℕ) : Function.Surjective (sampleRSPTagAxes bits) := by
  intro tags
  let E : (Fin 8 → Axis) ≃ Fin (5^8) := finFunctionFinEquiv
  let t := E tags
  have hWidth : 5^8 ≤ 2^(tagSampleBits bits) := by
    calc
      5^8 ≤ 2^19 := by decide
      _ ≤ 2^(tagSampleBits bits) := Nat.pow_le_pow_right (by decide) (by unfold tagSampleBits; omega)
  let j := Fin.castLE hWidth t
  refine ⟨(bitsEquivFin (tagSampleBits bits)).symm j,?_⟩
  unfold sampleRSPTagAxes
  rw [Equiv.apply_symm_apply]
  change E.symm (residueTicket j) = tags
  rw [show residueTicket j = t from Fin.ext (Nat.mod_eq_of_lt t.isLt),Equiv.symm_apply_apply]

private theorem completed_rawPairs (rows : List Str) :
    rspCompletedReplies (rows.flatMap (fun w => [w,[]])) = rows.map (fun w => (w,[])) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,rspCompletedReplies,List.map_cons,ih]

private theorem rawPairs_length (rows : List Str) :
    (rows.flatMap (fun w => [w,[]])).length = 2*rows.length := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,ih]
    omega

/-- The literal verifier replay of these already packed synthetic rows has
no tests and retains the prescribed labels. -/
theorem rspPreparedPrefix_allKeeps_of_packed {S : QFHEScheme} (κ L bits C₀ d N : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str)
    (coins : Fin N → RSPAttemptCoins S κ L bits) (reports : Fin N → Str)
    (axes : Fin modes.length → Fin 9 → Axis) (labels : Fin modes.length → Qubits 9)
    (hK : modes.length ≤ N) (hKeep : ∀ i, rspChoosePreparation C₀ modes.length d (coins i).keep = true)
    (hAxes : ∀ i : Fin modes.length,
      rspPreparationAxes modes[i] (bitsEquivFin 2 (coins (Fin.castLE hK i)).equatorial)
        (sampleRSPTagAxes bits (coins (Fin.castLE hK i)).tags) = axes i)
    (hDecode : ∀ i : Fin modes.length,
      rspAttemptDecode decode (.prepare (axes i)) (coins (Fin.castLE hK i)) (reports (Fin.castLE hK i)) = List.ofFn (labels i))
    (hCoins : ∀ i : Fin N, rspAttemptCoinsAt S κ L bits i.val tape = coins i) :
      let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape ((List.ofFn reports).flatMap (fun w => [w,[]]))
      log.tests = 0 ∧ log.wins = 0 ∧ log.retainedLabels = List.ofFn (fun i => (axes i,labels i)) := by
  let raw := (List.ofFn reports).flatMap (fun w => [w,[]])
  have hLen : raw.length = 2*N := by simp only [raw,rawPairs_length,List.length_ofFn]
  change let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw;
    log.tests = 0 ∧ log.wins = 0 ∧ log.retainedLabels = List.ofFn (fun i => (axes i,labels i))
  dsimp only
  rw [rspVerifierPrefixLog_eq_indexed,hLen,show 2*N/2 = N by omega]
  let read (i : ℕ) := rspAttemptCoinsAt S κ L bits i tape
  let reply (i : ℕ) := (rspCompletedReplies raw).getD i ([],[])
  let choose := rspIndexedChoice C₀ modes.length d read
  have hChoose (i : ℕ) (hi : i < N) : choose i = true := by
    change rspChoosePreparation C₀ modes.length d (rspAttemptCoinsAt S κ L bits i tape).keep = true
    rw [hCoins ⟨i,hi⟩]
    exact hKeep ⟨i,hi⟩
  have hKept (n : ℕ) (hn : n ≤ N) : rspKeptIndices choose modes.length n = List.range (min modes.length n) := by
    unfold rspKeptIndices
    have hFilter : (List.range n).filter choose = List.range n := List.filter_eq_self.mpr
      (fun i hi => hChoose i ((List.mem_range.mp hi).trans_le hn))
    rw [hFilter,List.take_range]
  have hNext (i : ℕ) (hi : i < N) : rspIndexedRequest C₀ d modes read i =
      .prepare (rspPreparationAxes (modes.getD (min modes.length i) .computational)
        (bitsEquivFin 2 (read i).equatorial) (sampleRSPTagAxes bits (read i).tags)) := by
    have h := hChoose i hi
    change rspChoosePreparation C₀ modes.length d (read i).keep = true at h
    simp only [rspIndexedRequest,rspAttemptRequestAtCount,h,show rspKeptIndices (rspIndexedChoice C₀ modes.length d read) modes.length i = _ from hKept i hi.le,List.length_range,if_true]
  have hBefore (i : Fin modes.length) : rspIndexedRequest C₀ d modes read i.val = .prepare (axes i) := by
    rw [hNext i.val (i.isLt.trans_le hK),Nat.min_eq_right i.isLt.le,List.getD_eq_getElem _ _ i.isLt]
    change RSPAttemptRequest.prepare (rspPreparationAxes modes[i] (bitsEquivFin 2 (rspAttemptCoinsAt S κ L bits i.val tape).equatorial)
      (sampleRSPTagAxes bits (rspAttemptCoinsAt S κ L bits i.val tape).tags)) = .prepare (axes i)
    rw [show rspAttemptCoinsAt S κ L bits i.val tape = coins (Fin.castLE hK i) from hCoins (Fin.castLE hK i),hAxes i]
  have hReply (i : Fin modes.length) : (reply i.val).1 = reports (Fin.castLE hK i) := by
    have hi : i.val < (List.ofFn reports).length := by simpa only [List.length_ofFn] using i.isLt.trans_le hK
    simp only [reply,raw,completed_rawPairs,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_ofFn,
      dif_pos (i.isLt.trans_le hK),Option.map_some,Option.getD_some]
    rfl
  have hTests : ((List.range N).filter (fun i => !(choose i))).length = 0 := by
    suffices (List.range N).filter (fun i => !(choose i)) = [] by simp [this]
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    simp [hChoose i (List.mem_range.mp hi)]
  have hWins : ((List.range N).filter (rspIndexedWin decode C₀ d modes read reply)).length = 0 := by
    suffices (List.range N).filter (rspIndexedWin decode C₀ d modes read reply) = [] by simp [this]
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    simp only [rspIndexedWin,hNext i (List.mem_range.mp hi),Bool.false_eq_true,not_false_eq_true]
  refine ⟨hTests,hWins,?_⟩
  simp only [RSPAttemptLog.retainedLabels,rspIndexedLog,List.reverse_reverse,List.map_map]
  change (rspKeptIndices choose modes.length N).map
    ((fun row : RSPRetainedPreparation => (row.axes,row.label)) ∘ rspIndexedRetained decode C₀ d modes read reply) = _
  rw [hKept N le_rfl,Nat.min_eq_left hK]
  apply List.ext_getElem
  · simp
  · intro j hj hk
    have hi : j < modes.length := by simpa only [List.length_ofFn] using hk
    let i : Fin modes.length := ⟨j,hi⟩
    rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    change ((rspIndexedRetained decode C₀ d modes read reply i.val).axes,
      (rspIndexedRetained decode C₀ d modes read reply i.val).label) = (axes i,labels i)
    unfold rspIndexedRetained
    rw [hBefore i,hReply i]
    change (axes i,fun j => (rspAttemptDecode decode (.prepare (axes i))
      (rspAttemptCoinsAt S κ L bits i.val tape) (reports (Fin.castLE hK i))).getD j.val false) = (axes i,labels i)
    rw [show rspAttemptCoinsAt S κ L bits i.val tape = coins (Fin.castLE hK i) from hCoins (Fin.castLE hK i),hDecode i]
    congr 1
    funext j
    rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos j.isLt]
    rfl

/-- If every original attempt chooses preparation, the chosen coins and
raw reports realize the prescribed first K axes and labels. Attempts
after K keep their literal clock positions without adding to the log. -/
theorem rspPreparedPrefix_allKeeps {S : QFHEScheme} (κ L bits C₀ d N cap : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (later : Str)
    (coins : Fin N → RSPAttemptCoins S κ L bits) (reports : Fin N → Str)
    (axes : Fin modes.length → Fin 9 → Axis) (labels : Fin modes.length → Qubits 9)
    (hK : modes.length ≤ N) (hKeep : ∀ i, rspChoosePreparation C₀ modes.length d (coins i).keep = true)
    (hCap : ∀ i, (reports i).length ≤ cap)
    (hAxes : ∀ i : Fin modes.length,
      rspPreparationAxes modes[i] (bitsEquivFin 2 (coins (Fin.castLE hK i)).equatorial)
        (sampleRSPTagAxes bits (coins (Fin.castLE hK i)).tags) = axes i)
    (hDecode : ∀ i : Fin modes.length,
      rspAttemptDecode decode (.prepare (axes i)) (coins (Fin.castLE hK i)) (reports (Fin.castLE hK i)) = List.ofFn (labels i)) :
    ∃ tape raw, tape.drop (N*rspAttemptCoinWidth S κ L bits) = later ∧ raw.length = 2*N ∧
      (∀ w ∈ raw, w.length ≤ cap) ∧
      let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw
      log.tests = 0 ∧ log.wins = 0 ∧ log.retainedLabels = List.ofFn (fun i => (axes i,labels i)) := by
  obtain ⟨tape,hTape,hCoins⟩ := exists_rspAttemptTape coins later
  let raw := (List.ofFn reports).flatMap (fun w => [w,[]])
  have hLen : raw.length = 2*N := by simp only [raw,rawPairs_length,List.length_ofFn]
  have hWidth : ∀ w ∈ raw, w.length ≤ cap := by
    intro w hw
    obtain ⟨row,hRow,hMem⟩ := List.mem_flatMap.mp hw
    rcases List.mem_cons.mp hMem with rfl | hEmpty
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hRow
      exact hCap i
    · obtain rfl := List.mem_singleton.mp hEmpty
      exact Nat.zero_le _
  refine ⟨tape,raw,hTape,hLen,hWidth,?_⟩
  exact rspPreparedPrefix_allKeeps_of_packed κ L bits C₀ d N modes decode tape coins reports
    axes labels hK hKeep hAxes hDecode hCoins

end QSampVerif.HNTest
