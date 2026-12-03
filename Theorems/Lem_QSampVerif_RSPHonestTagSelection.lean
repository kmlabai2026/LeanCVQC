import Theorems.Lem_QSampVerif_RSPHonestCounterLaw
import Theorems.Lem_QSampVerif_RSPHonestTagPlacement

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeMeasurement

private theorem list_getElem_of_eq {X : Type} {l q : List X}
    (e : l = q) (i : ℕ) (hi : i < l.length) (hq : i < q.length) : l[i] = q[i] := by
  subst q
  rfl

theorem rspKeptIndices_congr (choose other : ℕ → Bool) (K N : ℕ)
    (h : ∀ i < N, choose i = other i) :
    rspKeptIndices choose K N = rspKeptIndices other K N := by
  unfold rspKeptIndices
  exact congrArg (fun rows : List ℕ => rows.take K) (List.filter_congr fun i hi => h i (List.mem_range.mp hi))

/-- A selected attempt is a preparation. Its rank is the exact retained
count at that point, which determines the computation basis request. -/
theorem rspKeptIndices_rank (choose : ℕ → Bool) (K N i : ℕ)
    (hi : i < (rspKeptIndices choose K N).length) :
    let j := (rspKeptIndices choose K N)[i]
    j < N ∧ choose j = true ∧ (rspKeptIndices choose K j).length = i := by
  induction N with
  | zero => simp [rspKeptIndices] at hi
  | succ n ih =>
    let l := rspKeptIndices choose K n
    let add := choose n && decide (l.length < K)
    have hStep : rspKeptIndices choose K (n + 1) = if add then l ++ [n] else l :=
      rspKeptIndices_succ choose K n
    change _ ∧ _ ∧ _
    cases h : add
    · have hList : rspKeptIndices choose K (n + 1) = l := by
        simpa only [h, Bool.false_eq_true, if_false] using hStep
      have hBound : i < l.length := hList ▸ hi
      have hIdx : (rspKeptIndices choose K (n + 1))[i] = l[i] := by
        exact list_getElem_of_eq hList i hi hBound
      rw [hIdx]
      have hh := ih hBound
      exact ⟨hh.1.trans (Nat.lt_succ_self n), hh.2⟩
    · have hTrue : choose n = true := (Bool.and_eq_true_iff.mp h).1
      have hList : rspKeptIndices choose K (n + 1) = l ++ [n] := by simpa only [h, if_true] using hStep
      have hBound : i < (l ++ [n]).length := hList ▸ hi
      have hIdx : (rspKeptIndices choose K (n + 1))[i] = (l ++ [n])[i] := by
        exact list_getElem_of_eq hList i hi hBound
      rw [hIdx]
      by_cases hBefore : i < l.length
      · rw [List.getElem_append_left hBefore]
        have hh := ih hBefore
        exact ⟨hh.1.trans (Nat.lt_succ_self n), hh.2⟩
      · have hEq : i = l.length := by simp only [List.length_append, List.length_cons, List.length_nil] at hBound; omega
        rw [List.getElem_append_right (by omega), List.getElem_singleton]
        exact ⟨Nat.lt_succ_self n, hTrue, hEq.symm⟩

variable {S : QFHEScheme} {κ L bits : ℕ}

/-- The indexed transcript log preserves valid distinct physical banks,
regardless of the contents of any measured reply. -/
theorem rspIndexedLog_retained_banks (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (decode : RSPFirstDecoder) (coins : ℕ → RSPAttemptCoins S κ L bits) (replies : ℕ → Str × Str) (N : ℕ) :
    let log := rspIndexedLog decode C₀ depth modes coins replies N
    (∀ p ∈ log.retained, p.attempt < log.attempts) ∧ (log.retained.map RSPRetainedPreparation.attempt).Nodup := by
  let choose := rspIndexedChoice C₀ modes.length depth coins
  let selected := rspKeptIndices choose modes.length N
  let read := rspIndexedRetained decode C₀ depth modes coins replies
  have hRead (i : ℕ) : (read i).attempt = i := rfl
  change (∀ p ∈ (selected.map read).reverse, p.attempt < N) ∧
    ((selected.map read).reverse.map RSPRetainedPreparation.attempt).Nodup
  constructor
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
    have hBound := List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take hi)).1
    exact hBound
  · have hMap : RSPRetainedPreparation.attempt ∘ read = id := funext hRead
    simp only [List.map_reverse, List.nodup_reverse, List.map_map, hMap, List.map_id, selected, rspKeptIndices]
    exact ((List.nodup_range).filter choose).take

/-- The chronological row in the original private log consists of the
indexed preparation data from exactly the chosen attempt order. -/
theorem rspIndexedLog_keptRow {r : ℕ} [NeZero r] (C₀ depth : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (replies : ℕ → Str × Str) (N : ℕ)
    (hKeep : r * r ≤ (rspIndexedLog decode C₀ depth modes coins replies N).retained.length)
    (v : RSPTagVertex r) :
    let choose := rspIndexedChoice C₀ modes.length depth coins
    let selected := rspKeptIndices choose modes.length N
    let rank := rspTagVertexOrder r v
    let attempt := selected[rank.val]'(by
      apply rank.isLt.trans_le
      simpa only [rspIndexedLog, List.length_reverse, List.length_map] using hKeep)
    let axes := rspPreparationAxes (modes.getD rank.val .computational)
      (bitsEquivFin 2 (coins attempt).equatorial) (sampleRSPTagAxes bits (coins attempt).tags)
    let lab := rspAttemptDecode decode (.prepare axes) (coins attempt) (replies attempt).1
    rspIndexedRequest C₀ depth modes coins attempt = .prepare axes ∧
      keptAtTagVertex r (rspIndexedLog decode C₀ depth modes coins replies N) hKeep v =
        ⟨attempt, axes, fun j => lab.getD j.val false⟩ := by
  let choose := rspIndexedChoice C₀ modes.length depth coins
  let selected := rspKeptIndices choose modes.length N
  let rank := rspTagVertexOrder r v
  have hLen : rank.val < selected.length := rank.isLt.trans_le
    (by simpa only [rspIndexedLog, List.length_reverse, List.length_map] using hKeep)
  let attempt := selected[rank.val]
  let axes := rspPreparationAxes (modes.getD rank.val .computational)
      (bitsEquivFin 2 (coins attempt).equatorial) (sampleRSPTagAxes bits (coins attempt).tags)
  let lab := rspAttemptDecode decode (.prepare axes) (coins attempt) (replies attempt).1
  have hRank : attempt < N ∧ choose attempt = true ∧
      (rspKeptIndices choose modes.length attempt).length = rank.val :=
    rspKeptIndices_rank choose modes.length N rank.val hLen
  have hReq : rspIndexedRequest C₀ depth modes coins attempt = .prepare axes := by
    have hc : rspChoosePreparation C₀ modes.length depth (coins attempt).keep = true := hRank.2.1
    unfold rspIndexedRequest rspAttemptRequestAtCount
    rw [if_pos hc]
    change RSPAttemptRequest.prepare
      (rspPreparationAxes (modes.getD (rspKeptIndices choose modes.length attempt).length .computational)
        (bitsEquivFin 2 (coins attempt).equatorial) (sampleRSPTagAxes bits (coins attempt).tags)) = _
    rw [hRank.2.2]
  change _ ∧ keptAtTagVertex r (rspIndexedLog decode C₀ depth modes coins replies N) hKeep v =
      ⟨attempt, axes, fun j => lab.getD j.val false⟩
  refine ⟨hReq, ?_⟩
  unfold keptAtTagVertex
  simp only [rspIndexedLog, List.get_eq_getElem, List.reverse_reverse, List.getElem_map]
  change rspIndexedRetained decode C₀ depth modes coins replies attempt = _
  unfold rspIndexedRetained
  rw [hReq]

/-- Retained physical addresses are fixed by the keep coins, even when
their decoded labels and the other outcomes of the prefix change. -/
theorem rspIndexedTagChosen_congr {r : ℕ} [NeZero r] (C₀ depth N : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (coins other : ℕ → RSPAttemptCoins S κ L bits) (replies otherReplies : ℕ → Str × Str)
    (hChoice : ∀ i < N, rspIndexedChoice C₀ modes.length depth coins i = rspIndexedChoice C₀ modes.length depth other i)
    (hKeep : r * r ≤ (rspIndexedLog decode C₀ depth modes coins replies N).retained.length)
    (hOther : r * r ≤ (rspIndexedLog decode C₀ depth modes other otherReplies N).retained.length) :
    let l := rspIndexedLog decode C₀ depth modes coins replies N
    let o := rspIndexedLog decode C₀ depth modes other otherReplies N
    let hl := rspIndexedLog_retained_banks C₀ depth modes decode coins replies N
    let ho := rspIndexedLog_retained_banks C₀ depth modes decode other otherReplies N
    rspTagChosenAttempts r l hKeep hl.1 hl.2 = rspTagChosenAttempts r o hOther ho.1 ho.2 := by
  let l := rspIndexedLog decode C₀ depth modes coins replies N
  let o := rspIndexedLog decode C₀ depth modes other otherReplies N
  let left := rspKeptIndices (rspIndexedChoice C₀ modes.length depth coins) modes.length N
  let right := rspKeptIndices (rspIndexedChoice C₀ modes.length depth other) modes.length N
  have hLists : left = right := rspKeptIndices_congr _ _ _ _ hChoice
  dsimp only
  apply Function.Embedding.ext
  intro v
  apply Fin.ext
  change (keptAtTagVertex r l hKeep v).attempt = (keptAtTagVertex r o hOther v).attempt
  have hRowL := congrArg RSPRetainedPreparation.attempt
    (rspIndexedLog_keptRow C₀ depth modes decode coins replies N hKeep v).2
  have hRowR := congrArg RSPRetainedPreparation.attempt
    (rspIndexedLog_keptRow C₀ depth modes decode other otherReplies N hOther v).2
  rw [hRowL, hRowR]
  let i := (rspTagVertexOrder r v).val
  have hL : i < left.length := (rspTagVertexOrder r v).isLt.trans_le
    (by simpa only [rspIndexedLog, List.length_reverse, List.length_map] using hKeep)
  have hR : i < right.length := hLists ▸ hL
  change left[i]'hL = right[i]'hR
  exact list_getElem_of_eq hLists i hL hR

/-- Resampling a preparation packet's cryptographic coins and report cannot
change the source counters. Test rows keep their complete observed packet. -/
theorem rspIndexedChecks_eq_of_tests (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (decode : RSPFirstDecoder) (coins other : ℕ → RSPAttemptCoins S κ L bits)
    (replies otherReplies : ℕ → Str × Str) (N : ℕ)
    (hChoice : ∀ i < N, rspIndexedChoice C₀ modes.length depth coins i = rspIndexedChoice C₀ modes.length depth other i)
    (hTest : ∀ i < N, rspIndexedChoice C₀ modes.length depth coins i = false →
      coins i = other i ∧ replies i = otherReplies i)
    (hCal : 0 < rspCalibrationNumerator C₀ modes.length depth) :
    rspAttemptChecks C₀ depth modes.length (rspIndexedLog decode C₀ depth modes coins replies N) =
      rspAttemptChecks C₀ depth modes.length (rspIndexedLog decode C₀ depth modes other otherReplies N) := by
  have hClass (i : Fin N) : NativeMeasurement.rspOutcomeClass C₀ depth modes decode coins replies i.val =
      NativeMeasurement.rspOutcomeClass C₀ depth modes decode other otherReplies i.val := by
    unfold NativeMeasurement.rspOutcomeClass
    rw [← hChoice i.val i.isLt]
    cases h : rspIndexedChoice C₀ modes.length depth coins i.val
    · obtain ⟨hC, hR⟩ := hTest i.val i.isLt h
      have hc : rspChoosePreparation C₀ modes.length depth (coins i.val).keep = false := h
      have ho := hc
      rw [hC] at ho
      simp only [rspIndexedWin, rspIndexedRequest, rspAttemptRequestAtCount, ho,
        Bool.false_eq_true, if_false, hC, hR]
    · rfl
  apply Bool.eq_iff_iff.mpr
  have hL := NativeMeasurement.rspIndexedChecks_iff C₀ depth modes decode coins replies N hCal
  have hR := NativeMeasurement.rspIndexedChecks_iff C₀ depth modes decode other otherReplies N hCal
  dsimp only at hL hR
  rw [hL, hR]
  simp only [hClass]

end QSampVerif.HNTest
