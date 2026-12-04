import Theorems.Lem_QSampVerif_NativeSourceSparseReplay
import Theorems.Lem_QSampVerif_NativeSourceOriginalAdviceSchedule
import Theorems.Lem_QSampVerif_RSPSourceSetupSeparation

set_option autoImplicit false
set_option maxRecDepth 9800
set_option maxHeartbeats 2100000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- The sparse replay and the original-window expansion use the same
rank on every literal attempt, including tests and surplus attempts. -/
theorem NativeSourceHistoryInputs.sparseRank_eq_windowRank {rounds bits : ℕ} (S : QFHEScheme)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (x : NativeSourceHistoryInputs rounds modes.length bits)
    (j : ℕ) (hj : j ≤ rounds) :
    let coins := fun i => rspAttemptCoinsAt S κ L bits i x.original
    let windows := rspSourceKeepWindows (rspIndexedChoice C₀ modes.length d coins) modes.length rounds
    nativeSparseChartCount (x.retain S C₀ κ L d modes) j = nativeSourceAttemptRank windows j := by
  intro coins windows
  let choose := rspIndexedChoice C₀ modes.length d coins
  let keep := x.retain S C₀ κ L d modes
  change nativeSparseChartCount keep j = nativeSourceAttemptRank windows j
  induction j with
  | zero => exact (nativeSourceAttemptRank_zero windows).symm
  | succ i ih =>
    let t : Fin rounds := ⟨i,hj⟩
    let tag := decide (i ∈ rspKeptIndices choose modes.length rounds)
    have hTag : tag = keep i := by
      apply Bool.eq_iff_iff.mpr
      simp only [tag,decide_eq_true_eq]
      rw [rspKeptIndices_mem_at choose modes.length t.isLt]
      change (choose i = true ∧ (rspKeptIndices choose modes.length i).length < modes.length) ↔
        (choose i && decide ((rspKeptIndices choose modes.length i).length < modes.length)) = true
      simp only [Bool.and_eq_true,decide_eq_true_eq]
    have hRank : nativeSourceAttemptRank windows (i+1) = nativeSourceAttemptRank windows i + tag.toNat :=
      nativeSourceAttemptRank_literal_succ choose modes.length rounds t
    rw [hRank,hTag]
    simp only [nativeSparseChartCount,ih (Nat.le_of_succ_le hj)]
    cases keep i <;> simp

/-- Every tagged native window carries the literal attempt number and
the exact keep flag used by sparse original raw replay. -/
theorem NativeSourceHistoryInputs.sparseWindowTag {rounds bits : ℕ} (S : QFHEScheme)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (x : NativeSourceHistoryInputs rounds modes.length bits) :
    let coins := fun j => rspAttemptCoinsAt S κ L bits j x.original
    let choose := rspIndexedChoice C₀ modes.length d coins
    let windows := rspSourceKeepWindows choose modes.length rounds
    ∀ i : Fin windows.tagged.length, windows.tagged.get i = (i.val,x.retain S C₀ κ L d modes i.val) := by
  intro coins choose windows i
  have hLen : windows.tagged.length = rounds := by simp [windows,rspSourceKeepWindows_tagged]
  have hi : i.val < rounds := hLen ▸ i.isLt
  have hIndex : (windows.tagged.get i).1 = i.val := by
    change (windows.tagged[i.val]'i.isLt).1 = _
    simp only [windows,rspSourceKeepWindows_tagged,List.getElem_map,List.getElem_range]
  apply Prod.ext hIndex
  have hTag : (windows.tagged.get i).2 = decide (i.val ∈ rspKeptIndices choose modes.length rounds) := by
    change (windows.tagged[i.val]'i.isLt).2 = _
    simp only [windows,rspSourceKeepWindows_tagged,List.getElem_map,List.getElem_range]
  rw [hTag]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,rspKeptIndices_mem_at choose modes.length hi]
  change (choose i.val = true ∧ (rspKeptIndices choose modes.length i.val).length < modes.length) ↔
    (choose i.val && decide ((rspKeptIndices choose modes.length i.val).length < modes.length)) = true
  simp only [Bool.and_eq_true,decide_eq_true_eq]

/-- The sparse replay rank has exactly the growth used by the tagged
window transfers, without a separate cast on each incoming ket. -/
theorem NativeSourceHistoryInputs.sparseWindowGrowth {rounds bits : ℕ} (S : QFHEScheme)
    (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (x : NativeSourceHistoryInputs rounds modes.length bits) :
    let coins := fun j => rspAttemptCoinsAt S κ L bits j x.original
    let windows := rspSourceKeepWindows (rspIndexedChoice C₀ modes.length d coins) modes.length rounds
    let keep := x.retain S C₀ κ L d modes
    let rank := nativeSparseChartCount keep
    ∀ i : Fin windows.tagged.length, rank (i.val+1) = rank i.val + (windows.tagged.get i).2.toNat := by
  intro coins windows keep rank i
  have h := congrArg Prod.snd (x.sparseWindowTag S C₀ d κ L modes i)
  change (windows.tagged.get i).2 = keep i.val at h
  rw [h]
  change (if keep i.val then rank i.val+1 else rank i.val) = rank i.val + (keep i.val).toNat
  cases keep i.val <;> rfl

/-- The complete original score and shortage check on a surviving branch
forces every original retained window to be present. -/
theorem NativeSourceHistoryInputs.fullWindows_of_accepted {rounds bits : ℕ} {P : Prover} (S : QFHEScheme)
    (right : Bool) (decode : RSPFirstDecoder) (C₀ d κ L clip : ℕ) (modes : List RSPComputationMode)
    (x : NativeSourceHistoryInputs rounds modes.length bits) (p : NativeArenaHistory (ScheduledHistoryReport P) rounds) :
    let coins := fun i => rspAttemptCoinsAt S κ L bits i x.original
    let c := x.counters S right decode C₀ d κ L clip modes p
    let windows := rspSourceKeepWindows (rspIndexedChoice C₀ modes.length d coins) modes.length rounds
    rspMarkedAccepted C₀ modes.length d c.keeps.val c.tests.val c.wins.val c.aborted = true → windows.before.length = modes.length := by
  intro coins c windows hAccepted
  have hCount : modes.length ≤ c.keeps.val := by
    simp only [rspMarkedAccepted,Bool.and_eq_true,decide_eq_true_eq] at hAccepted
    exact hAccepted.1.2
  have hLength : windows.before.length = (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length rounds).length := by
    have h := congrArg List.length (rspSourceKeepWindows_spec (rspIndexedChoice C₀ modes.length d coins) modes.length rounds).1
    simpa only [windows,List.length_map] using h
  have hKeep := rspIndexedMarkedCounters_log decode C₀ d modes coins (scheduledHistoryReplies clip p) x.tape
    (scheduledHistoryBad p) (x.expected S right C₀ d κ L modes) rounds
  have hValue : c.keeps.val = ((List.range rounds).filter (rspIndexedChoice C₀ modes.length d coins)).length := hKeep.1
  rw [hLength,rspKeptIndices_count,← hValue,min_eq_left hCount]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
