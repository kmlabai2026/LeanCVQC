import Theorems.Lem_QSampVerif_NativeSourceWindowClockMaps

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

theorem nativeSourceClockChannel_atRanks {V : ℕ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (windows : RSPKeepWindows)
    (call : ∀ i : Fin windows.tagged.length,
      V (nativeSourceAttemptRank windows i.val) →ₗ[ℝ] V (nativeSourceAttemptRank windows (i.val+1)))
    (i : Fin windows.tagged.length) (a b : ℕ)
    (hIn : nativeSourceAttemptRank windows i.val = a) (hOut : nativeSourceAttemptRank windows (i.val+1) = b) :
    nativeSourceClockChannel windows call i.val a b =
      cast (congrArg₂ (fun k l => V k →ₗ[ℝ] V l) hIn hOut) (call i) := by
  subst a
  subst b
  exact nativeSourceClockChannel_at windows call i

private theorem nativeSourceClockPosition_onRecord (choose : ℕ → Bool) (K N i : ℕ) (keep : Bool)
    (hFit : i < N) (hGet : (rspSourceKeepWindows choose K N).tagged[i]? = some (i,keep)) :
    ∃ h : i < (rspSourceKeepWindows choose K N).tagged.length,
      ((rspSourceKeepWindows choose K N).tagged.get ⟨i,h⟩).2 = keep := by
  have hi : i < (rspSourceKeepWindows choose K N).tagged.length := by
    simpa only [rspSourceKeepWindows_tagged,List.length_map,List.length_range] using hFit
  refine ⟨hi,?_⟩
  rw [List.getElem?_eq_getElem hi] at hGet
  exact congrArg Prod.snd (Option.some.inj hGet)

/-- Every original test or surplus preparation belongs to a
stationary chart, including those that follow the final kept reply. -/
theorem nativeSourceClockPosition_unretained (choose : ℕ → Bool) (K N : ℕ) :
    let W := rspSourceKeepWindows choose K N
    let rank := nativeSourceAttemptRank W
    ∀ k i, ((∃ p : Fin W.before.length, p.val = k ∧ i ∈ (W.before.get p).1) ∨
      (k = W.before.length ∧ i ∈ W.after)) →
      ∃ h : i < W.tagged.length, (W.tagged.get ⟨i,h⟩).2 = false ∧ rank i = k ∧ rank (i+1) = k := by
  intro W rank k i h
  have hRaw : rank i = k ∧ i < N ∧ W.tagged[i]? = some (i,false) := by
    rcases h with ⟨p, hp, hi⟩ | ⟨hk, hi⟩
    · obtain ⟨j,hj,hGet⟩ := List.mem_iff_getElem.mp hi
      have hStage := nativeSourceAttemptRank_inBefore choose K N p ⟨j,hj⟩
      change rank ((W.before.get p).1[j]) = p.val ∧ (W.before.get p).1[j] < N ∧
        W.tagged[(W.before.get p).1[j]]? = some ((W.before.get p).1[j],false) at hStage
      rwa [hGet,hp] at hStage
    · obtain ⟨j,hj,hGet⟩ := List.mem_iff_getElem.mp hi
      have hStage := nativeSourceAttemptRank_inAfter choose K N ⟨j,hj⟩
      change rank W.after[j] = W.before.length ∧ W.after[j] < N ∧ W.tagged[W.after[j]]? = some (W.after[j],false) at hStage
      rwa [hGet,← hk] at hStage
  obtain ⟨hRank,hFit,hGet⟩ := hRaw
  obtain ⟨hi,hFlag⟩ := nativeSourceClockPosition_onRecord choose K N i false hFit hGet
  refine ⟨hi,hFlag,hRank,?_⟩
  have hNext := nativeSourceAttemptRank_succ W ⟨i,hi⟩
  rw [hFlag] at hNext
  exact hNext.trans hRank

/-- The original retained positions grow the same live chart by
exactly one source register at their literal clock indices. -/
theorem nativeSourceClockPosition_retained (choose : ℕ → Bool) (K N : ℕ)
    (k : Fin (rspSourceKeepWindows choose K N).before.length) :
    let W := rspSourceKeepWindows choose K N
    let i := (W.before.get k).2
    let rank := nativeSourceAttemptRank W
    ∃ h : i < W.tagged.length, (W.tagged.get ⟨i,h⟩).2 = true ∧ rank i = k.val ∧ rank (i+1) = k.val+1 := by
  intro W i rank
  obtain ⟨hRank,hFit,hGet⟩ := nativeSourceAttemptRank_atRetained choose K N k
  obtain ⟨hi,hFlag⟩ := nativeSourceClockPosition_onRecord choose K N i true hFit hGet
  have hNext := nativeSourceAttemptRank_succ W ⟨i,hi⟩
  rw [hFlag] at hNext
  exact ⟨hi,hFlag,hRank,hNext.trans (congrArg (·+1) hRank)⟩

end QSampVerif.HNTest.NativeLabel
