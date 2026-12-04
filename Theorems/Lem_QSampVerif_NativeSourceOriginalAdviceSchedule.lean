import Theorems.Lem_QSampVerif_NativeSourceRetainedAdvice
import Theorems.Lem_QSampVerif_NativeSourceChronologyIntervals

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest.NativeLabel

theorem nativeSourceAttemptRank_lt_of_kept (windows : RSPKeepWindows) (i : Fin windows.tagged.length)
    (h : (windows.tagged.get i).2 = true) : nativeSourceAttemptRank windows i.val < windows.before.length := by
  have hNext := nativeSourceAttemptRank_le windows (i.val+1)
  rw [nativeSourceAttemptRank_succ windows i,h] at hNext
  exact Nat.lt_of_succ_le hNext

/-- The original attempt clock chooses the prescribed physical mode
at each retained position. Every test and surplus attempt keeps only
its own ciphertext choice. -/
def nativeSourceAttemptMode (windows : RSPKeepWindows) (mode : Fin windows.before.length → SourcePhysicalPhaseMode)
    (i : Fin windows.tagged.length) : Option SourcePhysicalPhaseMode :=
  if h : (windows.tagged.get i).2 = true then some (mode ⟨nativeSourceAttemptRank windows i.val,
    nativeSourceAttemptRank_lt_of_kept windows i h⟩) else none

theorem nativeSourceAttemptMode_stationary (windows : RSPKeepWindows) (mode : Fin windows.before.length → SourcePhysicalPhaseMode)
    (i : Fin windows.tagged.length) (h : (windows.tagged.get i).2 = false) :
    nativeSourceAttemptMode windows mode i = none := by
  unfold nativeSourceAttemptMode
  rw [dif_neg (by rw [h]; decide)]

theorem nativeSourceAttemptMode_atRetained (choose : ℕ → Bool) (K N : ℕ)
    (mode : Fin (rspSourceKeepWindows choose K N).before.length → SourcePhysicalPhaseMode)
    (k : Fin (rspSourceKeepWindows choose K N).before.length) :
    let windows := rspSourceKeepWindows choose K N
    let i := (windows.before.get k).2
    ∃ h : i < windows.tagged.length, nativeSourceAttemptMode windows mode ⟨i,h⟩ = some (mode k) := by
  intro windows i
  obtain ⟨hRank,hFit,hAt⟩ := nativeSourceAttemptRank_atRetained choose K N k
  have hLen : windows.tagged.length = N := by simp [windows,rspSourceKeepWindows_tagged]
  have hi : i < windows.tagged.length := by simpa only [hLen] using hFit
  refine ⟨hi,?_⟩
  have hTag : (windows.tagged.get ⟨i,hi⟩).2 = true := by
    change windows.tagged[i]? = some (i,true) at hAt
    have h := congrArg (Option.map Prod.snd) hAt
    rw [List.getElem?_eq_getElem hi,Option.map_some,Option.map_some] at h
    exact Option.some.inj h
  rw [nativeSourceAttemptMode,dif_pos hTag]
  exact congrArg (fun b => some (mode b)) (Fin.ext hRank)

/-- The actual kept occurrence is represented on the original attempt
clock, so the rest of the physical advice excludes exactly that draw. -/
abbrev NativeSourceOriginalFixedAdvice (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (mode : Fin windows.before.length → SourcePhysicalPhaseMode)
    (selected : Fin windows.tagged.length) :=
  NativeSourceUnchallengedAdvice S κ L selected (nativeSourceAttemptMode windows mode)

end QSampVerif.HNTest.NativeLabel
