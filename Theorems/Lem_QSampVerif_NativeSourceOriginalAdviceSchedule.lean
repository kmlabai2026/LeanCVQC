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

theorem nativeSourceAttemptMode_retained (windows : RSPKeepWindows) (mode : Fin windows.before.length → SourcePhysicalPhaseMode)
    (i : Fin windows.tagged.length) (h : (windows.tagged.get i).2 = true) :
    nativeSourceAttemptMode windows mode i =
      some (mode ⟨nativeSourceAttemptRank windows i.val,nativeSourceAttemptRank_lt_of_kept windows i h⟩) := by
  rw [nativeSourceAttemptMode,dif_pos h]

private theorem nativeSourceAttemptRank_retained_injective (windows : RSPKeepWindows)
    (i j : Fin windows.tagged.length) (hi : (windows.tagged.get i).2 = true) (hj : (windows.tagged.get j).2 = true)
    (hRank : nativeSourceAttemptRank windows i.val = nativeSourceAttemptRank windows j.val) : i = j := by
  apply Fin.ext
  by_contra h
  cases lt_or_gt_of_ne h with
  | inl hij =>
    have hNext := nativeSourceAttemptRank_mono windows (Nat.succ_le_of_lt hij)
    rw [show nativeSourceAttemptRank windows (i.val+1) = nativeSourceAttemptRank windows i.val+1 by
      rw [nativeSourceAttemptRank_succ,hi]; rfl] at hNext
    omega
  | inr hji =>
    have hNext := nativeSourceAttemptRank_mono windows (Nat.succ_le_of_lt hji)
    rw [show nativeSourceAttemptRank windows (j.val+1) = nativeSourceAttemptRank windows j.val+1 by
      rw [nativeSourceAttemptRank_succ,hj]; rfl] at hNext
    omega

/-- On a kept literal slot, its rank selects that very same attempt
from the original retained windows. -/
theorem nativeSourceAttemptRank_windowIndex (choose : ℕ → Bool) (K N : ℕ)
    (i : Fin (rspSourceKeepWindows choose K N).tagged.length)
    (h : ((rspSourceKeepWindows choose K N).tagged.get i).2 = true) :
    let windows := rspSourceKeepWindows choose K N
    let k : Fin windows.before.length := ⟨nativeSourceAttemptRank windows i.val,
      nativeSourceAttemptRank_lt_of_kept windows i h⟩
    (windows.before.get k).2 = i.val := by
  intro windows k
  obtain ⟨hRank,hFit,hAt⟩ := nativeSourceAttemptRank_atRetained choose K N k
  let j := (windows.before.get k).2
  have hLen : windows.tagged.length = N := by simp [windows,rspSourceKeepWindows_tagged]
  let slot : Fin windows.tagged.length := ⟨j,by rw [hLen]; exact hFit⟩
  have hTag : (windows.tagged.get slot).2 = true := by
    change windows.tagged[j]? = some (j,true) at hAt
    have hMap := congrArg (Option.map Prod.snd) hAt
    rw [List.getElem?_eq_getElem slot.isLt,Option.map_some,Option.map_some] at hMap
    exact Option.some.inj hMap
  exact congrArg Fin.val (nativeSourceAttemptRank_retained_injective windows slot i hTag h hRank)

theorem nativeSourceOriginalRetainedStep_atClock (P : Prover) (choose : ℕ → Bool) (K N : ℕ)
    (i : Fin (rspSourceKeepWindows choose K N).tagged.length)
    (h : ((rspSourceKeepWindows choose K N).tagged.get i).2 = true) (second : Bool) :
    let windows := rspSourceKeepWindows choose K N
    let k := nativeSourceAttemptRank windows i.val
    nativeOriginalRetainedStep P windows second k = nativeOriginalSourceStep P k i.val second := by
  intro windows k
  have hFit : k < windows.before.length := nativeSourceAttemptRank_lt_of_kept windows i h
  have hIndex := nativeSourceAttemptRank_windowIndex choose K N i h
  rw [nativeOriginalRetainedStep,List.getElem?_eq_getElem hFit,Option.getD_some]
  exact congrArg (fun j => nativeOriginalSourceStep P k j second) hIndex

theorem nativeSourceClockTag_index (choose : ℕ → Bool) (K N : ℕ)
    (i : Fin (rspSourceKeepWindows choose K N).tagged.length) :
    ((rspSourceKeepWindows choose K N).tagged.get i).1 = i.val := by
  change ((rspSourceKeepWindows choose K N).tagged[i.val]'i.isLt).1 = _
  simp only [rspSourceKeepWindows_tagged,List.getElem_map,List.getElem_range]

theorem nativeSourceClockTag_prepare {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d N : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits) :
    let choose := rspIndexedChoice C₀ modes.length d coins
    let windows := rspSourceKeepWindows choose modes.length N
    ∀ (i : Fin windows.tagged.length), (windows.tagged.get i).2 = true →
      ∃ axes, rspIndexedRequest C₀ d modes coins i.val = .prepare axes := by
  intro choose windows i h
  let k : Fin windows.before.length := ⟨nativeSourceAttemptRank windows i.val,
    nativeSourceAttemptRank_lt_of_kept windows i h⟩
  have hIndex : (windows.before.get k).2 = i.val := nativeSourceAttemptRank_windowIndex choose modes.length N i h
  obtain ⟨axes,hRequest⟩ := rspSourceKeepWindows_request_prepare C₀ d N modes coins k
  refine ⟨axes,?_⟩
  exact (congrArg (rspIndexedRequest C₀ d modes coins) hIndex).symm.trans hRequest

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
