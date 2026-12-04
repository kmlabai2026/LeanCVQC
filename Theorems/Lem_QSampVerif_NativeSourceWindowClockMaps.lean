import Theorems.Lem_QSampVerif_NativeSourceOriginalAdviceSchedule
import Theorems.Lem_QSampVerif_NativeSourceLiteralChallenge

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6900

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- Present the actual fixed chronological call at its window ranks.
The original windows only query indices with the corresponding input
and output ranks. -/
noncomputable def nativeSourceClockChannel {V : ℕ → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    (windows : RSPKeepWindows)
    (call : ∀ i : Fin windows.tagged.length,
      V (nativeSourceAttemptRank windows i.val) →ₗ[ℝ] V (nativeSourceAttemptRank windows (i.val+1)))
    (j a b : ℕ) : V a →ₗ[ℝ] V b :=
  if hj : j < windows.tagged.length then
    if h : a = nativeSourceAttemptRank windows j ∧ b = nativeSourceAttemptRank windows (j+1) then
      cast (congrArg₂ (fun k l => V k →ₗ[ℝ] V l) h.1.symm h.2.symm) (call ⟨j,hj⟩)
    else 0
  else 0

theorem nativeSourceClockChannel_at {V : ℕ → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    (windows : RSPKeepWindows)
    (call : ∀ i : Fin windows.tagged.length,
      V (nativeSourceAttemptRank windows i.val) →ₗ[ℝ] V (nativeSourceAttemptRank windows (i.val+1)))
    (i : Fin windows.tagged.length) :
    nativeSourceClockChannel windows call i.val (nativeSourceAttemptRank windows i.val)
      (nativeSourceAttemptRank windows (i.val+1)) = call i := by
  unfold nativeSourceClockChannel
  rw [dif_pos i.isLt,dif_pos ⟨rfl,rfl⟩]
  rfl

theorem nativeSourceClockChannel_sigma {V : ℕ → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    (windows : RSPKeepWindows)
    (call : ∀ i : Fin windows.tagged.length,
      V (nativeSourceAttemptRank windows i.val) →ₗ[ℝ] V (nativeSourceAttemptRank windows (i.val+1)))
    (i : Fin windows.tagged.length) (b : ℕ) (h : b = nativeSourceAttemptRank windows (i.val+1))
    (u : V (nativeSourceAttemptRank windows i.val)) :
    (⟨b,nativeSourceClockChannel windows call i.val (nativeSourceAttemptRank windows i.val) b u⟩ : Sigma V) =
      ⟨nativeSourceAttemptRank windows (i.val+1),call i u⟩ := by
  subst b
  rw [nativeSourceClockChannel_at]

/-- Splitting the fixed physical clock into its original intervening
and retained windows requires no compatibility outside that clock. -/
theorem nativeSourceClockChallenge_read {V : ℕ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (S : QFHEScheme) (κ L : ℕ) (choose : ℕ → Bool) (K N : ℕ) (init : V 0) :
    let windows := rspSourceKeepWindows choose K N
    let rank := nativeSourceAttemptRank windows
    ∀ (selected : Fin windows.tagged.length) (mode : Fin windows.tagged.length → Option SourcePhysicalPhaseMode)
      (call : ∀ i, NativeSourceChallengeAdvice S κ L selected mode i → V (rank i.val) →ₗ[ℝ] V (rank (i.val+1)))
      (observe : V windows.before.length →ₗ[ℝ] ℝ),
      let average (i : Fin windows.tagged.length) := ∑ a, nativeSourceChallengeAdviceWeight S κ L selected mode i a • call i a
      let U (k j : ℕ) := nativeSourceClockChannel windows average j k k
      let R (k j : ℕ) := nativeSourceClockChannel windows average j k (k+1)
      observe (nativeAttemptWindow (U windows.before.length) windows.after
        (dependentChronologicalApply V init windows.before.length (fun i =>
          (R i.val (windows.before.get i).2).comp (nativeAttemptWindow (U i.val) (windows.before.get i).1)))) =
        ∑ rest : NativeSourceUnchallengedAdvice S κ L selected mode,
          nativeSourceUnchallengedAdviceWeight S κ L selected mode *
            ∑ cipher : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L *
              observe (cast (congrArg V (nativeSourceAttemptRank_final windows))
                (dependentChronologicalApply (fun k => V (rank k)) init windows.tagged.length
                  (fun i => call i ((nativeSourceChallengeAdviceEquiv S κ L selected mode).symm (rest,cipher) i)))) := by
  intro windows rank selected mode call observe average U R
  refine nativeSourceLiteralChallenge_terminal S κ L windows init U R selected mode call observe ?_
  intro i u
  have hIndex : (windows.tagged.get i).1 = i.val := nativeSourceClockTag_index choose K N i
  have hNext := nativeSourceAttemptRank_succ windows i
  cases hFlag : (windows.tagged.get i).2 with
  | false =>
    rw [hFlag] at hNext
    have hRank : rank i.val = rank (i.val+1) := hNext.symm
    simp only [hFlag,Bool.false_eq_true,if_false,hIndex]
    exact nativeSourceClockChannel_sigma windows average i (rank i.val) hRank u
  | true =>
    rw [hFlag] at hNext
    have hRank : rank i.val+1 = rank (i.val+1) := hNext.symm
    simp only [hFlag,if_true,hIndex]
    exact nativeSourceClockChannel_sigma windows average i (rank i.val+1) hRank u

end QSampVerif.HNTest.NativeLabel
