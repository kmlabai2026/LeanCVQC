import Theorems.Lem_QSampVerif_NativeSourceClockLabelDensity

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 5900

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- The independent advice average is unchanged when the native
call's output is assigned to the next literal clock rank. -/
theorem nativeSourceClockLabel_choice {n i j j' : ℕ} {A : Type*} [Fintype A] (h : j = j')
    (work : A → ℕ) (T : ∀ a, NativeSourceLoggedCall (nativeSourceWidth n i) (nativeSourceWidth n j) (work a))
    (weight : A → ℝ) (ρ : NativeSourceLabelState n i) :
    let next (a : A) := (T a).withOutputWidth (congrArg (nativeSourceWidth n) h)
    (⟨j,∑ a, weight a • (T a).labelStep ρ⟩ : Sigma (NativeSourceLabelState n)) =
      ⟨j',∑ a, weight a • (next a).labelStep ρ⟩ := by
  subst j'
  rfl

/-- A nonretained original test or surplus instruction leaves the
live register unchanged at the next literal clock index. -/
theorem nativeSourceClockLabel_stationary {n : ℕ} (windows : RSPKeepWindows) (slot : Fin windows.tagged.length)
    (hTag : (windows.tagged.get slot).2 = false)
    {A : Type*} [Fintype A] (work : A → ℕ)
    (T : ∀ a, NativeSourceLoggedCall (nativeSourceWidth n (nativeSourceAttemptRank windows slot.val))
      (nativeSourceWidth n (nativeSourceAttemptRank windows slot.val)) (work a))
    (weight : A → ℝ) (ρ : NativeSourceLabelState n (nativeSourceAttemptRank windows slot.val)) :
    let rank := nativeSourceAttemptRank windows
    let same : rank slot.val = rank (slot.val+1) := by
      dsimp only [rank]
      rw [nativeSourceAttemptRank_succ,hTag]
      rfl
    let next (a : A) := (T a).withOutputWidth (congrArg (nativeSourceWidth n) same)
    (⟨rank slot.val,∑ a, weight a • (T a).labelStep ρ⟩ : Sigma (NativeSourceLabelState n)) =
      ⟨rank (slot.val+1),∑ a, weight a • (next a).labelStep ρ⟩ := by
  intro rank same next
  exact nativeSourceClockLabel_choice same work T weight ρ

/-- A retained original instruction adds exactly the native source
tag register before the next measured reply. -/
theorem nativeSourceClockLabel_growing {n : ℕ} (windows : RSPKeepWindows) (slot : Fin windows.tagged.length)
    (hTag : (windows.tagged.get slot).2 = true)
    {A : Type*} [Fintype A] (work : A → ℕ)
    (T : ∀ a, NativeSourceLoggedCall (nativeSourceWidth n (nativeSourceAttemptRank windows slot.val))
      (regularTagWidth (nativeSourceWidth n (nativeSourceAttemptRank windows slot.val))) (work a))
    (weight : A → ℝ) (ρ : NativeSourceLabelState n (nativeSourceAttemptRank windows slot.val)) :
    let rank := nativeSourceAttemptRank windows
    let grow : rank slot.val+1 = rank (slot.val+1) := by
      dsimp only [rank]
      rw [nativeSourceAttemptRank_succ,hTag]
      rfl
    let next (a : A) := (T a).withOutputWidth (congrArg (nativeSourceWidth n) grow)
    (⟨rank slot.val+1,∑ a, weight a • (T a).labelStep ρ⟩ : Sigma (NativeSourceLabelState n)) =
      ⟨rank (slot.val+1),∑ a, weight a • (next a).labelStep ρ⟩ := by
  intro rank grow next
  exact nativeSourceClockLabel_choice grow work T weight ρ

end QSampVerif.HNTest.NativeLabel
