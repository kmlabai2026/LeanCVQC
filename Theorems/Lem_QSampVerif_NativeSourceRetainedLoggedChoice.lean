import Theorems.Lem_QSampVerif_NativeSourceRetainedAdvice

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- The fixed cipher and original twirl or axis choice keep their
joint weight after either order of enumeration. -/
theorem nativeSourceRetainedAdvice_average {M : Type*} [AddCommMonoid M] [SMul ℝ M]
    (S : QFHEScheme) (κ L : ℕ) (mode : SourcePhysicalPhaseMode)
    (f : RSPAttemptCipherCoins S κ L → NativeSourceRetainedExtraAdvice mode → M) :
    (∑ a : NativeSourceRetainedAdvice S κ L mode, nativeSourceRetainedAdviceWeight S κ L mode • f a.1 a.2) =
      ∑ extra : NativeSourceRetainedExtraAdvice mode, ∑ cipher : RSPAttemptCipherCoins S κ L,
        nativeSourceRetainedAdviceWeight S κ L mode • f cipher extra := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- A mode with no extra sampled choice uses exactly the original
cipher probability. -/
theorem nativeSourceRetainedAdvice_average_unique {M : Type*} [AddCommMonoid M] [SMul ℝ M]
    (S : QFHEScheme) (κ L : ℕ) (mode : SourcePhysicalPhaseMode)
    (hWeight : nativeSourceRetainedExtraWeight mode = 1) (hUnique : Subsingleton (NativeSourceRetainedExtraAdvice mode))
    (extra : NativeSourceRetainedExtraAdvice mode) (f : RSPAttemptCipherCoins S κ L → M) :
    (∑ a : NativeSourceRetainedAdvice S κ L mode, nativeSourceRetainedAdviceWeight S κ L mode • f a.1) =
      ∑ cipher : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L • f cipher := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun cipher _ => ?_
  rw [Finset.sum_eq_single extra]
  · rw [nativeSourceRetainedAdviceWeight,hWeight,mul_one]
  · intro a _ ha
    exact (ha (hUnique.elim a extra)).elim
  · simp

end QSampVerif.HNTest.NativeLabel
