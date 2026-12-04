import Theorems.Lem_QSampVerif_NativeSourceChallengeAdvice

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- The original unchallenged calls consume precisely their own
private advice. At the selected slot the caller instead receives the
genuine cipher draw. -/
noncomputable def nativeSourceChallengeAdviceCall {N : ℕ} {A : Fin N → Type*}
    (S : QFHEScheme) (κ L : ℕ) (selected : Fin N) (mode : Fin N → Option SourcePhysicalPhaseMode)
    (chosen : RSPAttemptCipherCoins S κ L → A selected)
    (other : ∀ j : {j : Fin N // j ≠ selected}, NativeSourceAttemptAdvice S κ L (mode j.val) → A j.val)
    (i : Fin N) (a : NativeSourceChallengeAdvice S κ L selected mode i) : A i :=
  if h : i = selected then h.symm ▸ chosen (cast (if_pos h) a)
    else other ⟨i,h⟩ (cast (if_neg h) a)

/-- Joining the advice reproduces the same dependent original array
with its single updated challenge slot. -/
theorem nativeSourceChallengeAdviceCall_update {N : ℕ} {A : Fin N → Type*}
    (S : QFHEScheme) (κ L : ℕ) (selected : Fin N) (mode : Fin N → Option SourcePhysicalPhaseMode)
    (chosen : RSPAttemptCipherCoins S κ L → A selected)
    (other : ∀ j : {j : Fin N // j ≠ selected}, NativeSourceAttemptAdvice S κ L (mode j.val) → A j.val)
    (rest : NativeSourceUnchallengedAdvice S κ L selected mode) (cipher : RSPAttemptCipherCoins S κ L)
    (base : ∀ i, A i) (hBase : ∀ j : {j : Fin N // j ≠ selected}, base j.val = other j (rest j)) :
    (fun i => nativeSourceChallengeAdviceCall S κ L selected mode chosen other i
      ((nativeSourceChallengeAdviceEquiv S κ L selected mode).symm (rest,cipher) i)) =
      Function.update base selected (chosen cipher) := by
  let e := nativeSourceChallengeAdviceEquiv S κ L selected mode
  let packed := e.symm (rest,cipher)
  have hPacked : e packed = (rest,cipher) := e.apply_symm_apply _
  funext i
  by_cases hi : i = selected
  · subst i
    have hCipher : cast (if_pos (show selected = selected from rfl)) (packed selected) = cipher :=
      congrArg Prod.snd hPacked
    rw [Function.update_self,nativeSourceChallengeAdviceCall,dif_pos rfl]
    exact congrArg chosen hCipher
  · let j : {j : Fin N // j ≠ selected} := ⟨i,hi⟩
    have hRest : cast (if_neg hi) (packed i) = rest j := congrArg (fun a => a.1 j) hPacked
    rw [Function.update_of_ne hi,hBase j,nativeSourceChallengeAdviceCall,dif_neg hi]
    exact congrArg (other j) hRest

end QSampVerif.HNTest.NativeLabel
