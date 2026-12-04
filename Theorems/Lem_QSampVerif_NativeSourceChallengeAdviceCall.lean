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

/-- At the selected position the average draws exactly one
ciphertext, with the chosen local continuation already fixed. -/
theorem nativeSourceChallengeAdviceCall_selected_average {N : ℕ} {A : Fin N → Type*}
    [∀ j, AddCommMonoid (A j)] [∀ j, SMul ℝ (A j)]
    (S : QFHEScheme) (κ L : ℕ) (selected : Fin N) (mode : Fin N → Option SourcePhysicalPhaseMode)
    (chosen : RSPAttemptCipherCoins S κ L → A selected)
    (other : ∀ j : {j : Fin N // j ≠ selected}, NativeSourceAttemptAdvice S κ L (mode j.val) → A j.val) :
    (∑ a, nativeSourceChallengeAdviceWeight S κ L selected mode selected a •
      nativeSourceChallengeAdviceCall S κ L selected mode chosen other selected a) =
      ∑ cipher, nativeSourceCipherWeight S κ L • chosen cipher := by
  let e : NativeSourceChallengeAdvice S κ L selected mode selected ≃ RSPAttemptCipherCoins S κ L := Equiv.cast (if_pos rfl)
  let value := nativeSourceChallengeAdviceCall S κ L selected mode chosen other selected
  have hAverage : (∑ a, nativeSourceChallengeAdviceWeight S κ L selected mode selected a • value a) =
      ∑ cipher, nativeSourceCipherWeight S κ L • value (e.symm cipher) :=
    nativeSourceChallengeAdvice_selected_sum S κ L selected mode value
  refine hAverage.trans (Finset.sum_congr rfl fun cipher _ => congrArg (nativeSourceCipherWeight S κ L • ·) ?_)
  unfold value nativeSourceChallengeAdviceCall
  rw [dif_pos rfl]
  exact congrArg chosen (e.apply_symm_apply cipher)

/-- Every other physical stage integrates only its own original
private advice. -/
theorem nativeSourceChallengeAdviceCall_other_average {N : ℕ} {A : Fin N → Type*}
    [∀ j, AddCommMonoid (A j)] [∀ j, SMul ℝ (A j)]
    (S : QFHEScheme) (κ L : ℕ) (selected : Fin N) (mode : Fin N → Option SourcePhysicalPhaseMode)
    (chosen : RSPAttemptCipherCoins S κ L → A selected)
    (other : ∀ j : {j : Fin N // j ≠ selected}, NativeSourceAttemptAdvice S κ L (mode j.val) → A j.val)
    (j : {j : Fin N // j ≠ selected}) :
    (∑ a, nativeSourceChallengeAdviceWeight S κ L selected mode j.val a •
      nativeSourceChallengeAdviceCall S κ L selected mode chosen other j.val a) =
      ∑ a, nativeSourceAttemptAdviceWeight S κ L (mode j.val) • other j a := by
  let e : NativeSourceChallengeAdvice S κ L selected mode j.val ≃ NativeSourceAttemptAdvice S κ L (mode j.val) :=
    Equiv.cast (if_neg j.property)
  let value := nativeSourceChallengeAdviceCall S κ L selected mode chosen other j.val
  have hAverage : (∑ a, nativeSourceChallengeAdviceWeight S κ L selected mode j.val a • value a) =
      ∑ a, nativeSourceAttemptAdviceWeight S κ L (mode j.val) • value (e.symm a) :=
    nativeSourceChallengeAdvice_other_sum S κ L selected mode j.val j.property value
  refine hAverage.trans (Finset.sum_congr rfl fun a _ => congrArg (nativeSourceAttemptAdviceWeight S κ L (mode j.val) • ·) ?_)
  unfold value nativeSourceChallengeAdviceCall
  rw [dif_neg j.property]
  exact congrArg (other j) (e.apply_symm_apply a)

/-- Assemble the same fixed physical clock at every ciphertext.
The selected location initially has its actual empty comparison
stage, and all other locations use their own fixed private advice. -/
noncomputable def nativeSourceChallengeAdviceBase {N : ℕ} {A : Fin N → Type*}
    (S : QFHEScheme) (κ L : ℕ) (selected : Fin N) (mode : Fin N → Option SourcePhysicalPhaseMode)
    (cut : A selected)
    (other : ∀ j : {j : Fin N // j ≠ selected}, NativeSourceAttemptAdvice S κ L (mode j.val) → A j.val)
    (rest : NativeSourceUnchallengedAdvice S κ L selected mode) (i : Fin N) : A i :=
  if h : i = selected then h.symm ▸ cut else other ⟨i,h⟩ (rest ⟨i,h⟩)

theorem nativeSourceChallengeAdviceBase_spec {N : ℕ} {A : Fin N → Type*}
    (S : QFHEScheme) (κ L : ℕ) (selected : Fin N) (mode : Fin N → Option SourcePhysicalPhaseMode)
    (cut : A selected)
    (other : ∀ j : {j : Fin N // j ≠ selected}, NativeSourceAttemptAdvice S κ L (mode j.val) → A j.val)
    (rest : NativeSourceUnchallengedAdvice S κ L selected mode) :
    let B := nativeSourceChallengeAdviceBase S κ L selected mode cut other rest
    B selected = cut ∧ ∀ j : {j : Fin N // j ≠ selected}, B j.val = other j (rest j) := by
  intro B
  refine ⟨?_,?_⟩
  · simp only [B,nativeSourceChallengeAdviceBase,dite_true]
  · intro j
    simp only [B,nativeSourceChallengeAdviceBase,dif_neg j.property]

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
