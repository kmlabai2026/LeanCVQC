import Theorems.Lem_QSampVerif_NativeSourceOriginalAdviceSchedule

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- The literal selected slot draws only its genuine challenge
ciphertext. Every other slot retains its own original private advice,
including the mode's independent twirl and axis coins. -/
def NativeSourceChallengeAdvice {N : ℕ} (S : QFHEScheme) (κ L : ℕ) (selected : Fin N)
    (mode : Fin N → Option SourcePhysicalPhaseMode) (i : Fin N) : Type :=
  if i = selected then RSPAttemptCipherCoins S κ L else NativeSourceAttemptAdvice S κ L (mode i)

instance nativeSourceChallengeAdvice_fintype {N : ℕ} (S : QFHEScheme) (κ L : ℕ) (selected : Fin N)
    (mode : Fin N → Option SourcePhysicalPhaseMode) (i : Fin N) :
    Fintype (NativeSourceChallengeAdvice S κ L selected mode i) := by
  unfold NativeSourceChallengeAdvice
  split
  · exact inferInstance
  · exact inferInstance

noncomputable def nativeSourceChallengeAdviceWeight {N : ℕ} (S : QFHEScheme) (κ L : ℕ) (selected : Fin N)
    (mode : Fin N → Option SourcePhysicalPhaseMode) (i : Fin N) :
    NativeSourceChallengeAdvice S κ L selected mode i → ℝ :=
  if i = selected then fun _ => nativeSourceCipherWeight S κ L else fun _ => nativeSourceAttemptAdviceWeight S κ L (mode i)

/-- Recover the original cryptographic seeds from a slot's private
advice without reading any twirl or forced-axis sample. -/
def nativeSourceAttemptCipherAdvice (S : QFHEScheme) (κ L : ℕ) :
    (mode : Option SourcePhysicalPhaseMode) → NativeSourceAttemptAdvice S κ L mode → RSPAttemptCipherCoins S κ L
  | none, a => a
  | some _, a => a.1

/-- Freeze the source controller's private test keys and full setup.
The selected slot is a preparation, so its dummy cipher is used only
to totalize the fixed controller input. -/
def nativeSourceUnchallengedCiphers {N : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (selected : Fin N) (mode : Fin N → Option SourcePhysicalPhaseMode)
    (rest : NativeSourceUnchallengedAdvice S κ L selected mode) (dummy : RSPAttemptCipherCoins S κ L) :
    Fin N → RSPAttemptCipherCoins S κ L :=
  fun i => if h : i = selected then dummy else nativeSourceAttemptCipherAdvice S κ L (mode i) (rest ⟨i,h⟩)

theorem nativeSourceChallengeAdvice_selected_sum {N : ℕ} {V : Type*} [AddCommMonoid V] [SMul ℝ V]
    (S : QFHEScheme) (κ L : ℕ) (selected : Fin N) (mode : Fin N → Option SourcePhysicalPhaseMode)
    (value : NativeSourceChallengeAdvice S κ L selected mode selected → V) :
    let e : NativeSourceChallengeAdvice S κ L selected mode selected ≃ RSPAttemptCipherCoins S κ L :=
      Equiv.cast (if_pos rfl)
    (∑ a, nativeSourceChallengeAdviceWeight S κ L selected mode selected a • value a) =
      ∑ c : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L • value (e.symm c) := by
  intro e
  rw [← e.symm.sum_comp]
  simp only [nativeSourceChallengeAdviceWeight,if_true]

theorem nativeSourceChallengeAdvice_other_sum {N : ℕ} {V : Type*} [AddCommMonoid V] [SMul ℝ V]
    (S : QFHEScheme) (κ L : ℕ) (selected : Fin N) (mode : Fin N → Option SourcePhysicalPhaseMode)
    (i : Fin N) (h : i ≠ selected) (value : NativeSourceChallengeAdvice S κ L selected mode i → V) :
    let e : NativeSourceChallengeAdvice S κ L selected mode i ≃ NativeSourceAttemptAdvice S κ L (mode i) :=
      Equiv.cast (if_neg h)
    (∑ a, nativeSourceChallengeAdviceWeight S κ L selected mode i a • value a) =
      ∑ a : NativeSourceAttemptAdvice S κ L (mode i),
        nativeSourceAttemptAdviceWeight S κ L (mode i) • value (e.symm a) := by
  intro e
  rw [← e.symm.sum_comp]
  simp only [nativeSourceChallengeAdviceWeight,if_neg h]

theorem nativeSourceChallengeAdviceWeight_sum {N : ℕ} (S : QFHEScheme) (κ L : ℕ) (selected : Fin N)
    (mode : Fin N → Option SourcePhysicalPhaseMode) (i : Fin N) :
    (∑ a : NativeSourceChallengeAdvice S κ L selected mode i, nativeSourceChallengeAdviceWeight S κ L selected mode i a) = 1 := by
  by_cases h : i = selected
  · let e : NativeSourceChallengeAdvice S κ L selected mode i ≃ RSPAttemptCipherCoins S κ L :=
      Equiv.cast (by unfold NativeSourceChallengeAdvice; rw [if_pos h])
    rw [← e.symm.sum_comp]
    simpa only [nativeSourceChallengeAdviceWeight,if_pos h] using nativeSourceCipherWeight_sum S κ L
  · let e : NativeSourceChallengeAdvice S κ L selected mode i ≃ NativeSourceAttemptAdvice S κ L (mode i) :=
      Equiv.cast (by unfold NativeSourceChallengeAdvice; rw [if_neg h])
    rw [← e.symm.sum_comp]
    simpa only [nativeSourceChallengeAdviceWeight,if_neg h] using nativeSourceAttemptAdviceWeight_sum S κ L (mode i)

/-- The genuine selected draw and the original unchallenged advice
are exactly the original literal slots, with a shared selected slot
rather than any additional ciphertext choice. -/
noncomputable def nativeSourceChallengeAdviceEquiv {N : ℕ} (S : QFHEScheme) (κ L : ℕ) (selected : Fin N)
    (mode : Fin N → Option SourcePhysicalPhaseMode) :
    (∀ i, NativeSourceChallengeAdvice S κ L selected mode i) ≃
      (NativeSourceUnchallengedAdvice S κ L selected mode × RSPAttemptCipherCoins S κ L) :=
  (nativeSourceSeparateSelectedChoice selected (NativeSourceChallengeAdvice S κ L selected mode)).trans
    ((Equiv.piCongrRight fun j : {j : Fin N // j ≠ selected} =>
      Equiv.cast (by
        show NativeSourceChallengeAdvice S κ L selected mode j.val = NativeSourceAttemptAdvice S κ L (mode j.val)
        unfold NativeSourceChallengeAdvice
        rw [if_neg j.property])).prodCongr
      (Equiv.cast (if_pos rfl : NativeSourceChallengeAdvice S κ L selected mode selected = RSPAttemptCipherCoins S κ L)))

/-- Averaging over the original literal clock puts the selected
ciphertext inside its fixed-advice Born experiment. -/
theorem nativeSourceChallengeAdvice_split {N : ℕ} (S : QFHEScheme) (κ L : ℕ) (selected : Fin N)
    (mode : Fin N → Option SourcePhysicalPhaseMode) (value : (∀ i, NativeSourceChallengeAdvice S κ L selected mode i) → ℝ) :
    let e := nativeSourceChallengeAdviceEquiv S κ L selected mode
    (∑ a : ∀ i, NativeSourceChallengeAdvice S κ L selected mode i,
      (∏ i, nativeSourceChallengeAdviceWeight S κ L selected mode i (a i)) * value a) =
        ∑ rest : NativeSourceUnchallengedAdvice S κ L selected mode,
          nativeSourceUnchallengedAdviceWeight S κ L selected mode *
            ∑ cipher : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L * value (e.symm (rest,cipher)) := by
  intro e
  rw [nativeSourceSelectedAdviceAverage_split selected (NativeSourceChallengeAdvice S κ L selected mode)
    (nativeSourceChallengeAdviceWeight S κ L selected mode) value]
  let X (i : Fin N) := NativeSourceChallengeAdvice S κ L selected mode i
  let eRest : (∀ j : {j : Fin N // j ≠ selected}, X j.val) ≃ NativeSourceUnchallengedAdvice S κ L selected mode :=
    Equiv.piCongrRight fun j => Equiv.cast
      (if_neg j.property : NativeSourceChallengeAdvice S κ L selected mode j.val = NativeSourceAttemptAdvice S κ L (mode j.val))
  let eSelected : X selected ≃ RSPAttemptCipherCoins S κ L := Equiv.cast
    (if_pos rfl : NativeSourceChallengeAdvice S κ L selected mode selected = RSPAttemptCipherCoins S κ L)
  let F (a : ∀ j : {j : Fin N // j ≠ selected}, X j.val) :=
    (∏ i : {j : Fin N // j ≠ selected}, nativeSourceChallengeAdviceWeight S κ L selected mode i.val (a i)) *
      ∑ b : X selected, nativeSourceChallengeAdviceWeight S κ L selected mode selected b *
        value ((nativeSourceSeparateSelectedChoice selected X).symm (a,b))
  change (∑ a, F a) = _
  rw [← eRest.symm.sum_comp F]
  refine Finset.sum_congr rfl fun rest _ => ?_
  have hRest : (∏ j : {j : Fin N // j ≠ selected}, nativeSourceChallengeAdviceWeight S κ L selected mode j.val (eRest.symm rest j)) =
      nativeSourceUnchallengedAdviceWeight S κ L selected mode := by
    unfold nativeSourceUnchallengedAdviceWeight
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [nativeSourceChallengeAdviceWeight,if_neg j.property]
  unfold F
  rw [hRest]
  apply congrArg (fun z => nativeSourceUnchallengedAdviceWeight S κ L selected mode * z)
  rw [← eSelected.symm.sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [nativeSourceChallengeAdviceWeight]
  rfl

end QSampVerif.HNTest.NativeLabel
