import Theorems.Lem_QSampVerif_NativeSourceFixedCipherAverage
import Theorems.Lem_QSampVerif_SourceComplexHybridPhase

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- The extra private advice at an unchallenged retained attempt.
The chosen polarized phase itself has already been fixed by the
stopped expansion. Its forced-axis coins remain private advice. -/
def NativeSourceRetainedExtraAdvice : SourcePhysicalPhaseMode → Type
  | .inl true => Unit
  | .inl false => IdealTwirlCoins
  | .inr (((none,_),_),_) => Unit
  | .inr (((some i,_),_),_) => Qubits i.val × SourceAxisRequest

instance nativeSourceRetainedExtraAdvice_fintype (mode : SourcePhysicalPhaseMode) :
    Fintype (NativeSourceRetainedExtraAdvice mode) := by
  rcases mode with b | ⟨⟨⟨i,s⟩,p⟩,z⟩
  · cases b
    · exact inferInstanceAs (Fintype IdealTwirlCoins)
    · exact inferInstanceAs (Fintype Unit)
  · cases i with
    | none => exact inferInstanceAs (Fintype Unit)
    | some i => exact inferInstanceAs (Fintype (Qubits i.val × SourceAxisRequest))

instance nativeSourceRetainedExtraAdvice_nonempty (mode : SourcePhysicalPhaseMode) :
    Nonempty (NativeSourceRetainedExtraAdvice mode) := by
  rcases mode with b | ⟨⟨⟨i,s⟩,p⟩,z⟩
  · cases b
    · exact inferInstanceAs (Nonempty IdealTwirlCoins)
    · exact inferInstanceAs (Nonempty Unit)
  · cases i with
    | none => exact inferInstanceAs (Nonempty Unit)
    | some i => exact inferInstanceAs (Nonempty (Qubits i.val × SourceAxisRequest))

noncomputable def nativeSourceRetainedExtraWeight (mode : SourcePhysicalPhaseMode) : ℝ :=
  (Fintype.card (NativeSourceRetainedExtraAdvice mode) : ℝ)⁻¹

theorem nativeSourceRetainedExtraWeight_nonneg (mode : SourcePhysicalPhaseMode) :
    0 ≤ nativeSourceRetainedExtraWeight mode := by
  unfold nativeSourceRetainedExtraWeight
  positivity

theorem nativeSourceRetainedExtraWeight_sum (mode : SourcePhysicalPhaseMode) :
    (∑ _ : NativeSourceRetainedExtraAdvice mode, nativeSourceRetainedExtraWeight mode) = 1 := by
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nativeSourceRetainedExtraWeight]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

theorem nativeSourceRetainedExtraWeight_real : nativeSourceRetainedExtraWeight (.inl true) = 1 := by
  let e : NativeSourceRetainedExtraAdvice (.inl true) ≃ Unit := Equiv.refl _
  rw [nativeSourceRetainedExtraWeight,Fintype.card_congr e,Fintype.card_unit,Nat.cast_one,inv_one]

theorem nativeSourceRetainedExtraWeight_ideal :
    nativeSourceRetainedExtraWeight (.inl false) = (Fintype.card IdealTwirlCoins : ℝ)⁻¹ := by
  let e : NativeSourceRetainedExtraAdvice (.inl false) ≃ IdealTwirlCoins := Equiv.refl _
  rw [nativeSourceRetainedExtraWeight,Fintype.card_congr e]

theorem nativeSourceRetainedExtraWeight_saved (s : Bool) (pair : Fin 3) (z : Fin 4) :
    nativeSourceRetainedExtraWeight (.inr (((none,s),pair),z)) = 1 := by
  let e : NativeSourceRetainedExtraAdvice (.inr (((none,s),pair),z)) ≃ Unit := Equiv.refl _
  rw [nativeSourceRetainedExtraWeight,Fintype.card_congr e,Fintype.card_unit,Nat.cast_one,inv_one]

theorem nativeSourceRetainedExtraWeight_forced (i : Fin 19) (s : Bool) (pair : Fin 3) (z : Fin 4) :
    nativeSourceRetainedExtraWeight (.inr (((some i,s),pair),z)) =
      (1/2)^i.val * (Fintype.card SourceAxisRequest : ℝ)⁻¹ := by
  let e : NativeSourceRetainedExtraAdvice (.inr (((some i,s),pair),z)) ≃ Qubits i.val × SourceAxisRequest := Equiv.refl _
  rw [nativeSourceRetainedExtraWeight,Fintype.card_congr e]
  simp only [Fintype.card_prod,Nat.cast_mul,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,
    mul_inv_rev,one_div,inv_pow]
  rw [mul_comm]

/-- At every unchallenged retained position the ciphertext coins and
the mode's extra advice are independently sampled outside the native
guarded acceptance. -/
abbrev NativeSourceRetainedAdvice (S : QFHEScheme) (κ L : ℕ) (mode : SourcePhysicalPhaseMode) :=
  RSPAttemptCipherCoins S κ L × NativeSourceRetainedExtraAdvice mode

noncomputable def nativeSourceRetainedAdviceWeight (S : QFHEScheme) (κ L : ℕ) (mode : SourcePhysicalPhaseMode) : ℝ :=
  nativeSourceCipherWeight S κ L * nativeSourceRetainedExtraWeight mode

theorem nativeSourceRetainedAdviceWeight_nonneg (S : QFHEScheme) (κ L : ℕ) (mode : SourcePhysicalPhaseMode) :
    0 ≤ nativeSourceRetainedAdviceWeight S κ L mode := by
  exact mul_nonneg (by unfold nativeSourceCipherWeight; positivity) (nativeSourceRetainedExtraWeight_nonneg mode)

theorem nativeSourceRetainedAdviceWeight_sum (S : QFHEScheme) (κ L : ℕ) (mode : SourcePhysicalPhaseMode) :
    (∑ _ : NativeSourceRetainedAdvice S κ L mode, nativeSourceRetainedAdviceWeight S κ L mode) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [nativeSourceRetainedAdviceWeight, ← Finset.mul_sum,
    nativeSourceRetainedExtraWeight_sum,mul_one,nativeSourceCipherWeight_sum]

/-- Each nonselected attempt chooses its original ciphertext coins.
Only a retained mode can require an additional twirl or axis choice. -/
def NativeSourceAttemptAdvice (S : QFHEScheme) (κ L : ℕ) (mode : Option SourcePhysicalPhaseMode) : Type :=
  mode.elim (RSPAttemptCipherCoins S κ L) (NativeSourceRetainedAdvice S κ L)

instance nativeSourceAttemptAdvice_fintype (S : QFHEScheme) (κ L : ℕ) (mode : Option SourcePhysicalPhaseMode) :
    Fintype (NativeSourceAttemptAdvice S κ L mode) := by
  cases mode with
  | none => exact inferInstanceAs (Fintype (RSPAttemptCipherCoins S κ L))
  | some f => exact inferInstanceAs (Fintype (NativeSourceRetainedAdvice S κ L f))

noncomputable def nativeSourceAttemptAdviceWeight (S : QFHEScheme) (κ L : ℕ) (mode : Option SourcePhysicalPhaseMode) : ℝ :=
  mode.elim (nativeSourceCipherWeight S κ L) (nativeSourceRetainedAdviceWeight S κ L)

theorem nativeSourceAttemptAdviceWeight_nonneg (S : QFHEScheme) (κ L : ℕ) (mode : Option SourcePhysicalPhaseMode) :
    0 ≤ nativeSourceAttemptAdviceWeight S κ L mode := by
  cases mode with
  | none => change 0 ≤ nativeSourceCipherWeight S κ L; unfold nativeSourceCipherWeight; positivity
  | some f => exact nativeSourceRetainedAdviceWeight_nonneg S κ L f

theorem nativeSourceAttemptAdviceWeight_sum (S : QFHEScheme) (κ L : ℕ) (mode : Option SourcePhysicalPhaseMode) :
    (∑ _ : NativeSourceAttemptAdvice S κ L mode, nativeSourceAttemptAdviceWeight S κ L mode) = 1 := by
  cases mode with
  | none => exact nativeSourceCipherWeight_sum S κ L
  | some f => exact nativeSourceRetainedAdviceWeight_sum S κ L f

/-- Fix private randomness only on the other original attempts. The
selected ciphertext coins are sampled inside the physical comparison. -/
abbrev NativeSourceUnchallengedAdvice {N : ℕ} (S : QFHEScheme) (κ L : ℕ) (selected : Fin N)
    (mode : Fin N → Option SourcePhysicalPhaseMode) :=
  ∀ i : {i : Fin N // i ≠ selected}, NativeSourceAttemptAdvice S κ L (mode i.val)

noncomputable def nativeSourceUnchallengedAdviceWeight {N : ℕ} (S : QFHEScheme) (κ L : ℕ) (selected : Fin N)
    (mode : Fin N → Option SourcePhysicalPhaseMode) : ℝ :=
  ∏ i : {i : Fin N // i ≠ selected}, nativeSourceAttemptAdviceWeight S κ L (mode i.val)

theorem nativeSourceUnchallengedAdviceWeight_nonneg {N : ℕ} (S : QFHEScheme) (κ L : ℕ) (selected : Fin N)
    (mode : Fin N → Option SourcePhysicalPhaseMode) : 0 ≤ nativeSourceUnchallengedAdviceWeight S κ L selected mode :=
  Finset.prod_nonneg fun i _ => nativeSourceAttemptAdviceWeight_nonneg S κ L (mode i.val)

theorem nativeSourceUnchallengedAdviceWeight_sum {N : ℕ} (S : QFHEScheme) (κ L : ℕ) (selected : Fin N)
    (mode : Fin N → Option SourcePhysicalPhaseMode) :
    (∑ _ : NativeSourceUnchallengedAdvice S κ L selected mode, nativeSourceUnchallengedAdviceWeight S κ L selected mode) = 1 := by
  unfold nativeSourceUnchallengedAdviceWeight
  let f (i : {i : Fin N // i ≠ selected}) (_ : NativeSourceAttemptAdvice S κ L (mode i.val)) :=
    nativeSourceAttemptAdviceWeight S κ L (mode i.val)
  calc
    _ = ∏ i, ∑ a, f i a := (Fintype.prod_sum f).symm
    _ = 1 := Finset.prod_eq_one fun i _ => nativeSourceAttemptAdviceWeight_sum S κ L (mode i.val)

/-- Split an original chronological array exactly at the chosen
retained occurrence, preserving all other attempts and their types. -/
noncomputable def nativeSourceSeparateSelectedChoice {N : ℕ} (selected : Fin N) (X : Fin N → Type*) :
    (∀ i, X i) ≃ ((∀ i : {i : Fin N // i ≠ selected}, X i.val) × X selected) where
  toFun a := (fun i => a i.val,a selected)
  invFun a i := if h : i = selected then h.symm ▸ a.2 else a.1 ⟨i,h⟩
  left_inv a := by
    funext i
    by_cases h : i = selected
    · subst i
      simp
    · simp [h]
  right_inv a := by
    apply Prod.ext
    · funext i
      simp [i.property]
    · simp

/-- In the whole-word value the selected ciphertext average stays
inside the comparison, with every other original choice conditioned
before that ciphertext is sampled. -/
theorem nativeSourceSelectedAdviceAverage_split {N : ℕ} (selected : Fin N) (X : Fin N → Type*)
    [∀ i, Fintype (X i)] (weight : ∀ i, X i → ℝ) (F : (∀ i, X i) → ℝ) :
    let E := nativeSourceSeparateSelectedChoice selected X
    (∑ a : ∀ i, X i, (∏ i, weight i (a i))*F a) =
      ∑ rest : ∀ i : {i : Fin N // i ≠ selected}, X i.val,
        (∏ i, weight i.val (rest i)) * ∑ chosen : X selected, weight selected chosen * F (E.symm (rest,chosen)) := by
  intro E
  rw [← E.symm.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro rest _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro chosen _
  let a := E.symm (rest,chosen)
  let w (i : Fin N) := weight i (a i)
  have hOther (i : {i : Fin N // i ≠ selected}) : a i.val = rest i :=
    congrFun (congrArg Prod.fst (E.apply_symm_apply (rest,chosen))) i
  have hSel : a selected = chosen := congrArg Prod.snd (E.apply_symm_apply (rest,chosen))
  have hProd : (∏ i, w i) = (∏ i ∈ Finset.univ.erase selected, w i) * w selected :=
    (Finset.prod_erase_mul Finset.univ w (Finset.mem_univ selected)).symm
  have hRest : (∏ i ∈ Finset.univ.erase selected, w i) =
      ∏ i : {i : Fin N // i ≠ selected}, weight i.val (rest i) := by
    rw [Finset.prod_subtype (p := fun i => i ≠ selected) (Finset.univ.erase selected) (fun i => by simp) w]
    exact Finset.prod_congr rfl fun i _ => congrArg (weight i.val) (hOther i)
  change ((∏ i, w i) * F a) = _
  rw [hProd,hRest,mul_assoc,show w selected = weight selected chosen from congrArg (weight selected) hSel]

end QSampVerif.HNTest.NativeLabel
