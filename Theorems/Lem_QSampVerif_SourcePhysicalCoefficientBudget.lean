import Theorems.Lem_QSampVerif_SourceFourierBudget
import Theorems.Lem_QSampVerif_SourcePhaseCharacters
import Theorems.Lem_QSampVerif_SourceTwirl
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Classical

noncomputable section

abbrev SourcePhysicalTypeLabels {j : ℕ} (equatorial : Finset (Fin j)) :=
  (Fin equatorial.card → ZMod 8) × (Fin (j - equatorial.card) → ZMod 2)

private theorem sum_eachSourceType (j : ℕ) :
    (∑ a : Finset (Fin j), (2 : ℝ)^a.card * Real.sqrt ((8 : ℝ)^a.card * (2 : ℝ)^(j-a.card))) =
      (2 * Real.sqrt 8 + Real.sqrt 2)^j := by
  let f (e : ℕ) : ℝ := (2 : ℝ)^e * Real.sqrt ((8 : ℝ)^e * (2 : ℝ)^(j-e))
  have hUniv : (Finset.univ : Finset (Finset (Fin j))) = (Finset.univ : Finset (Fin j)).powerset := by
    ext x
    simp
  change (∑ a : Finset (Fin j), f a.card) = _
  rw [hUniv,Finset.sum_powerset]
  simp only [Finset.sum_powersetCard,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simpa only [f,mul_assoc] using preparationTypeBudget_eq j

/-- The common row-history reference weights can vary with the selected
local Fourier component and the type of each defective preparation.
Only equatorial sites have a two-way split, giving the square-root
coefficient budget `50^j` from the actual component index sets. -/
theorem sourcePhysicalTypeCoefficientBudget {j : ℕ}
    (reference : (a : Finset (Fin j)) → (Fin a.card → Bool) → SourcePhysicalTypeLabels a → ℝ)
    (hNonneg : ∀ a v χ, 0 ≤ reference a v χ)
    (hBudget : ∀ a v, ∑ χ : SourcePhysicalTypeLabels a, reference a v χ ≤ 1) :
    (∑ a : Finset (Fin j), ∑ v : Fin a.card → Bool, ∑ χ : SourcePhysicalTypeLabels a, Real.sqrt (reference a v χ))^2 ≤
      (50 : ℝ)^j := by
  have hOne (a : Finset (Fin j)) (v : Fin a.card → Bool) :
      ∑ χ : SourcePhysicalTypeLabels a, Real.sqrt (reference a v χ) ≤
        Real.sqrt ((8 : ℝ)^a.card * (2 : ℝ)^(j-a.card)) := by
    have hCauchy := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (SourcePhysicalTypeLabels a))
      (hNonneg a v) (fun _ => zero_le_one (α := ℝ))
    simp only [Real.sqrt_one,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hCauchy
    have hCard : ((Fintype.card (SourcePhysicalTypeLabels a) : ℕ) : ℝ) = (8 : ℝ)^a.card * (2 : ℝ)^(j-a.card) := by
      rw [sourcePhaseCharacter_card]
      push_cast
      rfl
    rw [hCard] at hCauchy
    refine hCauchy.trans ?_
    simpa only [Real.sqrt_one,one_mul] using
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hBudget a v)) (Real.sqrt_nonneg _)
  have hTotal : (∑ a : Finset (Fin j), ∑ v : Fin a.card → Bool, ∑ χ : SourcePhysicalTypeLabels a, Real.sqrt (reference a v χ)) ≤
      (2 * Real.sqrt 8 + Real.sqrt 2)^j := by
    rw [← sum_eachSourceType]
    apply Finset.sum_le_sum
    intro a _
    calc
      _ ≤ ∑ _ : Fin a.card → Bool, Real.sqrt ((8 : ℝ)^a.card * (2 : ℝ)^(j-a.card)) :=
        Finset.sum_le_sum (fun v _ => hOne a v)
      _ = _ := by simp
  have hPos : 0 ≤ ∑ a : Finset (Fin j), ∑ v : Fin a.card → Bool,
      ∑ χ : SourcePhysicalTypeLabels a, Real.sqrt (reference a v χ) := by positivity
  apply (pow_le_pow_left₀ hPos hTotal 2).trans_eq
  rw [← preparationTypeBudget_eq,preparationTypeBudget_sq]

/-- The low expansion's coefficient budget uses the literal choices of
defective positions, real or ideal substitutions, nine-bit records,
majority groups and the padded minority-Pauli list. Combining the two
conjugation sign groups is covered by the supplied per-branch bound. -/
theorem sourcePhysicalLowCoefficientBudget (K d t : ℕ)
    (weight : (j : ℕ) → Finset (Fin K) → Bool → (Fin t → Fin 4) → (Fin j → Bool) → (Fin j → Qubits 9) → Bool → ℝ)
    (hWeight : ∀ j s b q truth answers, (∑ sign : Bool, weight j s b q truth answers sign) ≤ (50 : ℝ)^j) :
    (∑ j ∈ Finset.range d, ((2 : ℝ)^t / (4 : ℝ)^t) *
      ∑ s ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ b : Bool, ∑ q : Fin t → Fin 4,
        ∑ truth : Fin j → Bool, ∑ answers : Fin j → Qubits 9, ∑ sign : Bool, weight j s b q truth answers sign) ≤
      (2 : ℝ) ^ (t + 1) * ∑ j ∈ Finset.range d, (K.choose j : ℝ) * 2 ^ (60 * j) := by
  let scale := (2 : ℝ)^t / (4 : ℝ)^t
  have hScale : 0 ≤ scale := by dsimp [scale]; positivity
  calc
    _ ≤ ∑ j ∈ Finset.range d, scale *
       ∑ _ ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ _ : Bool, ∑ _ : Fin t → Fin 4,
         ∑ _ : Fin j → Bool, ∑ _ : Fin j → Qubits 9, (50 : ℝ)^j := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ hScale
      exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun q _ =>
        Finset.sum_le_sum fun truth _ => Finset.sum_le_sum fun answers _ => hWeight j s b q truth answers
    _ = (2 : ℝ)^(t+1) * ∑ j ∈ Finset.range d, (K.choose j : ℝ) * (2^9 * 2 * 50)^j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
        Finset.card_powersetCard,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      change scale * (↑(K.choose j) * (2 * (4^t * (2^j * ((2^9)^j * (50 : ℝ)^j))))) = _
      have hBase : ((2 : ℝ)^9 * 2 * 50)^j = ((2 : ℝ)^9)^j * 2^j * 50^j := by
        simp only [mul_pow]
      rw [hBase,pow_succ]
      dsimp only [scale]
      field_simp
      ring
    _ ≤ _ := preparationFullCoefficient_le K d t

/-- The canonical signed source families and fixed marked replies
can stay explicit through the physical Fourier expansion. Their
coefficients remain within the stated coarse output budget. -/
theorem sourcePhysicalCanonicalFamilyCoefficientBudget (K d t : ℕ)
    (weight : (j : ℕ) → (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → Bool →
      (Fin t → Fin 4) → (Fin j → Bool) → (Fin j → Qubits 9) → Bool → ℝ)
    (hWeight : ∀ j, j < d → ∀ (T : Finset (Fin K)), T.card = j →
      ∀ f b q truth answers, (∑ sign : Bool, weight j T f b q truth answers sign) ≤ (100 : ℝ)^j) :
    (∑ j ∈ Finset.range d, ((2 : ℝ)^t / (4 : ℝ)^t) *
      ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ b : Bool, ∑ q : Fin t → Fin 4,
        ∑ truth : Fin j → Bool, ∑ answers : Fin j → Qubits 9, ∑ f : ↥T → SourceDefectFamily,
          |∏ i : ↥T, sourceDefectCoefficient (f i)| * ∑ sign : Bool, weight j T f b q truth answers sign) ≤
      (2 : ℝ)^(t+1) * ∑ j ∈ Finset.range d, (K.choose j : ℝ) * 2^(60*j) := by
  let scale := (2 : ℝ)^t / (4 : ℝ)^t
  have hScale : 0 ≤ scale := by unfold scale; positivity
  have hFamily (T : Finset (Fin K)) : (∑ f : ↥T → SourceDefectFamily,
      |∏ i : ↥T, sourceDefectCoefficient (f i)|) = 63^T.card := by
    simp_rw [Finset.abs_prod]
    rw [← Fintype.prod_sum (fun (_ : ↥T) f => |sourceDefectCoefficient f|)]
    simp only [sourceDefectCoefficient_sum_abs,Finset.prod_const,Finset.card_univ,Fintype.card_coe]
  calc
    _ ≤ ∑ j ∈ Finset.range d, scale *
        ∑ _ ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ _ : Bool, ∑ _ : Fin t → Fin 4,
          ∑ _ : Fin j → Bool, ∑ _ : Fin j → Qubits 9, (63 : ℝ)^j*(100 : ℝ)^j := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ hScale
      apply Finset.sum_le_sum
      intro T hT
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro q _
      apply Finset.sum_le_sum
      intro truth _
      apply Finset.sum_le_sum
      intro answers _
      have hCard := (Finset.mem_powersetCard.mp hT).2
      calc
        _ ≤ ∑ f : ↥T → SourceDefectFamily, |∏ i : ↥T, sourceDefectCoefficient (f i)| * (100 : ℝ)^j :=
          Finset.sum_le_sum fun f _ =>
            mul_le_mul_of_nonneg_left (hWeight j (Finset.mem_range.mp hj) T hCard f b q truth answers) (abs_nonneg _)
        _ = _ := by rw [← Finset.sum_mul,hFamily,hCard]
    _ = (2 : ℝ)^(t+1) * ∑ j ∈ Finset.range d, (K.choose j : ℝ) * (2^9*2*63*100)^j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
        Finset.card_powersetCard,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      have hBase : ((2 : ℝ)^9*2*63*100)^j = ((2 : ℝ)^9)^j * 2^j * 63^j * 100^j := by
        simp only [mul_pow]
      rw [hBase,pow_succ]
      dsimp only [scale]
      field_simp
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j _
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by norm_num) j) (by positivity)

end

end QSampVerif
