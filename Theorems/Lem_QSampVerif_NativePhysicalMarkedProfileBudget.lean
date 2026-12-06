import Theorems.Lem_QSampVerif_NativePhysicalSignedComposition

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif

open scoped Classical

private abbrev Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)

private theorem markedProfile_sqrt_sum {e z j : ℕ} (hCount : e+z ≤ j)
    (mass : Labels e z → ℝ) (hMass : ∀ a, 0 ≤ mass a) (budget : ℝ)
    (hSum : ∑ a, mass a ≤ (2 : ℝ)^j * budget) :
    (∑ a, Real.sqrt (mass a)) ≤ Real.sqrt ((16 : ℝ)^j) * Real.sqrt budget := by
  have hCard : (Fintype.card (Labels e z) : ℝ) ≤ (8 : ℝ)^j := by
    rw [sourcePhaseCharacter_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
    calc
      (8 : ℝ)^e * 2^z ≤ 8^e * 8^z :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) z) (by positivity)
      _ = 8^(e+z) := (pow_add _ _ _).symm
      _ ≤ 8^j := pow_le_pow_right₀ (by norm_num) hCount
  have hCS := Real.sum_sqrt_mul_sqrt_le Finset.univ (fun _ : Labels e z => zero_le_one) hMass
  simp only [Real.sqrt_one,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hCS
  refine hCS.trans ?_
  rw [← Real.sqrt_mul (show 0 ≤ (Fintype.card (Labels e z) : ℝ) by positivity),
    ← Real.sqrt_mul (show 0 ≤ (16 : ℝ)^j by positivity)]
  apply Real.sqrt_le_sqrt
  calc
    (Fintype.card (Labels e z) : ℝ) * ∑ a, mass a ≤ (8 : ℝ)^j * ((2 : ℝ)^j * budget) :=
      mul_le_mul hCard hSum (Finset.sum_nonneg fun a _ => hMass a) (by positivity)
    _ = (16 : ℝ)^j * budget := by rw [← mul_assoc,← mul_pow]; norm_num

/-- Summing the actual raw sign classes of a marked Fourier pair uses
one joint reference budget for each arm. This includes the empty
marked set, with no factor for an unused sign class. -/
theorem nativePhysicalMarkedProfile_signBudget {e z e' z' j : ℕ}
    (hLeftCount : e+z ≤ j) (hRightCount : e'+z' ≤ j)
    (left : Bool → Labels e z → ℝ) (right : Bool → Labels e' z' → ℝ)
    (hLeft : ∀ s a, 0 ≤ left s a) (hRight : ∀ s b, 0 ≤ right s b)
    (lBudget rBudget : ℝ) (hlBudget : 0 ≤ lBudget)
    (hLeftMass : ∑ a, ∑ s : Bool, left s a ≤ (2 : ℝ)^j * lBudget)
    (hRightMass : ∑ b, ∑ s : Bool, right s b ≤ (2 : ℝ)^j * rBudget) :
    (∑ s : Bool, (∑ a, Real.sqrt (left s a)) * ∑ b, Real.sqrt (right s b)) ≤
      (16 : ℝ)^j * Real.sqrt (lBudget*rBudget) := by
  refine (nativePhysicalCrossSignBudget left right hLeft hRight).trans ?_
  have hl := markedProfile_sqrt_sum hLeftCount (fun a => ∑ s : Bool, left s a)
    (fun a => Finset.sum_nonneg fun s _ => hLeft s a) lBudget hLeftMass
  have hr := markedProfile_sqrt_sum hRightCount (fun b => ∑ s : Bool, right s b)
    (fun b => Finset.sum_nonneg fun s _ => hRight s b) rBudget hRightMass
  refine (mul_le_mul hl hr (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
  rw [Real.sqrt_mul hlBudget]
  calc
    _ = (Real.sqrt ((16 : ℝ)^j))^2 * (Real.sqrt lBudget * Real.sqrt rBudget) := by ring
    _ = _ := by rw [Real.sq_sqrt (by positivity)]

/-- For a fixed original graph mode profile, the actual split marked
source labels need only the Fourier dimensions at vertices entering the
graph. Summing both arms uses their original marked-reply budget. -/
theorem nativePhysicalCenteredMarkedProfile_le {O R : Type*} [Fintype O] [Fintype R]
    {e z e' z' j : ℕ} (hLeftCount : e+z ≤ j) (hRightCount : e'+z' ≤ j)
    (target : O → ℂ) (output : Labels e z → Labels e' z' → R → O → ℂ)
    (left : Labels e z → R → ℝ) (right : Labels e' z' → R → ℝ)
    (hLeft : ∀ a r, 0 ≤ left a r) (hRight : ∀ b r, 0 ≤ right b r)
    (lBudget rBudget error : ℝ) (hlBudget : 0 ≤ lBudget) (hError : 0 ≤ error)
    (hLeftMass : ∑ a, ∑ r, left a r ≤ (2 : ℝ)^j * lBudget)
    (hRightMass : ∑ b, ∑ r, right b r ≤ (2 : ℝ)^j * rBudget)
    (hCross : ∀ a b r, acceptedL1 (centerAccepted target (output a b r)) ≤
      error * Real.sqrt (left a r * right b r)) :
    acceptedL1 (centerAccepted target (∑ a, ∑ b, ∑ r, output a b r)) ≤
      error * (16 : ℝ)^j * Real.sqrt (lBudget*rBudget) := by
  refine (nativePhysicalCenteredCrossSum_le target output left right hLeft hRight error hError hCross).trans ?_
  have hl := markedProfile_sqrt_sum hLeftCount (fun a => ∑ r, left a r)
    (fun a => Finset.sum_nonneg fun r _ => hLeft a r) lBudget hLeftMass
  have hr := markedProfile_sqrt_sum hRightCount (fun b => ∑ r, right b r)
    (fun b => Finset.sum_nonneg fun r _ => hRight b r) rBudget hRightMass
  calc
    _ ≤ error * ((Real.sqrt ((16 : ℝ)^j) * Real.sqrt lBudget) * (Real.sqrt ((16 : ℝ)^j) * Real.sqrt rBudget)) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (mul_le_mul hl hr (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)) hError
    _ = _ := by
      rw [Real.sqrt_mul hlBudget]
      calc
        _ = error * (Real.sqrt ((16 : ℝ)^j))^2 * (Real.sqrt lBudget * Real.sqrt rBudget) := by ring
        _ = _ := by rw [Real.sq_sqrt (by positivity)]

/-- Sum the actual graph-mode profiles at the marked sites. The
reference of each profile is shared by its two raw sign classes. -/
theorem nativePhysicalCenteredMarkedRosterProfiles {O H : Type*} [Fintype O] [Fintype H]
    {Raw : H → Type*} [∀ i, Fintype (Raw i)] (j : ℕ) (hProfiles : Fintype.card H ≤ 2^j)
    (e z e' z' : H → ℕ)
    (hLeftCount : ∀ i, e i+z i ≤ j) (hRightCount : ∀ i, e' i+z' i ≤ j)
    (target : O → ℂ)
    (output : Bool → (i : H) → Labels (e i) (z i) → Labels (e' i) (z' i) → Raw i → O → ℂ)
    (left : Bool → (i : H) → Labels (e i) (z i) → Raw i → ℝ)
    (right : Bool → (i : H) → Labels (e' i) (z' i) → Raw i → ℝ)
    (hLeft : ∀ s i a r, 0 ≤ left s i a r) (hRight : ∀ s i a r, 0 ≤ right s i a r)
    (hLeftMass : ∀ i, ∑ a, ∑ s, ∑ r, left s i a r ≤ (2 : ℝ)^j)
    (hRightMass : ∀ i, ∑ a, ∑ s, ∑ r, right s i a r ≤ (2 : ℝ)^j)
    (error : ℝ) (hError : 0 ≤ error)
    (hCross : ∀ s i a b r, acceptedL1 (centerAccepted target (output s i a b r)) ≤
      error * Real.sqrt (left s i a r * right s i b r)) :
    let weight (s : Bool) :=
      ∑ i : H, (∑ a, Real.sqrt (∑ r, left s i a r)) * ∑ b, Real.sqrt (∑ r, right s i b r)
    (∑ s : Bool, weight s) ≤ (100 : ℝ)^j ∧
      ∀ s : Bool, acceptedL1 (centerAccepted target (∑ i : H, ∑ a, ∑ b, ∑ r, output s i a b r)) ≤
        error * weight s := by
  intro weight
  constructor
  · unfold weight
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ : H, (16 : ℝ)^j := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hL (s : Bool) (a : Labels (e i) (z i)) : 0 ≤ ∑ r, left s i a r :=
          Finset.sum_nonneg (fun r _ => hLeft s i a r)
        have hR (s : Bool) (b : Labels (e' i) (z' i)) : 0 ≤ ∑ r, right s i b r :=
          Finset.sum_nonneg (fun r _ => hRight s i b r)
        have h := nativePhysicalMarkedProfile_signBudget (hLeftCount i) (hRightCount i)
          (fun s a => ∑ r, left s i a r) (fun s b => ∑ r, right s i b r) hL hR
          1 1 zero_le_one (by simpa only [mul_one] using hLeftMass i)
          (by simpa only [mul_one] using hRightMass i)
        simpa only [mul_one,Real.sqrt_one] using h
      _ = (Fintype.card H : ℝ)*(16 : ℝ)^j := by simp
      _ ≤ (2 : ℝ)^j*(16 : ℝ)^j := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hProfiles
      _ ≤ _ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) j
  · intro s
    let rows (i : H) : O → ℂ := ∑ a, ∑ b, ∑ r, output s i a b r
    calc
      _ ≤ ∑ i : H, acceptedL1 (centerAccepted target (rows i)) := by
        change acceptedL1 (centerAccepted target (∑ i : H, rows i)) ≤ _
        simp only [map_sum,acceptedL1,Finset.sum_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ ≤ ∑ i : H, error * (∑ a, Real.sqrt (∑ r, left s i a r)) *
          (∑ b, Real.sqrt (∑ r, right s i b r)) := by
        exact Finset.sum_le_sum fun i _ => nativePhysicalCenteredCrossSum_le target (output s i)
          (left s i) (right s i) (hLeft s i) (hRight s i) error hError (hCross s i)
      _ = _ := by
        unfold weight
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

end QSampVerif
