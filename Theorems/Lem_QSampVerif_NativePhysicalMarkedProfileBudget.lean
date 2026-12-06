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

end QSampVerif
