import Theorems.Lem_QSampVerif_NativeSourceStoppedMarkedMass
import Theorems.Lem_QSampVerif_SourceDefectTicketCompiler

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeLabel

open scoped Classical

/-- In the normalized independent mark experiment, fixing the mark set
and its chosen families leaves every unmarked family draw unrestricted.
The marginal therefore has the exact coefficient of the stopped sum. -/
theorem nativeStoppedMarkedTape_mass {K d : ℕ} (A : Finset (Fin K)) (hA : A.card = d)
    (family : ↥A → SourceDefectFamily) (r : ℝ) :
    (∑ tape : Fin K → Option SourceDefectFamily,
      if ∀ i : ↥A, tape i.val = some (family i) then
        ∏ i : Fin K, sourceMarkCoin r (decide (i ∈ A)) * sourceDefectFamilyLaw (tape i)
      else 0) =
      (r^d * (1-r)^(K-d) / (63 : ℝ)^d) * |∏ i : ↥A, sourceDefectCoefficient (family i)| := by
  let slot (i : Fin K) (f : Option SourceDefectFamily) : ℝ :=
    if h : i ∈ A then
      if f = some (family ⟨i,h⟩) then r * sourceDefectFamilyLaw f else 0
    else (1-r)*sourceDefectFamilyLaw f
  have hTape (tape : Fin K → Option SourceDefectFamily) :
      (if ∀ i : ↥A, tape i.val = some (family i) then
        ∏ i : Fin K, sourceMarkCoin r (decide (i ∈ A)) * sourceDefectFamilyLaw (tape i)
      else 0) = ∏ i : Fin K, slot i (tape i) := by
    by_cases h : ∀ i : ↥A, tape i.val = some (family i)
    · rw [if_pos h]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ A
      · simp only [slot,dif_pos hi,h ⟨i,hi⟩,if_true,sourceMarkCoin,decide_eq_true_eq,if_pos hi]
      · simp only [slot,dif_neg hi,sourceMarkCoin,decide_eq_true_eq,if_neg hi]
    · rw [if_neg h]
      obtain ⟨i,hi⟩ := not_forall.mp h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i.val) (by simp only [slot,dif_pos i.property,if_neg hi])
  simp_rw [hTape]
  rw [← Fintype.prod_sum slot,← nativeStoppedMarkedWeight_eq A hA family r]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ A
  · simp only [slot,dif_pos hi,Finset.sum_ite_eq',Finset.mem_univ,if_true,sourceDefectFamilyLaw]
  · simp only [slot,dif_neg hi,← Finset.mul_sum,sourceDefectFamilyLaw_sum,mul_one]

end QSampVerif.HNTest.NativeLabel
