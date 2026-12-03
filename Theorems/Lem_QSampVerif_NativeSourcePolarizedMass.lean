import Theorems.Lem_QSampVerif_NativeSourcePolarizedReplay
import Theorems.Lem_QSampVerif_NativeMarkedFamilySideMass

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- The Born mass of each physical phase arm is at most the average
of its two accepted native branch masses. It includes postselection. -/
theorem sourcePolarizedBranch_bornWeight_le {A B : Type*} [Fintype A] [Fintype B]
    (K J : Matrix B A ℂ) (z : Fin 4) (ψ : A → ℂ) :
    bornWeight (sourcePolarizedBranch K J z *ᵥ ψ) ≤
      (bornWeight (K *ᵥ ψ) + bornWeight (J *ᵥ ψ))/2 := by
  let u := K *ᵥ ψ
  let v := J *ᵥ ψ
  have hz : ‖zPhase z‖ = 1 := norm_zPhase _
  have hh : ‖(2⁻¹ : ℂ)‖ = (2⁻¹ : ℝ) := by norm_num
  simp only [sourcePolarizedBranch,Matrix.smul_mulVec,Matrix.add_mulVec,bornWeight,Pi.smul_apply,Pi.add_apply,
    smul_eq_mul,norm_mul,hh,← Finset.sum_add_distrib]
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  let a := ‖u x‖
  let b := ‖v x‖
  let c := ‖u x + zPhase z * v x‖
  have hc : c ≤ a+b := (norm_add_le _ _).trans_eq (by simp only [a,b,norm_mul,hz,one_mul])
  have hc0 : 0 ≤ c := norm_nonneg _
  have h1 : c^2 ≤ (a+b)^2 := pow_le_pow_left₀ hc0 hc 2
  have h2 : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  change ((2⁻¹ : ℝ)*c)^2 ≤ (a^2+b^2)*2⁻¹
  nlinarith [h1.trans h2]

/-- A fixed local phase experiment on every original reply fiber is
subnormalized, even if the public continuation keeps only a subset
of ciphertexts or raw first replies. -/
theorem nativeSourcePolarizedPair_bornWeight_le {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (pair : Fin 3) (z : Fin 4) (ψ : QState n) :
    let K := nativeDefectSideOperator S κ L first next anchor axes decode
    (∑ r ∈ records, bornWeight (sourcePolarizedBranch (K (sourceDefectPair pair).1 r) (K (sourceDefectPair pair).2 r) z *ᵥ ψ)) ≤
      bornWeight ψ := by
  intro K
  let side (b : Bool) (r : SourceRecord S κ L first) := bornWeight (K b r *ᵥ ψ)
  have hFull : (∑ r : SourceRecord S κ L first, ∑ b : Bool, side b r) = bornWeight ψ := by
    have h := bornWeight_completeKraus (fun (p : SourceRecord S κ L first × Bool) => K p.2 p.1)
      (nativeDefectSideOperator_krausFamily S κ L first next anchor axes decode) ψ
    rw [Fintype.sum_prod_type] at h
    exact h
  have hSide (b : Bool) : (∑ r ∈ records, side b r) ≤ bornWeight ψ := by
    rw [← hFull]
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ records) (fun r _ _ => by unfold side bornWeight; positivity)).trans
    apply Finset.sum_le_sum
    intro r _
    exact Finset.single_le_sum (f := fun b => side b r) (by intro b _; unfold side bornWeight; positivity) (Finset.mem_univ b)
  calc
    _ ≤ ∑ r ∈ records, (side (sourceDefectPair pair).1 r + side (sourceDefectPair pair).2 r)/2 :=
      Finset.sum_le_sum fun r _ => sourcePolarizedBranch_bornWeight_le _ _ z ψ
    _ = ((∑ r ∈ records, side (sourceDefectPair pair).1 r) + ∑ r ∈ records, side (sourceDefectPair pair).2 r)/2 := by
      simp only [div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib]
    _ ≤ _ := by linarith [hSide (sourceDefectPair pair).1,hSide (sourceDefectPair pair).2]

end QSampVerif.HNTest.NativeLabel
