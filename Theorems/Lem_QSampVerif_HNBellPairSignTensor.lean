import Theorems.Lem_QSampVerif_HNBellPairSign

set_option autoImplicit false

namespace QSampVerif.HNTest

open scoped Matrix Kronecker

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The complete tensor of Bell-edge operators in a pairing chart.
Every unpaired wire can remain in a separate spectator register. -/
noncomputable def pairFamilyTensor (M : I → Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    Matrix (I → Bool × Bool) (I → Bool × Bool) ℂ :=
  Matrix.of fun a b => ∏ i, M i (a i) (b i)

theorem pairFamilyTensor_mul (M N : I → Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    pairFamilyTensor M * pairFamilyTensor N = pairFamilyTensor (fun i => M i * N i) := by
  ext a b
  simp only [Matrix.mul_apply, pairFamilyTensor, Matrix.of_apply, ← Finset.prod_mul_distrib, Fintype.prod_sum]

noncomputable def bellFamilyProjector (u v : I → Bool) :
    Matrix (I → Bool × Bool) (I → Bool × Bool) ℂ :=
  pairFamilyTensor fun i => bellPairProjector (u i) (v i)

noncomputable def pureBellFamilyAccept (b : Bool) (u v : I → Bool) (signs : I → Bool × Bool) :
    Matrix (I → Bool × Bool) (I → Bool × Bool) ℂ :=
  pairFamilyTensor fun i => shiftedPairAccept (bellBranchAxis b sourceAxisG) (bellBranchAxis b sourceAxisG)
    (v i) (u i) (signs i).1 (signs i).2

noncomputable def mixedBellFamilyAccept (b : Bool) (swap u v : I → Bool) (signs : I → Bool × Bool) :
    Matrix (I → Bool × Bool) (I → Bool × Bool) ℂ :=
  pairFamilyTensor fun i => shiftedPairAccept (bellBranchAxis b (bellMixedAxis (swap i)).1)
    (bellBranchAxis b (bellMixedAxis (swap i)).2) (!(v i)) (!(u i)) (signs i).1 (signs i).2

private theorem tensor_zeroOn_disagree (M : I → Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (active : I → Bool) (signs : I → Bool × Bool) :
    pairFamilyTensor (fun i => if active i && xor (signs i).1 (signs i).2 then 0 else M i) =
      if ∀ i, active i = true → (signs i).1 = (signs i).2 then pairFamilyTensor M else 0 := by
  classical
  by_cases h : ∀ i, active i = true → (signs i).1 = (signs i).2
  · rw [if_pos h]
    apply congrArg pairFamilyTensor
    funext i
    by_cases hc : active i = true
    · simp [hc, h i hc]
    · have hFalse : active i = false := by cases h' : active i <;> simp_all
      simp [hFalse]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi, hs⟩ := h
    have hx : xor (signs i).1 (signs i).2 = true := by
      cases ha : (signs i).1 <;> cases hb : (signs i).2 <;> simp_all
    ext p q
    change (∏ j, (if active j && xor (signs j).1 (signs j).2 then 0 else M j) (p j) (q j)) = 0
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hx])

/-- Lemma 4.24 for an arbitrary finite collection of disjoint pair slots. -/
theorem pureBellFamily_sign_identity (b : Bool) (u v : I → Bool) (signs : I → Bool × Bool) :
    pureBellFamilyAccept b u v signs * bellFamilyProjector u v =
      if ∀ i, v i = true → (signs i).1 = (signs i).2 then bellFamilyProjector u v else 0 := by
  classical
  rw [pureBellFamilyAccept, bellFamilyProjector, pairFamilyTensor_mul]
  simp_rw [bellPair_GG_sign_identity]
  exact tensor_zeroOn_disagree (fun i => bellPairProjector (u i) (v i)) v signs

/-- The mixed-basis identity tests the complementary set of pairs,
with no assumption about the orientation of the alternating G/F axes. -/
theorem mixedBellFamily_sign_identity (b : Bool) (swap u v : I → Bool) (signs : I → Bool × Bool) :
    mixedBellFamilyAccept b swap u v signs * bellFamilyProjector u v =
      if ∀ i, v i = false → (signs i).1 = (signs i).2 then bellFamilyProjector u v else 0 := by
  classical
  rw [mixedBellFamilyAccept, bellFamilyProjector, pairFamilyTensor_mul]
  simp_rw [bellPair_mixed_sign_identity]
  have hActive (i : I) : (!(v i)) = true ↔ v i = false := by cases v i <;> decide
  simpa only [hActive] using
    tensor_zeroOn_disagree (fun i => bellPairProjector (u i) (v i)) (fun i => !(v i)) signs

end QSampVerif.HNTest
