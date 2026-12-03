import Theorems.Lem_QSampVerif_PreparationComposition

set_option autoImplicit false

namespace QSampVerif

open scoped Matrix Kronecker Classical

noncomputable section

private theorem prod_erase_eq_otherCopies {I : Type*} [Fintype I] [DecidableEq I] (i : I) (f : I → ℂ) :
    (∏ j ∈ (Finset.univ : Finset I).erase i, f j) = ∏ j : {j // j ≠ i}, f j.val := by
  rw [← Finset.prod_coe_sort]
  let e : ((Finset.univ : Finset I).erase i) ≃ {j // j ≠ i} :=
    Equiv.subtypeEquivRight fun j => by simp
  exact e.prod_comp (fun j => f j.val)

/-- Move the copy of the next literal edge to the active plaintext
factor while retaining the dependent record type of every other copy. -/
theorem copywiseOuterProduct_split_copy {I : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i,Fintype (R i)] (u v : ∀ i, EuclideanSpace ℂ (R i)) (i : I) :
    let E := Equiv.piSplitAt i R
    let otherU (j : {j // j ≠ i}) := u j.val
    let otherV (j : {j // j ≠ i}) := v j.val
    (copywiseOuterProduct u v).submatrix E.symm E.symm =
      Matrix.vecMulVec (u i).ofLp (star (v i).ofLp) ⊗ₖ copywiseOuterProduct otherU otherV := by
  intro E otherU otherV
  ext ⟨x,xs⟩ ⟨y,ys⟩
  let a := E.symm (x,xs)
  let b := E.symm (y,ys)
  have ha : a i = x := congrArg Prod.fst (E.apply_symm_apply (x,xs))
  have hb : b i = y := congrArg Prod.fst (E.apply_symm_apply (y,ys))
  have hs (j : {j // j ≠ i}) : a j.val = xs j :=
    congrArg (fun (p : R i × (∀ j : {j // j ≠ i}, R j.val)) => p.2 j) (E.apply_symm_apply (x,xs))
  have ht (j : {j // j ≠ i}) : b j.val = ys j :=
    congrArg (fun (p : R i × (∀ j : {j // j ≠ i}, R j.val)) => p.2 j) (E.apply_symm_apply (y,ys))
  let f (j : I) := (u j).ofLp (a j) * star ((v j).ofLp (b j))
  change (∏ j, f j) =
    ((u i).ofLp x * star ((v i).ofLp y)) * ∏ j : {j // j ≠ i}, (u j.val).ofLp (xs j) * star ((v j.val).ofLp (ys j))
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),prod_erase_eq_otherCopies]
  simp only [f,ha,hb,hs,ht]

/-- A physical Pauli, local projector, or decoded feedback acting on the
next copy changes that copy's exact cross factor. Other private records
remain coherent and all unaffected copy factors retain their original form. -/
theorem copywiseOuterProduct_local_cross {I : Type*} [Fintype I] [DecidableEq I] {R : I → Type*}
    [∀ i,Fintype (R i)] [∀ i,DecidableEq (R i)] {D : Type*}
    (u v : ∀ i, EuclideanSpace ℂ (R i)) (i : I) (L K : Matrix D (R i) ℂ) :
    let E := Equiv.piSplitAt i R
    let Other := ∀ j : {j // j ≠ i}, R j.val
    let otherU (j : {j // j ≠ i}) := u j.val
    let otherV (j : {j // j ≠ i}) := v j.val
    let J := (1 : Matrix Other Other ℂ)
    (L ⊗ₖ J) * (copywiseOuterProduct u v).submatrix E.symm E.symm * (K ⊗ₖ J)ᴴ =
      Matrix.vecMulVec (L *ᵥ (u i).ofLp) (star (K *ᵥ (v i).ofLp)) ⊗ₖ copywiseOuterProduct otherU otherV := by
  intro E Other otherU otherV J
  rw [copywiseOuterProduct_split_copy,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  unfold J
  rw [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

end

end QSampVerif
