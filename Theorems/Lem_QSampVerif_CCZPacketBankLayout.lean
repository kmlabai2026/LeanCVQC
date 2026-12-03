import Theorems.Lem_QSampVerif_CCZNativeReadPadMatrices

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.TrapCode

open scoped Matrix Kronecker Classical

/-- A packet-position permutation transports the corresponding pad table,
including phases on entangled state amplitudes. -/
theorem packetBankPadMatrix_relabel {I J : Type*} [Fintype I] [Fintype J]
    {v : ℕ} (e : I ≃ J) (π : Equiv.Perm (Positions v)) (p : J → Pad (Positions v)) :
    (packetBankPadMatrix π p).submatrix (fun (a : I → Report v) => a ∘ e.symm)
      (fun (a : I → Report v) => a ∘ e.symm) = packetBankPadMatrix π (p ∘ e) := by
  ext a b
  simp only [packetBankPadMatrix, Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply]
  have he : b ∘ e.symm = (fun j => rawZIndex π (p j) (a (e.symm j))) ↔
      b = (fun i => rawZIndex π (p (e i)) (a i)) := by
    constructor
    · intro h
      funext i
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun h (e i)
    · intro h
      funext j
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun h (e.symm j)
  simp only [he]
  rw [← Equiv.prod_comp e (fun j => PauliBinary.sign ((p j).z ⬝ᵥ (a (e.symm j) + (p j).x)))]
  simp only [Equiv.symm_apply_apply]

/-- Factoring the packet index into two disjoint banks gives their exact
tensor product. Both factors act jointly with all other registers. -/
theorem packetBankPadMatrix_tensor {I J : Type*} [Fintype I] [Fintype J]
    {v : ℕ} (π : Equiv.Perm (Positions v)) (p : I ⊕ J → Pad (Positions v)) :
    let E := (Equiv.sumArrowEquivProdArrow I J (Report v)).symm
    (packetBankPadMatrix π p).submatrix E E =
      packetBankPadMatrix π (p ∘ Sum.inl) ⊗ₖ packetBankPadMatrix π (p ∘ Sum.inr) := by
  dsimp only
  ext a b
  let E := Equiv.sumArrowEquivProdArrow I J (Report v)
  simp only [Matrix.submatrix_apply, packetBankPadMatrix, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Function.comp_apply]
  let f (i : I) := rawZIndex π (p (.inl i)) (a.1 i)
  let g (j : J) := rawZIndex π (p (.inr j)) (a.2 j)
  have he : E.symm b = (fun j => rawZIndex π (p j) (E.symm a j)) ↔ b.1 = f ∧ b.2 = g := by
    constructor
    · intro h
      exact ⟨funext fun i => congrFun h (.inl i),funext fun j => congrFun h (.inr j)⟩
    · rintro ⟨hi,hj⟩
      funext j
      cases j with
      | inl i => exact congrFun hi i
      | inr j => exact congrFun hj j
  rw [Fintype.prod_sum_type]
  change (if E.symm b = (fun j => rawZIndex π (p j) (E.symm a j)) then _ else 0) =
    (if b.1 = f then _ else 0) * (if b.2 = g then _ else 0)
  by_cases hi : b.1 = f <;> by_cases hj : b.2 = g
  · simp only [if_pos (he.mpr ⟨hi,hj⟩), if_pos hi, if_pos hj]
    rfl
  · simp only [if_neg (fun ht => hj (he.mp ht).2), if_pos hi, if_neg hj, mul_zero]
  · simp only [if_neg (fun ht => hi (he.mp ht).1), if_neg hi, if_pos hj, zero_mul]
  · simp only [if_neg (fun ht => hi (he.mp ht).1), if_neg hi, if_neg hj, zero_mul]

end QSampVerif.TrapCode
