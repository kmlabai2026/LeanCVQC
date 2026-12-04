import Theorems.Lem_QSampVerif_CCZNativeLoadedPadMatrices

set_option autoImplicit false

namespace QSampVerif.TrapCode

open scoped Classical Matrix Kronecker

/-- A bank pad has exactly the individual packet-coordinate entries,
including the zero constraints at every original packet address. -/
theorem packetBankPadMatrix_entry_prod {I : Type*} [Fintype I] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (p : I → Pad (Positions v)) (x y : I → Report v) :
    packetBankPadMatrix π p x y = ∏ i : I,
      if y i = rawZIndex π (p i) (x i) then PauliBinary.sign ((p i).z ⬝ᵥ (x i+(p i).x)) else 0 := by
  unfold packetBankPadMatrix
  rw [Matrix.of_apply]
  by_cases h : y = fun i => rawZIndex π (p i) (x i)
  · rw [if_pos h]
    apply Finset.prod_congr rfl
    intro i _
    rw [if_pos (congrFun h i)]
  · rw [if_neg h]
    have hBad : ∃ i, y i ≠ rawZIndex π (p i) (x i) := by
      by_contra! hAll
      exact h (funext hAll)
    obtain ⟨i,hi⟩ := hBad
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Currying a physical packet bank separates the original pad on each
row of the product without changing its address. -/
theorem packetBankPadMatrix_curry {I J : Type*} [Fintype I] [Fintype J] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (p : I × J → Pad (Positions v)) :
    let E := (Equiv.curry I J (Report v)).symm
    (packetBankPadMatrix π p).submatrix E E =
      Matrix.of (fun x y : I → J → Report v => ∏ i : I, packetBankPadMatrix π (fun j => p (i,j)) (x i) (y i)) := by
  intro E
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.of_apply,packetBankPadMatrix_entry_prod,Fintype.prod_prod_type]
  rfl

/-- On the two original endpoint coordinates the pair pad equals the
corresponding numbered bank pad. -/
theorem packetBankPadMatrix_pair {v : ℕ} (π : Equiv.Perm (Positions v)) (p : Fin 2 → Pad (Positions v)) :
    (packetBankPadMatrix π p).submatrix (fun z : Report v × Report v => ![z.1,z.2])
      (fun z : Report v × Report v => ![z.1,z.2]) = packetPairPadMatrix v π (p 0) (p 1) := by
  ext x y
  simp only [Matrix.submatrix_apply,packetPairPadMatrix,Matrix.of_apply,packetBankPadMatrix_entry_prod,Fin.prod_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  by_cases h₀ : y.1 = rawZIndex π (p 0) x.1 <;> by_cases h₁ : y.2 = rawZIndex π (p 1) x.2 <;>
    simp only [Prod.ext_iff,h₀,h₁,if_true,if_false,true_and,false_and,and_false,mul_zero,zero_mul,PauliBinary.sign_add]

end QSampVerif.TrapCode
