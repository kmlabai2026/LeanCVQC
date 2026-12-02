import Theorems.Lem_QSampVerif_TriorthogonalOneBad
import Theorems.Lem_QSampVerif_DistillationRetainedReport

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open PauliBinary Distillation TrapCode
open scoped Matrix Classical

abbrev AccusedWidth (v : ℕ) := 3 * (3 * 7 ^ v)

private abbrev FlatWord (v : ℕ) := BinaryWord (Fin (AccusedWidth v))
abbrev FlatCoordinateFrame (v : ℕ) := FlatWord v × FlatWord v

private noncomputable def accusedCoordinates (v : ℕ) :
    Fin (AccusedWidth v) ≃ Fin 3 × Positions v :=
  Fintype.equivOfCardEq (by simp [AccusedWidth, Positions, Fintype.card_prod])

private noncomputable def flatten (v : ℕ) :
    CoordinateTriple v ≃ FlatWord v where
  toFun p j := p (accusedCoordinates v j).1 (accusedCoordinates v j).2
  invFun w b j := w ((accusedCoordinates v).symm (b, j))
  left_inv p := by funext b j; simp
  right_inv w := by funext i; simp

private theorem flatten_add (v : ℕ) (a b : CoordinateTriple v) :
    flatten v (a + b) = flatten v a + flatten v b := rfl

private theorem flatten_dot (v : ℕ) (a b : CoordinateTriple v) :
    flatten v a ⬝ᵥ flatten v b = ∑ j, a j ⬝ᵥ b j := by
  change (∑ i, a (accusedCoordinates v i).1 (accusedCoordinates v i).2 *
      b (accusedCoordinates v i).1 (accusedCoordinates v i).2) = _
  rw [Equiv.sum_comp (accusedCoordinates v) (fun i => a i.1 i.2 * b i.1 i.2)]
  simp only [Fintype.sum_prod_type, dotProduct]

private theorem sign_sum_eq_prod {ι : Type*} (s : Finset ι) (a : ι → ZMod 2) :
    sign (∑ i ∈ s, a i) = ∏ i ∈ s, sign (a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t h ht => simp [Finset.sum_insert, Finset.prod_insert, h, sign_add, ht]

/-- Turn the binary Pauli label into the exact three-block physical ordering of Section 10. -/
noncomputable def localPauliLabel (v : ℕ) (q : FlatCoordinateFrame v) : CoordinateFrame v :=
  ((flatten v).symm q.1, (flatten v).symm q.2)

/-- The Pauli expansion coefficient of an arbitrary linear operator on one whole physical
coordinate triple, following the generic finite measured-register expansion. -/
noncomputable def localPauliCoefficient (v : ℕ) (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (q : FlatCoordinateFrame v) : ℂ :=
  measuredPauliCoeff (fun (p r : FlatWord v × Unit) =>
    K ((flatten v).symm p.1) ((flatten v).symm r.1)) q () ()

/-- An arbitrary complex operator on the accused coordinate triple is the coherent sum of
the exact Paulis used in the syndrome-survivor statement, also in arbitrary reference slices. -/
theorem localPauliExpansion {Ref : Type*} (v : ℕ)
    (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (ψ : CoordinateTriple v → Ref → ℂ) (out : CoordinateTriple v) (r : Ref) :
    (K *ᵥ (fun p => ψ p r)) out =
      ∑ q : FlatCoordinateFrame v, localPauliCoefficient v K q *
        coordinatePauli (localPauliLabel v q) ψ out r := by
  let e := flatten v
  let M : Matrix (FlatWord v × Unit) (FlatWord v × Unit) ℂ :=
    fun p r => K (e.symm p.1) (e.symm r.1)
  have hK (p : CoordinateTriple v) : K out p =
      ∑ q : FlatCoordinateFrame v,
        if e p = e out + q.1 then sign (q.2 ⬝ᵥ e p) * localPauliCoefficient v K q else 0 := by
    have h := congrArg (fun N : Matrix (FlatWord v × Unit)
        (FlatWord v × Unit) ℂ => N (e out, ()) (e p, ())) (measuredPauliExpansion_coeff M)
    simpa only [measuredPauliExpansion, Matrix.of_apply, localPauliCoefficient, M, e,
      Equiv.symm_apply_apply] using h.symm
  have hShift (p : CoordinateTriple v) (q : FlatCoordinateFrame v) :
      e p = e out + q.1 ↔ p = out + (localPauliLabel v q).1 := by
    rw [← e.injective.eq_iff]
    change e p = e out + q.1 ↔ e p = flatten v (out + (e.symm q.1))
    rw [flatten_add, e.apply_symm_apply]
  change (∑ p, K out p * ψ p r) = _
  simp only [hK, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  have hTerm (p : CoordinateTriple v) :
      (if e p = e out + q.1 then sign (q.2 ⬝ᵥ e p) * localPauliCoefficient v K q else 0) * ψ p r =
        if p = out + (localPauliLabel v q).1 then
          sign (q.2 ⬝ᵥ e p) * localPauliCoefficient v K q * ψ p r else 0 := by
    by_cases h : p = out + (localPauliLabel v q).1
    · rw [if_pos ((hShift p q).mpr h), if_pos h]
    · rw [if_neg ((hShift p q).not.mpr h), if_neg h, zero_mul]
  simp only [hTerm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hexp : (q.2 ⬝ᵥ e (out + (localPauliLabel v q).1)) =
      ∑ j, (localPauliLabel v q).2 j ⬝ᵥ (out j + (localPauliLabel v q).1 j) := by
    rw [← e.apply_symm_apply q.2]
    exact flatten_dot v (e.symm q.2) _
  rw [hexp, sign_sum_eq_prod]
  unfold coordinatePauli
  ring

end QSampVerif.TriorthogonalCCZ
