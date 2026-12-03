import Theorems.Lem_QSampVerif_HNNativeSeedEffects

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

noncomputable section

private theorem gram_slice {k : ℕ} {B : Type*} [Fintype B]
    (T : Matrix B (Qubits k) ℂ) (f : QState k) :
    (∑ u, ∑ v, star (f u) * (Tᴴ * T) u v * f v) = ∑ b, ((‖(T *ᵥ f) b‖ ^ 2 : ℝ) : ℂ) := by
  calc
    _ = star f ⬝ᵥ ((Tᴴ * T) *ᵥ f) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
    _ = star (T *ᵥ f) ⬝ᵥ (T *ᵥ f) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    _ = _ := by
      unfold dotProduct
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Pi.star_apply]
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem expR_gram {n k : ℕ} {B : Type*} [Fintype B] (T : Matrix B (Qubits k) ℂ)
    (ψ : JVec n k) :
    expR ψ (Tᴴ * T) = ∑ a, ∑ b, ‖(T *ᵥ (fun i => ψ (a, i))) b‖ ^ 2 := by
  unfold expR
  simp_rw [gram_slice T]
  simp only [Complex.re_sum, Complex.ofReal_re]

theorem reportRows_mulVec {I O : Type*} [Fintype I] (U : Matrix O I ℂ)
    (accept : O → Bool) (f : I → ℂ) (x : O) :
    (reportRows U accept *ᵥ f) x = if accept x then (U *ᵥ f) x else 0 := by
  cases h : accept x <;> simp [reportRows, Matrix.mulVec, dotProduct, h]

/-- Present the ideal CQ test as a literal joint outcome probability, with one
clean-workspace native response on the reference register. The verifier may
choose its Boolean predicate based on the first plaintext report. -/
theorem idealTest_nativeSeedEffect {k m : ℕ} (C : COCircuit) (msg : Str) (ψ : JVec C.k k)
    (h : k ≤ m) (B : Layered m) (accept : Str → Qubits m → Bool) :
    idealTest C msg ψ (fun report => nativeSeedEffect h B (accept report)) =
      ∑ x : Qubits C.N, ∑ b : Qubits m,
        if accept (List.ofFn fun j => x (C.outW.get j)) b then
          ‖runLayered B (auxiliarySeed h (fun i => liftRun C.circ (initIdeal C msg ψ) (x, i))) b‖ ^ 2
        else 0 := by
  let φ := liftRun C.circ (initIdeal C msg ψ)
  let U := nativeSeedMatrix h B
  let read (x : Qubits C.N) : Qubits C.outW.length := fun j => x (C.outW.get j)
  have hTerm (a : Qubits C.outW.length) :
      expR (jproject C.outW a φ) (nativeSeedEffect h B (accept (List.ofFn a))) =
        ∑ x : Qubits C.N, ∑ b : Qubits m, if a = read x then
          if accept (List.ofFn a) b then ‖(U *ᵥ (fun i => φ (x, i))) b‖ ^ 2 else 0
        else 0 := by
    rw [nativeSeedEffect, expR_gram]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => ?_
    rw [reportRows_mulVec]
    by_cases hax : a = read x
    · have hReport : ∀ j : Fin C.outW.length, x (C.outW.get j) = a j :=
        fun j => congrFun hax.symm j
      have hProject : (fun i => jproject C.outW a φ (x, i)) = (fun i => φ (x, i)) := by
        funext i
        exact if_pos hReport
      rw [if_pos hax, hProject]
      split <;> simp [U]
    · have hReport : ¬ ∀ j : Fin C.outW.length, x (C.outW.get j) = a j :=
        fun hRead => hax (funext hRead).symm
      have hProject : (fun i => jproject C.outW a φ (x, i)) = 0 := by
        funext i
        exact if_neg hReport
      rw [if_neg hax, hProject, Matrix.mulVec_zero]
      split <;> simp
  change (∑ a : Qubits C.outW.length,
    expR (jproject C.outW a φ) (nativeSeedEffect h B (accept (List.ofFn a)))) = _
  simp_rw [hTerm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  rw [nativeSeedMatrix_mulVec]

end

end QSampVerif.HNTest.NativeMeasurement
