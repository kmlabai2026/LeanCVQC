import Theorems.Lem_QSampVerif_RSPRetainedHandoff

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid
open scoped Classical Matrix

noncomputable section

/-- A rank-one retained marginal of a physical branch implies exact
factorization in the original wire chart, including zero-mass branches. -/
theorem referenceMarginal_rankOne_factor {n m : ℕ} (e : Fin n ↪ Fin m)
    (ψ : QState m) (ket : QState n) (weight : ℂ)
    (hKet : ∃ u, ket u ≠ 0)
    (hMarginal : referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) = weight • Matrix.vecMulVec ket (star ket)) :
    let C := wireSubsetBasisEquiv e
    ∃ ref : ({i : Fin m // i ∉ Set.range e} → Bool) → ℂ,
      ∀ x : Qubits m, ψ x = ket ((C x).1) * ref (C x).2 := by
  intro C
  obtain ⟨v,hv⟩ := hKet
  let R := {i : Fin m // i ∉ Set.range e} → Bool
  let f (u : Qubits n) (s : R) := ψ (C.symm (u,s))
  have hGram (u v : Qubits n) :
      (∑ s : R, f u s * star (f v s)) = weight * (ket u * star (ket v)) := by
    have h := congrFun (congrFun hMarginal u) v
    simpa only [referenceMarginal,Matrix.of_apply,Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul,
      Pi.star_apply,f,C] using h
  have hProportional (u : Qubits n) (s : R) : f u s * ket v = f v s * ket u := by
    let g (s : R) := f u s * ket v - f v s * ket u
    have hNorm (s : R) : (g s * star (g s)).re = ‖g s‖ ^ 2 := by
      change (g s * starRingEnd ℂ (g s)).re = _
      rw [Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
    have hSum : (∑ t : R, g t * star (g t)) = 0 := by
      calc
        _ = (∑ t : R, f u t * star (f u t)) * (ket v * star (ket v)) -
            (∑ t : R, f u t * star (f v t)) * (ket v * star (ket u)) -
            (∑ t : R, f v t * star (f u t)) * (ket u * star (ket v)) +
            (∑ t : R, f v t * star (f v t)) * (ket u * star (ket u)) := by
          simp only [Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro t _
          simp only [g,star_sub,star_mul]
          ring
        _ = 0 := by
          rw [hGram,hGram,hGram,hGram]
          ring
    have hNonnegative : (∑ t : R, ‖g t‖ ^ 2) = 0 := by
      have h := congrArg Complex.re hSum
      simpa only [Complex.re_sum,hNorm,Complex.zero_re] using h
    have hs : ‖g s‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg ‖g t‖)).mp hNonnegative s (Finset.mem_univ s)
    have hg : g s = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hs)
    exact sub_eq_zero.mp hg
  refine ⟨fun s => f v s / ket v,fun x => ?_⟩
  have hx : f (C x).1 (C x).2 = ψ x := congrArg ψ (C.symm_apply_apply x)
  have h := hProportional (C x).1 (C x).2
  rw [← hx,← mul_div_assoc,eq_div_iff hv]
  exact h.trans (mul_comm _ _)

end

end QSampVerif.HNTest.NativeMeasurement
