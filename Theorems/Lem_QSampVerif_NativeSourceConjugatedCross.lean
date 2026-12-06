import Theorems.Lem_QSampVerif_NativeSourceCoherentMajorityTape
import Theorems.Lem_QSampVerif_NativeProverConjugatedEffect

set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker Classical

noncomputable section

theorem nativeMatrix_mapStar_smul {A B : Type*} (c : ℂ) (D : Matrix A B ℂ) :
    (c • D).map star = star c • D.map star := by
  ext u v
  change (starRingEnd ℂ) (c * D u v) = (starRingEnd ℂ) c * (starRingEnd ℂ) (D u v)
  exact map_mul _ _ _

theorem nativeMatrix_mapStar_kronecker {A B C D : Type*} (M : Matrix A B ℂ) (N : Matrix C D ℂ) :
    (M ⊗ₖ N).map star = M.map star ⊗ₖ N.map star := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change (starRingEnd ℂ) (M a c * N b d) = (starRingEnd ℂ) (M a c) * (starRingEnd ℂ) (N b d)
  exact map_mul _ _ _

/-- The paired signed source operators and their input conjugate
under exactly the same raw record. -/
theorem nativeSourceCrossLinear_mapStar {A B I : Type*} [Fintype A] [Fintype I]
    (K L : I → Matrix B A ℂ) (ρ : Matrix A A ℂ) :
    (nativeSourceCrossLinear K L ρ).map star =
      nativeSourceCrossLinear (fun i => (K i).map star) (fun i => (L i).map star) (ρ.map star) := by
  simp only [nativeSourceCrossLinear_apply,nativeMatrix_mapStar_sum,nativeMatrix_mapStar_mul,nativeMatrix_mapStar_adjoint]

theorem nativeSourceMinorityWeight_mapStar {X : Type*} [Fintype X]
    (q : X → Fin 4) (m t : ℕ) :
    star (((2 : ℂ)^m / (2 : ℂ)^t) • ∏ i, orientationPauliSign (q i)) =
      ((2 : ℂ)^m / (2 : ℂ)^t) • ∏ i, orientationPauliSign (q i) := by
  change (starRingEnd ℂ) (((2 : ℂ)^m / (2 : ℂ)^t) * ∏ i, orientationPauliSign (q i)) = _
  rw [map_mul,map_div₀,map_pow,map_pow,map_ofNat,map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  unfold orientationPauliSign
  split <;> simp

theorem nativeSourceMinorityWeight_norm_le {X : Type*} [Fintype X]
    (q : X → Fin 4) {m t : ℕ} (h : m ≤ t) :
    ‖((2 : ℂ)^m / (2 : ℂ)^t) • ∏ i, orientationPauliSign (q i)‖ ≤ 1 := by
  have hSigns : ‖∏ i, orientationPauliSign (q i)‖ = 1 := by
    rw [norm_prod]
    apply Finset.prod_eq_one
    intro i _
    unfold orientationPauliSign
    split <;> simp
  simp only [norm_smul, hSigns, mul_one, norm_div, norm_pow, Complex.norm_two]
  exact (div_le_one (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) h)

end

end QSampVerif.HNTest.NativeLabel
