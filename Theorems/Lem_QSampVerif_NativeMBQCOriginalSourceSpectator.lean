import Theorems.Lem_QSampVerif_NativeSourceSignedOrientationFactors
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceEntry

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 11500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms NativeFixedTranscript Distillation
open scoped Classical Matrix Kronecker

noncomputable section

/-- The retained source reference can be expanded into common columns
before the graph pad acts. Each column uses the same original physical
roster chart and spectator on both coherent arms. -/
theorem nativeSourceGraphSpectator_orientedCross {A B S O I T : Type*}
    [Fintype A] [Fintype I] [Fintype T]
    (E : A ≃ B × S) (ψ φ : B → ℂ) (U : Matrix S T ℂ) (P : Matrix A A ℂ)
    (K L : I → Matrix O A ℂ) :
    let w (χ : B → ℂ) (c : T) := P *ᵥ (fun p : A => χ (E p).1 * U (E p).2 c)
    nativeSourceCrossLinear K L (P * ((Matrix.vecMulVec ψ (star φ)) ⊗ₖ (U * Uᴴ)).submatrix E E * Pᴴ) =
      ∑ i : I, ∑ c : T, Matrix.vecMulVec (K i *ᵥ w ψ c) (star (L i *ᵥ w φ c)) := by
  intro w
  let v (χ : B → ℂ) (c : T) (x : A) := χ (E x).1 * U (E x).2 c
  have hColumns : ((Matrix.vecMulVec ψ (star φ)) ⊗ₖ (U * Uᴴ)).submatrix E E =
      ∑ c : T, Matrix.vecMulVec (v ψ c) (star (v φ c)) := by
    ext x y
    simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.vecMulVec_apply,Pi.star_apply,Matrix.sum_apply,v,Finset.mul_sum,star_mul]
    exact Finset.sum_congr rfl (fun c _ => by ring)
  rw [hColumns]
  simp only [nativeSourceCrossLinear_apply,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    ← Matrix.star_mulVec,w,v]

/-- Expanding the actual spectator reference into graph-input columns
spends exactly its original trace. -/
theorem nativeSourceGraphSpectator_columnNorm {S T : Type*} [Fintype S] [Fintype T]
    (U : Matrix S T ℂ) : (∑ c : T, bornWeight (fun i => U i c)) = (U * Uᴴ).trace.re := by
  simp only [bornWeight,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun c _ => ?_))
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

end

end QSampVerif.HNTest.NativeLabel
