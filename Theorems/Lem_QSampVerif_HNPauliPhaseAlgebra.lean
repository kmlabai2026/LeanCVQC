import Theorems.Lem_QSampVerif_HNCompiledPauliWord

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- The phase operator squares to the central sign up to the three local
anticommutation defects. The YX defect has one right-hand Z insertion,
where the compiled switching comparison is used. -/
theorem pauliPhaseOperator_square_defect {n k : ℕ} (B : RoundStep n) (j : Fin k) (ψ : QState n) :
    let x := pauliBasisMatrix B X (coordinateMask j)
    let y := pauliBasisMatrix B Y (coordinateMask j)
    let z := pauliBasisMatrix B Z (coordinateMask j)
    let d := pauliPhaseOperator B j
    bornWeight ((d * d + 1) *ᵥ ψ) ≤ 4 * (
      bornWeight ((z * x + x * z) *ᵥ ψ) +
      bornWeight ((y * x + x * y) *ᵥ (z *ᵥ ψ)) +
      bornWeight ((y * z + z * y) *ᵥ ψ)) := by
  let x := pauliBasisMatrix B X (coordinateMask j)
  let y := pauliBasisMatrix B Y (coordinateMask j)
  let z := pauliBasisMatrix B Z (coordinateMask j)
  let d := pauliPhaseOperator B j
  let u := z * x + x * z
  let v := y * x + x * y
  let w := y * z + z * y
  change bornWeight ((d * d + 1) *ᵥ ψ) ≤
    4 * (bornWeight (u *ᵥ ψ) + bornWeight (v *ᵥ (z *ᵥ ψ)) + bornWeight (w *ᵥ ψ))
  have hd : dᴴ * d = 1 := pauliPhaseOperator_isometry B j
  have hd' : d * dᴴ = 1 := mul_eq_one_comm.mp hd
  have hAdj : dᴴ = x * (z * y) := by
    simp only [d, pauliPhaseOperator, Matrix.conjTranspose_mul, pauliBasisMatrix_selfadjoint, x, y, z]
  have hReverse : d + dᴴ = y * u - v * z + x * w := by
    rw [hAdj]
    change y * z * x + x * (z * y) = y * u - v * z + x * w
    simp only [u, v, w, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hSquare : (d * d + 1) *ᵥ ψ = d *ᵥ ((d + dᴴ) *ᵥ ψ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_add, hd']
  rw [hSquare, bornWeight_isometry d hd, hReverse, Matrix.add_mulVec, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h := bornWeight_add_three_le (y *ᵥ (u *ᵥ ψ)) (-(v *ᵥ (z *ᵥ ψ))) (x *ᵥ (w *ᵥ ψ))
  have hNeg : bornWeight (-(v *ᵥ (z *ᵥ ψ))) = bornWeight (v *ᵥ (z *ᵥ ψ)) := by
    simp [bornWeight, Pi.neg_apply, norm_neg]
  rw [hNeg, bornWeight_isometry y (pauliBasisMatrix_isometry B Y _),
    bornWeight_isometry x (pauliBasisMatrix_isometry B X _)] at h
  simpa only [sub_eq_add_neg] using h

end QSampVerif.HNTest
