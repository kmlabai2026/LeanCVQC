import Theorems.Lem_QSampVerif_HNNativeBasisMeasurement

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Matrix

noncomputable section

/-- The EPR Born weight of one pair of single-qubit axis outcomes. -/
def localEPRWeight (w z : Axis) (a b : Bool) : ℝ :=
  (1 / 2 : ℝ) * ((sourceTagState (w, a) * sourceTagState (z, b)).trace).re

private theorem localAlice_effect (x a : Bool) :
    sourceTagState (if x then X else Y, a) =
      (1 / 2 : ℂ) • (1 + (if a then (-1 : ℂ) else 1) • (if x then pauliX else pauliY)) := by
  cases x <;> rw [sourceTagState_formula] <;> rfl

private theorem localBob_effect (y b : Bool) :
    sourceTagState (if y then G else F, b) =
      (1 / 2 : ℂ) • (1 + (if b then (-1 : ℂ) else 1) • (if y then sourceAxisG else sourceAxisF)) := by
  cases y <;> rw [sourceTagState_formula] <;> rfl

set_option maxHeartbeats 1200000 in
/-- The genuine X/Y versus F/G axis convention has the CHSH winning parity
chosen by the trial. Each of the two winning outcomes has equal mass. -/
theorem localChsh_weight (x y a b : Bool) :
    localEPRWeight (if x then X else Y) (if y then G else F) a b =
      if xor a b = (x && !y) then (2 + Real.sqrt 2) / 8 else (2 - Real.sqrt 2) / 8 := by
  have hScale : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    field_simp
    nlinarith only [h]
  unfold localEPRWeight
  rw [localAlice_effect, localBob_effect]
  cases x <;> cases y <;> cases a <;> cases b <;>
    norm_num [sourceAxisF, sourceAxisG, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply, pauliX, pauliY, Matrix.of_apply,
      Complex.real_smul, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, hScale] <;> ring

/-- Every question pair attains the exact CHSH probability on the shared
EPR qubit with the native orientation of both measurement axes. -/
theorem localChsh_win (x y : Bool) :
    (∑ a : Bool, ∑ b : Bool, if xor a b = (x && !y) then
      localEPRWeight (if x then X else Y) (if y then G else F) a b else 0) =
      1 / 2 + Real.sqrt 2 / 4 := by
  simp only [localChsh_weight, Fintype.sum_bool]
  cases x <;> cases y <;> simp <;> ring

end

end QSampVerif.HNTest.NativeMeasurement
