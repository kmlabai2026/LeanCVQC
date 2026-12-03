import Theorems.Lem_QSampVerif_HNNativeBellMeasurement
import Theorems.Lem_QSampVerif_CompiledSwitching

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

noncomputable section

private abbrev scale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private theorem hMat_sign (x b : Bool) : hMat x b = answerSign (x && b) * scale := by
  cases x <;> cases b <;> simp [hMat, answerSign]

private theorem hadamard_sign (x b : Bool) : hadamard x b = answerSign (x && b) * scale := by
  cases x <;> cases b <;> simp [hadamard, answerSign, Complex.ofReal_inv]

private theorem bobX_sign (a b : Bool) :
    bobLocalMeasurement X a b = answerSign (a && b) * scale := by
  change (hadamard * gateT ^ (0 : ℕ)) (xor a false) b = _
  rw [Bool.xor_false, pow_zero, Matrix.mul_one, hadamard_sign]

private theorem bobZ_entry (a b : Bool) :
    bobLocalMeasurement Z a b = (1 : Matrix Bool Bool ℂ) a b := by
  change (1 : Matrix Bool Bool ℂ) (xor a false) b = _
  rw [Bool.xor_false]

private theorem phaseEntry (e : ℕ) (a b : Bool) :
    (hadamard * gateT ^ e) a b =
      (answerSign (a && b) * scale) * (if b then eighthRoot ^ e else 1) := by
  rw [gateT, Matrix.diagonal_pow, Matrix.mul_diagonal, hadamard_sign]
  cases b <;> simp [eighthRoot]

private theorem bobF_sign (a b : Bool) :
    bobLocalMeasurement F a b =
      (answerSign (!a && b) * scale) * (if b then eighthRoot else 1) := by
  change (hadamard * gateT ^ (1 : ℕ)) (xor a true) b = _
  simpa only [Bool.xor_true, pow_one] using phaseEntry 1 (!a) b

private theorem bobG_sign (a b : Bool) :
    bobLocalMeasurement G a b =
      (answerSign (!a && b) * scale) * (if b then eighthRoot ^ 3 else 1) := by
  change (hadamard * gateT ^ (3 : ℕ)) (xor a true) b = _
  simpa only [Bool.xor_true] using phaseEntry 3 (!a) b

/-- The local two-party EPR overlap on a Bell-tested edge. The conjugated
Bell operation is real, and its report order is XX followed by ZZ. -/
def bellPairOverlap (x z : Bool) (u v : Axis) (a b : Bool) : ℂ :=
  ∑ i : Bool, bobLocalMeasurement u a i * bobLocalMeasurement v b (xor z i) * hMat x i

theorem bellPairOverlap_X_zero (x z a b : Bool) (h : xor a b ≠ x) :
    bellPairOverlap x z X X a b = 0 := by
  unfold bellPairOverlap
  cases x <;> cases z <;> cases a <;> cases b <;>
    simp [bobX_sign, hMat_sign, answerSign] at h ⊢

theorem bellPairOverlap_Z_zero (x z a b : Bool) (h : xor a b ≠ z) :
    bellPairOverlap x z Z Z a b = 0 := by
  unfold bellPairOverlap
  cases x <;> cases z <;> cases a <;> cases b <;>
    simp [bobZ_entry, Matrix.one_apply] at h ⊢

private theorem bobY_sign (a b : Bool) :
    bobLocalMeasurement Y a b =
      (answerSign (!a && b) * scale) * (if b then Complex.I else 1) := by
  change (hadamard * gateT ^ (2 : ℕ)) (xor a true) b = _
  simpa only [Bool.xor_true, eighthRoot_sq] using phaseEntry 2 (!a) b

/-- On two Y tags the Bell reports predict YY with the minus sign:
`YY = -XX ZZ`. -/
theorem bellPairOverlap_Y_zero (x z a b : Bool) (h : xor a b ≠ !(xor x z)) :
    bellPairOverlap x z Y Y a b = 0 := by
  unfold bellPairOverlap
  cases x <;> cases z <;> cases a <;> cases b <;>
    simp [bobY_sign, hMat_sign, answerSign] at h ⊢ <;>
    ring_nf <;> simp [Complex.I_sq]

/-- Odd ZZ outcomes impose the pure-G condition of the sign test. -/
theorem bellPairOverlap_GG_zero (x a b : Bool) (h : xor a b = xor x true) :
    bellPairOverlap x true G G a b = 0 := by
  unfold bellPairOverlap
  cases x <;> cases a <;> cases b <;>
    simp [bobG_sign, hMat_sign, answerSign] at h ⊢ <;> ring

/-- Even ZZ outcomes impose the mixed-axis condition at either orientation
of the alternating F/G labels. -/
theorem bellPairOverlap_GF_zero (x a b : Bool) (h : xor a b = x) :
    bellPairOverlap x false G F a b = 0 := by
  unfold bellPairOverlap
  cases x <;> cases a <;> cases b <;>
    simp [bobG_sign, bobF_sign, hMat_sign, answerSign] at h ⊢ <;>
    ring_nf <;> simp [eighthRoot_four]

theorem bellPairOverlap_FG_zero (x a b : Bool) (h : xor a b = x) :
    bellPairOverlap x false F G a b = 0 := by
  unfold bellPairOverlap at *
  have he : (∑ i : Bool, bobLocalMeasurement F a i * bobLocalMeasurement G b (xor false i) * hMat x i) =
      ∑ i : Bool, bobLocalMeasurement G b i * bobLocalMeasurement F a (xor false i) * hMat x i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Bool.false_xor, mul_comm (bobLocalMeasurement F a i)]
  rw [he]
  exact bellPairOverlap_GF_zero x b a ((Bool.xor_comm b a).trans h)

end

end QSampVerif.HNTest.NativeMeasurement
