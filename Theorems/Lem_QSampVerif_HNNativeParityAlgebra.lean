import Theorems.Lem_QSampVerif_HNNativeParityTensor

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Matrix Classical

noncomputable section

private theorem parityProduct_apply (b c : Basis 9) (a d : Qubits 9) (x y : Qubits 9) :
    (parityMatrix b a * parityMatrix c d) x y =
      ∏ i : Fin 9, (parityLocal b a i * parityLocal c d i) (x i) (y i) := by
  rw [Matrix.mul_apply]
  simp only [parityMatrix, Matrix.of_apply, ← Finset.prod_mul_distrib]
  simp only [Matrix.mul_apply, Fintype.prod_sum]

private theorem axisMatrix_X : axisMatrix X = pauliX := axisMatrix_eq X
private theorem axisMatrix_Y : axisMatrix Y = pauliY := axisMatrix_eq Y
private theorem axisMatrix_Z : axisMatrix Z = pauliZ := axisMatrix_eq Z
private theorem axisMatrix_F : axisMatrix F = sourceAxisF := axisMatrix_eq F
private theorem axisMatrix_G : axisMatrix G = sourceAxisG := axisMatrix_eq G

private def groupMatrices (g : Bool) (u : Fin 3) : Matrix Bool Bool ℂ :=
  if g then ![pauliZ, sourceAxisF, sourceAxisG] u else ![pauliX, pauliY, pauliZ] u

private theorem groupMatrix_eq (g : Bool) (u : Fin 3) : axisMatrix (sourceAxes g u) = groupMatrices g u := by
  rw [axisMatrix_eq]
  cases g <;> fin_cases u <;> rfl

private theorem axis_anti_reverse {A B : Matrix Bool Bool ℂ} (h : A * B = -(B * A)) :
    B * A = -(A * B) := by rw [h, neg_neg]

private theorem localAxis_anti (g : Bool) (u v : Fin 3) (h : u ≠ v) :
    axisMatrix (sourceAxes g u) * axisMatrix (sourceAxes g v) =
      (-1 : ℂ) • (axisMatrix (sourceAxes g v) * axisMatrix (sourceAxes g u)) := by
  simp only [groupMatrix_eq, neg_one_smul]
  have hXY : pauliX * pauliY = -(pauliY * pauliX) := by
    ext a b
    cases a <;> cases b <;> simp [pauliX, pauliY, Matrix.mul_apply]
  have hXZ : pauliX * pauliZ = -(pauliZ * pauliX) := by
    ext a b
    cases a <;> cases b <;> simp [pauliX, pauliZ, Matrix.mul_apply]
  have hYZ : pauliY * pauliZ = -(pauliZ * pauliY) := by
    ext a b
    cases a <;> cases b <;> simp [pauliY, pauliZ, Matrix.mul_apply]
  have hZF : pauliZ * sourceAxisF = -(sourceAxisF * pauliZ) := by
    ext a b
    cases a <;> cases b <;>
      simp [sourceAxisF, pauliX, pauliY, pauliZ, Matrix.mul_apply, Complex.real_smul] <;> ring
  have hZG : pauliZ * sourceAxisG = -(sourceAxisG * pauliZ) := by
    ext a b
    cases a <;> cases b <;>
      simp [sourceAxisG, pauliX, pauliY, pauliZ, Matrix.mul_apply, Complex.real_smul] <;> ring
  have hFG : sourceAxisF * sourceAxisG = -(sourceAxisG * sourceAxisF) := by
    ext a b
    cases a <;> cases b <;>
      simp [sourceAxisF, sourceAxisG, pauliX, pauliY, Matrix.mul_apply, Complex.real_smul] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  cases g <;> fin_cases u <;> fin_cases v <;>
    first
    | contradiction
    | exact hXY
    | exact axis_anti_reverse hXY
    | exact hXZ
    | exact axis_anti_reverse hXZ
    | exact hYZ
    | exact axis_anti_reverse hYZ
    | exact hZF
    | exact axis_anti_reverse hZF
    | exact hZG
    | exact axis_anti_reverse hZG
    | exact hFG
    | exact axis_anti_reverse hFG

/-- The exact swap phase for the two tested sets of three source axes. -/
theorem parityMatrix_group_swap (g : Bool) (u v : Fin 3) (huv : u ≠ v)
    (a d : Qubits 9) :
    let A := parityMatrix (.pure (sourceAxes g u)) a
    let B := parityMatrix (.pure (sourceAxes g v)) d
    A * B = answerSign (dotBits a d) • (B * A) := by
  dsimp only
  ext x y
  rw [Matrix.smul_apply, smul_eq_mul, parityProduct_apply, parityProduct_apply, dotBits, sign_sum,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have h := congrFun (congrFun (localAxis_anti g u v huv) (x i)) (y i)
  cases ha : a i <;> cases hd : d i <;>
    simp [parityLocal, axes, ha, hd, answerSign, Matrix.smul_apply, smul_eq_mul] at h ⊢ <;>
    exact h

private theorem xz_axis_product :
    axisMatrix X * axisMatrix Z = (-Complex.I) • axisMatrix Y := by
  rw [axisMatrix_X, axisMatrix_Z, axisMatrix_Y]
  ext a b
  cases a <;> cases b <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply]

private theorem gz_axis_product :
    axisMatrix G * axisMatrix Z = (-Complex.I) • axisMatrix F := by
  rw [axisMatrix_G, axisMatrix_Z, axisMatrix_F]
  ext a b
  cases a <;> cases b <;>
    simp [sourceAxisF, sourceAxisG, pauliX, pauliY, pauliZ, Matrix.mul_apply, Complex.real_smul] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem uniform_parity_product (w z u : Axis) (c : ℂ)
    (h : axisMatrix w * axisMatrix z = c • axisMatrix u) (mask : Qubits 9) :
    parityMatrix (.pure w) mask * parityMatrix (.pure z) mask =
      (c ^ hammingWeight mask) • parityMatrix (.pure u) mask := by
  ext x y
  rw [parityProduct_apply]
  have hWeight : (∏ i : Fin 9, if mask i then c else 1) = c ^ hammingWeight mask := by
    rw [← Finset.prod_filter]
    simp only [hammingWeight, Finset.prod_const]
  simp only [Matrix.smul_apply, parityMatrix, Matrix.of_apply, smul_eq_mul, ← hWeight,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  cases hj : mask j
  · simp [parityLocal, hj]
  · simp only [parityLocal, axes, hj, if_true]
    exact congrFun (congrFun h (x j)) (y j)

private theorem even_phase (k : ℕ) (hk : Even k) :
    (-Complex.I) ^ k = answerSign ((k / 2) % 2 == 1) := by
  obtain ⟨j, hj⟩ := hk
  have hK : k = 2 * (k / 2) := by omega
  conv_lhs => rw [hK, pow_mul]
  have hi : (-Complex.I) ^ 2 = -1 := by simp [Complex.I_sq]
  rw [hi, pow_eq_pow_mod (k / 2) (by norm_num : (-1 : ℂ) ^ 2 = 1)]
  have hMod : (k / 2) % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases h : (k / 2) % 2 <;> simp [answerSign]

/-- The measured X/Z/Y relation with its exact even-weight sign. -/
theorem parityMatrix_xz_even (mask : Qubits 9) (hm : Even (hammingWeight mask)) :
    parityMatrix (.pure X) mask * parityMatrix (.pure Z) mask =
      answerSign (((hammingWeight mask / 2) % 2) == 1) • parityMatrix (.pure Y) mask := by
  rw [uniform_parity_product X Z Y (-Complex.I) xz_axis_product, even_phase _ hm]

/-- The measured G/Z/F relation with its exact even-weight sign. -/
theorem parityMatrix_gz_even (mask : Qubits 9) (hm : Even (hammingWeight mask)) :
    parityMatrix (.pure G) mask * parityMatrix (.pure Z) mask =
      answerSign (((hammingWeight mask / 2) % 2) == 1) • parityMatrix (.pure F) mask := by
  rw [uniform_parity_product G Z F (-Complex.I) gz_axis_product, even_phase _ hm]

end

end QSampVerif.HNTest.NativeMeasurement
