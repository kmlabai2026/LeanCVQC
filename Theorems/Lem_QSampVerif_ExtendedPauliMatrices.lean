import Definitions.QSampVerif_ExtendedPauli
import Theorems.Lem_QSampVerif_TagEdge

set_option autoImplicit false

namespace QSampVerif.ExtendedPauli

open QAlgorithms
open scoped Matrix

private theorem pauliX_square : pauliX * pauliX = 1 := by
  ext a b
  cases a <;> cases b <;> simp [pauliX, Matrix.mul_apply]

private theorem pauliY_square : pauliY * pauliY = 1 := by
  ext a b
  cases a <;> cases b <;> simp [pauliY, Matrix.mul_apply, Complex.I_mul_I]

private theorem pauliZ_square : pauliZ * pauliZ = 1 := by
  ext a b
  cases a <;> cases b <;> simp [pauliZ, Matrix.mul_apply]

private theorem y_x_anticommute : pauliY * pauliX = -(pauliX * pauliY) := by
  ext a b
  cases a <;> cases b <;> simp [pauliX, pauliY, Matrix.mul_apply]

theorem x_z_anticommute : pauliZ * pauliX = -(pauliX * pauliZ) := by
  ext a b
  cases a <;> cases b <;> simp [pauliX, pauliZ, Matrix.mul_apply]

private theorem y_z_anticommute : pauliZ * pauliY = -(pauliY * pauliZ) := by
  ext a b
  cases a <;> cases b <;> simp [pauliY, pauliZ, Matrix.mul_apply]

theorem g_z_anticommute : pauliZ * sourceAxisG = -(sourceAxisG * pauliZ) := by
  simp only [sourceAxisG, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    x_z_anticommute, y_z_anticommute, ← neg_add, smul_neg]

private theorem scale_squared : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), one_div]

theorem g_square : sourceAxisG * sourceAxisG = 1 := by
  have h : (pauliY + pauliX) * (pauliY + pauliX) = (1 : Matrix Bool Bool ℂ) + 1 := by
    simp only [Matrix.mul_add, Matrix.add_mul, pauliY_square, pauliX_square, y_x_anticommute]
    abel
  rw [sourceAxisG, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h, scale_squared]
  module

theorem derived_y : Complex.I • (pauliX * pauliZ) = pauliY := by
  ext a b
  cases a <;> cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply]

/-- The actual one-qubit axes satisfy the conjugation relation of the formal group. -/
theorem g_conjugates_x : sourceAxisG * pauliX * sourceAxisG = Complex.I • (pauliX * pauliZ) := by
  have hXX : (pauliY * pauliX) * pauliX = pauliY := by rw [Matrix.mul_assoc, pauliX_square, Matrix.mul_one]
  have hYX : (pauliY * pauliX) * pauliY = -pauliX := by
    rw [y_x_anticommute, Matrix.neg_mul, Matrix.mul_assoc, pauliY_square, Matrix.mul_one]
  have h : ((pauliY + pauliX) * pauliX) * (pauliY + pauliX) = pauliY + pauliY := by
    simp only [Matrix.mul_add, Matrix.add_mul, hXX, hYX, pauliX_square, Matrix.one_mul]
    abel
  rw [sourceAxisG, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h, scale_squared, derived_y]
  module

theorem derived_f : Complex.I • (sourceAxisG * pauliZ) = sourceAxisF := by
  ext a b
  cases a <;> cases b <;>
    simp [sourceAxisG, sourceAxisF, pauliX, pauliY, pauliZ, Matrix.mul_apply, Complex.real_smul] <;>
    linear_combination (Complex.I_sq) * (↑(Real.sqrt 2) : ℂ)⁻¹

private def bitGate (U : Matrix Bool Bool ℂ) (b : Bool) : Matrix Bool Bool ℂ := if b then U else 1

private theorem bitGate_mul (U : Matrix Bool Bool ℂ) (hU : U * U = 1) (b c : Bool) :
    bitGate U b * bitGate U c = bitGate U (xor b c) := by
  cases b <;> cases c <;> simp [bitGate, hU]

private def minusSign (b : Bool) : ℂ := if b then -1 else 1

private theorem z_through_x (z x : Bool) :
    bitGate pauliZ z * bitGate pauliX x = minusSign (z && x) • (bitGate pauliX x * bitGate pauliZ z) := by
  cases z <;> cases x <;> simp [bitGate, minusSign, x_z_anticommute]

private theorem z_through_g (z g : Bool) :
    bitGate pauliZ z * bitGate sourceAxisG g =
      minusSign (z && g) • (bitGate sourceAxisG g * bitGate pauliZ z) := by
  cases z <;> cases g <;> simp [bitGate, minusSign, g_z_anticommute]

private def gThroughXPhase (b : Bool) : ℂ := if b then -Complex.I else 1

private theorem g_through_x (g x : Bool) :
    bitGate sourceAxisG g * bitGate pauliX x = gThroughXPhase (g && x) •
      (bitGate pauliX x * bitGate sourceAxisG g * bitGate pauliZ (g && x)) := by
  have h : sourceAxisG * pauliX = (-Complex.I) • (pauliX * sourceAxisG * pauliZ) := by
    calc
      _ = (sourceAxisG * pauliX * sourceAxisG) * sourceAxisG := by
        rw [Matrix.mul_assoc (sourceAxisG * pauliX), g_square, Matrix.mul_one]
      _ = _ := by
        rw [g_conjugates_x, Matrix.smul_mul, Matrix.mul_assoc pauliX, g_z_anticommute, Matrix.mul_neg,
          smul_neg, ← neg_smul, ← Matrix.mul_assoc]
  cases g <;> cases x <;> simp [bitGate, gThroughXPhase, h]

/-- The defining matrices for the three exponents of one normal-form letter. -/
noncomputable def letterOperator (a : ExtendedPauliLetter) : Matrix Bool Bool ℂ :=
  bitGate pauliX a.x * bitGate sourceAxisG a.g * bitGate pauliZ a.z

theorem letterOperator_identity : letterOperator ExtendedPauliLetter.identity = 1 := by
  simp [letterOperator, bitGate, ExtendedPauliLetter.identity]

theorem letterOperator_unitary (a : ExtendedPauliLetter) : (letterOperator a)ᴴ * letterOperator a = 1 := by
  have hX : pauliXᴴ = pauliX := by
    ext x y
    cases x <;> cases y <;> simp [pauliX]
  have hZ : pauliZᴴ = pauliZ := by
    ext x y
    cases x <;> cases y <;> simp [pauliZ]
  have hG : sourceAxisGᴴ = sourceAxisG := by
    ext x y
    cases x <;> cases y <;> simp [sourceAxisG, pauliX, pauliY, Complex.real_smul, Complex.conj_ofReal]
  have hMul (U V : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) : (U * V)ᴴ * (U * V) = 1 := by
    calc
      _ = Vᴴ * ((Uᴴ * U) * V) := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.one_mul, hV]
  unfold letterOperator
  apply hMul
  · apply hMul
    · cases a.x <;> simp [bitGate, hX, pauliX_square]
    · cases a.g <;> simp [bitGate, hG, g_square]
  · cases a.z <;> simp [bitGate, hZ, pauliZ_square]

/-- The central powers in the defining representation. -/
noncomputable def centralCoefficient (p : ZMod 4) : ℂ := Complex.I ^ p.val

private theorem i_four : Complex.I ^ 4 = 1 := by
  rw [show 4 = 2 * 2 by decide, pow_mul, Complex.I_sq]
  norm_num

theorem centralCoefficient_add (p q : ZMod 4) :
    centralCoefficient (p + q) = centralCoefficient p * centralCoefficient q := by
  rw [centralCoefficient, ZMod.val_add, ← pow_eq_pow_mod (p.val + q.val) i_four, pow_add]
  rfl

private theorem letter_phase (a b : ExtendedPauliLetter) :
    (minusSign (a.z && b.x) * minusSign (a.z && b.g)) *
        (gThroughXPhase (a.g && b.x) * minusSign (a.g && b.x && b.g)) =
      centralCoefficient (a.phaseTwist b) := by
  rcases a with ⟨ax, ag, az⟩
  rcases b with ⟨bx, bg, bz⟩
  cases ag <;> cases az <;> cases bx <;> cases bg <;>
    norm_num [minusSign, gThroughXPhase, centralCoefficient, ExtendedPauliLetter.phaseTwist,
      ZMod.val_natCast, show (2 : ZMod 4).val = 2 by decide, show (3 : ZMod 4).val = 3 by decide,
      show (4 : ZMod 4).val = 0 by decide, show (5 : ZMod 4).val = 1 by decide,
      show (9 : ZMod 4).val = 1 by decide, pow_succ, Complex.I_mul_I]

/-- The physical matrices realize the exact multiplication table, including
the central cocycle retained by the extended Pauli normal form. -/
theorem letterOperator_mul (a b : ExtendedPauliLetter) :
    letterOperator a * letterOperator b = centralCoefficient (a.phaseTwist b) • letterOperator (a.product b) := by
  let X := bitGate pauliX
  let G := bitGate sourceAxisG
  let Z := bitGate pauliZ
  let d := a.g && b.x
  let c := minusSign (a.z && b.x) * minusSign (a.z && b.g)
  let e := gThroughXPhase d * minusSign (d && b.g)
  have hFirst : Z a.z * (X b.x * G b.g) = c • (X b.x * G b.g * Z a.z) := by
    rw [← Matrix.mul_assoc, z_through_x, Matrix.smul_mul, Matrix.mul_assoc,
      z_through_g, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc]
  have hSecond : G a.g * (X b.x * G b.g) = e • (X b.x * (G a.g * G b.g) * Z d) := by
    rw [← Matrix.mul_assoc, g_through_x, Matrix.smul_mul, Matrix.mul_assoc,
      z_through_g, Matrix.mul_smul, smul_smul]
    congr 1
    simp only [X, G, Z, d, Matrix.mul_assoc]
  change (X a.x * G a.g * Z a.z) * (X b.x * G b.g * Z b.z) = _
  calc
    _ = X a.x * G a.g * (Z a.z * (X b.x * G b.g)) * Z b.z := by simp only [Matrix.mul_assoc]
    _ = c • (X a.x * (G a.g * (X b.x * G b.g)) * Z a.z * Z b.z) := by
      rw [hFirst, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      simp only [Matrix.mul_assoc]
    _ = (c * e) • ((X a.x * X b.x) * (G a.g * G b.g) * ((Z d * Z a.z) * Z b.z)) := by
      rw [hSecond, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
      congr 1
      simp only [Matrix.mul_assoc]
    _ = _ := by
      have hz : xor (xor d a.z) b.z = xor (xor a.z b.z) d := by
        cases d <;> cases a.z <;> cases b.z <;> decide
      rw [letter_phase a b]
      simp only [X, G, Z, bitGate_mul pauliX pauliX_square, bitGate_mul sourceAxisG g_square,
        bitGate_mul pauliZ pauliZ_square, hz, ExtendedPauliLetter.product, letterOperator]
      rfl

private noncomputable def tensorLetters {n : ℕ} (L : Fin n → Matrix Bool Bool ℂ) :
    Matrix (Qubits n) (Qubits n) ℂ := Matrix.of fun x y => ∏ i, L i (x i) (y i)

private theorem tensorLetters_mul {n : ℕ} (A B : Fin n → Matrix Bool Bool ℂ) :
    tensorLetters A * tensorLetters B = tensorLetters fun i => A i * B i := by
  ext x y
  simp only [tensorLetters, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib, Fintype.prod_sum]

private theorem tensorLetters_one (n : ℕ) : tensorLetters (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [tensorLetters]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

private theorem tensorLetters_smul {n : ℕ} (c : Fin n → ℂ) (A : Fin n → Matrix Bool Bool ℂ) :
    tensorLetters (fun i => c i • A i) = (∏ i, c i) • tensorLetters A := by
  ext x y
  simp only [tensorLetters, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

private theorem centralCoefficient_sum {ι : Type*} [Fintype ι] (p : ι → ZMod 4) :
    centralCoefficient (∑ i, p i) = ∏ i, centralCoefficient (p i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [centralCoefficient]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, centralCoefficient_add, ih]

/-- The tensor-product defining representation of the extended Pauli group. -/
noncomputable def definingRepresentation {n : ℕ} (a : ExtendedPauli n) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  centralCoefficient a.phase • tensorLetters fun i => letterOperator (a.word i)

theorem definingRepresentation_one (n : ℕ) : definingRepresentation (1 : ExtendedPauli n) = 1 := by
  change centralCoefficient 0 • tensorLetters (fun _ : Fin n => letterOperator ExtendedPauliLetter.identity) = 1
  simp [centralCoefficient, letterOperator_identity, tensorLetters_one]

theorem definingRepresentation_mul {n : ℕ} (a b : ExtendedPauli n) :
    definingRepresentation (a * b) = definingRepresentation a * definingRepresentation b := by
  simp only [definingRepresentation, mul_phase, mul_word, centralCoefficient_add, centralCoefficient_sum,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, tensorLetters_mul, letterOperator_mul, tensorLetters_smul]
  congr 1
  ring

theorem definingRepresentation_unitary {n : ℕ} (a : ExtendedPauli n) :
    (definingRepresentation a)ᴴ * definingRepresentation a = 1 := by
  have hScalar : centralCoefficient a.phase * star (centralCoefficient a.phase) = 1 := by
    have hNorm : ‖centralCoefficient a.phase‖ = 1 := by simp [centralCoefficient, norm_pow]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hNorm]
    norm_num
  have hAdj (A : Fin n → Matrix Bool Bool ℂ) :
      (tensorLetters A)ᴴ = tensorLetters fun i => (A i)ᴴ := by
    ext x y
    simp only [tensorLetters, Matrix.of_apply, Matrix.conjTranspose_apply, star_prod]
  simp only [definingRepresentation, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hScalar, one_smul, hAdj, tensorLetters_mul, letterOperator_unitary, tensorLetters_one]

theorem definingRepresentation_central {n : ℕ} (p : ZMod 4) :
    definingRepresentation (central n p) = centralCoefficient p • (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
  simp [definingRepresentation, central, letterOperator_identity, tensorLetters_one]

private noncomputable def letterBase (a : ExtendedPauliLetter) : ℂ :=
  if a.g then (Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.I) else 1

private def letterRatio (a : ExtendedPauliLetter) : ℂ :=
  (if a.g then -Complex.I else 1) * minusSign a.z

private theorem letterBase_ne_zero (a : ExtendedPauliLetter) : letterBase a ≠ 0 := by
  have hS : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.2 (by norm_num : 0 < (2 : ℝ))
  have hI : (1 : ℂ) + Complex.I ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    norm_num at he
  cases hg : a.g <;> simp [letterBase, hg, hS, hI]

private theorem letter_entry (a : ExtendedPauliLetter) (x y : Bool) :
    letterOperator a x y = if x = xor (xor a.x a.g) y then
      letterBase a * (if y then letterRatio a else 1) else 0 := by
  rcases a with ⟨a, g, z⟩
  cases a <;> cases g <;> cases z <;> cases x <;> cases y <;>
    simp [letterOperator, bitGate, sourceAxisG, pauliX, pauliY, pauliZ, letterBase, letterRatio,
      minusSign, Matrix.mul_apply, Complex.real_smul, Complex.ofReal_inv] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem letterRatio_eq_one (a : ExtendedPauliLetter) (h : letterRatio a = 1) :
    a.g = false ∧ a.z = false := by
  rcases a with ⟨_, g, z⟩
  have hre := congrArg Complex.re h
  cases g <;> cases z <;> norm_num [letterRatio, minusSign] at hre <;> exact ⟨rfl, rfl⟩

/-- The defining representation is faithful. Support identifies each wire's
binary shift, and the phase ratio on a single excited coordinate identifies G and Z. -/
theorem definingRepresentation_injective (n : ℕ) :
    Function.Injective (definingRepresentation (n := n)) := by
  have hKernel (a : ExtendedPauli n) (ha : definingRepresentation a = 1) : a = 1 := by
    let zero : Qubits n := fun _ => false
    let shift (y : Qubits n) : Qubits n := fun i => xor (xor (a.word i).x (a.word i).g) (y i)
    let base := centralCoefficient a.phase * ∏ i, letterBase (a.word i)
    have hEntry (y : Qubits n) : definingRepresentation a (shift y) y =
        base * ∏ i, if y i then letterRatio (a.word i) else 1 := by
      simp only [definingRepresentation, tensorLetters, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, letter_entry, shift, if_true, Finset.prod_mul_distrib, base, mul_assoc]
    have hAtZero : definingRepresentation a (shift zero) zero = base := by
      simpa only [zero, Bool.false_eq_true, if_false, Finset.prod_const_one, mul_one] using hEntry zero
    have hBase : base ≠ 0 := by
      apply mul_ne_zero
      · exact pow_ne_zero _ Complex.I_ne_zero
      · exact Finset.prod_ne_zero_iff.mpr fun i _ => letterBase_ne_zero _
    have hZero : shift zero = zero := by
      by_contra h
      rw [ha, Matrix.one_apply_ne h] at hAtZero
      exact hBase hAtZero.symm
    have hAtOne : base = 1 := by simpa only [ha, hZero, Matrix.one_apply_eq] using hAtZero.symm
    have hShift (y : Qubits n) : shift y = y := by
      funext i
      have hi := congrFun hZero i
      change xor (xor (a.word i).x (a.word i).g) false = false at hi
      change xor (xor (a.word i).x (a.word i).g) (y i) = y i
      simp only [Bool.xor_false] at hi
      rw [hi, Bool.false_xor]
    have hLetter (i : Fin n) : a.word i = ExtendedPauliLetter.identity := by
      let y := Function.update zero i true
      have hProduct : (∏ j, if y j then letterRatio (a.word j) else 1) = letterRatio (a.word i) := by
        rw [Finset.prod_eq_single i]
        · simp [y]
        · intro j _ hj
          simp [y, zero, Function.update_of_ne hj]
        · simp
      have hRatio := hEntry y
      rw [hProduct, hShift y, ha, Matrix.one_apply_eq, hAtOne, one_mul] at hRatio
      obtain ⟨hg, hz⟩ := letterRatio_eq_one (a.word i) hRatio.symm
      have hx := congrFun hZero i
      change xor (xor (a.word i).x (a.word i).g) false = false at hx
      simp only [hg, Bool.xor_false] at hx
      cases hw : a.word i with
      | mk x g z =>
        rw [hw] at hx hg hz
        change x = false at hx
        change g = false at hg
        change z = false at hz
        subst x
        subst g
        subst z
        rfl
    have hPhase : centralCoefficient a.phase = 1 := by
      have h := congrFun (congrFun ha zero) zero
      simp only [definingRepresentation, hLetter, letterOperator_identity, tensorLetters_one,
        Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] at h
      exact h
    have hp : a.phase = 0 := by
      generalize a.phase = p at hPhase ⊢
      fin_cases p
      · rfl
      · change Complex.I ^ 1 = 1 at hPhase
        have h := congrArg Complex.re hPhase
        norm_num at h
      · change Complex.I ^ 2 = 1 at hPhase
        rw [Complex.I_sq] at hPhase
        norm_num at hPhase
      · change Complex.I ^ 3 = 1 at hPhase
        rw [pow_succ, Complex.I_sq, neg_one_mul] at hPhase
        have h := congrArg Complex.re hPhase
        norm_num at h
    exact ExtendedPauli.ext hp (funext hLetter)
  intro a b hab
  have h : definingRepresentation (a * b⁻¹) = 1 := by
    rw [definingRepresentation_mul, hab, ← definingRepresentation_mul, mul_inv_cancel, definingRepresentation_one]
  exact mul_inv_eq_one.mp (hKernel _ h)

end QSampVerif.ExtendedPauli
