import Theorems.Lem_QSampVerif_HNControlledCombination
import Theorems.Lem_QSampVerif_ExtendedPauliSignWords

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms ExtendedPauli
open scoped Matrix

variable {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
variable (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1)

private noncomputable abbrev axes (i : Fin n) := representedCoordinateAxes ρ hAdj hCentral i

private theorem map_commutes (ρ : ExtendedPauli n →* Matrix D D ℂ) {u v : ExtendedPauli n}
    (h : Commute u v) : Commute (ρ u) (ρ v) := by
  show ρ u * ρ v = ρ v * ρ u
  rw [← map_mul, ← map_mul, h.eq]

private theorem phase_commutes (ρ : ExtendedPauli n →* Matrix D D ℂ) (g : ExtendedPauli n) :
    Commute (ρ (central n 1)) (ρ g) :=
  map_commutes ρ (central_commutes 1 g)

private theorem phase_square (hCent : ρ (central n 2) = -1) : ρ (central n 1) * ρ (central n 1) = -1 := by
  rw [← map_mul, central_mul]
  exact hCent

private noncomputable abbrev scale : ℂ := (Real.sqrt 2 : ℂ)⁻¹

private theorem scale_square : scale * scale = 1 / 2 := by
  have h : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = 1 / 2 := by
    rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), one_div]
  simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using congrArg Complex.ofReal h

private theorem factor_canonicalG (A : ExactCoordinateAxes D) :
    A.canonicalG = scale • (A.x * (1 + A.phase * A.z)) := by
  simp only [ExactCoordinateAxes.canonicalG, ExactCoordinateAxes.y, Matrix.mul_add, Matrix.mul_one,
    ← Matrix.mul_assoc A.x, ← A.phase_x.eq, Matrix.mul_assoc]
  rw [add_comm]

/-- The algebraic form of the canonical G/G product in an arbitrary
negative-central representation, before applying the Bell reports. -/
theorem representedCanonicalGG_expansion (j k : Fin n) (h : j ≠ k) :
    let A := axes ρ hAdj hCentral j
    let B := axes ρ hAdj hCentral k
    let J := ρ (central n 1)
    A.canonicalG * B.canonicalG =
      (1 / 2 : ℂ) • ((A.x * B.x) * (1 - A.z * B.z + J * (A.z + B.z))) := by
  let A := axes ρ hAdj hCentral j
  let B := axes ρ hAdj hCentral k
  let J := ρ (central n 1)
  have hJX : Commute J B.x := B.phase_x
  have hJZ : Commute J A.z := phase_commutes ρ _
  have hZX : Commute A.z B.x := map_commutes ρ (coordinateGenerators_commute j k h 1 0)
  have hCross : Commute (1 + J * A.z) B.x := (Commute.one_left _).add_left (hJX.mul_left hZX)
  have hTail : (J * A.z) * (J * B.z) = -(A.z * B.z) := by
    calc
      _ = J * ((A.z * J) * B.z) := by simp only [Matrix.mul_assoc]
      _ = (J * J) * (A.z * B.z) := by rw [hJZ.symm.eq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [phase_square ρ hCentral, Matrix.neg_mul, Matrix.one_mul]
  have hPair : (1 + J * A.z) * (1 + J * B.z) =
      1 - A.z * B.z + J * (A.z + B.z) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hTail]
    abel
  change A.canonicalG * B.canonicalG = (1 / 2 : ℂ) • ((A.x * B.x) * (1 - A.z * B.z + J * (A.z + B.z)))
  rw [factor_canonicalG, factor_canonicalG, Matrix.smul_mul, Matrix.mul_smul, smul_smul, scale_square]
  change (1 / 2 : ℂ) • ((A.x * (1 + J * A.z)) * (B.x * (1 + J * B.z))) = _
  congr 1
  calc
    _ = A.x * (((1 + J * A.z) * B.x) * (1 + J * B.z)) := by simp only [Matrix.mul_assoc]
    _ = (A.x * B.x) * ((1 + J * A.z) * (1 + J * B.z)) := by rw [hCross.eq]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hPair]

theorem representedCanonicalGG_on_bell (j k : Fin n) (h : j ≠ k) (u : Bool) (P : Matrix D D ℂ)
    (hX : ((axes ρ hAdj hCentral j).x * (axes ρ hAdj hCentral k).x) * P = answerSign u • P)
    (hZ : ((axes ρ hAdj hCentral j).z * (axes ρ hAdj hCentral k).z) * P = -P) :
    ((axes ρ hAdj hCentral j).canonicalG * (axes ρ hAdj hCentral k).canonicalG) * P = answerSign u • P := by
  let A := axes ρ hAdj hCentral j
  let B := axes ρ hAdj hCentral k
  let J := ρ (central n 1)
  have hOpposite : B.z * P = -(A.z * P) := by
    calc
      _ = A.z * ((A.z * B.z) * P) := by
        rw [← Matrix.mul_assoc A.z (A.z * B.z), ← Matrix.mul_assoc A.z A.z, A.z_square, Matrix.one_mul]
      _ = _ := by rw [hZ, Matrix.mul_neg]
  have hDrop : (1 - A.z * B.z + J * (A.z + B.z)) * P = P + P := by
    have hSum : (A.z + B.z) * P = 0 := by rw [Matrix.add_mul, hOpposite, add_neg_cancel]
    rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, hZ, Matrix.mul_assoc J, hSum,
      Matrix.mul_zero, add_zero, sub_neg_eq_add]
  rw [representedCanonicalGG_expansion ρ hAdj hCentral j k h]
  change ((1 / 2 : ℂ) • ((A.x * B.x) * (1 - A.z * B.z + J * (A.z + B.z)))) * P =
    answerSign u • P
  rw [Matrix.smul_mul, Matrix.mul_assoc, hDrop, Matrix.mul_add, hX]
  module

private theorem representedCanonicalGF_product (j k : Fin n) (h : j ≠ k) (swap : Bool) :
    let A := axes ρ hAdj hCentral j
    let B := axes ρ hAdj hCentral k
    let J := ρ (central n 1)
    (if swap then A.canonicalF * B.canonicalG else A.canonicalG * B.canonicalF) =
      J * ((A.canonicalG * B.canonicalG) * (if swap then A.z else B.z)) := by
  let A := axes ρ hAdj hCentral j
  let B := axes ρ hAdj hCentral k
  let J := ρ (central n 1)
  have hJ : Commute A.canonicalG J := A.canonicalG_commutes_of J
    (phase_commutes ρ _).symm (phase_commutes ρ _).symm (Commute.refl _)
  have hZ : Commute A.z B.canonicalG := (B.canonicalG_commutes_of A.z
    (map_commutes ρ (coordinateGenerators_commute k j h.symm 0 1))
    (map_commutes ρ (coordinateGenerators_commute k j h.symm 1 1))
    (phase_commutes ρ _)).symm
  cases swap
  · change A.canonicalG * (J * (B.canonicalG * B.z)) =
      J * ((A.canonicalG * B.canonicalG) * B.z)
    rw [← Matrix.mul_assoc A.canonicalG J, hJ.eq]
    simp only [Matrix.mul_assoc]
  · change (J * (A.canonicalG * A.z)) * B.canonicalG =
      J * ((A.canonicalG * B.canonicalG) * A.z)
    simp only [Matrix.mul_assoc, hZ.eq]

theorem representedCanonicalGF_on_bell (j k : Fin n) (h : j ≠ k) (swap u : Bool) (P : Matrix D D ℂ)
    (hX : ((axes ρ hAdj hCentral j).x * (axes ρ hAdj hCentral k).x) * P = answerSign u • P)
    (hZ : ((axes ρ hAdj hCentral j).z * (axes ρ hAdj hCentral k).z) * P = P) :
    (if swap then (axes ρ hAdj hCentral j).canonicalF * (axes ρ hAdj hCentral k).canonicalG
      else (axes ρ hAdj hCentral j).canonicalG * (axes ρ hAdj hCentral k).canonicalF) * P =
        answerSign (!u) • P := by
  let A := axes ρ hAdj hCentral j
  let B := axes ρ hAdj hCentral k
  let J := ρ (central n 1)
  let K := if swap then A.z else B.z
  let X₂ := A.x * B.x
  let Z₂ := A.z * B.z
  have hZcomm : Commute A.z B.z := map_commutes ρ (coordinateGenerators_commute j k h 1 1)
  have hKcomm : Commute Z₂ K := by
    cases swap
    · exact hZcomm.mul_left (Commute.refl _)
    · exact (Commute.refl _).mul_left hZcomm.symm
  have hZon : Z₂ * (K * P) = K * P := by
    rw [← Matrix.mul_assoc, hKcomm.eq, Matrix.mul_assoc, hZ]
  have hAddZ : (A.z + B.z) * (K * P) = P + P := by
    cases swap
    · change (A.z + B.z) * (B.z * P) = _
      rw [← Matrix.mul_assoc, Matrix.add_mul, B.z_square, Matrix.add_mul, Matrix.one_mul, hZ]
    · change (A.z + B.z) * (A.z * P) = _
      rw [← Matrix.mul_assoc, Matrix.add_mul, A.z_square, hZcomm.symm.eq, Matrix.add_mul, Matrix.one_mul, hZ]
  have hReduce : (1 - Z₂ + J * (A.z + B.z)) * (K * P) = J * P + J * P := by
    rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, hZon, sub_self, zero_add, Matrix.mul_assoc, hAddZ, Matrix.mul_add]
  have hXphase : Commute J X₂ := (phase_commutes ρ _).mul_right (phase_commutes ρ _)
  have hInner : (A.canonicalG * B.canonicalG) * (K * P) = X₂ * (J * P) := by
    rw [representedCanonicalGG_expansion ρ hAdj hCentral j k h]
    change ((1 / 2 : ℂ) • (X₂ * (1 - Z₂ + J * (A.z + B.z)))) * (K * P) = _
    rw [Matrix.smul_mul, Matrix.mul_assoc, hReduce, Matrix.mul_add]
    module
  change (if swap then A.canonicalF * B.canonicalG else A.canonicalG * B.canonicalF) * P =
    answerSign (!u) • P
  rw [representedCanonicalGF_product ρ hAdj hCentral j k h swap]
  change (J * ((A.canonicalG * B.canonicalG) * K)) * P = _
  rw [Matrix.mul_assoc J, Matrix.mul_assoc (A.canonicalG * B.canonicalG), hInner]
  calc
    J * (X₂ * (J * P)) = X₂ * ((J * J) * P) := by
      rw [← Matrix.mul_assoc J X₂, hXphase.eq]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [phase_square ρ hCentral, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, hX]
      cases u <;> simp [answerSign]

/-- The represented F generator on a single coordinate. -/
noncomputable def representedBellF (j : Fin n) : Matrix D D ℂ :=
  ρ (central n 1 * gWord (axisMask j) * zWord (axisMask j))

private theorem representedBellF_factor (j : Fin n) :
    representedBellF ρ j = (axes ρ hAdj hCentral j).canonicalF * (axes ρ hAdj hCentral j).axisSign := by
  unfold representedBellF
  rw [map_mul, map_mul, Matrix.mul_assoc]
  exact (axes ρ hAdj hCentral j).f_factorization

private theorem signCommute_F (j k : Fin n) :
    Commute (axes ρ hAdj hCentral j).axisSign (axes ρ hAdj hCentral k).canonicalF := by
  unfold ExactCoordinateAxes.canonicalF
  exact (representedAxisSign_commutes_central ρ hAdj hCentral j 1).mul_right
    ((representedAxisSign_commutes_canonicalG ρ hAdj hCentral j k).mul_right
      (representedAxisSign_commutes_generator ρ hAdj hCentral j k 1))

omit [DecidableEq D] in
private theorem commute_pair_factors (A B S T : Matrix D D ℂ)
    (hSA : Commute S A) (hTB : Commute T B) (hTA : Commute T A) :
    (A * S) * (B * T) = (S * T) * (A * B) := by
  rw [hSA.symm.eq, hTB.symm.eq]
  calc
    _ = S * ((A * T) * B) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hTA.symm.eq]; simp only [Matrix.mul_assoc]

/-- The equal-sign projector of a pair, written directly on the
negative-central representation space. -/
noncomputable def representedEqualSigns (j k : Fin n) : Matrix D D ℂ :=
  controlProjection ((axes ρ hAdj hCentral j).axisSign * (axes ρ hAdj hCentral k).axisSign) false

/-- The two exact native group terms in one represented coordinate sign. -/
def axisSignChoice (j : Fin n) (useY : Bool) : ExtendedPauli n :=
  (if useY then central n 1 * (xWord (axisMask j) * zWord (axisMask j)) else xWord (axisMask j)) *
    gWord (axisMask j)

theorem representedAxisSign_eq_sum (j : Fin n) :
    (axes ρ hAdj hCentral j).axisSign = scale • ∑ b, ρ (axisSignChoice j b) := by
  let J := ρ (central n 1)
  let X := ρ (xWord (axisMask j))
  let Z := ρ (zWord (axisMask j))
  let G := ρ (gWord (axisMask j))
  change (scale • (J * (X * Z) + X)) * G = _
  simp only [Matrix.smul_mul, Matrix.add_mul, Fintype.sum_bool, axisSignChoice, if_true, Bool.false_eq_true,
    if_false, map_mul, J, X, Z, G, add_comm]

/-- The unscaled equal-sign defect is a real linear combination of
five exact represented group operators. -/
theorem representedAxisSign_pair_complement (j k : Fin n) :
    1 - (axes ρ hAdj hCentral j).axisSign * (axes ρ hAdj hCentral k).axisSign =
      1 - (1 / 2 : ℂ) • ∑ a : Bool, ∑ b : Bool, ρ (axisSignChoice j a * axisSignChoice k b) := by
  rw [representedAxisSign_eq_sum ρ hAdj hCentral j, representedAxisSign_eq_sum ρ hAdj hCentral k,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, scale_square, Matrix.sum_mul]
  simp only [Matrix.mul_sum, map_mul]

private theorem controlProjection_signed_product_on_bell (R T P : Matrix D D ℂ) (s : Bool)
    (h : T * P = answerSign s • (R * P)) :
    controlProjection T s * P = controlProjection R false * P := by
  have hs : answerSign s * answerSign s = 1 := by cases s <;> simp [answerSign]
  simp only [controlProjection, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, h,
    smul_smul, hs, show answerSign false = 1 from rfl, one_smul]

/-- The pure-G Bell-edge identity before changing to any concrete tensor
chart. Only the two specified X/Z eigenvalue equations are required of P. -/
theorem representedGG_bell_sign_identity (j k : Fin n) (hne : j ≠ k) (u : Bool) (P : Matrix D D ℂ)
    (hX : ((axes ρ hAdj hCentral j).x * (axes ρ hAdj hCentral k).x) * P = answerSign u • P)
    (hZ : ((axes ρ hAdj hCentral j).z * (axes ρ hAdj hCentral k).z) * P = -P) :
    controlProjection ((axes ρ hAdj hCentral j).g * (axes ρ hAdj hCentral k).g) u * P =
      representedEqualSigns ρ hAdj hCentral j k * P := by
  let A := axes ρ hAdj hCentral j
  let B := axes ρ hAdj hCentral k
  let R := A.axisSign * B.axisSign
  have hPair : A.g * B.g = R * (A.canonicalG * B.canonicalG) := by
    rw [A.g_factorization, B.g_factorization]
    exact commute_pair_factors _ _ _ _
      (representedAxisSign_commutes_canonicalG ρ hAdj hCentral j j)
      (representedAxisSign_commutes_canonicalG ρ hAdj hCentral k k)
      (representedAxisSign_commutes_canonicalG ρ hAdj hCentral k j)
  have hActual : (A.g * B.g) * P = answerSign u • (R * P) := by
    rw [hPair, Matrix.mul_assoc, representedCanonicalGG_on_bell ρ hAdj hCentral j k hne u P hX hZ, Matrix.mul_smul]
  exact controlProjection_signed_product_on_bell R _ P u hActual

/-- The alternating G/F Bell-edge identity on an even ZZ outcome,
with either orientation of the two physical axes. -/
theorem representedGF_bell_sign_identity (j k : Fin n) (hne : j ≠ k) (swap u : Bool) (P : Matrix D D ℂ)
    (hX : ((axes ρ hAdj hCentral j).x * (axes ρ hAdj hCentral k).x) * P = answerSign u • P)
    (hZ : ((axes ρ hAdj hCentral j).z * (axes ρ hAdj hCentral k).z) * P = P) :
    controlProjection (if swap then representedBellF ρ j * (axes ρ hAdj hCentral k).g
      else (axes ρ hAdj hCentral j).g * representedBellF ρ k) (!u) * P =
        representedEqualSigns ρ hAdj hCentral j k * P := by
  let A := axes ρ hAdj hCentral j
  let B := axes ρ hAdj hCentral k
  let R := A.axisSign * B.axisSign
  let T := if swap then representedBellF ρ j * B.g else A.g * representedBellF ρ k
  let M := if swap then A.canonicalF * B.canonicalG else A.canonicalG * B.canonicalF
  have hPair : T = R * M := by
    cases swap
    · change A.g * representedBellF ρ k = R * (A.canonicalG * B.canonicalF)
      rw [A.g_factorization, representedBellF_factor ρ hAdj hCentral k]
      exact commute_pair_factors _ _ _ _
        (representedAxisSign_commutes_canonicalG ρ hAdj hCentral j j)
        (signCommute_F ρ hAdj hCentral k k)
        (representedAxisSign_commutes_canonicalG ρ hAdj hCentral k j)
    · change representedBellF ρ j * B.g = R * (A.canonicalF * B.canonicalG)
      rw [representedBellF_factor ρ hAdj hCentral j, B.g_factorization]
      exact commute_pair_factors _ _ _ _
        (signCommute_F ρ hAdj hCentral j j)
        (representedAxisSign_commutes_canonicalG ρ hAdj hCentral k k)
        (signCommute_F ρ hAdj hCentral k j)
  have hM : M * P = answerSign (!u) • P :=
    representedCanonicalGF_on_bell ρ hAdj hCentral j k hne swap u P hX hZ
  have hActual : T * P = answerSign (!u) • (R * P) := by
    rw [hPair, Matrix.mul_assoc, hM, Matrix.mul_smul]
  exact controlProjection_signed_product_on_bell R T P (!u) hActual

end QSampVerif.HNTest
