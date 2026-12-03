import Theorems.Lem_QSampVerif_ExtendedPauliFlag

set_option autoImplicit false

namespace QSampVerif.ExtendedPauli

open QAlgorithms
open scoped Matrix

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The exact relations of the three represented axes at one coordinate.
The fourth matrix is the represented central generator. -/
structure ExactCoordinateAxes (D : Type*) [Fintype D] [DecidableEq D] where
  x : Matrix D D ℂ
  z : Matrix D D ℂ
  g : Matrix D D ℂ
  phase : Matrix D D ℂ
  x_square : x * x = 1
  z_square : z * z = 1
  g_square : g * g = 1
  x_adjoint : xᴴ = x
  g_adjoint : gᴴ = g
  z_x : z * x = -(x * z)
  z_g : z * g = -(g * z)
  g_x_g : g * x * g = phase * (x * z)
  phase_x : Commute phase x

namespace ExactCoordinateAxes

variable (A : ExactCoordinateAxes D)

noncomputable def y : Matrix D D ℂ := A.phase * (A.x * A.z)

private theorem y_as_conjugation : A.y = A.g * A.x * A.g := A.g_x_g.symm

private theorem y_square : A.y * A.y = 1 := by
  rw [A.y_as_conjugation]
  calc
    _ = A.g * (A.x * ((A.g * A.g) * (A.x * A.g))) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [A.g_square, Matrix.one_mul, ← Matrix.mul_assoc A.x A.x, A.x_square, Matrix.one_mul, A.g_square]

private theorem y_adjoint : A.yᴴ = A.y := by
  rw [A.y_as_conjugation]
  simp only [Matrix.conjTranspose_mul, A.g_adjoint, A.x_adjoint, Matrix.mul_assoc]

private theorem y_x : A.y * A.x = -(A.x * A.y) := by
  unfold y
  calc
    _ = A.phase * (A.x * (A.z * A.x)) := by simp only [Matrix.mul_assoc]
    _ = -(A.phase * (A.x * (A.x * A.z))) := by rw [A.z_x, Matrix.mul_neg, Matrix.mul_neg]
    _ = _ := by rw [← Matrix.mul_assoc A.x A.phase, ← A.phase_x.eq, Matrix.mul_assoc]

private theorem y_z : A.y * A.z = -(A.z * A.y) := by
  rw [A.y_as_conjugation]
  calc
    _ = A.g * (A.x * (A.g * A.z)) := by simp only [Matrix.mul_assoc]
    _ = -(A.g * (A.x * (A.z * A.g))) := by
      rw [A.z_g, Matrix.mul_neg, Matrix.mul_neg, neg_neg]
    _ = -(A.z * (A.g * (A.x * A.g))) := by
      have hx : A.x * A.z = -(A.z * A.x) := by rw [A.z_x, neg_neg]
      have hg : A.g * A.z = -(A.z * A.g) := by rw [A.z_g, neg_neg]
      calc
        _ = A.g * (A.z * (A.x * A.g)) := by
          rw [← Matrix.mul_assoc A.x A.z, hx, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        _ = _ := by rw [← Matrix.mul_assoc A.g A.z, hg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The canonical G factor in the conjugation sector selected by the
represented central generator. -/
noncomputable def canonicalG : Matrix D D ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (A.y + A.x)

noncomputable def canonicalF : Matrix D D ℂ := A.phase * (A.canonicalG * A.z)

/-- The commuting sign at the coordinate is the ratio of the actual G
factor and the canonical G axis. -/
noncomputable def axisSign : Matrix D D ℂ := A.canonicalG * A.g

private theorem axisScale_square : ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
  have h : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = 1 / 2 := by
    rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), one_div]
  simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using congrArg Complex.ofReal h

theorem canonicalG_square : A.canonicalG * A.canonicalG = 1 := by
  have h : (A.y + A.x) * (A.y + A.x) = (1 : Matrix D D ℂ) + 1 := by
    simp only [Matrix.mul_add, Matrix.add_mul, A.y_square, A.x_square, A.y_x]
    abel
  rw [canonicalG, Matrix.smul_mul, Matrix.mul_smul, smul_smul, axisScale_square, h]
  module

theorem canonicalG_adjoint : A.canonicalGᴴ = A.canonicalG := by
  simp [canonicalG, Matrix.conjTranspose_smul, A.y_adjoint, A.x_adjoint]

private theorem g_x : A.g * A.x = A.y * A.g := by
  rw [A.y_as_conjugation, Matrix.mul_assoc (A.g * A.x), A.g_square, Matrix.mul_one]

private theorem g_y : A.g * A.y = A.x * A.g := by
  rw [A.y_as_conjugation]
  calc
    _ = (A.g * A.g) * (A.x * A.g) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [A.g_square, Matrix.one_mul]

private theorem g_canonicalG : Commute A.g A.canonicalG := by
  show A.g * A.canonicalG = A.canonicalG * A.g
  simp only [canonicalG, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, A.g_x, A.g_y]
  rw [add_comm]

private theorem canonicalG_y : A.canonicalG * A.y = A.x * A.canonicalG := by
  simp only [canonicalG, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, A.y_square, A.x_square]
  rw [add_comm]

private theorem canonicalG_z : A.canonicalG * A.z = -(A.z * A.canonicalG) := by
  have h : A.x * A.z = -(A.z * A.x) := by rw [A.z_x, neg_neg]
  simp only [canonicalG, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, A.y_z, h, ← neg_add, smul_neg]

theorem axisSign_adjoint : A.axisSignᴴ = A.axisSign := by
  simp only [axisSign, Matrix.conjTranspose_mul, A.canonicalG_adjoint, A.g_adjoint]
  exact A.g_canonicalG.eq

theorem axisSign_square : A.axisSign * A.axisSign = 1 := by
  unfold axisSign
  calc
    _ = A.canonicalG * ((A.g * A.canonicalG) * A.g) := by simp only [Matrix.mul_assoc]
    _ = (A.canonicalG * A.canonicalG) * (A.g * A.g) := by rw [A.g_canonicalG.eq]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [A.canonicalG_square, A.g_square, Matrix.mul_one]

theorem axisSign_commutes_x : Commute A.axisSign A.x := by
  show A.axisSign * A.x = A.x * A.axisSign
  simp only [axisSign, Matrix.mul_assoc, A.g_x]
  rw [← Matrix.mul_assoc A.canonicalG, A.canonicalG_y, Matrix.mul_assoc]

theorem axisSign_commutes_z : Commute A.axisSign A.z := by
  show A.axisSign * A.z = A.z * A.axisSign
  have hg : A.g * A.z = -(A.z * A.g) := by rw [A.z_g, neg_neg]
  rw [axisSign, Matrix.mul_assoc, hg, Matrix.mul_neg, ← Matrix.mul_assoc,
    A.canonicalG_z, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

theorem axisSign_commutes_g : Commute A.axisSign A.g := by
  exact A.g_canonicalG.symm.mul_left (Commute.refl _)

theorem canonicalG_commutes_of (M : Matrix D D ℂ) (hx : Commute A.x M)
    (hz : Commute A.z M) (hp : Commute A.phase M) : Commute A.canonicalG M := by
  have hy : Commute A.y M := hp.mul_left (hx.mul_left hz)
  show A.canonicalG * M = M * A.canonicalG
  simp only [canonicalG, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hx.eq, hy.eq]

theorem axisSign_commutes_of (M : Matrix D D ℂ) (hx : Commute A.x M)
    (hz : Commute A.z M) (hg : Commute A.g M) (hp : Commute A.phase M) : Commute A.axisSign M :=
  (A.canonicalG_commutes_of M hx hz hp).mul_left hg

theorem g_factorization : A.g = A.canonicalG * A.axisSign := by
  rw [axisSign, ← Matrix.mul_assoc, A.canonicalG_square, Matrix.one_mul]

theorem f_factorization : A.phase * (A.g * A.z) = A.canonicalF * A.axisSign := by
  conv_lhs => rw [A.g_factorization]
  rw [canonicalF, Matrix.mul_assoc A.canonicalG A.axisSign, A.axisSign_commutes_z.eq]
  simp only [Matrix.mul_assoc]

end ExactCoordinateAxes

variable {n : ℕ}

/-- The mask selecting a single coordinate of an extended Pauli word. -/
def axisMask (j : Fin n) : Qubits n := fun i => decide (i = j)

theorem commute_of_disjoint_support (u v : ExtendedPauli n)
    (h : ∀ i, u.word i = ExtendedPauliLetter.identity ∨ v.word i = ExtendedPauliLetter.identity) :
    Commute u v := by
  show u * v = v * u
  have hp : (∑ i, ExtendedPauliLetter.phaseTwist (u.word i) (v.word i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rcases h i with hu | hv
    · rw [hu, ExtendedPauliLetter.identity_phaseTwist]
    · rw [hv, ExtendedPauliLetter.phaseTwist_identity]
  have hq : (∑ i, ExtendedPauliLetter.phaseTwist (v.word i) (u.word i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rcases h i with hu | hv
    · rw [hu, ExtendedPauliLetter.phaseTwist_identity]
    · rw [hv, ExtendedPauliLetter.identity_phaseTwist]
  apply ExtendedPauli.ext
  · simp only [ExtendedPauli.mul_phase, hp, hq, add_zero, add_comm]
  · funext i
    rw [ExtendedPauli.mul_word, ExtendedPauli.mul_word]
    rcases h i with hu | hv
    · rw [hu, ExtendedPauliLetter.identity_product, ExtendedPauliLetter.product_identity]
    · rw [hv, ExtendedPauliLetter.identity_product, ExtendedPauliLetter.product_identity]

private theorem axisMask_and_self (j : Fin n) :
    (fun i => axisMask j i && axisMask j i) = axisMask j := by
  funext i
  exact Bool.and_self _

private theorem axisMask_xor_self (j : Fin n) :
    (fun i => xor (axisMask j i) (axisMask j i)) = (fun _ => false) := by
  funext i
  exact Bool.xor_self _

private theorem axisMask_sum (j : Fin n) (k : ℕ) :
    (∑ i, ((k * (axisMask j i).toNat : ℕ) : ZMod 4)) = k := by
  rw [Finset.sum_eq_single j]
  · simp [axisMask]
  · intro i _ hi
    simp [axisMask, hi]
  · simp

private theorem axisMask_weight (j : Fin n) : (∑ i, ((axisMask j i).toNat : ZMod 4)) = 1 := by
  simpa using axisMask_sum j 1

private theorem word_square_x (j : Fin n) : xWord (axisMask j) * xWord (axisMask j) = 1 := by
  rw [xWord_mul, axisMask_xor_self]
  rfl

private theorem word_square_z (j : Fin n) : zWord (axisMask j) * zWord (axisMask j) = 1 := by
  rw [zWord_mul, axisMask_xor_self]
  rfl

private theorem word_square_g (j : Fin n) : gWord (axisMask j) * gWord (axisMask j) = 1 := by
  rw [gWord_mul, axisMask_xor_self]
  rfl

/-- Every matrix representation on the negative central sector supplies
the exact axes and the local G/F sign. -/
noncomputable def representedCoordinateAxes (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) (j : Fin n) :
    ExactCoordinateAxes D where
  x := ρ (xWord (axisMask j))
  z := ρ (zWord (axisMask j))
  g := ρ (gWord (axisMask j))
  phase := ρ (central n 1)
  x_square := by rw [← map_mul, word_square_x, map_one]
  z_square := by rw [← map_mul, word_square_z, map_one]
  g_square := by rw [← map_mul, word_square_g, map_one]
  x_adjoint := by rw [hAdj, inv_eq_of_mul_eq_one_right (word_square_x j)]
  g_adjoint := by rw [hAdj, inv_eq_of_mul_eq_one_right (word_square_g j)]
  z_x := by
    rw [← map_mul, zWord_mul_xWord]
    simp only [Bool.and_self, axisMask_sum, Nat.cast_ofNat, map_mul, hCentral, Matrix.neg_mul, Matrix.one_mul]
  z_g := by
    rw [← map_mul, zWord_mul_gWord]
    simp only [Bool.and_self, axisMask_sum, Nat.cast_ofNat, map_mul, hCentral, Matrix.neg_mul, Matrix.one_mul]
  g_x_g := by
    rw [← map_mul, ← map_mul, gWord_conjugates_xWord, axisMask_and_self]
    simp only [Bool.and_self, axisMask_weight, map_mul]
  phase_x := by
    show ρ (central n 1) * ρ (xWord (axisMask j)) = ρ (xWord (axisMask j)) * ρ (central n 1)
    rw [← map_mul, ← map_mul, central_commutes]

/-- The local X, Z and G generators. -/
def coordinateGenerator (j : Fin n) (i : Fin 3) : ExtendedPauli n :=
  ![xWord (axisMask j), zWord (axisMask j), gWord (axisMask j)] i

theorem coordinateGenerator_support (j : Fin n) (i : Fin 3) (l : Fin n) (h : l ≠ j) :
    (coordinateGenerator j i).word l = ExtendedPauliLetter.identity := by
  fin_cases i <;> simp [coordinateGenerator, xWord, zWord, gWord, axisMask, h, ExtendedPauliLetter.identity]

theorem coordinateGenerators_commute (j k : Fin n) (h : j ≠ k) (p q : Fin 3) :
    Commute (coordinateGenerator j p) (coordinateGenerator k q) := by
  apply commute_of_disjoint_support
  intro i
  by_cases hi : i = j
  · exact Or.inr (coordinateGenerator_support k q i (hi.trans_ne h))
  · exact Or.inl (coordinateGenerator_support j p i hi)

private theorem map_commute (ρ : ExtendedPauli n →* Matrix D D ℂ) {a b : ExtendedPauli n}
    (h : Commute a b) : Commute (ρ a) (ρ b) := by
  show ρ a * ρ b = ρ b * ρ a
  rw [← map_mul, ← map_mul, h.eq]

theorem representedAxisSign_commutes_generator (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) (j k : Fin n) (p : Fin 3) :
    Commute (representedCoordinateAxes ρ hAdj hCentral j).axisSign (ρ (coordinateGenerator k p)) := by
  by_cases h : j = k
  · subst k
    fin_cases p
    · exact (representedCoordinateAxes ρ hAdj hCentral j).axisSign_commutes_x
    · exact (representedCoordinateAxes ρ hAdj hCentral j).axisSign_commutes_z
    · exact (representedCoordinateAxes ρ hAdj hCentral j).axisSign_commutes_g
  · exact (representedCoordinateAxes ρ hAdj hCentral j).axisSign_commutes_of _
      (map_commute ρ (coordinateGenerators_commute j k h 0 p))
      (map_commute ρ (coordinateGenerators_commute j k h 1 p))
      (map_commute ρ (coordinateGenerators_commute j k h 2 p))
      (map_commute ρ (central_commutes 1 (coordinateGenerator k p)))

theorem representedAxisSign_commutes_central (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) (j : Fin n) (p : ZMod 4) :
    Commute (representedCoordinateAxes ρ hAdj hCentral j).axisSign (ρ (central n p)) := by
  exact (representedCoordinateAxes ρ hAdj hCentral j).axisSign_commutes_of _
    (map_commute ρ (central_commutes p (xWord (axisMask j))).symm)
    (map_commute ρ (central_commutes p (zWord (axisMask j))).symm)
    (map_commute ρ (central_commutes p (gWord (axisMask j))).symm)
    (map_commute ρ (central_commutes p (central n 1)).symm)

theorem representedAxisSigns_commute (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) (j k : Fin n) :
    Commute (representedCoordinateAxes ρ hAdj hCentral j).axisSign
      (representedCoordinateAxes ρ hAdj hCentral k).axisSign := by
  exact ((representedCoordinateAxes ρ hAdj hCentral k).axisSign_commutes_of _
    (representedAxisSign_commutes_generator ρ hAdj hCentral j k 0).symm
    (representedAxisSign_commutes_generator ρ hAdj hCentral j k 1).symm
    (representedAxisSign_commutes_generator ρ hAdj hCentral j k 2).symm
    (representedAxisSign_commutes_central ρ hAdj hCentral j 1).symm).symm

theorem representedAxisSign_commutes_canonicalG (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1) (j k : Fin n) :
    Commute (representedCoordinateAxes ρ hAdj hCentral j).axisSign
      (representedCoordinateAxes ρ hAdj hCentral k).canonicalG := by
  exact ((representedCoordinateAxes ρ hAdj hCentral k).canonicalG_commutes_of _
    (representedAxisSign_commutes_generator ρ hAdj hCentral j k 0).symm
    (representedAxisSign_commutes_generator ρ hAdj hCentral j k 1).symm
    (representedAxisSign_commutes_central ρ hAdj hCentral j 1).symm).symm

end QSampVerif.ExtendedPauli
