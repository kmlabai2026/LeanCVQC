import Theorems.Lem_QSampVerif_HNCanonicalParity

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1350000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

theorem coordinateMask_weight (i : Fin 9) : hammingWeight (coordinateMask i) = 1 := by
  unfold hammingWeight
  have h : (Finset.univ.filter fun j => coordinateMask i j = true) = {i} := by
    ext j
    simp [coordinateMask]
  rw [h, Finset.card_singleton]

private theorem pauliAxisWord_coordinate_outside (w : Axis) (i j : Fin 9) (h : j ≠ i) :
    (pauliAxisWord w (coordinateMask i)).word j = ExtendedPauliLetter.identity := by
  fin_cases w <;> simp [pauliAxisWord, xWord, yWord, zWord, fWord, gWord, coordinateMask, h,
    ExtendedPauliLetter.identity]

private theorem pauliAxisWord_zero (w : Axis) : pauliAxisWord w (fun _ => false) = 1 := by
  fin_cases w <;> apply ExtendedPauli.ext <;> rfl

private theorem pauliAxisWord_coordinate_square (w : Axis) (i : Fin 9) :
    pauliAxisWord w (coordinateMask i) * pauliAxisWord w (coordinateMask i) = 1 := by
  let W := pauliAxisWord w (coordinateMask i)
  have hW (j : Fin 9) (hj : j ≠ i) : W.word j = ExtendedPauliLetter.identity :=
    pauliAxisWord_coordinate_outside w i j hj
  have hSum : (∑ j, ExtendedPauliLetter.phaseTwist (W.word j) (W.word j)) =
      ExtendedPauliLetter.phaseTwist (W.word i) (W.word i) := by
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      rw [hW j hji, ExtendedPauliLetter.phaseTwist_identity]
    · simp
  apply ExtendedPauli.ext
  · change W.phase + W.phase + _ = 0
    rw [hSum]
    unfold W
    fin_cases w <;> simp [pauliAxisWord, xWord, yWord, zWord, fWord, gWord, coordinateMask, coordinateMask_weight,
      ExtendedPauliLetter.phaseTwist, show (1 : ZMod 4) + 1 + 2 = 0 by decide]
  · funext j
    change ExtendedPauliLetter.product (W.word j) (W.word j) = ExtendedPauliLetter.identity
    by_cases hji : j = i
    · subst j
      unfold W
      fin_cases w <;> simp [pauliAxisWord, xWord, yWord, zWord, fWord, gWord, coordinateMask,
        ExtendedPauliLetter.product, ExtendedPauliLetter.identity]
    · rw [hW j hji, ExtendedPauliLetter.identity_product]

private theorem axisRestriction_coordinate (axes : Fin 9 → Axis) (i : Fin 9) (w : Axis) :
    axisRestriction axes (coordinateMask i) w =
      (if axes i = w then coordinateMask i else fun _ => false) := by
  funext j
  by_cases h : j = i
  · subst j
    by_cases hw : axes i = w <;> simp [axisRestriction, coordinateMask, hw]
  · by_cases hw : axes i = w <;> simp [axisRestriction, coordinateMask, h, hw]

theorem mixedAxisWord_coordinate (axes : Fin 9 → Axis) (i : Fin 9) :
    mixedAxisWord axes (coordinateMask i) = pauliAxisWord (axes i) (coordinateMask i) := by
  let w := axes i
  have hw : w = X ∨ w = Y ∨ w = Z ∨ w = F ∨ w = G := by
    have h : ∀ a : Axis, a = X ∨ a = Y ∨ a = Z ∨ a = F ∨ a = G := by decide
    exact h w
  rw [mixedAxisWord_eq_product]
  simp only [axisRestriction_coordinate, show axes i = w from rfl]
  change _ = pauliAxisWord w (coordinateMask i)
  rcases hw with h | h | h | h | h <;> rw [h] <;>
    norm_num [X, Y, Z, F, G, Fin.ext_iff, pauliAxisWord_zero]

theorem mixedSignMask_coordinate (axes : Fin 9 → Axis) (i : Fin 9) :
    mixedSignMask axes (coordinateMask i) = pureSignMask (axes i) (coordinateMask i) := by
  funext j
  by_cases hj : j = i
  · subst j
    by_cases h : axes i = F ∨ axes i = G <;> simp [mixedSignMask, pureSignMask, h, coordinateMask]
  · by_cases h : axes i = F ∨ axes i = G <;> simp [mixedSignMask, pureSignMask, h, coordinateMask, hj]

theorem canonicalMixedParity_coordinate {A : Type*} [Fintype A] [DecidableEq A] (axes : Fin 9 → Axis) (i : Fin 9) :
    canonicalMixedParity (A := A) axes (coordinateMask i) = canonicalAxisParity (axes i) (coordinateMask i) := by
  unfold canonicalMixedParity canonicalAxisParity
  rw [mixedAxisWord_coordinate, mixedSignMask_coordinate]

private theorem canonicalCoordinate_involution {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (g : ExtendedPauli k) (a : Qubits k) (h : g * g = 1) :
    let T := minusSectorAction (A := A) g * signedAxisWord (A := A) a
    Tᴴ = T ∧ T * T = 1 := by
  let R := minusSectorAction (A := A) g
  let U := signedAxisWord (A := A) a
  have hc : Commute U R := signedAxisWord_commutes a g
  have hAdjR : Rᴴ = R := by
    unfold R
    rw [minusSectorAction_adjoint, inv_eq_of_mul_eq_one_right h]
  have hAdjU : Uᴴ = U := signedAxisWord_adjoint a
  have hSqR : R * R = 1 := by
    calc
      R * R = minusSectorAction (A := A) (g * g) := (minusSectorAction_mul g g).symm
      _ = _ := by rw [h, minusSectorAction_one]
  have hSqU : U * U = 1 := signedAxisWord_square a
  constructor
  · change (R * U)ᴴ = R * U
    rw [Matrix.conjTranspose_mul, hAdjR, hAdjU, hc.eq]
  · change (R * U) * (R * U) = 1
    rw [hc.mul_mul_mul_comm R U, hSqR, hSqU, Matrix.mul_one]

theorem canonicalMixedParity_coordinate_involution {A : Type*} [Fintype A] [DecidableEq A]
    (axes : Fin 9 → Axis) (i : Fin 9) :
    let T := canonicalMixedParity (A := A) axes (coordinateMask i)
    Tᴴ = T ∧ T * T = 1 := by
  dsimp only
  rw [canonicalMixedParity_coordinate]
  exact canonicalCoordinate_involution (pauliAxisWord (axes i) (coordinateMask i)) _ (pauliAxisWord_coordinate_square (axes i) i)

private theorem canonicalCoordinates_commute {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (a b : Qubits k) (g h : ExtendedPauli k) (hWord : Commute g h) :
    Commute (minusSectorAction (A := A) g * signedAxisWord (A := A) a)
      (minusSectorAction (A := A) h * signedAxisWord (A := A) b) := by
  have hR : Commute (minusSectorAction (A := A) g) (minusSectorAction (A := A) h) :=
    hWord.map (minusSectorRepresentation (n := k) (A := A))
  have hA : Commute (signedAxisWord (A := A) a) (signedAxisWord (A := A) b) := signedAxisWords_commute a b
  have hi := signedAxisWord_commutes (A := A) a h
  have hj := (signedAxisWord_commutes (A := A) b g).symm
  exact (hR.mul_right hj).mul_left (hi.mul_right hA)

theorem canonicalMixedParity_coordinates_commute {A : Type*} [Fintype A] [DecidableEq A]
    (axes : Fin 9 → Axis) (i j : Fin 9) :
    Commute (canonicalMixedParity (A := A) axes (coordinateMask i)) (canonicalMixedParity (A := A) axes (coordinateMask j)) := by
  by_cases h : i = j
  · subst j
    exact Commute.refl _
  simp only [canonicalMixedParity_coordinate, canonicalAxisParity]
  let g := pauliAxisWord (axes i) (coordinateMask i)
  let h' := pauliAxisWord (axes j) (coordinateMask j)
  let a := pureSignMask (axes i) (coordinateMask i)
  let b := pureSignMask (axes j) (coordinateMask j)
  have hWord : Commute g h' := by
    apply commute_of_disjoint_support
    intro t
    by_cases ht : t = i
    · exact Or.inr (pauliAxisWord_coordinate_outside (axes j) j t (ht.trans_ne h))
    · exact Or.inl (pauliAxisWord_coordinate_outside (axes i) i t ht)
  exact canonicalCoordinates_commute (A := A) a b g h' hWord

end QSampVerif.HNTest
