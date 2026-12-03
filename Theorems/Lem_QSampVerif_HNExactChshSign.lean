import Theorems.Lem_QSampVerif_HNGroupRigidity
import Theorems.Lem_QSampVerif_ExtendedPauliCoordinateSigns

set_option autoImplicit false
set_option maxRecDepth 1800

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

private theorem exactCoordinate_chsh_gap {I : Type*} [Fintype I] [DecidableEq I]
    (A : ExactCoordinateAxes I) (hPhase : A.phase * A.phase = -1) :
    (Real.sqrt 2)⁻¹ • (A.g - A.phase * (A.g * A.z)) - A.x = A.x * (A.axisSign - 1) := by
  let t := (Real.sqrt 2)⁻¹
  let β : ℂ := ((Real.sqrt 2 : ℂ)⁻¹)
  have hβ : (t : ℂ) = β := by simp [t, β]
  have hScale : β * β = (1 / 2 : ℂ) := by
    have h : t * t = 1 / 2 := by
      dsimp only [t]
      rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), one_div]
    simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, hβ] using congrArg Complex.ofReal h
  have hY : A.phase * (A.y * A.z) = -A.x := by
    calc
      _ = (A.phase * A.phase) * (A.x * (A.z * A.z)) := by simp only [ExactCoordinateAxes.y, Matrix.mul_assoc]
      _ = _ := by rw [hPhase, A.z_square, Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul]
  have hF : A.canonicalF = β • (A.y - A.x) := by
    unfold ExactCoordinateAxes.canonicalF ExactCoordinateAxes.canonicalG
    change A.phase * ((β • (A.y + A.x)) * A.z) = _
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul, hY]
    change β • (-A.x + A.y) = _
    rw [sub_eq_add_neg, add_comm]
  have hCanon : A.canonicalG - A.canonicalF = β • (A.x + A.x) := by
    rw [hF]
    change β • (A.y + A.x) - β • (A.y - A.x) = _
    module
  have hDiff : A.g - A.phase * (A.g * A.z) = (A.canonicalG - A.canonicalF) * A.axisSign := by
    rw [A.f_factorization, A.g_factorization, Matrix.sub_mul]
  have hCasts (M : Matrix I I ℂ) : t • M = β • M := by
    ext i j
    simp [Complex.real_smul, smul_eq_mul, hβ]
  rw [hDiff, hCanon, hCasts, Matrix.smul_mul, smul_smul, hScale, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one]
  module

theorem fWord_coordinate_normal {k : ℕ} (j : Fin k) :
    fWord (coordinateMask j) = central k 1 * (gWord (coordinateMask j) * zWord (coordinateMask j)) := by
  have hw : hammingWeight (coordinateMask j) = 1 := by
    unfold hammingWeight
    have h : (Finset.univ.filter fun i => coordinateMask j i = true) = {j} := by
      ext i
      simp [coordinateMask]
    rw [h, Finset.card_singleton]
  apply ExtendedPauli.ext
  · simp [fWord, hw, ExtendedPauli.mul_phase, central, gWord, zWord, ExtendedPauliLetter.phaseTwist, ExtendedPauliLetter.identity]
  · funext i
    simp [fWord, central, gWord, zWord, ExtendedPauliLetter.product, ExtendedPauliLetter.identity]

noncomputable def signedCoordinateAxes {k : ℕ} (A : Type*) [Fintype A] [DecidableEq A] (j : Fin k) :
    ExactCoordinateAxes (MinusBasis k A) := by
  let ρ : ExtendedPauli k →* Matrix (MinusBasis k A) (MinusBasis k A) ℂ := minusSectorRepresentation
  have hAdj (g : ExtendedPauli k) : (ρ g)ᴴ = ρ g⁻¹ := minusSectorAction_adjoint (A := A) g
  have hCentral : ρ (central k 2) = -1 := minusSectorAction_centralTwo
  exact representedCoordinateAxes ρ hAdj hCentral j

theorem signedCoordinate_chsh_word_gap {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (j : Fin k) :
    let e := coordinateMask j
    let M := signedCoordinateAxes A j
    let R := minusSectorAction (A := A) (n := k)
    (Real.sqrt 2)⁻¹ • (R (gWord e) - R (fWord e)) - R (xWord e) = R (xWord e) * (M.axisSign - 1) := by
  let M := signedCoordinateAxes A j
  let ρ : ExtendedPauli k →* Matrix (MinusBasis k A) (MinusBasis k A) ℂ := minusSectorRepresentation
  have hPhase : M.phase * M.phase = -1 := by
    change ρ (central k 1) * ρ (central k 1) = -1
    rw [← map_mul, central_mul, show (1 : ZMod 4) + 1 = 2 by decide]
    exact minusSectorAction_centralTwo
  have hF : ρ (fWord (coordinateMask j)) = M.phase * (M.g * M.z) := by
    rw [fWord_coordinate_normal, map_mul, map_mul]
    rfl
  have h := exactCoordinate_chsh_gap M hPhase
  rw [← hF] at h
  exact h

theorem signedCoordinate_chsh_gap {A : Type*} [Fintype A] [DecidableEq A] (j : Fin 9) :
    let e := coordinateMask j
    let M := signedCoordinateAxes A j
    let T (w : Axis) := minusSectorAction (A := A) (pauliAxisWord w e)
    (Real.sqrt 2)⁻¹ • (T G - T F) - T X = T X * (M.axisSign - 1) :=
  signedCoordinate_chsh_word_gap (A := A) j

theorem signedSectorAction_isometry {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (g : ExtendedPauli k) :
    (minusSectorAction (A := A) g)ᴴ *ₘ minusSectorAction g = 1 := by
  rw [minusSectorAction_adjoint]
  calc
    _ = minusSectorAction (g⁻¹ * g) := (minusSectorAction_mul _ _).symm
    _ = _ := by rw [inv_mul_cancel, minusSectorAction_one]

end QSampVerif.HNTest
