import Theorems.Lem_QSampVerif_HNBellRepresentedSigns
import Theorems.Lem_QSampVerif_ExtendedPauliSignFlag

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms ExtendedPauli PauliBinary
open scoped Matrix

variable {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
variable (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1)

private abbrev Word (n : ℕ) := Fin n → ZMod 2

theorem axisSignWord_axisMask (j : Fin n) :
    axisSignWord ρ hAdj hCentral (axisMask j) =
      (representedCoordinateAxes ρ hAdj hCentral j).axisSign := by
  let S := fun i => (representedCoordinateAxes ρ hAdj hCentral i).axisSign
  let f : Fin n → Matrix D D ℂ := fun i => if axisMask j i then S i else 1
  have hProd (l : List (Fin n)) (hNodup : l.Nodup) : (l.map f).prod = if j ∈ l then S j else 1 := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, ih (List.nodup_cons.mp hNodup).2]
      by_cases h : i = j
      · subst i
        have hTail := (List.nodup_cons.mp hNodup).1
        simp [f, axisMask, hTail]
      · simp [f, axisMask, h, Ne.symm h]
  have h := hProd (List.finRange n) (List.nodup_finRange n)
  change ((List.finRange n).map f).prod = S j
  simpa only [List.mem_finRange, if_true] using h

private theorem bitsOfZMod_single (j : Fin n) : bitsOfZMod (Pi.single j 1 : Word n) = axisMask j := by
  funext i
  by_cases h : i = j
  · subst i; simp [bitsOfZMod, axisMask]
  · simp [bitsOfZMod, axisMask, h]

private theorem bitsOfZMod_add (a b : Word n) :
    bitsOfZMod (a + b) = fun i => xor (bitsOfZMod a i) (bitsOfZMod b i) := by
  funext i
  exact (show ∀ u v : ZMod 2, decide (u + v = 1) = xor (decide (u = 1)) (decide (v = 1)) from by decide)
    (a i) (b i)

/-- The exact operator equality of two represented signs is the event
that the corresponding two bits of the Walsh character agree. -/
theorem axisSignSpace_mul_representedEqualSigns (j k : Fin n) (t : Word n) :
    axisSignSpace ρ hAdj hCentral t * representedEqualSigns ρ hAdj hCentral j k =
      if t j = t k then axisSignSpace ρ hAdj hCentral t else 0 := by
  let a : Word n := Pi.single j 1 + Pi.single k 1
  let P := axisSignSpace ρ hAdj hCentral t
  let S := fun i => (representedCoordinateAxes ρ hAdj hCentral i).axisSign
  have hPair : axisSignWord ρ hAdj hCentral (bitsOfZMod a) = S j * S k := by
    rw [show a = Pi.single j 1 + Pi.single k 1 from rfl, bitsOfZMod_add, bitsOfZMod_single, bitsOfZMod_single,
      ← axisSignWord_mul, axisSignWord_axisMask, axisSignWord_axisMask]
  have hEigen : P * (S j * S k) = sign (t j + t k) • P := by
    have h := axisSignSpace_mul_signWord ρ hAdj hCentral t a
    change P * axisSignWord ρ hAdj hCentral (bitsOfZMod a) = sign ((Pi.single j 1 + Pi.single k 1) ⬝ᵥ t) • P at h
    rw [hPair, add_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul] at h
    exact h
  change P * controlProjection (S j * S k) false = _
  simp only [controlProjection, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
    show answerSign false = 1 from rfl, one_smul, hEigen]
  by_cases ht : t j = t k
  · simp only [PauliBinary.sign, CharTwo.add_eq_zero, ht, if_true, one_smul]
    module
  · simp only [PauliBinary.sign, CharTwo.add_eq_zero, ht, if_false, neg_one_smul, add_neg_cancel, smul_zero]

theorem representedEqualSigns_sum (j k : Fin n) :
    representedEqualSigns ρ hAdj hCentral j k =
      ∑ t : Word n, if t j = t k then axisSignSpace ρ hAdj hCentral t else 0 := by
  calc
    _ = (1 : Matrix D D ℂ) * representedEqualSigns ρ hAdj hCentral j k := (Matrix.one_mul _).symm
    _ = ∑ t : Word n, axisSignSpace ρ hAdj hCentral t * representedEqualSigns ρ hAdj hCentral j k := by
      rw [← axisSignSpace_sum ρ hAdj hCentral, Matrix.sum_mul]
    _ = _ := Finset.sum_congr rfl fun t _ => axisSignSpace_mul_representedEqualSigns ρ hAdj hCentral j k t

end QSampVerif.HNTest
