import Theorems.Lem_QSampVerif_HNNativeObservables

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

/-- Operator table with the same chronological multiplication as squareWord. -/
def squareOperators {R : Type*} [Mul R] (a b x z : R) : Fin 3 → Fin 3 → R :=
  ![![x, a, a * x], ![b, z, z * b], ![b * x, z * a, (z * a) * (b * x)]]

def lineOperator {R : Type*} [Mul R] (a b x z : R) (column : Bool) (line slot : Fin 3) : R :=
  if column then squareOperators a b x z slot line else squareOperators a b x z line slot

section

variable {R : Type*} [Ring R]
variable (a b x z : R)
variable (hax : Commute a x) (haz : Commute a z) (hbx : Commute b x) (hbz : Commute b z)
variable (hab : b * a = -(a * b)) (hxz : x * z = -(z * x))

include hax hbz hab hxz in
private theorem lastRowCommute : Commute (b * x) (z * a) := by
  show (b * x) * (z * a) = (z * a) * (b * x)
  calc
    _ = b * (x * z) * a := by noncomm_ring
    _ = -((b * z) * (x * a)) := by rw [hxz]; noncomm_ring
    _ = -((z * b) * (a * x)) := by rw [hbz.eq, hax.symm.eq]
    _ = -(z * (b * a) * x) := by noncomm_ring
    _ = _ := by rw [hab]; noncomm_ring

include haz hbx hxz in
private theorem lastColumnForward : (a * x) * (z * b) = -((z * a) * (b * x)) := by
  calc
    _ = a * (x * z) * b := by noncomm_ring
    _ = -((a * z) * (x * b)) := by rw [hxz]; noncomm_ring
    _ = _ := by rw [haz.eq, hbx.symm.eq]

include hab in
private theorem lastColumnBackward : (z * b) * (a * x) = -((z * a) * (b * x)) := by
  calc
    _ = z * (b * a) * x := by noncomm_ring
    _ = _ := by rw [hab]; noncomm_ring

include hax haz hbx hbz hab hxz in
/-- Every line begins with commuting operators. The two sign reversals on the
last row and column arise from the two independent anticommuting pairs. -/
theorem square_line_commute_first_two (column : Bool) (line : Fin 3) :
    Commute (lineOperator a b x z column line 0) (lineOperator a b x z column line 1) := by
  cases column <;> fin_cases line
  · exact hax.symm
  · exact hbz
  · exact lastRowCommute a b x z hax hbz hab hxz
  · exact hbx.symm
  · exact haz
  · exact (lastColumnForward a b x z haz hbx hxz).trans (lastColumnBackward a b x z hab).symm

include hab in
/-- The third observable is the product of the first two. The final column
carries the unique negative parity. -/
theorem square_line_signed_third (column : Bool) (line : Fin 3) :
    lineOperator a b x z column line 1 * lineOperator a b x z column line 0 =
      if column && (line == 2) then -(lineOperator a b x z column line 2)
      else lineOperator a b x z column line 2 := by
  cases column <;> fin_cases line
  all_goals first | rfl | exact lastColumnBackward a b x z hab

private theorem commuting_square (u v : R) (h : Commute u v) (hu : u * u = 1) (hv : v * v = 1) :
    (u * v) * (u * v) = 1 := by
  calc
    _ = u * (v * u) * v := by noncomm_ring
    _ = u * (u * v) * v := by rw [h.symm.eq]
    _ = (u * u) * (v * v) := by noncomm_ring
    _ = _ := by rw [hu, hv, one_mul]

variable (ha : a * a = 1) (hb : b * b = 1) (hx : x * x = 1) (hz : z * z = 1)

include hax haz hbx hbz hab hxz ha hb hx hz in
/-- Every matrix represented by a square word is an involution whenever
the four input generators are involutions. -/
theorem squareOperators_involutions (r c : Fin 3) :
    squareOperators a b x z r c * squareOperators a b x z r c = 1 := by
  fin_cases r <;> fin_cases c
  · exact hx
  · exact ha
  · exact commuting_square a x hax ha hx
  · exact hb
  · exact hz
  · exact commuting_square z b hbz.symm hz hb
  · exact commuting_square b x hbx hb hx
  · exact commuting_square z a haz.symm hz ha
  · exact commuting_square (z * a) (b * x) (lastRowCommute a b x z hax hbz hab hxz).symm
      (commuting_square z a haz.symm hz ha) (commuting_square b x hbx hb hx)

include hax haz hbx hbz hab hxz ha hb hx hz in
/-- The product of a line is the signed identity required by the literal
Magic Square acceptance predicate. -/
theorem square_line_product (column : Bool) (line : Fin 3) :
    lineOperator a b x z column line 2 *
      (lineOperator a b x z column line 1 * lineOperator a b x z column line 0) =
      if column && (line == 2) then (-1 : R) else 1 := by
  rw [square_line_signed_third a b x z hab]
  have hSquare : lineOperator a b x z column line 2 * lineOperator a b x z column line 2 = 1 := by
    cases column
    · exact squareOperators_involutions a b x z hax haz hbx hbz hab hxz ha hb hx hz line 2
    · exact squareOperators_involutions a b x z hax haz hbx hbz hab hxz ha hb hx hz 2 line
  by_cases h : (column && (line == 2)) = true
  · rw [if_pos h, if_pos h, mul_neg, hSquare]
  · rw [if_neg h, if_neg h, hSquare]

end

end QSampVerif.HNTest.NativeMeasurement
