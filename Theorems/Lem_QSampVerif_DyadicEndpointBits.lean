import Theorems.Lem_QSampVerif_DyadicRootMachine

set_option autoImplicit false

namespace QSampVerif.DyadicTickets

open QSampVerif.BinaryTM2

private theorem ticketTotal (p : ℕ) : (2 : ℕ) ^ (p + 3) = 8 * 2 ^ p := by
  rw [pow_add (2 : ℕ) p 3]
  omega

theorem powerInverseSqrtTwoFloor_lt (p : ℕ) : powerInverseSqrtTwoFloor p < 2 ^ p := by
  rw [powerInverseSqrtTwoFloor_eq]
  have ha : (0 : ℝ) < ((2 : ℕ) ^ p : ℕ) := by positivity
  exact_mod_cast (inverseSqrtTwoFloor_bounds (2 ^ p)).1.trans_lt
    (mul_lt_of_lt_one_right ha inverseSqrtTwo_lt_one)

private theorem activeSizes_closedForm (p : ℕ) :
    activeSizes (p + 3) =
      ![2 * (2 ^ p + powerInverseSqrtTwoFloor p), 2 * (2 ^ p - powerInverseSqrtTwoFloor p),
        2 * powerInverseSqrtTwoFloor p, 2 * powerInverseSqrtTwoFloor p] := by
  let a := (2 : ℕ) ^ (p + 3) / 8
  let k := inverseSqrtTwoFloor a
  change ![2 * (a + k), 2 * (a - k), 2 * k, 2 * k] = _
  have ha : a = (2 : ℕ) ^ p := by
    rw [show a = (2 : ℕ) ^ (p + 3) / 8 from rfl, ticketTotal,
      Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  have hk : k = powerInverseSqrtTwoFloor p := by
    rw [show k = inverseSqrtTwoFloor a from rfl, ha, powerInverseSqrtTwoFloor_eq]
  rw [ha, hk]

private theorem fillerSize_closedForm (p : ℕ) :
    fillerSize (p + 3) = 2 * (2 ^ p - powerInverseSqrtTwoFloor p) := by
  have hRoot := powerInverseSqrtTwoFloor_lt p
  rw [fillerSize, activeSizes_closedForm, Fin.sum_univ_four, ticketTotal]
  simp
  omega

private theorem sizes_closedForm (p : ℕ) :
    let a := (2 : ℕ) ^ p
    let k := powerInverseSqrtTwoFloor p
    sizes (p + 3) = ![2 * (a + k), 2 * (a - k), 2 * k, 2 * k, 2 * (a - k), 2 * (a - k)] := by
  dsimp only
  have hA (i : Fin 4) := sizes_active (p + 3) i
  rw [activeSizes_closedForm] at hA
  have hF (i : Fin 2) := sizes_filler (p + 3) i
  rw [fillerSize_closedForm] at hF
  funext i
  fin_cases i
  · exact hA 0
  · exact hA 1
  · exact hA 2
  · exact hA 3
  · exact hF 0
  · exact hF 1

theorem upper_closedForm (p : ℕ) (i : Fin 6) :
    let a := (2 : ℕ) ^ p
    let k := powerInverseSqrtTwoFloor p
    upper (p + 3) i =
      ![2 * a + 2 * k, 4 * a, 4 * a + 2 * k, 4 * a + 4 * k, 6 * a + 2 * k, 8 * a] i := by
  have hRoot := powerInverseSqrtTwoFloor_lt p
  fin_cases i <;> simp [upper, prefixSize, sizes_closedForm, Fin.sum_univ_succ] <;> omega

private theorem thresholdNumber_append (xs ys : List Bool) :
    thresholdNumber (xs ++ ys) = thresholdNumber xs + 2 ^ xs.length * thresholdNumber ys := by
  induction xs with
  | nil => simp [thresholdNumber]
  | cons b xs ih =>
    simp only [List.cons_append, thresholdNumber, List.length_cons, pow_succ, ih]
    ring

private theorem thresholdNumber_zeros (p : ℕ) :
    thresholdNumber (List.replicate p false) = 0 := by
  induction p with
  | zero => rfl
  | succ p ih => simp [List.replicate_succ, thresholdNumber, ih]

/-- Add fixed boundary bits around the root digits or around a zero word of
the same length. -/
def upperBitsFromRoot (rootDigits : List Bool) : Fin 6 → List Bool :=
  let zeros := List.replicate rootDigits.length false
  ![[false] ++ rootDigits ++ [true, false, false],
    [false, false] ++ zeros ++ [true, false],
    [false] ++ rootDigits ++ [false, true, false],
    [false, false] ++ rootDigits ++ [true, false],
    [false] ++ rootDigits ++ [true, true, false],
    [false, false, false] ++ zeros ++ [true]]

theorem upperBitsFromRoot_length (rootDigits : List Bool) (i : Fin 6) :
    (upperBitsFromRoot rootDigits i).length = rootDigits.length + 4 := by
  fin_cases i <;> simp [upperBitsFromRoot]

/-- Build each lower threshold from the preceding upper threshold. -/
def lowerBitsFromRoot (rootDigits : List Bool) : Fin 6 → List Bool :=
  Fin.cases (List.replicate (rootDigits.length + 4) false)
    (fun i => upperBitsFromRoot rootDigits i.castSucc)

theorem lowerBitsFromRoot_length (rootDigits : List Bool) (i : Fin 6) :
    (lowerBitsFromRoot rootDigits i).length = rootDigits.length + 4 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [lowerBitsFromRoot]
  · simpa [lowerBitsFromRoot] using upperBitsFromRoot_length rootDigits j.castSucc

theorem upperBits_eq_fromRoot (p : ℕ) (i : Fin 6) :
    upperBits (p + 3) i = upperBitsFromRoot (thresholdBits p (powerInverseSqrtTwoFloor p)) i := by
  let ds := thresholdBits p (powerInverseSqrtTwoFloor p)
  have hLen : ds.length = p := thresholdBits_length _ _
  have hVal : thresholdNumber ds = powerInverseSqrtTwoFloor p :=
    thresholdNumber_thresholdBits _ _ (powerInverseSqrtTwoFloor_lt p)
  change upperBits (p + 3) i = upperBitsFromRoot ds i
  have hWidth : (upperBits (p + 3) i).length = (upperBitsFromRoot ds i).length := by
    rw [upperBits_length, upperBitsFromRoot_length, hLen]
  apply eq_of_length_eq_value_eq hWidth
  simp only [← thresholdNumber_eq_value]
  rw [thresholdNumber_upperBits _ (by omega) _, upper_closedForm]
  fin_cases i <;>
    simp [upperBitsFromRoot, thresholdNumber_append, thresholdNumber_zeros, thresholdNumber, hVal,
      hLen, Bool.toNat] <;> omega

theorem lowerBits_eq_fromRoot (p : ℕ) (i : Fin 6) :
    lowerBits (p + 3) i = lowerBitsFromRoot (thresholdBits p (powerInverseSqrtTwoFloor p)) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · apply eq_of_length_eq_value_eq (by simp [lowerBitsFromRoot])
    simp only [← thresholdNumber_eq_value]
    rw [thresholdNumber_lowerBits _ (by omega) _]
    simp [lower, lowerBitsFromRoot, thresholdNumber_zeros]
  · change upperBits (p + 3) j.castSucc = _
    exact upperBits_eq_fromRoot p j.castSucc

/-- Both comparator thresholds are obtained by copying the root bits or a zero
word of the same length and adding fixed prefixes and suffixes. -/
theorem endpoints_eq_fromRoot (bits : ℕ) (hbits : 3 ≤ bits) (i : Fin 6) :
    let ds := thresholdBits (bits - 3) (powerInverseSqrtTwoFloor (bits - 3))
    lowerBits bits i = lowerBitsFromRoot ds i ∧ upperBits bits i = upperBitsFromRoot ds i := by
  exact ⟨by simpa only [Nat.sub_add_cancel hbits] using lowerBits_eq_fromRoot (bits - 3) i,
    by simpa only [Nat.sub_add_cancel hbits] using upperBits_eq_fromRoot (bits - 3) i⟩

end QSampVerif.DyadicTickets
