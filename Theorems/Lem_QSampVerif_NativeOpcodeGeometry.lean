import Theorems.Lem_QSampVerif_NativeProgramCode
import Theorems.Lem_QSampVerif_UnaryTupleArithmetic

set_option autoImplicit false

namespace QSampVerif.NativeProgramCode

open QAlgorithms.Complexity NativeProgrammableReadout UnaryTupleArithmetic

/-- The bit test for the native program record in unary wire numbering. -/
def recordBit (n op first second : ℕ) (hasSecond : Bool) (j : ℕ) : Bool :=
  if j < 5 then decide (j = op)
  else if j < 5 + n then decide (j = 5 + first)
  else hasSecond && decide (j = 5 + n + second)

theorem record_eq_bit {n : ℕ} (g : Instr n) (j : Fin (recordWidth n)) :
    record (some g) j = recordBit n (opcode g) (firstWire g) ((secondWire g).map Fin.val |>.getD 0)
      (secondWire g).isSome j.val := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · simp only [record, Fin.addCases_left, recordBit, Fin.val_castAdd, if_pos a.isLt, address,
      Option.some.injEq]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [Fin.ext_iff, eq_comm]
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · have ha := a.isLt
      simp only [record, Fin.addCases_right, Fin.addCases_left, recordBit, Fin.val_natAdd, Fin.val_castAdd,
        if_neg (show ¬5 + a.val < 5 by omega), if_pos (show 5 + a.val < 5 + n by omega),
        address, Option.some.injEq, Nat.add_right_inj]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      rw [Fin.ext_iff, eq_comm]
    · have ha := a.isLt
      simp only [record, Fin.addCases_right, recordBit, Fin.val_natAdd,
        if_neg (show ¬5 + (n + a.val) < 5 by omega),
        if_neg (show ¬5 + (n + a.val) < 5 + n by omega), address]
      cases h : secondWire g with
      | none => simp
      | some b =>
        simp only [Option.some.injEq, Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        rw [Fin.ext_iff]
        omega

/-- Unary equality chooses between two computed integer fields. -/
theorem ifEq {k : ℕ} {f g u v : (Fin k → ℕ) → ℕ} (hf : HasProgram f) (hg : HasProgram g)
    (hu : HasProgram u) (hv : HasProgram v) :
    HasProgram (fun a => if f a = g a then u a else v a) := by
  have he : (fun a => if f a < g a then v a else if g a < f a then v a else u a) =
      fun a => if f a = g a then u a else v a := by
    funext a
    rcases lt_trichotomy (f a) (g a) with h | h | h
    · simp [h, ne_of_lt h]
    · simp [h]
    · simp [h, ne_of_gt h, Nat.not_lt_of_ge h.le]
  rw [← he]
  exact ifLt hf hg hv (ifLt hg hf hv hu)

/-- The exact native opcode bit is testable by unary address arithmetic.
Returns 1 for a set bit and 0 otherwise. -/
theorem recordBit_hasProgram {k : ℕ} {n op first second j : (Fin k → ℕ) → ℕ}
    (hN : HasProgram n) (hOp : HasProgram op) (hFirst : HasProgram first)
    (hSecond : HasProgram second) (hJ : HasProgram j) (hasSecond : Bool) :
    HasProgram (fun a => if recordBit (n a) (op a) (first a) (second a) hasSecond (j a) then 1 else 0) := by
  let code (a : Fin k → ℕ) :=
    if j a < 5 then if j a = op a then 1 else 0
    else if j a < 5 + n a then if j a = 5 + first a then 1 else 0
    else if j a = 5 + n a + second a then if hasSecond then 1 else 0 else 0
  have hc : HasProgram code :=
    ifLt hJ (constant 5) (ifEq hJ hOp (constant 1) (constant 0))
      (ifLt hJ (add (constant 5) hN) (ifEq hJ (add (constant 5) hFirst) (constant 1) (constant 0))
        (ifEq hJ (add (add (constant 5) hN) hSecond) (constant (if hasSecond then 1 else 0)) (constant 0)))
  have hEq : code = fun a => if recordBit (n a) (op a) (first a) (second a) hasSecond (j a) then 1 else 0 := by
    funext a
    by_cases h : j a < 5
    · simp [code, recordBit, h]
    · by_cases hn : j a < 5 + n a
      · simp [code, recordBit, h, hn]
      · by_cases hs : j a = 5 + n a + second a
        · simp only [code, recordBit, if_neg h, if_neg hn, if_pos hs, decide_eq_true hs, Bool.and_true]
        · simp only [code, recordBit, if_neg h, if_neg hn, if_neg hs, decide_eq_false hs, Bool.and_false,
            Bool.false_eq_true, if_false]
  exact hEq ▸ hc

end QSampVerif.NativeProgramCode
