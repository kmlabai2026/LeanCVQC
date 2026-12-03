import Theorems.Lem_QSampVerif_MBQCTrapPauliChronology
import Theorems.Lem_QSampVerif_MBQCCopyStart

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCopy MBQCPadWord
open scoped Matrix Classical

noncomputable section

private theorem hadamard_plus : hMat *ᵥ equatorialState 0 = (Pi.single false 1 : Bool → ℂ) := by
  have hSq : (↑(Real.sqrt 2) : ℂ)^2 = 2 := by exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  have hNZ : (↑(Real.sqrt 2) : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  funext b
  cases b <;> simp [hMat,equatorialState,Matrix.mulVec,dotProduct]
  field_simp
  linear_combination -hSq

private def resetProduct {n : ℕ} (zeroed : Finset (Fin n)) : QState n :=
  wireProduct (fun j => if j ∈ zeroed then Pi.single false 1 else equatorialState 0)

private theorem resetProduct_step {n : ℕ} (zeroed : Finset (Fin n)) (q : Fin n) (h : q ∉ zeroed) :
    (Instr.h q).apply (resetProduct zeroed) = resetProduct (insert q zeroed) := by
  unfold resetProduct
  change apply1 hMat q (wireProduct _) = _
  rw [apply1_wireProduct,if_neg h,hadamard_plus]
  congr 1
  funext j
  by_cases hj : j = q
  · subst j; simp
  · simp [Finset.mem_insert,hj]

private theorem run_resetProduct {n : ℕ} (wires : List (Fin n)) (zeroed : Finset (Fin n))
    (hDistinct : wires.Nodup) (hFresh : ∀ q ∈ wires, q ∉ zeroed) :
    runLayer (wires.map Instr.h) (resetProduct zeroed) = resetProduct (zeroed ∪ wires.toFinset) := by
  induction wires generalizing zeroed with
  | nil => simp [runLayer]
  | cons q rest ih =>
    have hq : q ∉ rest := (List.nodup_cons.mp hDistinct).1
    rw [List.map_cons,runLayer,List.foldl_cons,resetProduct_step _ _ (hFresh q List.mem_cons_self)]
    change runLayer (rest.map Instr.h) (resetProduct (insert q zeroed)) = _
    rw [ih _ (List.nodup_cons.mp hDistinct).2]
    · congr 1
      ext j
      simp only [Finset.mem_union,List.toFinset_cons,Finset.mem_insert]
      tauto
    · intro j hj hmem
      obtain hEq | hOld := Finset.mem_insert.mp hmem
      · exact hq (hEq ▸ hj)
      · exact hFresh j (List.mem_cons_of_mem _ hj) hOld

/-- Each selected native Hadamard initializes its own plus input to zero,
while the original unused wires stay in their plus states. -/
theorem runLayer_hadamardReset {n : ℕ} (wires : List (Fin n)) (hDistinct : wires.Nodup) :
    runLayer (wires.map Instr.h) (MBQCRecordedCopy.plusRows n) =
      wireProduct (fun j => if j ∈ wires then Pi.single false 1 else equatorialState 0) := by
  have h := run_resetProduct wires ∅ hDistinct (fun q _ => Finset.notMem_empty q)
  change runLayer (wires.map Instr.h) (wireProduct (fun _ => equatorialState 0)) = _
  simpa only [resetProduct,Finset.notMem_empty,if_false,Finset.empty_union,List.mem_toFinset] using h

end

end QSampVerif
