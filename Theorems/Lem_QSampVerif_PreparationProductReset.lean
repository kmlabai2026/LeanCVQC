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

theorem hadamard_zero : hMat *ᵥ (Pi.single false 1 : Bool → ℂ) = equatorialState 0 := by
  funext b
  cases b <;> simp [hMat,equatorialState,Matrix.mulVec,dotProduct]

theorem wireProduct_zeroState (n : ℕ) : wireProduct (fun _ : Fin n => (Pi.single false 1 : Bool → ℂ)) = zeroState n := by
  funext y
  by_cases h : y = (fun _ => false)
  · rw [h]
    simp [wireProduct,zeroState]
  · obtain ⟨i,hi⟩ : ∃ i, y i ≠ false := by simpa only [funext_iff,not_forall] using h
    rw [wireProduct,zeroState,if_neg h,Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Pi.single_eq_of_ne hi])]

private def hadamardProduct {n : ℕ} (seen : Finset (Fin n)) (before after : Bool → ℂ) : QState n :=
  wireProduct (fun j => if j ∈ seen then after else before)

private theorem hadamardProduct_step {n : ℕ} (seen : Finset (Fin n)) (q : Fin n) (h : q ∉ seen)
    (before after : Bool → ℂ) (hTransform : hMat *ᵥ before = after) :
    (Instr.h q).apply (hadamardProduct seen before after) = hadamardProduct (insert q seen) before after := by
  unfold hadamardProduct
  change apply1 hMat q (wireProduct _) = _
  rw [apply1_wireProduct,if_neg h,hTransform]
  congr 1
  funext j
  by_cases hj : j = q
  · subst j; simp
  · simp [Finset.mem_insert,hj]

private theorem run_hadamardProduct {n : ℕ} (wires : List (Fin n)) (seen : Finset (Fin n))
    (before after : Bool → ℂ) (hTransform : hMat *ᵥ before = after)
    (hDistinct : wires.Nodup) (hFresh : ∀ q ∈ wires, q ∉ seen) :
    runLayer (wires.map Instr.h) (hadamardProduct seen before after) = hadamardProduct (seen ∪ wires.toFinset) before after := by
  induction wires generalizing seen with
  | nil => simp [runLayer]
  | cons q rest ih =>
    have hq : q ∉ rest := (List.nodup_cons.mp hDistinct).1
    rw [List.map_cons,runLayer,List.foldl_cons,hadamardProduct_step _ _ (hFresh q List.mem_cons_self) _ _ hTransform]
    change runLayer (rest.map Instr.h) (hadamardProduct (insert q seen) before after) = _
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
  have h := run_hadamardProduct wires ∅ _ _ hadamard_plus hDistinct (fun q _ => Finset.notMem_empty q)
  change runLayer (wires.map Instr.h) (wireProduct (fun _ => equatorialState 0)) = _
  simpa only [hadamardProduct,Finset.notMem_empty,if_false,Finset.empty_union,List.mem_toFinset] using h

theorem runLayer_hadamardPlus {n : ℕ} (wires : List (Fin n)) (hDistinct : wires.Nodup) :
    runLayer (wires.map Instr.h) (zeroState n) =
      wireProduct (fun j => if j ∈ wires then equatorialState 0 else Pi.single false 1) := by
  have h := run_hadamardProduct wires ∅ _ _ hadamard_zero hDistinct (fun q _ => Finset.notMem_empty q)
  simpa only [hadamardProduct,Finset.notMem_empty,if_false,Finset.empty_union,List.mem_toFinset,wireProduct_zeroState] using h

end

end QSampVerif
