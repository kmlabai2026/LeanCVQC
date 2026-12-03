import Theorems.Lem_QSampVerif_FiniteStateReadout
import Definitions.Def_QSampVerif_cssGroup

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity

/-- Approximate zero and plus states use one logical qubit. The outer two
reports certify the selected stabilizer, and the middle report needs
only valid authentication and decoding. -/
def acceptSingleDistillation (d : Fin 3 → Option Bool) : Prop :=
  d 0 = some false ∧ (d 1).isSome ∧ d 2 = some false

/-- Each consumed copy of an EPR or Hadamard pair must have valid equal
logical outcomes, in the appropriate public measurement bases. -/
def acceptPairDistillation (d : Fin 3 → Fin 2 → Option Bool) : Prop :=
  ∀ j, (d j 0).isSome ∧ d j 0 = d j 1

def fixedOptionWord (o : Option Bool) : Str := [o.isSome,o.getD false]

private def readFixedOption (w : Str) (first : ℕ) : Option Bool :=
  if w.getD first false then some (w.getD (first+1) false) else none

private theorem readFixedOption_app (w : Str) (o : Option Bool) :
    readFixedOption (fixedOptionWord o ++ w) 0 = o := by cases o <;> rfl

private theorem readFixedOption_table (os : List (Option Bool)) (n : ℕ) (hn : n < os.length) :
    readFixedOption (os.flatMap fixedOptionWord) (2*n) = os[n] := by
  induction os generalizing n with
  | nil => simp at hn
  | cons o os ih =>
    cases n with
    | zero => exact readFixedOption_app _ o
    | succ n =>
      have h : n < os.length := by simpa using hn
      rw [List.flatMap_cons]
      have h' (i : ℕ) : (fixedOptionWord o ++ os.flatMap fixedOptionWord).getD (2+i) false =
          (os.flatMap fixedOptionWord).getD i false := by
        rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp [fixedOptionWord]),
          show (fixedOptionWord o).length = 2 from rfl,Nat.add_sub_cancel_left,List.getD_eq_getElem?_getD]
      unfold readFixedOption
      rw [show 2*(n+1) = 2+2*n by omega,show 2+2*n+1 = 2+(2*n+1) by omega,h',h']
      exact ih n h

/-- Fixed-width checked decoder outcomes, in the three measured copy
positions and the original order of the registers in each copy. -/
def singleDistillationReportWord (d : Fin 3 → Option Bool) : Str :=
  false :: (List.ofFn d).flatMap fixedOptionWord

def pairDistillationReportWord (d : Fin 3 → Fin 2 → Option Bool) : Str :=
  true :: (List.ofFn fun i : Fin (3*2) => d (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).flatMap fixedOptionWord

private theorem readSingleDistillation (d : Fin 3 → Option Bool) (i : Fin 3) :
    readFixedOption (singleDistillationReportWord d) (1+2*i.val) = d i := by
  have hi : i.val < (List.ofFn d).length := by simp
  simp only [readFixedOption,singleDistillationReportWord,show 1+2*i.val = 2*i.val+1 by omega,List.getD_cons_succ]
  change readFixedOption ((List.ofFn d).flatMap fixedOptionWord) (2*i.val) = _
  rw [readFixedOption_table _ _ hi,List.getElem_ofFn]

private theorem readPairDistillation (d : Fin 3 → Fin 2 → Option Bool) (i : Fin 3) (q : Fin 2) :
    readFixedOption (pairDistillationReportWord d) (1+2*(2*i.val+q.val)) = d i q := by
  let a : Fin (3*2) := finProdFinEquiv (i,q)
  have ha : a.val = 2*i.val+q.val := by change q.val+2*i.val = _; omega
  have h : a.val < (List.ofFn fun j : Fin (3*2) => d (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2).length := by simp
  rw [← ha]
  simp only [readFixedOption,pairDistillationReportWord,show 1+2*a.val = 2*a.val+1 by omega,List.getD_cons_succ]
  change readFixedOption ((List.ofFn fun j : Fin (3*2) => d (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2).flatMap
    fixedOptionWord) (2*a.val) = _
  rw [readFixedOption_table _ _ h,List.getElem_ofFn,show finProdFinEquiv.symm a = (i,q) from Equiv.symm_apply_apply ..]

open Classical in
/-- Check the Section 7 logical support after the individual physical
trap and syndrome readouts, including the missing-outcome cases. -/
theorem distillationSupport_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    (∀ d : Fin 3 → Option Bool, f (singleDistillationReportWord d) = [decide (acceptSingleDistillation d)]) ∧
    (∀ d : Fin 3 → Fin 2 → Option Bool, f (pairDistillationReportWord d) = [decide (acceptPairDistillation d)]) := by
  let answer (w : Str) :=
    if w.getD 0 false then [decide (acceptPairDistillation (fun i q => readFixedOption w (1+2*(2*i.val+q.val))))]
    else [decide (acceptSingleDistillation (fun i => readFixedOption w (1+2*i.val)))]
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 13 answer
  have hSize (os : List (Option Bool)) : (os.flatMap fixedOptionWord).length = 2*os.length := by
    induction os with
    | nil => rfl
    | cons o os ih =>
      simp only [List.flatMap_cons,List.length_append,fixedOptionWord,List.length_cons,List.length_nil,ih]
      omega
  refine ⟨f,hf,?_,?_⟩
  · intro d
    rw [h _ (by simp only [singleDistillationReportWord,List.length_cons,hSize,List.length_ofFn]; decide)]
    have hRead : (fun i : Fin 3 => readFixedOption (singleDistillationReportWord d) (1+2*i.val)) = d :=
      funext (readSingleDistillation d)
    simp only [answer,show (singleDistillationReportWord d).getD 0 false = false from rfl,Bool.false_eq_true,if_false,hRead]
  · intro d
    rw [h _ (by simp only [pairDistillationReportWord,List.length_cons,hSize,List.length_ofFn]; decide)]
    have hRead : (fun (i : Fin 3) (q : Fin 2) => readFixedOption (pairDistillationReportWord d) (1+2*(2*i.val+q.val))) = d :=
      funext fun i => funext (readPairDistillation d i)
    simp only [answer,show (pairDistillationReportWord d).getD 0 false = true from rfl,if_true,hRead]

end QSampVerif.Distillation
