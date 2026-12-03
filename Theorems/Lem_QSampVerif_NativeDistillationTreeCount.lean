import Theorems.Lem_QSampVerif_NativeDistillationTreeProgram
import Theorems.Lem_QSampVerif_DistillationLiveFrontier

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif.Distillation

open QAlgorithms.Complexity UnaryTupleArithmetic

private theorem fourTreeNode_count_sum (depth : ℕ) :
    3*(∑ i : Fin depth, 4^(depth-(i.val+1)))+1 = 4^depth := by
  induction depth with
  | zero => simp
  | succ depth ih =>
    rw [Fin.sum_univ_succ]
    change 3*(4^depth + ∑ i : Fin depth, 4^(depth+1-(i.val+1+1)))+1 = 4^(depth+1)
    have h : (∑ i : Fin depth, 4^(depth+1-(i.val+1+1))) =
        ∑ i : Fin depth, 4^(depth-(i.val+1)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show depth+1-(i.val+1+1) = depth-(i.val+1) by omega]
    rw [h,pow_succ]
    omega

/-- The bottom-up implementation processes exactly the paper's number of
internal nodes. This count does not depend on addresses or raw reports. -/
theorem fourTreeNodeOrder_length (depth : ℕ) : (fourTreeNodeOrder depth).length = distillationRounds depth := by
  have hLen : (fourTreeNodeOrder depth).length = ∑ i : Fin depth, 4^(depth-(i.val+1)) := by
    simp only [fourTreeNodeOrder,List.length_flatMap,List.length_map,List.length_finRange]
    rw [← List.ofFn_eq_map,List.sum_ofFn]
  have hSemantic := distillationRounds_size depth
  have hNative := fourTreeNode_count_sum depth
  omega

/-- Compute the actual fixed native tree horizon from its unary leaf count. -/
theorem distillationRounds_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ depth, f (unary (4^depth)) = unary (distillationRounds depth) := by
  obtain ⟨divide,hDivide,hd⟩ := UnaryVariableDivision.div
    (sub (argument (0 : Fin 1)) (constant 1)) (constant 3)
  let copy := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hCopy : PolyTimeComputable copy := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => divide (selfDelim (copy w)),hDivide.comp (StringTransducers.selfDelim_polytime.comp hCopy),?_⟩
  intro depth
  have hCap : selfDelim (copy (unary (4^depth))) = input (![4^depth] : Fin 1 → ℕ) := by
    simp [copy,StringTransducers.rewriteBits,input,tup]
  change divide (selfDelim (copy (unary (4^depth)))) = _
  rw [hCap,hd]
  have h := distillationRounds_size depth
  apply congrArg unary
  change (4^depth-1)/3 = distillationRounds depth
  omega

end QSampVerif.Distillation
