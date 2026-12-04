import Theorems.Lem_QSampVerif_CCZNativeOriginalTreeReports
import Theorems.Lem_QSampVerif_CCZNativePreparedAuxRoster

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 10500

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation
open scoped Classical

noncomputable section

private theorem chronologicalProbabilityProduct {A : Type*} [Fintype A] [Nonempty A] (n : ℕ)
    (step : Fin n → (Fin n → A) → A → ℝ)
    (hMass : ∀ i raw, ∑ a, step i raw a = 1)
    (hPast : ∀ i left right, (∀ j : Fin n, j.val < i.val → left j = right j) → ∀ a, step i left a = step i right a) :
    (∑ raw : Fin n → A, ∏ i, step i raw (raw i)) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => A)
    let base : Fin (n+1) → A := fun _ => Classical.choice inferInstance
    let next (a : A) (i : Fin n) (b : Fin n → A) (r : A) := step i.succ (e (a,b)) r
    let w (raw : Fin (n+1) → A) := ∏ i, step i raw (raw i)
    have hSplit (a : A) (b : Fin n → A) : w (e (a,b)) = step 0 base a * ∏ i, next a i b (b i) := by
      unfold w
      rw [Fin.prod_univ_succ]
      simp only [e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
      have hHead : step 0 (e (a,b)) a = step 0 base a :=
        hPast 0 (e (a,b)) base (fun j hj => (Nat.not_lt_zero j.val hj).elim) a
      exact congrArg (· * (∏ i, next a i b (b i))) hHead
    have hNext (a : A) : (∑ b : Fin n → A, ∏ i, next a i b (b i)) = 1 := by
      apply ih (next a) (fun i b => hMass i.succ (e (a,b)))
      intro i left right hEarlier r
      apply hPast i.succ (e (a,left)) (e (a,right)) _ r
      intro j hj
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact hEarlier j (Nat.lt_of_succ_lt_succ hj)
    change (∑ raw, w raw) = 1
    rw [← Equiv.sum_comp e w,Fintype.sum_prod_type]
    simp only [hSplit,← Finset.mul_sum,hNext,mul_one]
    exact hMass 0 base

variable {v depth : ℕ}
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
variable (K : CCZTreeNode depth → CCZNodeAuxPacket → Pad (Positions v))
variable (order : CCZTreeNode depth → Fin 14 → Fin 3 → Bool) (leaf : Fin (14^depth) → RegisterKeys v 3)

/-- Each node's raw weight depends on the earlier retained child keys
and the original local preparation keys. -/
def originalTreeNodeRecordWeight (raw : CCZTreeNode depth → OriginalNodeRecords v)
    (node : CCZTreeNode depth) (r : OriginalNodeRecords v) : ℝ :=
  let keys := originalTreeChildKeys split tracks π K order leaf raw node
  originalNodeRecordWeight split tracks π (order node) (K node) (originalNodeUseInput (K node) keys)
    (originalNodeDerivedSyndrome split tracks π (order node) (K node) keys node) (fun _ _ => originalNodeDecoderKeys (K node)) r

/-- The actual report-dependent child keys can be used throughout the
original bottom-up ledger with unit total mass over raw words. -/
theorem originalTreeNodeRecordWeight_total [Fintype (OriginalNodeRecords v)] [Nonempty (OriginalNodeRecords v)] :
    (∑ raw : CCZTreeNode depth → OriginalNodeRecords v,
      ∏ node, originalTreeNodeRecordWeight split tracks π K order leaf raw node (raw node)) = 1 := by
  let n := cczDistillationNodes depth
  let e : CCZTreeNode depth ≃ Fin n := Equiv.ofBijective cczTreeNodeOrdinal
    ⟨cczTreeNodeOrdinal_injective depth,cczTreeNodeOrdinal_surjective depth⟩
  let reports := Equiv.arrowCongr e (Equiv.refl (OriginalNodeRecords v))
  let step (i : Fin n) (raw : Fin n → OriginalNodeRecords v) (r : OriginalNodeRecords v) :=
    originalTreeNodeRecordWeight split tracks π K order leaf (reports.symm raw) (e.symm i) r
  let f (raw : CCZTreeNode depth → OriginalNodeRecords v) :=
    ∏ node, originalTreeNodeRecordWeight split tracks π K order leaf raw node (raw node)
  have hRecord (q : Fin n → OriginalNodeRecords v) :
      f (reports.symm q) = ∏ i, step i q (q i) := by
    unfold f
    refine (Equiv.prod_comp e.symm _).symm.trans (Finset.prod_congr rfl (fun i _ => ?_))
    have hAt : reports.symm q (e.symm i) = q i := by
      change q (e (e.symm i)) = q i
      rw [Equiv.apply_symm_apply]
    unfold step
    rw [hAt]
  change (∑ raw, f raw) = 1
  rw [← Equiv.sum_comp reports.symm f]
  simp only [hRecord]
  apply chronologicalProbabilityProduct n step
  · intro i raw
    unfold step originalTreeNodeRecordWeight
    let node := e.symm i
    let keys := originalTreeChildKeys split tracks π K order leaf (reports.symm raw) node
    refine Eq.trans (Finset.sum_congr ?_ (fun _ _ => rfl))
      (originalNodeRecordWeight_total split tracks π (order node) (K node) (originalNodeUseInput (K node) keys)
        (originalNodeDerivedSyndrome split tracks π (order node) (K node) keys node)
        (fun _ _ => originalNodeDecoderKeys (K node)))
    ext a
    simp only [Finset.mem_univ]
  · intro i left right hEarlier r
    unfold step originalTreeNodeRecordWeight
    have hl : (cczTreeNodeOrdinal (e.symm i)).val = i.val := congrArg Fin.val (e.apply_symm_apply i)
    have hKeys := originalTreeChildKeys_congr_prefix split tracks π K order leaf (reports.symm left) (reports.symm right) (e.symm i)
      (fun node h => hEarlier (e node) (hl ▸ h))
    rw [hKeys]

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
