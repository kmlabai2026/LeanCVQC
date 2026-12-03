import Theorems.Lem_QSampVerif_ProtocolCCZLiteralReplyTable
import Theorems.Lem_QSampVerif_ProtocolCCZLiteralPrefix

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity

/-- Concatenate the physical node states along the actual CCZ clock.
The carried state is shared at each original node boundary. -/
theorem literalChronologicalStatePath {v depth ambient reports : ℕ} (R : NativeCCZRun v depth ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (raw : Fin R.horizon → Qubits reports)
    (boundary : Fin (R.nodes+1) → NativeCCZKeyState v)
    (nodePath : Fin R.nodes → Fin (cczDistillationNodeRounds+1) → NativeCCZKeyState v)
    (hGlue : ∀ i, nodePath i 0 = boundary i.castSucc ∧ nodePath i 154 = boundary i.succ)
    (hSteps : ∀ (i : Fin R.nodes) (k : Fin cczDistillationNodeRounds),
      let r : Fin R.horizon := finProdFinEquiv (i,k)
      R.advance split tracks r.val (List.ofFn (raw r)) (nodePath i k.castSucc) = some (nodePath i k.succ)) :
    ∃ trace : ℕ → NativeCCZKeyState v, trace 0 = boundary 0 ∧ trace R.horizon = boundary (Fin.last R.nodes) ∧
      (∀ i k, trace (finProdFinEquiv (i,k) : Fin R.horizon).val = nodePath i k.castSucc) ∧
      ∀ r : Fin R.horizon, R.advance split tracks r.val (List.ofFn (raw r)) (trace r.val) = some (trace (r.val+1)) := by
  classical
  let e : Fin R.nodes × Fin cczDistillationNodeRounds ≃ Fin R.horizon := finProdFinEquiv
  let trace (r : ℕ) := if h : r < R.horizon then
    let a := e.symm ⟨r,h⟩
    nodePath a.1 a.2.castSucc
    else boundary (Fin.last R.nodes)
  have hFinish : trace R.horizon = boundary (Fin.last R.nodes) := dif_neg (Nat.lt_irrefl _)
  have hAt (i : Fin R.nodes) (k : Fin cczDistillationNodeRounds) :
      trace (e (i,k)).val = nodePath i k.castSucc := by
    unfold trace
    rw [dif_pos (e (i,k)).isLt,show (⟨(e (i,k)).val,(e (i,k)).isLt⟩ : Fin R.horizon) = e (i,k) from rfl,
      e.symm_apply_apply]
  have hInit : trace 0 = boundary 0 := by
    by_cases h : 0 < R.nodes
    · let i : Fin R.nodes := ⟨0,h⟩
      let k : Fin cczDistillationNodeRounds := ⟨0,by decide⟩
      exact (hAt i k).trans (hGlue i).1
    · have hZero : R.nodes = 0 := Nat.eq_zero_of_not_pos h
      have hHorizon : R.horizon = 0 := by unfold NativeCCZRun.horizon; rw [hZero,Nat.zero_mul]
      have hLast : Fin.last R.nodes = (0 : Fin (R.nodes+1)) := Fin.ext hZero
      exact (hHorizon ▸ hFinish).trans (congrArg boundary hLast)
  have hStepEnd (i : Fin R.nodes) (k : Fin cczDistillationNodeRounds) :
      trace ((e (i,k)).val+1) = nodePath i k.succ := by
    by_cases hk : k.val+1 < cczDistillationNodeRounds
    · let t : Fin cczDistillationNodeRounds := ⟨k.val+1,hk⟩
      have ht : (e (i,t)).val = (e (i,k)).val+1 := by
        change (k.val+1)+cczDistillationNodeRounds*i.val = k.val+cczDistillationNodeRounds*i.val+1
        omega
      exact (ht ▸ hAt i t).trans (congrArg (nodePath i) (Fin.ext rfl))
    · have hk' : k.val+1 = cczDistillationNodeRounds := Nat.le_antisymm k.isLt (Nat.le_of_not_gt hk)
      have hLast : k.succ = 154 := Fin.ext (show k.val+1 = 154 from hk')
      rw [hLast,(hGlue i).2]
      have hTime : (e (i,k)).val+1 = (i.val+1)*cczDistillationNodeRounds := by
        calc
          _ = (k.val+1)+cczDistillationNodeRounds*i.val := Nat.add_right_comm ..
          _ = cczDistillationNodeRounds+cczDistillationNodeRounds*i.val := congrArg (·+_) hk'
          _ = _ := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm i.val,Nat.add_comm]
      by_cases hi : i.val+1 < R.nodes
      · let j : Fin R.nodes := ⟨i.val+1,hi⟩
        let t : Fin cczDistillationNodeRounds := ⟨0,by decide⟩
        have hNext : (e (j,t)).val = (e (i,k)).val+1 := by
          rw [hTime]
          change 0+cczDistillationNodeRounds*(i.val+1) = _
          rw [Nat.zero_add,Nat.mul_comm]
        rw [← hNext,hAt]
        exact (hGlue j).1.trans (congrArg boundary (Fin.ext rfl))
      · have hi' : i.val+1 = R.nodes := Nat.le_antisymm i.isLt (Nat.le_of_not_gt hi)
        rw [hTime,hi']
        change trace R.horizon = _
        exact hFinish.trans (congrArg boundary (Fin.ext hi'.symm))
  refine ⟨trace,hInit,hFinish,hAt,?_⟩
  intro r
  let a := e.symm r
  have hR : e a = r := e.apply_symm_apply r
  rw [← hR,hAt,hStepEnd]
  exact hSteps a.1 a.2

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
