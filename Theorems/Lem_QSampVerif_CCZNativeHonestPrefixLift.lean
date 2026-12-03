import Theorems.Lem_QSampVerif_CCZNativeHonestResourceTail
import Theorems.Lem_QSampVerif_CCZNativeHonestLowerHistory

set_option autoImplicit false
set_option maxRecDepth 4900
set_option maxHeartbeats 1100000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection HNTest

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
variable (s : Fin 10)

/-- The given physical basis multiplier can be taken outside this command's
Clifford word. It may depend on untouched resources or parked outputs. -/
def PreservesUseMultiplier (factor : QState ambient) : Prop :=
  ∀ ψ : QState ambient, P.runUseGroup node member split tracks i s (fun x => ψ x * factor x) =
    fun x => P.runUseGroup node member split tracks i s ψ x * factor x

theorem preservesUseMultiplier_mul (a b : QState ambient)
    (ha : P.PreservesUseMultiplier node member split tracks i s a)
    (hb : P.PreservesUseMultiplier node member split tracks i s b) :
    P.PreservesUseMultiplier node member split tracks i s (fun x => a x * b x) := by
  intro ψ
  have hfun : (fun x => ψ x * (a x * b x)) = (fun x => (ψ x * a x) * b x) := by
    funext x
    exact (mul_assoc _ _ _).symm
  rw [hfun,hb,ha]
  funext x
  exact mul_assoc _ _ _

/-- The physical unused resource product commutes with the current word. -/
theorem preservesUseMultiplier_resourceTail (π : Equiv.Perm (Positions v))
    (H : Fin 4 → Fin 2 → Pad (Positions v)) (p q : Fin 3 → Fin 8 → Pad (Positions v))
    (out : Fin 3 → Fin 4 → Pad (Positions v)) :
    P.PreservesUseMultiplier node member split tracks i s
      (P.literalUseResourceTail node member split tracks i π H p q out s.succ) :=
  fun ψ => P.runUseGroup_mul_resourceTail node member split tracks i π H p q out s ψ

/-- A coherent function of all earlier parked lower outcomes commutes with
the current word, so earlier branch data can enter the next gain. -/
theorem preservesUseMultiplier_priorLower
    (f : ({g : Fin 3 // (cczUseControlCut g).val < s.val} → Fin 2 → Report v) → ℂ) :
    P.PreservesUseMultiplier node member split tracks i s (fun x => f (P.priorUseLowerBasis node member i s x)) :=
  fun ψ => P.runUseGroup_mul_priorLower node member split tracks i s ψ f

private theorem markedHistoryFiber_mul {T : Type*} [DecidableEq T]
    (read : Qubits ambient → T) (out : T) (ψ factor : QState ambient) :
    markedHistoryFiber read out (fun x => ψ x * factor x) =
      fun x => markedHistoryFiber read out ψ x * factor x := by
  funext x
  by_cases h : read x = out <;> simp [markedHistoryFiber,h]

/-- A factor supported outside every command in a prefix remains
multiplicative even after retaining all physical raw output projectors. -/
theorem useProjectedPrefix_mul (raw : UseBankReports v) (n : Fin 11) (ψ factor : QState ambient)
    (h : ∀ t : Fin 10, t.val < n.val → P.PreservesUseMultiplier node member split tracks i t factor) :
    P.useProjectedPrefix node member split tracks i raw (fun x => ψ x * factor x) n =
      fun x => P.useProjectedPrefix node member split tracks i raw ψ n x * factor x := by
  induction n using Fin.induction with
  | zero => rfl
  | succ t ih =>
    let A := P.useProjectedPrefix node member split tracks i raw
    let C := P.useProjectedCommand node member split tracks i raw t
    change C (A (fun x => ψ x * factor x) t.castSucc) = fun x => C (A ψ t.castSucc) x * factor x
    have hPrevious := ih (fun s hs => h s (Nat.lt_succ_of_lt hs))
    have hCurrent := h t (Nat.lt_succ_self t.val) (A ψ t.castSucc)
    change A (fun x => ψ x * factor x) t.castSucc = fun x => A ψ t.castSucc x * factor x at hPrevious
    rw [hPrevious]
    unfold C
    rw [P.useProjectedCommand_history,P.useProjectedCommand_history,hCurrent,markedHistoryFiber_mul]

/-- Promote any exact guarded command law to the complete chronological
state that still includes spectator resources and earlier coefficients. -/
theorem useProjectedPrefix_factor_next_mul (raw : UseBankReports v)
    (ψ priorState nextState factor : QState ambient) (previous current : ℂ)
    (hFactor : P.PreservesUseMultiplier node member split tracks i s factor)
    (hPrefix : P.useProjectedPrefix node member split tracks i raw ψ s.castSucc =
      P.useHistoryPrefix node member split tracks i raw s.castSucc
        (previous • (fun x => priorState x * factor x)))
    (hStep : ∀ x, P.useActualReports node member split tracks i s x = raw s →
      P.runUseGroup node member split tracks i s priorState x = current * nextState x) :
    P.useProjectedPrefix node member split tracks i raw ψ s.succ =
      P.useHistoryPrefix node member split tracks i raw s.succ
        ((previous*current) • (fun x => nextState x * factor x)) := by
  refine P.useProjectedPrefix_factor_next node member split tracks i raw s ψ
    (fun x => priorState x * factor x) (fun x => nextState x * factor x) previous current hPrefix ?_
  intro x hRaw
  rw [hFactor]
  exact (congrArg (fun c : ℂ => c * factor x) (hStep x hRaw)).trans (mul_assoc _ _ _)

/-- Exact command equality on its own reported branch gives the guarded
law for the chronological product. -/
theorem useProjectedCommand_guarded (raw : UseBankReports v)
    (priorState nextState : QState ambient) (current : ℂ)
    (hCommand : P.useProjectedCommand node member split tracks i raw s priorState =
      markedHistoryFiber (P.useActualReports node member split tracks i s) (raw s) (current • nextState))
    (x : Qubits ambient) (hx : P.useActualReports node member split tracks i s x = raw s) :
    P.runUseGroup node member split tracks i s priorState x = current * nextState x := by
  rw [P.useProjectedCommand_history] at hCommand
  have hh := congrFun hCommand x
  simp only [markedHistoryFiber,if_pos hx,Pi.smul_apply,smul_eq_mul] at hh
  exact hh

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
