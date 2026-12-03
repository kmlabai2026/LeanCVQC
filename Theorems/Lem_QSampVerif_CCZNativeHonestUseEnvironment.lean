import Theorems.Lem_QSampVerif_CCZNativeFutureAuxiliary
import Theorems.Lem_QSampVerif_RoundEffects

set_option autoImplicit false
set_option maxRecDepth 4550
set_option maxHeartbeats 1450000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity CCZInjection TrapCode HNTest

/-- A circuit commutes with multiplying by a scalar function of a
reference whose computational-basis fibers it preserves. -/
theorem runLayered_mulRef_of_fiber {Ref : Type*} [DecidableEq Ref] {n : ℕ}
    (C : Layered n) (read : Qubits n → Ref)
    (hFiber : ∀ r φ, markedHistoryFiber read r (runLayered C φ) = runLayered C (markedHistoryFiber read r φ))
    (ψ : QState n) (f : Ref → ℂ) :
    runLayered C (fun x => ψ x * f (read x)) = fun x => runLayered C ψ x * f (read x) := by
  funext x
  let r := read x
  let c := f r
  let χ : QState n := fun x => ψ x * f (read x)
  have hInput : markedHistoryFiber read r χ = c • markedHistoryFiber read r ψ := by
    funext y
    by_cases hy : read y = r
    · simp only [markedHistoryFiber,χ,hy,if_true,Pi.smul_apply,smul_eq_mul,c,mul_comm]
    · simp only [markedHistoryFiber,if_neg hy,Pi.smul_apply,smul_eq_mul,mul_zero]
  have hRef : markedHistoryFiber read r (runLayered C χ) x = runLayered C χ x := by
    exact if_pos rfl
  have hOutput : markedHistoryFiber read r (runLayered C ψ) x = runLayered C ψ x := by
    exact if_pos rfl
  have hRun := congrFun (hFiber r χ) x
  have hData := congrFun (hFiber r ψ) x
  rw [hRef,hInput,← nativeCircuitLinear_apply C (c • markedHistoryFiber read r ψ),map_smul,nativeCircuitLinear_apply] at hRun
  rw [hOutput] at hData
  rw [hRun]
  change c * runLayered C (markedHistoryFiber read r ψ) x = runLayered C ψ x * c
  rw [← hData,mul_comm]

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)

/-- Every unopened physical auxiliary amplitude can be carried as an
unchanged multiplicative factor across the current actual command. -/
theorem runUseGroup_mul_future (s : Fin 10) (ψ : QState ambient)
    (f : ({a : CCZNodeAuxPacket // FutureUsePacket i s a} → Report v) → ℂ) :
    P.runUseGroup node member split tracks i s (fun x => ψ x * f (P.futureUseBasis node i s x)) =
      fun x => P.runUseGroup node member split tracks i s ψ x * f (P.futureUseBasis node i s x) := by
  classical
  let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s)
  let C : Layered ambient := E.circ
  change @runLayered ambient C (fun x => ψ x * f (P.futureUseBasis node i s x)) =
    fun x => @runLayered ambient C ψ x * f (P.futureUseBasis node i s x)
  exact runLayered_mulRef_of_fiber C (P.futureUseBasis node i s)
    (fun r φ => P.runUseGroup_futureFiber node member split tracks i s r φ) ψ f

/-- An arbitrary function of a previous saved raw word remains a scalar
factor through the actual later group on the same physical bank. -/
theorem runUseGroup_mul_prior (past now : Fin 10) (h : past.val < now.val) (ψ : QState ambient)
    (f : (Fin (cczUseReadWord past).length → Report v) → ℂ) :
    P.runUseGroup node member split tracks i now (fun x => ψ x * f (P.useActualReports node member split tracks i past x)) =
      fun x => P.runUseGroup node member split tracks i now ψ x * f (P.useActualReports node member split tracks i past x) := by
  let E := packetCliffordEval (cczUseReadGateWord now) (cczUseReadWord now) (P.useReadPlace node member split tracks i now)
  let C : Layered ambient := E.circ
  change @runLayered ambient C (fun x => ψ x * f (P.useActualReports node member split tracks i past x)) =
    fun x => @runLayered ambient C ψ x * f (P.useActualReports node member split tracks i past x)
  exact runLayered_mulRef_of_fiber C (P.useActualReports node member split tracks i past)
    (fun r φ => P.useEval_preserves_priorFiber node member split tracks i past now h r φ) ψ f

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
