import Theorems.Lem_QSampVerif_NativeFourFramedSuffix
import Theorems.Lem_QSampVerif_NativeFourFiniteChronology

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7500

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open scoped Matrix Classical

private abbrev Word (m : ℕ) := NativeMeasuredWord m
private abbrev Key (m : ℕ) := Word m × Word m

/-- Expose both complete original refinement tapes for the framed native
Four suffix without moving or dropping any of its physical clocks. -/
theorem nativeFourFramedSuffix_complete_histories {n m : ℕ} {C S : ℕ → Type*} [∀ k, Fintype (C k)]
    (accept : ℕ → Finset (Word m))
    (outer : ∀ k, Matrix (Qubits n) (C k) ℂ → S k → Key m → Matrix (Qubits n) (C (k+1)) ℂ)
    (clear : ∀ k, S k → Key m → Word m → S (k+1)) (finish : ∀ k, S k → C k → ℂ)
    (N : ℕ) (G : Matrix (Qubits n) (C 0) ℂ) (F : S 0) :
    let next (k : ℕ) (X : Matrix (Qubits n) (C k) ℂ × S k) (p : Key m × Word m) :=
      (outer k X.1 X.2 p.1,clear k X.2 p.1 p.2)
    nativeFourFramedSuffix (fun _ => m) accept outer clear finish 0 N G F =
      ∑ q : Fin N → Key m, ∑ y : Fin N → Word m,
        if ∀ j : Fin N, y j ∈ accept j.val then
          let X := fourChronologicalPath next (G,F) N (fun i => (q i,y i))
          amplitudeDensity (X.1 *ᵥ finish N X.2)
        else 0 := by
  intro next
  let allowed (k : ℕ) (p : Key m × Word m) := p.2 ∈ accept k
  let value (k : ℕ) (X : Matrix (Qubits n) (C k) ℂ × S k) := amplitudeDensity (X.1 *ᵥ finish k X.2)
  have hSum (k h : ℕ) (A : Matrix (Qubits n) (C k) ℂ) (ψ : S k) :
      nativeFourFramedSuffix (fun _ => m) accept outer clear finish k h A ψ =
        fourChronologicalSum next allowed value k h (A,ψ) := by
    induction h generalizing k with
    | zero => rfl
    | succ h ih =>
      rw [nativeFourFramedSuffix,fourChronologicalSum]
      conv_rhs => rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro q _
      simp only [next,allowed,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
      exact Finset.sum_congr rfl (fun y _ => ih (k+1) (outer k A ψ q) (clear k ψ q y))
  rw [hSum,fourChronologicalSum_eq_histories]
  let E : ((Fin N → Key m) × (Fin N → Word m)) ≃ (Fin N → Key m × Word m) :=
    { toFun := fun q i => (q.1 i,q.2 i)
      invFun := fun t => (fun i => (t i).1,fun i => (t i).2)
      left_inv := fun _ => rfl
      right_inv := fun t => funext (fun i => Prod.eta (t i)) }
  rw [← E.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : ∀ j : Fin N, y j ∈ accept j.val
  · simp only [E,Equiv.coe_fn_mk,allowed,value,if_pos h]
  · simp only [E,Equiv.coe_fn_mk,allowed,value,if_neg h]

end QSampVerif.Distillation
