import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Classical

/-- Sum the accepted transitions of a finite chronological state machine. -/
noncomputable def fourChronologicalSum {A M : Type*} [Fintype A] [AddCommMonoid M]
    {S : ℕ → Type*} (next : ∀ k, S k → A → S (k+1))
    (accept : ℕ → A → Prop) (value : ∀ k, S k → M) : (k h : ℕ) → S k → M
  | k,0,F => value k F
  | k,h+1,F => ∑ a : A, if accept k a then fourChronologicalSum next accept value (k+1) h (next k F a) else 0

/-- Accumulate the actual states by adjoining the last record at each cut. -/
def fourChronologicalPath {A : Type*} {S : ℕ → Type*} (next : ∀ k, S k → A → S (k+1))
    (F : S 0) : (k : ℕ) → (Fin k → A) → S k
  | 0,_ => F
  | k+1,a => next k (fourChronologicalPath next F k (Fin.init a)) (a (Fin.last k))

private theorem fourChronologicalSum_last {A M : Type*} [Fintype A] [AddCommMonoid M]
    {S : ℕ → Type*} (next : ∀ k, S k → A → S (k+1)) (accept : ℕ → A → Prop)
    (value : ∀ k, S k → M) (k h : ℕ) (F : S k) :
    fourChronologicalSum next accept value k (h+1) F =
      fourChronologicalSum next accept
        (fun j G => ∑ a : A, if accept j a then value (j+1) (next j G a) else 0) k h F := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    conv_lhs => rw [fourChronologicalSum]
    conv_rhs => rw [fourChronologicalSum]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih]

private theorem fourChronologicalPath_snoc {A : Type*} {S : ℕ → Type*} (next : ∀ k, S k → A → S (k+1))
    (F : S 0) (h : ℕ) (t : Fin h → A) (a : A) :
    fourChronologicalPath next F (h+1) (Fin.snoc t a) =
      next h (fourChronologicalPath next F h t) a := by
  simp only [fourChronologicalPath,Fin.init_snoc,Fin.snoc_last]

private theorem fourChronologicalAccept_snoc {A : Type*} (accept : ℕ → A → Prop) {h : ℕ}
    (t : Fin h → A) (a : A) :
    (∀ j : Fin (h+1), accept j.val (Fin.snoc (α := fun _ => A) t a j)) ↔
      (∀ j : Fin h, accept j.val (t j)) ∧ accept h a := by
  constructor
  · intro hA
    exact ⟨fun j => by simpa only [Fin.snoc_castSucc,Fin.val_castSucc] using hA j.castSucc,
      by simpa only [Fin.snoc_last,Fin.val_last] using hA (Fin.last h)⟩
  · rintro ⟨hT,hA⟩ j
    exact Fin.lastCases (by simpa only [Fin.snoc_last,Fin.val_last] using hA)
      (fun i => by simpa only [Fin.snoc_castSucc,Fin.val_castSucc] using hT i) j

/-- The accepted chronological sum is the sum over full finite tapes
with the verifier's acceptance test on each literal position. -/
theorem fourChronologicalSum_eq_histories {A M : Type*} [Fintype A] [AddCommMonoid M]
    {S : ℕ → Type*} (next : ∀ k, S k → A → S (k+1)) (accept : ℕ → A → Prop)
    (value : ∀ k, S k → M) (h : ℕ) (F : S 0) :
    fourChronologicalSum next accept value 0 h F =
      ∑ t : Fin h → A, if ∀ j : Fin h, accept j.val (t j) then value h (fourChronologicalPath next F h t) else 0 := by
  induction h generalizing value with
  | zero =>
    simp [fourChronologicalSum,fourChronologicalPath,one_nsmul]
  | succ h ih =>
    rw [fourChronologicalSum_last,ih]
    let E := (Equiv.prodComm (Fin h → A) A).trans (Fin.snocEquiv (fun _ : Fin (h+1) => A))
    rw [← E.sum_comp,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    have hAccept (a : A) : (∀ j : Fin (h+1), accept j.val (E (t,a) j)) ↔
        (∀ j : Fin h, accept j.val (t j)) ∧ accept h a := fourChronologicalAccept_snoc accept t a
    have hPath (a : A) : fourChronologicalPath next F (h+1) (E (t,a)) =
        next h (fourChronologicalPath next F h t) a := fourChronologicalPath_snoc next F h t a
    simp only [hAccept,hPath]
    by_cases ht : ∀ j : Fin h, accept j.val (t j)
    · rw [if_pos ht]
      exact Finset.sum_congr rfl (fun a _ => if_congr (and_iff_right ht).symm rfl rfl)
    · have hNo (a : A) : ¬ ((∀ j : Fin h, accept j.val (t j)) ∧ accept h a) := fun h => ht h.1
      simp only [if_neg ht,if_neg (hNo _),Finset.sum_const_zero]

end QSampVerif.Distillation
