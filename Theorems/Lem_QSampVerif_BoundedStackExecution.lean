import Theorems.Thm_QAlgorithms_DeWolf_clocked_tm2_polytime

set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution

open Turing Turing.TM2 StateTransition
open E261Clock (pushCount pushMax)

section Registers

variable {K Λ σ : Type} {Γ : K → Type} {cap : ℕ}

/-- Each stack is a finite bank of optional symbols, starting at its top. -/
abbrev Bank (Γ : K → Type) (cap : ℕ) := ∀ k : K, Fin cap → Option (Γ k)

/-- The same finite label and variable state, with finite stack registers. -/
structure Registers (Γ : K → Type) (Λ σ : Type) (cap : ℕ) where
  label : Option Λ
  state : σ
  bank : Bank Γ cap

/-- A stack shorter than its register size is padded with absent entries. -/
def writeBank (S : ∀ k, List (Γ k)) : Bank Γ cap := fun k i => (S k)[i.val]?

def writeRegisters (c : TM2.Cfg Γ Λ σ) : Registers Γ Λ σ cap :=
  ⟨c.l, c.var, writeBank c.stk⟩

/-- An out-of-bounds entry is absent. This also handles empty register banks. -/
def readCell {α : Type} (S : Fin cap → Option α) (i : ℕ) : Option α :=
  if h : i < cap then S ⟨i, h⟩ else none

private theorem readCell_writeBank (S : ∀ k, List (Γ k)) (k : K) (hSize : (S k).length ≤ cap) (i : ℕ) :
    readCell (writeBank S k : Fin cap → Option (Γ k)) i = (S k)[i]? := by
  unfold readCell
  split
  · rfl
  · exact (List.getElem?_eq_none (by omega)).symm

/-- Pushing shifts old cells one place from the top. -/
def pushCell {α : Type} (a : α) (S : Fin cap → Option α) (i : Fin cap) : Option α :=
  if i.val = 0 then some a else readCell S (i.val - 1)

/-- Popping shifts old cells one place toward the top, leaving the last cell absent. -/
def popCell {α : Type} (S : Fin cap → Option α) (i : Fin cap) : Option α :=
  readCell S (i.val + 1)

variable [DecidableEq K]

private theorem writeBank_update (S : ∀ k, List (Γ k)) (k : K) (s : List (Γ k)) :
    (writeBank (Function.update S k s) : Bank Γ cap) =
      Function.update (writeBank S) k (fun i => s[i.val]?) := by
  funext j i
  by_cases hj : j = k
  · subst j
    simp [writeBank]
  · simp [writeBank, Function.update_of_ne hj]

private theorem writeBank_push (S : ∀ k, List (Γ k)) (k : K) (a : Γ k) (hSize : (S k).length ≤ cap) :
    (writeBank (Function.update S k (a :: S k)) : Bank Γ cap) =
      Function.update (writeBank S) k (pushCell a (writeBank S k)) := by
  rw [writeBank_update]
  congr 1
  funext i
  simp only [List.getElem?_cons, pushCell, readCell_writeBank S k hSize]

private theorem writeBank_pop (S : ∀ k, List (Γ k)) (k : K) (hSize : (S k).length ≤ cap) :
    (writeBank (Function.update S k (S k).tail) : Bank Γ cap) =
      Function.update (writeBank S) k (popCell (writeBank S k)) := by
  rw [writeBank_update]
  congr 1
  funext i
  simp only [List.getElem?_tail, popCell, readCell_writeBank S k hSize]

/-- Execute one stack-machine statement using only bounded registers. Each push
or pop shifts a single bank, and each read looks only at cell zero. -/
def runStmt : TM2.Stmt Γ Λ σ → σ → Bank Γ cap → Registers Γ Λ σ cap
  | .push k f q, v, B => runStmt q v (Function.update B k (pushCell (f v) (B k)))
  | .peek k f q, v, B => runStmt q (f v (readCell (B k) 0)) B
  | .pop k f q, v, B => runStmt q (f v (readCell (B k) 0)) (Function.update B k (popCell (B k)))
  | .load f q, v, B => runStmt q (f v) B
  | .branch f q₁ q₂, v, B => cond (f v) (runStmt q₁ v B) (runStmt q₂ v B)
  | .goto f, v, B => ⟨some (f v), v, B⟩
  | .halt, v, B => ⟨none, v, B⟩

/-- The bounded register semantics is exact if there is room for the possible
pushes in every stack through this statement. -/
theorem runStmt_correct (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k))
    (hFit : ∀ k, (S k).length + pushCount q ≤ cap) :
    (runStmt q v (writeBank S) : Registers Γ Λ σ cap) = writeRegisters (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have hSpace (j : K) : (Function.update S k (f v :: S k) j).length + pushCount q ≤ cap := by
      have hj := hFit j
      simp only [pushCount] at hj
      by_cases he : j = k
      · subst j
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hj
      · rw [Function.update_of_ne he]
        omega
    have hSize : (S k).length ≤ cap := by have := hFit k; omega
    simp only [runStmt, TM2.stepAux, ← writeBank_push S k (f v) hSize]
    exact ih _ _ hSpace
  | peek k f q ih =>
    have hSize : (S k).length ≤ cap := by have := hFit k; omega
    simp only [runStmt, TM2.stepAux, readCell_writeBank S k hSize, List.head?_eq_getElem?]
    exact ih _ _ hFit
  | pop k f q ih =>
    have hSpace (j : K) : (Function.update S k (S k).tail j).length + pushCount q ≤ cap := by
      have hj := hFit j
      simp only [pushCount] at hj
      by_cases he : j = k
      · subst j
        simp only [Function.update_self]
        exact (Nat.add_le_add_right (show (S k).tail.length ≤ (S k).length by simp) _).trans hj
      · simpa only [Function.update_of_ne he] using hj
    have hSize : (S k).length ≤ cap := by have := hFit k; omega
    simp only [runStmt, TM2.stepAux, readCell_writeBank S k hSize, List.head?_eq_getElem?, ← writeBank_pop S k hSize]
    exact ih _ _ hSpace
  | load f q ih => exact ih _ _ hFit
  | branch f q₁ q₂ ih₁ ih₂ =>
    have h₁ (k : K) : (S k).length + pushCount q₁ ≤ cap :=
      (Nat.add_le_add_left (le_max_left _ _) _).trans (hFit k)
    have h₂ (k : K) : (S k).length + pushCount q₂ ≤ cap :=
      (Nat.add_le_add_left (le_max_right _ _) _).trans (hFit k)
    cases he : f v with
    | true => simpa only [runStmt, TM2.stepAux, he, Bool.cond_true] using ih₁ _ _ h₁
    | false => simpa only [runStmt, TM2.stepAux, he, Bool.cond_false] using ih₂ _ _ h₂
  | goto _ | halt => rfl

end Registers

section Iteration

variable {K Λ σ : Type} {Γ : K → Type} {cap : ℕ}
variable [DecidableEq K]

/-- A halting stack machine stays at its last configuration when the fixed
schedule has more steps left. -/
def holdStep (M : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Γ Λ σ :=
  (TM2.step M c).getD c

/-- A fixed transition on the registers, including the identity after halting. -/
def stepRegisters (M : Λ → TM2.Stmt Γ Λ σ) (c : Registers Γ Λ σ cap) : Registers Γ Λ σ cap :=
  match c.label with
  | none => c
  | some l => runStmt (M l) c.state c.bank

private theorem stepRegisters_correct [Fintype Λ] (M : Λ → TM2.Stmt Γ Λ σ)
    (c : TM2.Cfg Γ Λ σ) (hFit : ∀ k, (c.stk k).length + pushMax M ≤ cap) :
    (stepRegisters M (writeRegisters c) : Registers Γ Λ σ cap) = writeRegisters (holdStep M c) := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => rfl
  | some l =>
    have hMax : pushCount (M l) ≤ pushMax M := Finset.le_sup (f := pushCount ∘ M) (Finset.mem_univ l)
    exact runStmt_correct (M l) v S (fun k => (Nat.add_le_add_left hMax _).trans (hFit k))

private theorem holdStep_growth [Fintype K] [Fintype Λ] (M : Λ → TM2.Stmt Γ Λ σ)
    (c : TM2.Cfg Γ Λ σ) :
    E261Clock.tot (holdStep M c).stk ≤ E261Clock.tot c.stk + pushMax M := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => exact Nat.le_add_right _ _
  | some l =>
    have hMax : pushCount (M l) ≤ pushMax M := Finset.le_sup (f := pushCount ∘ M) (Finset.mem_univ l)
    exact (E261Clock.tot_stepAux (M l) v S).trans (Nat.add_le_add_left hMax _)

/-- Enough room for initial cells plus the possible pushes permits exactly the same
fixed number of register transitions as native TM2 transitions. -/
theorem iterateRegisters_correct [Fintype K] [Fintype Λ] (M : Λ → TM2.Stmt Γ Λ σ)
    (t : ℕ) (c : TM2.Cfg Γ Λ σ) (hCap : E261Clock.tot c.stk + t * pushMax M ≤ cap) :
    ((stepRegisters M)^[t] (writeRegisters c) : Registers Γ Λ σ cap) =
      writeRegisters ((holdStep M)^[t] c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hGrowth := holdStep_growth M c
    have hBudget : E261Clock.tot c.stk + (t * pushMax M + pushMax M) ≤ cap := by
      simpa only [Nat.succ_mul] using hCap
    have hFit (k : K) : (c.stk k).length + pushMax M ≤ cap := by
      have hTotal : (c.stk k).length ≤ E261Clock.tot c.stk :=
        Finset.single_le_sum (f := fun j => (c.stk j).length) (fun j _ => Nat.zero_le _) (Finset.mem_univ k)
      omega
    rw [stepRegisters_correct M c hFit]
    exact ih _ (by omega)

private theorem holdIter_exact (M : Λ → TM2.Stmt Γ Λ σ) (t : ℕ) (a b : TM2.Cfg Γ Λ σ)
    (hRun : (flip bind (TM2.step M))^[t] (some a) = some b) : (holdStep M)^[t] a = b := by
  induction t generalizing a with
  | zero => exact Option.some.inj hRun
  | succ t ih =>
    rw [Function.iterate_succ_apply] at hRun ⊢
    cases hs : TM2.step M a with
    | none =>
      change (flip bind (TM2.step M))^[t] (TM2.step M a) = some b at hRun
      rw [hs, Function.iterate_fixed (show (flip bind (TM2.step M)) none = none from rfl)] at hRun
      cases hRun
    | some a' =>
      apply ih
      have ha : holdStep M a = a' := by simp [holdStep, hs]
      rwa [ha, ← hs]

private theorem holdIter_pad (M : Λ → TM2.Stmt Γ Λ σ) (a b : TM2.Cfg Γ Λ σ)
    (hHalt : b.l = none) (t : ℕ) (hRun : EvalsToInTime (TM2.step M) a (some b) t) :
    (holdStep M)^[t] a = b := by
  have hExact := holdIter_exact M hRun.steps a b hRun.evals_in_steps
  have hFix : holdStep M b = b := by cases b; simp_all [holdStep]
  have he : t - hRun.steps + hRun.steps = t := Nat.sub_add_cancel hRun.steps_le_m
  rw [← he, Function.iterate_add_apply, hExact, Function.iterate_fixed hFix]

end Iteration

section Witness

attribute [local instance] FinTM2.kFin FinTM2.ΛFin

private theorem initBank_size (tm : FinTM2) (w : List (tm.Γ tm.k₀)) : E261Clock.tot (initList tm w).stk = w.length := by
  unfold E261Clock.tot
  rw [Finset.sum_eq_single tm.k₀]
  · simp [initList]
  · intro k _ hk
    simp [initList, hk]
  · simp

/-- Fixed-time bounded registers for any Boolean-string TM2 witness. The time budget
may be chosen as an upper bound for all input lengths used by the enclosing circuit. -/
theorem run_witness {f : List Bool → List Bool}
    (M : TM2ComputableInPolyTime (id : List Bool → List Bool) id f)
    (w : List Bool) (t cap : ℕ) (hTime : M.time.eval w.length ≤ t)
    (hCap : w.length + t * pushMax M.tm.m ≤ cap) :
    let input := initList M.tm (w.map M.inputAlphabet.invFun)
    let output := haltList M.tm ((f w).map M.outputAlphabet.invFun)
    ((stepRegisters M.tm.m)^[t] (writeRegisters input) : Registers M.tm.Γ M.tm.Λ M.tm.σ cap) =
      writeRegisters output := by
  dsimp only
  refine (iterateRegisters_correct M.tm.m t _ (by simpa only [initBank_size, List.length_map] using hCap)).trans ?_
  have hRun := M.outputsFun w
  change EvalsToInTime (TM2.step M.tm.m) _ (some _) (M.time.eval w.length) at hRun
  exact congrArg writeRegisters (holdIter_pad M.tm.m _ _ rfl t
    ⟨hRun.toEvalsTo, hRun.steps_le_m.trans hTime⟩)

/-- The same bank capacity that fits the execution also fits its entire output. -/
theorem witness_output_fits {f : List Bool → List Bool}
    (M : TM2ComputableInPolyTime (id : List Bool → List Bool) id f)
    (w : List Bool) (t cap : ℕ) (hTime : M.time.eval w.length ≤ t)
    (hCap : w.length + t * pushMax M.tm.m ≤ cap) : (f w).length ≤ cap := by
  have hRun := M.outputsFun w
  have hOut : E261Clock.tot (haltList M.tm ((f w).map M.outputAlphabet.invFun)).stk = (f w).length := by
    unfold E261Clock.tot
    rw [Finset.sum_eq_single M.tm.k₁]
    · simp [haltList]
    · intro k _ hk
      simp [haltList, hk]
    · simp
  have hGrowth := E261Clock.tot_iter M.tm.m hRun.steps _ _ hRun.evals_in_steps
  simp only [id_eq, hOut, initBank_size, List.length_map] at hGrowth
  exact hGrowth.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (hRun.steps_le_m.trans hTime)) _).trans hCap)


end Witness

end QSampVerif.BoundedStackExecution
