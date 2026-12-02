import Mathlib.Computability.TuringMachine.Computable

/-!
# Boolean stack loops

A sweep consumes one source stack, applies a fixed finite list of writes
at each symbol, and then runs its continuation. Its runtime counts one
transition for each symbol and one for the empty stack.
-/

set_option autoImplicit false

namespace QSampVerif.Steane.UnaryTM2

open StateTransition Turing Turing.TM2

universe u v w

variable {K : Type u} {Λ : Type v}

abbrev Stacks (K : Type u) := K → List Bool
abbrev Stmt (K : Type u) (Λ : Type v) := TM2.Stmt (fun _ : K => Bool) Λ (Option Bool)
abbrev Cfg (K : Type u) (Λ : Type v) := TM2.Cfg (fun _ : K => Bool) Λ (Option Bool)

/-- A configuration at the entry to a stack loop has an empty local register. -/
def cfg (label : Λ) (data : Stacks K) : Cfg K Λ :=
  ⟨some label, none, data⟩

/-- Jump to the next label after clearing the local register. -/
def jump (label : Λ) : Stmt K Λ := .load (fun _ => none) (.goto fun _ => label)

/-- Push a fixed sequence of symbols, in the listed order, and run the continuation. -/
def write (letters : List (K × Bool)) (tail : Stmt K Λ) : Stmt K Λ :=
  letters.foldr (fun (stack, bit) tail => .push stack (fun _ => bit) tail) tail

/-- Pop one bit and select its continuation, with a separate continuation for an empty stack. -/
def onPop (stack : K) (present : Bool → Stmt K Λ) (absent : Stmt K Λ) : Stmt K Λ :=
  .pop stack (fun _ result => result) (.branch Option.isSome
    (.branch (Option.getD · false) (present true) (present false)) absent)

variable [DecidableEq K]

/-- The stack update performed by `write`. -/
def deposit (letters : List (K × Bool)) (S : Stacks K) : Stacks K :=
  letters.foldl (fun S (stack, bit) => Function.update S stack (bit :: S stack)) S

theorem deposit_append (first second : List (K × Bool)) (S : Stacks K) :
    deposit (first ++ second) S = deposit second (deposit first S) :=
  List.foldl_append

theorem deposit_apply (letters : List (K × Bool)) (S : Stacks K) (stack : K) :
    deposit letters S stack =
      (letters.filterMap fun (k, b) => if k = stack then some b else none).reverse ++ S stack := by
  induction letters generalizing S with
  | nil => rfl
  | cons a letters ih =>
    rcases a with ⟨k, b⟩
    change deposit letters (Function.update S k (b :: S k)) stack = _
    rw [ih]
    by_cases h : stack = k
    · subst k
      simp [List.append_assoc]
    · simp [h, Ne.symm h]

theorem deposit_flatMap_apply (bytes : List Bool) (letters : Bool → List (K × Bool))
    (S : Stacks K) (stack : K) :
    deposit (bytes.flatMap letters) S stack =
      (bytes.flatMap fun b => (letters b).filterMap
        (fun (k, bit) => if k = stack then some bit else none)).reverse ++ S stack := by
  rw [deposit_apply, List.filterMap_flatMap]

theorem deposit_replicate_apply (n : ℕ) (letters : List (K × Bool)) (S : Stacks K)
    (stack : K) :
    deposit (List.replicate n letters).flatten S stack =
      (List.replicate n
        (letters.filterMap fun (k, b) => if k = stack then some b else none).reverse).flatten ++
          S stack := by
  simp only [deposit_apply, List.filterMap_flatten, List.map_replicate, List.reverse_flatten,
    List.reverse_replicate]

theorem deposit_other (letters : List (K × Bool)) (S : Stacks K) (source : K)
    (hLetters : ∀ lt ∈ letters, lt.1 ≠ source) :
    deposit letters S source = S source := by
  induction letters generalizing S with
  | nil => rfl
  | cons a letters ih =>
    rcases a with ⟨target, bit⟩
    change deposit letters (Function.update S target (bit :: S target)) source = _
    rw [ih _ (fun lt h => hLetters lt (List.mem_cons_of_mem _ h))]
    exact Function.update_of_ne (hLetters _ (List.mem_cons_self ..)).symm _ _

private theorem deposit_overwrite (letters : List (K × Bool)) (source : K)
    (hLetters : ∀ lt ∈ letters, lt.1 ≠ source) (S : Stacks K) (old new : List Bool) :
    Function.update (deposit letters (Function.update S source old)) source new =
      deposit letters (Function.update S source new) := by
  funext stack
  by_cases h : stack = source
  · subst stack
    rw [Function.update_self, deposit_other letters _ _ hLetters, Function.update_self]
  · simp [deposit_apply, h]

theorem stepAux_write (letters : List (K × Bool)) (tail : Stmt K Λ)
    (state : Option Bool) (S : Stacks K) :
    stepAux (write letters tail) state S = stepAux tail state (deposit letters S) := by
  induction letters generalizing S with
  | nil => rfl
  | cons lt letters ih =>
    rcases lt with ⟨stack, bit⟩
    simp only [write, List.foldr_cons, stepAux.eq_1, deposit, List.foldl_cons]
    exact ih _

theorem stepAux_jump (label : Λ) (state : Option Bool) (S : Stacks K) :
    stepAux (jump label) state S = cfg label S := rfl

theorem stepAux_onPop (stack : K) (present : Bool → Stmt K Λ) (absent : Stmt K Λ)
    (state : Option Bool) (S : Stacks K) :
    stepAux (onPop stack present absent) state S =
      match S stack with
      | [] => stepAux absent none S
      | b :: tail => stepAux (present b) (some b) (Function.update S stack tail) := by
  cases hs : S stack with
  | nil =>
    simp [onPop, hs, show Function.update S stack [] = S by rw [← hs, Function.update_eq_self]]
  | cons bit tail => cases bit <;> simp [onPop, hs]

/-- A single successful transition as a bounded execution. -/
def oneStep {step : Cfg K Λ → Option (Cfg K Λ)} {a b : Cfg K Λ}
    (h : step a = some b) : EvalsToInTime step a (some b) 1 where
  steps := 1
  evals_in_steps := h
  steps_le_m := le_rfl

/-- Sequence two bounded executions, listing their budgets in execution order. -/
def thenRun {step : Cfg K Λ → Option (Cfg K Λ)} {a b c : Cfg K Λ} {m n : ℕ}
    (first : EvalsToInTime step a (some b) m) (second : EvalsToInTime step b (some c) n) :
    EvalsToInTime step a (some c) (m + n) := by
  rw [Nat.add_comm]
  exact EvalsToInTime.trans _ _ _ _ _ _ first second

/-- Increase the permitted number of steps without changing the execution. -/
def weaken {step : Cfg K Λ → Option (Cfg K Λ)} {a b : Cfg K Λ} {m n : ℕ}
    (execution : EvalsToInTime step a (some b) m) (h : m ≤ n) :
    EvalsToInTime step a (some b) n :=
  ⟨execution.toEvalsTo, execution.steps_le_m.trans h⟩

/-- Repeatedly consume one bit from a source and write to other stacks. -/
def sweep (source : K) (letters : Bool → List (K × Bool)) (again : Λ) (done : Stmt K Λ) :
    Stmt K Λ :=
  onPop source (fun bit => write (letters bit) (jump again)) done

theorem step_sweep (program : Λ → Stmt K Λ) (source : K)
    (letters : Bool → List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = sweep source letters again done) (S : Stacks K) :
    TM2.step program (cfg again S) = some
      (match S source with
      | [] => stepAux done none S
      | bit :: tail => cfg again (deposit (letters bit) (Function.update S source tail))) := by
  change some (stepAux (program again) none S) = _
  rw [hProgram, sweep, stepAux_onPop]
  split
  · rfl
  · rw [stepAux_write, stepAux_jump]

private def sweepExecutionAux (program : Λ → Stmt K Λ) (source : K)
    (letters : Bool → List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = sweep source letters again done)
    (hLetters : ∀ bit lt, lt ∈ letters bit → lt.1 ≠ source)
    (bytes : List Bool) (S : Stacks K) (hS : S source = bytes) :
    EvalsToInTime (TM2.step program) (cfg again S)
      (some (stepAux done none (deposit (bytes.flatMap letters) (Function.update S source []))))
      (bytes.length + 1) := by
  induction bytes generalizing S with
  | nil =>
    have hUpdate : Function.update S source [] = S := by rw [← hS, Function.update_eq_self]
    apply oneStep
    rw [step_sweep program source letters again done hProgram S, hS]
    simp only [List.flatMap_nil, deposit, List.foldl_nil, hUpdate]
  | cons bit bytes ih =>
    let S' := deposit (letters bit) (Function.update S source bytes)
    have hS' : S' source = bytes := by
      rw [show S' = deposit (letters bit) (Function.update S source bytes) from rfl,
        deposit_other _ _ _ (hLetters bit), Function.update_self]
    have hStep : TM2.step program (cfg again S) = some (cfg again S') := by
      rw [step_sweep program source letters again done hProgram S, hS]
    have h := thenRun (oneStep hStep) (ih S' hS')
    simpa only [S', List.flatMap_cons, deposit_append, deposit_overwrite _ _ (hLetters bit),
      List.length_cons, Nat.add_comm 1] using h

/-- A sweep consumes the entire source and performs its writes in source order within
`source.length + 1` transitions. The per-bit writes must leave the source untouched. -/
def sweepExecution (program : Λ → Stmt K Λ) (source : K)
    (letters : Bool → List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = sweep source letters again done)
    (hLetters : ∀ bit lt, lt ∈ letters bit → lt.1 ≠ source) (S : Stacks K) :
    EvalsToInTime (TM2.step program) (cfg again S)
      (some (stepAux done none (deposit ((S source).flatMap letters) (Function.update S source []))))
      ((S source).length + 1) :=
  sweepExecutionAux program source letters again done hProgram hLetters (S source) S rfl

private def popQuota (source : K) : ℕ → Stmt K Λ → Stmt K Λ → Stmt K Λ
  | 0, success, _ => success
  | quota + 1, success, exhausted =>
      onPop source (fun _ => popQuota source quota success exhausted) exhausted

private theorem stepAux_popQuota (source : K) (quota : ℕ) (success exhausted : Stmt K Λ)
    (hSuccess : ∀ state S, stepAux success state S = stepAux success none S)
    (state : Option Bool) (S : Stacks K) :
    stepAux (popQuota source quota success exhausted) state S =
      if quota ≤ (S source).length then
        stepAux success none (Function.update S source ((S source).drop quota))
      else stepAux exhausted none (Function.update S source []) := by
  induction quota generalizing state S with
  | zero => simp [popQuota, hSuccess, Function.update_eq_self]
  | succ quota ih =>
    rw [popQuota, stepAux_onPop]
    cases hs : S source with
    | nil =>
      have hUpdate : Function.update S source [] = S := by rw [← hs, Function.update_eq_self]
      simp [hUpdate]
    | cons bit tail => simp [ih, Function.update_idem]

/-- Consume groups of a fixed size and write the same symbols after each full group. The
continuation runs once the source is exhausted, after discarding any short final group. -/
def divide (source : K) (quota : ℕ) (letters : List (K × Bool)) (again : Λ)
    (done : Stmt K Λ) : Stmt K Λ :=
  popQuota source quota (write letters (jump again)) done

theorem step_divide (program : Λ → Stmt K Λ) (source : K) (quota : ℕ)
    (letters : List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = divide source quota letters again done) (S : Stacks K) :
    TM2.step program (cfg again S) =
      if quota ≤ (S source).length then
        some (cfg again (deposit letters (Function.update S source ((S source).drop quota))))
      else some (stepAux done none (Function.update S source [])) := by
  change some (stepAux (program again) none S) = _
  rw [hProgram, divide, stepAux_popQuota]
  · split <;> simp [stepAux_write, stepAux_jump]
  · intro state data
    simp [stepAux_write, stepAux_jump]

private def divideExecutionAux (program : Λ → Stmt K Λ) (source : K) (quota : ℕ)
    (letters : List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = divide source quota letters again done) (hQuota : 0 < quota)
    (hLetters : ∀ lt ∈ letters, lt.1 ≠ source)
    (bytes : List Bool) (S : Stacks K) (hS : S source = bytes) :
    EvalsToInTime (TM2.step program) (cfg again S)
      (some (stepAux done none (deposit (List.replicate (bytes.length / quota) letters).flatten
        (Function.update S source [])))) (bytes.length / quota + 1) := by
  by_cases hFull : quota ≤ bytes.length
  · let rest := bytes.drop quota
    let S' := deposit letters (Function.update S source rest)
    have hS' : S' source = rest := by
      rw [show S' = deposit letters (Function.update S source rest) from rfl,
        deposit_other _ _ _ hLetters, Function.update_self]
    have hStep : TM2.step program (cfg again S) = some (cfg again S') := by
      rw [step_divide program source quota letters again done hProgram S, hS, if_pos hFull]
    have hTail := divideExecutionAux program source quota letters again done hProgram hQuota
      hLetters rest S' hS'
    have h := thenRun (oneStep hStep) hTail
    have hLen : rest.length + quota = bytes.length := by
      simp only [rest, List.length_drop]
      exact Nat.sub_add_cancel hFull
    have hDiv : rest.length / quota + 1 = bytes.length / quota := by
      rw [← hLen, Nat.add_div_right _ hQuota]
    simp only [← hDiv, List.replicate_succ, List.flatten_cons, deposit_append, ←
      deposit_overwrite letters source hLetters S rest []]
    simpa only [Nat.add_comm 1, S'] using h
  · have hDiv : bytes.length / quota = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hFull)
    rw [hDiv]
    apply oneStep
    rw [step_divide program source quota letters again done hProgram S, hS, if_neg hFull]
    rfl
termination_by bytes.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- A fixed-quota loop takes one transition per complete group and one final transition. -/
def divideExecution (program : Λ → Stmt K Λ) (source : K) (quota : ℕ)
    (letters : List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = divide source quota letters again done) (hQuota : 0 < quota)
    (hLetters : ∀ lt ∈ letters, lt.1 ≠ source) (S : Stacks K) :
    EvalsToInTime (TM2.step program) (cfg again S)
      (some (stepAux done none (deposit (List.replicate ((S source).length / quota) letters).flatten
        (Function.update S source [])))) ((S source).length / quota + 1) :=
  divideExecutionAux program source quota letters again done hProgram hQuota hLetters (S source) S rfl

/-- Read the initial unary field, including its false delimiter, then run the continuation. -/
def scanUnaryWithDefault (source : K) (letters : List (K × Bool)) (again : Λ) (done exhausted : Stmt K Λ) :
    Stmt K Λ :=
  onPop source (fun bit => if bit then write letters (jump again) else done) exhausted

theorem step_scanUnaryWithDefault_true (program : Λ → Stmt K Λ) (source : K)
    (letters : List (K × Bool)) (again : Λ) (done exhausted : Stmt K Λ)
    (hProgram : program again = scanUnaryWithDefault source letters again done exhausted)
    (S : Stacks K) (tail : List Bool) (hSource : S source = true :: tail) :
    TM2.step program (cfg again S) =
      some (cfg again (deposit letters (Function.update S source tail))) := by
  change some (stepAux (program again) none S) = _
  simp [hProgram, scanUnaryWithDefault, stepAux_onPop, hSource, stepAux_write, stepAux_jump]

theorem step_scanUnaryWithDefault_false (program : Λ → Stmt K Λ) (source : K)
    (letters : List (K × Bool)) (again : Λ) (done exhausted : Stmt K Λ)
    (hProgram : program again = scanUnaryWithDefault source letters again done exhausted)
    (S : Stacks K) (tail : List Bool) (hSource : S source = false :: tail) :
    TM2.step program (cfg again S) =
      some (stepAux done (some false) (Function.update S source tail)) := by
  change some (stepAux (program again) none S) = _
  simp [hProgram, scanUnaryWithDefault, stepAux_onPop, hSource]

/-- A terminated unary field of length `n` is processed in `n+1` transitions, with one
copy of the fixed writes for each true symbol. -/
def scanUnaryWithDefaultExecution (program : Λ → Stmt K Λ) (source : K)
    (letters : List (K × Bool)) (again : Λ) (done exhausted : Stmt K Λ)
    (hProgram : program again = scanUnaryWithDefault source letters again done exhausted)
    (hLetters : ∀ lt ∈ letters, lt.1 ≠ source) (S : Stacks K)
    (n : ℕ) (tail : List Bool) (hSource : S source = List.replicate n true ++ false :: tail) :
    EvalsToInTime (TM2.step program) (cfg again S)
      (some (stepAux done (some false) (deposit (List.replicate n letters).flatten
        (Function.update S source tail)))) (n + 1) := by
  induction n generalizing S with
  | zero =>
    change S source = false :: tail at hSource
    exact oneStep (step_scanUnaryWithDefault_false program source letters again done exhausted hProgram S tail hSource)
  | succ n ih =>
    let rest := List.replicate n true ++ false :: tail
    let S' := deposit letters (Function.update S source rest)
    have hStep : TM2.step program (cfg again S) = some (cfg again S') :=
      step_scanUnaryWithDefault_true program source letters again done exhausted hProgram S rest hSource
    have hS' : S' source = rest := by
      rw [show S' = deposit letters (Function.update S source rest) from rfl,
        deposit_other _ _ _ hLetters, Function.update_self]
    have h := thenRun (oneStep hStep) (ih S' hS')
    simp only [List.replicate_succ, List.flatten_cons, deposit_append,
      ← deposit_overwrite letters source hLetters S rest tail]
    simpa only [Nat.add_comm 1, S'] using h


/-- A unary scan whose delimiter and empty-input continuations agree. -/
def scanUnary (source : K) (letters : List (K × Bool)) (again : Λ)
    (done : Stmt K Λ) : Stmt K Λ :=
  scanUnaryWithDefault source letters again done done

theorem step_scanUnary_true (program : Λ → Stmt K Λ) (source : K)
    (letters : List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = scanUnary source letters again done)
    (S : Stacks K) (tail : List Bool) (hSource : S source = true :: tail) :
    TM2.step program (cfg again S) =
      some (cfg again (deposit letters (Function.update S source tail))) :=
  step_scanUnaryWithDefault_true program source letters again done done hProgram S tail hSource

theorem step_scanUnary_false (program : Λ → Stmt K Λ) (source : K)
    (letters : List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = scanUnary source letters again done)
    (S : Stacks K) (tail : List Bool) (hSource : S source = false :: tail) :
    TM2.step program (cfg again S) =
      some (stepAux done (some false) (Function.update S source tail)) :=
  step_scanUnaryWithDefault_false program source letters again done done hProgram S tail hSource

/-- A terminated unary field is processed in one transition per true symbol and one for
the delimiter. -/
def scanUnaryExecution (program : Λ → Stmt K Λ) (source : K)
    (letters : List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = scanUnary source letters again done)
    (hLetters : ∀ lt ∈ letters, lt.1 ≠ source) (S : Stacks K)
    (n : ℕ) (tail : List Bool) (hSource : S source = List.replicate n true ++ false :: tail) :
    EvalsToInTime (TM2.step program) (cfg again S)
      (some (stepAux done (some false) (deposit (List.replicate n letters).flatten
        (Function.update S source tail)))) (n + 1) :=
  scanUnaryWithDefaultExecution program source letters again done done hProgram hLetters S n tail
    hSource

/-- Consume a unary field, advancing the control label for each true symbol. -/
def countUnary {R : Type w} (source : K) (label : R → Λ) (advance : R → R)
    (done exhausted : R → Stmt K Λ) (state : R) : Stmt K Λ :=
  onPop source (fun bit => if bit then jump (label (advance state)) else done state)
    (exhausted state)

/-- Reading a terminated unary field of length `n` applies the control update `n` times and
takes `n+1` transitions, including the delimiter. -/
def countUnaryExecution {R : Type w} (program : Λ → Stmt K Λ) (source : K)
    (label : R → Λ) (advance : R → R) (done exhausted : R → Stmt K Λ)
    (hProgram : ∀ r, program (label r) = countUnary source label advance done exhausted r)
    (state : R) (S : Stacks K) (n : ℕ) (tail : List Bool)
    (hSource : S source = List.replicate n true ++ false :: tail) :
    EvalsToInTime (TM2.step program) (cfg (label state) S)
      (some (stepAux (done (advance^[n] state)) (some false) (Function.update S source tail)))
      (n + 1) := by
  induction n generalizing state S with
  | zero =>
    apply oneStep
    change some (stepAux (program (label state)) none S) = _
    simp [hProgram, countUnary, stepAux_onPop, hSource]
  | succ n ih =>
    let rest := List.replicate n true ++ false :: tail
    let S' := Function.update S source rest
    have hStep : TM2.step program (cfg (label state) S) =
        some (cfg (label (advance state)) S') := by
      change some (stepAux (program (label state)) none S) = _
      have hCons : S source = true :: rest := hSource
      simp [hProgram, countUnary, stepAux_onPop, hCons, stepAux_jump, S']
    have hTail := ih (advance state) S' (by simp [S', rest])
    simpa only [S', Function.iterate_succ_apply, Function.update_idem, Nat.add_comm 1] using
      thenRun (oneStep hStep) hTail

end QSampVerif.Steane.UnaryTM2
