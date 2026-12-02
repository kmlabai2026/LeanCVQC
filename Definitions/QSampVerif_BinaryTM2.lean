import Definitions.QSampVerif_UnaryTM2

set_option autoImplicit false

namespace QSampVerif.BinaryTM2

open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2

/-- Interpret a stack as a little-endian binary integer. -/
def value : List Bool → ℕ
  | [] => 0
  | bit :: bits => bit.toNat + 2 * value bits

theorem value_lt (bits : List Bool) : value bits < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons b bits ih =>
    rw [value, List.length_cons, pow_succ]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem eq_of_length_eq_value_eq {xs ys : List Bool} (hLength : xs.length = ys.length)
    (hValue : value xs = value ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hLength
    | cons y ys =>
      have hTail : xs.length = ys.length := by simpa using hLength
      cases x <;> cases y <;> simp only [value, Bool.toNat_false, Bool.toNat_true] at hValue
      · rw [ih hTail (by omega)]
      · omega
      · omega
      · rw [ih hTail (by omega)]

/-- The low bit of a binary subtraction with an incoming borrow. -/
def diff (borrow x y : Bool) : Bool := xor (xor x y) borrow

/-- The next borrow after subtracting the current digits and the incoming borrow. -/
def nextBorrow (borrow x y : Bool) : Bool := (!x && (y || borrow)) || (y && borrow)

private theorem diff_value (borrow x y : Bool) :
    (diff borrow x y).toNat + y.toNat + borrow.toNat =
      x.toNat + 2 * (nextBorrow borrow x y).toNat := by
  cases borrow <;> cases x <;> cases y <;> decide

/-- Subtract equal-width binary words, returning low bits and the final borrow. -/
def subtract : List Bool → List Bool → Bool → List Bool × Bool
  | x :: xs, y :: ys, borrow =>
    let r := subtract xs ys (nextBorrow borrow x y)
    (diff borrow x y :: r.1, r.2)
  | _, _, borrow => ([], borrow)

theorem subtract_length {xs ys : List Bool} (h : xs.length = ys.length) (borrow : Bool) :
    (subtract xs ys borrow).1.length = xs.length := by
  induction xs generalizing ys borrow with
  | nil => cases ys <;> simp_all [subtract]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have hLength : xs.length = ys.length := by simpa using h
      simpa only [subtract, List.length_cons] using
        congrArg Nat.succ (ih hLength (nextBorrow borrow x y))

theorem subtract_value {xs ys : List Bool} (h : xs.length = ys.length) (borrow : Bool) :
    value (subtract xs ys borrow).1 + value ys + borrow.toNat =
      value xs + 2 ^ xs.length * (subtract xs ys borrow).2.toNat := by
  induction xs generalizing ys borrow with
  | nil =>
    cases ys with
    | nil => simp [subtract, value]
    | cons => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have hLength : xs.length = ys.length := by simpa using h
      have hTail := ih hLength (nextBorrow borrow x y)
      have hLow := diff_value borrow x y
      simp only [subtract, value, List.length_cons, pow_succ]
      rw [Nat.mul_right_comm]
      omega

theorem subtract_noBorrow_iff {xs ys : List Bool} (h : xs.length = ys.length) (borrow : Bool) :
    (subtract xs ys borrow).2 = false ↔ value ys + borrow.toNat ≤ value xs := by
  have hEq := subtract_value h borrow
  have hBound := value_lt (subtract xs ys borrow).1
  rw [subtract_length h] at hBound
  cases hb : (subtract xs ys borrow).2
  · have hLe : value ys + borrow.toNat ≤ value xs := by
      simp only [hb, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hEq
      omega
    simp [hLe]
  · have hLt : value xs < value ys + borrow.toNat := by
      simp only [hb, Bool.toNat_true, Nat.mul_one] at hEq
      omega
    simp [Nat.not_le.mpr hLt]

theorem subtract_value_of_noBorrow {xs ys : List Bool} (h : xs.length = ys.length)
    (borrow : Bool) (hBorrow : (subtract xs ys borrow).2 = false) :
    value (subtract xs ys borrow).1 = value xs - value ys - borrow.toNat := by
  have hEq := subtract_value h borrow
  simp only [hBorrow, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hEq
  omega

variable {K Λ : Type} [DecidableEq K]

private def writes (saveLeft saveRight output : K) (x y bit : Bool) : List (K × Bool) :=
  [(saveLeft, x), (saveRight, y), (output, bit)]

/-- One step of subtraction reads both operands and writes the original digits and the
difference to scratch stacks. The borrow is encoded by the next program label. -/
def subtractLoop (left right saveLeft saveRight output : K) (again : Bool → Λ)
    (done : Bool → Stmt K Λ) (borrow : Bool) : Stmt K Λ :=
  onPop left (fun x => onPop right (fun y =>
    write (writes saveLeft saveRight output x y (diff borrow x y))
      (jump (again (nextBorrow borrow x y)))) (done borrow)) (done borrow)

/-- Clear the two consumed operand stacks. -/
def clearInputs (S : Stacks K) (left right : K) : Stacks K :=
  Function.update (Function.update S left []) right []

private theorem overwrite_deposit (letters : List (K × Bool)) (s : K) (v : List Bool)
    (S : Stacks K) (hLetters : ∀ lt ∈ letters, lt.1 ≠ s) :
    Function.update (deposit letters S) s v = deposit letters (Function.update S s v) := by
  funext k
  by_cases h : k = s
  · subst k
    rw [Function.update_self, deposit_other letters _ _ hLetters, Function.update_self]
  · simp [deposit_apply, h]

private theorem clear_update (S : Stacks K) (left right : K) (x y : List Bool) :
    clearInputs (Function.update (Function.update S left x) right y) left right =
      clearInputs S left right := by
  funext k
  by_cases hr : k = right
  · simp [clearInputs, hr]
  · by_cases hl : k = left
    · subst k
      simp [clearInputs, hr]
    · simp [clearInputs, hr, hl]

/-- The write trace, in read order. Since each destination is a stack, its final
prefix is the reverse of the corresponding list of operand or result digits. -/
def subtractWrites (saveLeft saveRight output : K) (xs ys : List Bool) (borrow : Bool) :
    List (K × Bool) :=
  (xs.zip (ys.zip (subtract xs ys borrow).1)).flatMap
    (fun (x, y, bit) => writes saveLeft saveRight output x y bit)

omit [DecidableEq K] in
private theorem subtractWrites_cons (saveLeft saveRight output : K) (x y : Bool)
    (xs ys : List Bool) (borrow : Bool) :
    subtractWrites saveLeft saveRight output (x :: xs) (y :: ys) borrow =
      writes saveLeft saveRight output x y (diff borrow x y) ++
        subtractWrites saveLeft saveRight output xs ys (nextBorrow borrow x y) := by
  simp only [subtractWrites, subtract, List.zip_cons_cons, List.flatMap_cons]

omit [DecidableEq K] in
private theorem writes_avoid (saveLeft saveRight output source : K)
    (hL : saveLeft ≠ source) (hR : saveRight ≠ source) (hO : output ≠ source)
    (x y bit : Bool) :
    ∀ lt ∈ writes saveLeft saveRight output x y bit, lt.1 ≠ source := by
  intro lt h
  simp [writes] at h
  rcases h with rfl | rfl | rfl
  exacts [hL, hR, hO]

private def subtractExecutionAux (program : Λ → Stmt K Λ)
    (left right saveLeft saveRight output : K) (again : Bool → Λ) (done : Bool → Stmt K Λ)
    (hProgram : ∀ b, program (again b) = subtractLoop left right saveLeft saveRight output again done b)
    (hLR : left ≠ right)
    (hLL : saveLeft ≠ left) (hRL : saveRight ≠ left) (hOL : output ≠ left)
    (hLR' : saveLeft ≠ right) (hRR : saveRight ≠ right) (hOR : output ≠ right)
    (xs ys : List Bool) (hLength : xs.length = ys.length) (borrow : Bool)
    (S : Stacks K) (hLeft : S left = xs) (hRight : S right = ys) :
    EvalsToInTime (TM2.step program) (cfg (again borrow) S)
      (some (stepAux (done (subtract xs ys borrow).2) none
        (deposit (subtractWrites saveLeft saveRight output xs ys borrow)
          (clearInputs S left right)))) (xs.length + 1) := by
  induction xs generalizing ys borrow S with
  | nil =>
    cases ys with
    | cons => simp at hLength
    | nil =>
      apply oneStep
      change some (stepAux (program (again borrow)) none S) = _
      rw [hProgram, subtractLoop, stepAux_onPop, hLeft]
      simp only [subtract, subtractWrites, List.zip_nil_left, List.flatMap_nil, deposit, List.foldl_nil]
      have hClear : clearInputs S left right = S := by
        have hL : Function.update S left [] = S := by rw [← hLeft, Function.update_eq_self]
        rw [clearInputs, hL, ← hRight, Function.update_eq_self]
      rw [hClear]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hLength
    | cons y ys =>
      have hLength' : xs.length = ys.length := by simpa using hLength
      let letters := writes saveLeft saveRight output x y (diff borrow x y)
      let S' := deposit letters (Function.update (Function.update S left xs) right ys)
      have hAvoidLeft := writes_avoid saveLeft saveRight output left hLL hRL hOL x y (diff borrow x y)
      have hAvoidRight := writes_avoid saveLeft saveRight output right hLR' hRR hOR x y (diff borrow x y)
      have hLeft' : S' left = xs := by
        dsimp only [S']
        rw [deposit_other letters _ _ hAvoidLeft, Function.update_of_ne hLR, Function.update_self]
      have hRight' : S' right = ys := by
        dsimp only [S']
        rw [deposit_other letters _ _ hAvoidRight, Function.update_self]
      have hRun : TM2.step program (cfg (again borrow) S) =
          some (cfg (again (nextBorrow borrow x y)) S') := by
        change some (stepAux (program (again borrow)) none S) = _
        rw [hProgram, subtractLoop, stepAux_onPop, hLeft]
        change some (stepAux (onPop right (fun y =>
          write (writes saveLeft saveRight output x y (diff borrow x y))
            (jump (again (nextBorrow borrow x y)))) (done borrow)) (some x)
          (Function.update S left xs)) = _
        rw [stepAux_onPop, Function.update_of_ne hLR.symm, hRight]
        change some (stepAux (write letters (jump (again (nextBorrow borrow x y))))
          (some y) (Function.update (Function.update S left xs) right ys)) = _
        rw [stepAux_write, stepAux_jump]
      have hTail := ih ys hLength' (nextBorrow borrow x y) S' hLeft' hRight'
      have hClear : clearInputs S' left right = deposit letters (clearInputs S left right) := by
        dsimp only [S', clearInputs]
        rw [overwrite_deposit letters left _ _ hAvoidLeft,
          overwrite_deposit letters right _ _ hAvoidRight]
        exact congrArg (deposit letters) (clear_update S left right xs ys)
      have hExec := thenRun (oneStep hRun) hTail
      rw [hClear, ← deposit_append] at hExec
      simpa only [letters, subtractWrites, subtract, List.zip_cons_cons, List.flatMap_cons,
        List.length_cons, Nat.add_comm 1] using hExec

/-- A subtraction pass on equal-length operand stacks uses one step per digit and
one final branch on the borrow. The scratch destinations may retain arbitrary tails. -/
def subtractExecution (program : Λ → Stmt K Λ)
    (left right saveLeft saveRight output : K) (again : Bool → Λ) (done : Bool → Stmt K Λ)
    (hProgram : ∀ b, program (again b) = subtractLoop left right saveLeft saveRight output again done b)
    (hLR : left ≠ right)
    (hLL : saveLeft ≠ left) (hRL : saveRight ≠ left) (hOL : output ≠ left)
    (hLR' : saveLeft ≠ right) (hRR : saveRight ≠ right) (hOR : output ≠ right)
    (borrow : Bool) (S : Stacks K) (hLength : (S left).length = (S right).length) :
    EvalsToInTime (TM2.step program) (cfg (again borrow) S)
      (some (stepAux (done (subtract (S left) (S right) borrow).2) none
        (deposit (subtractWrites saveLeft saveRight output (S left) (S right) borrow)
          (clearInputs S left right)))) ((S left).length + 1) :=
  subtractExecutionAux program left right saveLeft saveRight output again done hProgram hLR
    hLL hRL hOL hLR' hRR hOR (S left) (S right) hLength borrow S rfl rfl

/-- The written digits of one of the three subtraction destinations. -/
theorem subtractWrites_filter (saveLeft saveRight output : K)
    (hLR : saveLeft ≠ saveRight) (hLO : saveLeft ≠ output) (hRO : saveRight ≠ output)
    (xs ys : List Bool) (hLength : xs.length = ys.length) (borrow : Bool) (k : K) :
    ((subtractWrites saveLeft saveRight output xs ys borrow).filterMap
      (fun (target, bit) => if target = k then some bit else none)) =
      if k = saveLeft then xs else if k = saveRight then ys else if k = output then
        (subtract xs ys borrow).1 else [] := by
  induction xs generalizing ys borrow with
  | nil => cases ys <;> simp_all [subtractWrites, subtract]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hLength
    | cons y ys =>
      have hTail : xs.length = ys.length := by simpa using hLength
      rw [subtractWrites_cons, List.filterMap_append, ih ys hTail]
      simp only [subtract]
      by_cases hL : k = saveLeft
      · subst k
        simp [writes, hLR.symm, hLO.symm]
      · by_cases hR : k = saveRight
        · subst k
          simp [writes, hLR, hLR.symm, hRO.symm]
        · by_cases hO : k = output
          · subst k
            simp [writes, hLO, hLO.symm, hRO, hRO.symm]
          · simp [writes, hL, Ne.symm hL, hR, Ne.symm hR, hO, Ne.symm hO]

/-- A byte transfer reverses its source onto the destination stack. -/
def transferExecution (program : Λ → Stmt K Λ) (source target : K)
    (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = sweep source (fun bit => [(target, bit)]) again done)
    (hNe : target ≠ source) (S : Stacks K) :
    EvalsToInTime (TM2.step program) (cfg again S)
      (some (stepAux done none (Function.update (Function.update S source []) target
        ((S source).reverse ++ S target)))) ((S source).length + 1) := by
  have hExec := sweepExecution program source (fun bit => [(target, bit)]) again done
    hProgram (by simpa using hNe) S
  convert hExec using 4
  funext k
  rw [deposit_flatMap_apply]
  by_cases hk : target = k
  · subst k
    simp [hNe]
  · have hEmpty : ((S source).flatMap fun _ => ([] : List Bool)) = [] :=
      List.flatMap_eq_nil_iff.mpr (by simp)
    simp [hk, Ne.symm hk, hEmpty]

/-- Discard all source bits before executing a continuation. -/
def discardExecution (program : Λ → Stmt K Λ) (source : K)
    (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = sweep source (fun _ => []) again done) (S : Stacks K) :
    EvalsToInTime (TM2.step program) (cfg again S)
      (some (stepAux done none (Function.update S source []))) ((S source).length + 1) := by
  have hEmpty : ((S source).flatMap fun _ => ([] : List (K × Bool))) = [] :=
    List.flatMap_eq_nil_iff.mpr (by simp)
  simpa [hEmpty, deposit] using sweepExecution program source (fun _ => []) again done
    hProgram (by simp) S

end QSampVerif.BinaryTM2
