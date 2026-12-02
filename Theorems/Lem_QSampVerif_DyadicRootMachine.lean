import Definitions.Def_QAlgorithms_ClassicalStringComputability
import Definitions.QSampVerif_BinaryTM2
import Theorems.Lem_QSampVerif_DyadicRootRecurrence
import Theorems.Lem_QSampVerif_TicketIntervals

set_option autoImplicit false

namespace QSampVerif.DyadicTickets

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2

private structure Words where
  root : List Bool
  remainder : List Bool
  digits : List Bool

private def firstWords : Words := ⟨[true, false], [true, false], [true]⟩

private def Words.step (s : Words) : Words :=
  let (d, b) := subtract s.remainder s.root true
  ⟨(!b) :: (s.root ++ [false]), (!b) :: (!b) :: (if b then s.remainder else d), (!b) :: s.digits⟩

private def Words.numeric (s : Words) : RootState := ⟨value s.root, value s.remainder⟩

private theorem value_append_zero (xs : List Bool) : value (xs ++ [false]) = value xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [value, ih]

private theorem Words.step_numeric (s : Words) (h : s.remainder.length = s.root.length) :
    s.step.numeric = s.numeric.step := by
  have hBorrow := subtract_noBorrow_iff h true
  have hNoBorrow : (subtract s.remainder s.root true).2 = false ↔
      value s.root < value s.remainder := by
    simpa [Nat.succ_le_iff, Bool.toNat] using hBorrow
  cases hb : (subtract s.remainder s.root true).2 with
  | false =>
    have hlo := hNoBorrow.mp hb
    have hVal := subtract_value_of_noBorrow h true hb
    simp [Words.step, Words.numeric, RootState.step, hb, hlo, value, hVal, value_append_zero]
    omega
  | true =>
    have hNo : ¬ value s.root < value s.remainder := fun h => by
      have := hNoBorrow.mpr h
      simp_all
    simp [Words.step, Words.numeric, RootState.step, hb, hNo, value, value_append_zero]
    omega

private theorem Words.step_width (s : Words) (h : s.remainder.length = s.root.length) :
    s.step.root.length = s.root.length + 2 ∧
      s.step.remainder.length = s.root.length + 2 ∧
      s.step.digits.length = s.digits.length + 1 := by
  have hDiff := subtract_length h true
  cases hb : (subtract s.remainder s.root true).2 <;>
    simp [Words.step, hb, hDiff, h, Nat.add_assoc]

private theorem Words.step_digits (s : Words) (h : value s.digits = value s.root) :
    value s.step.digits = value s.step.root := by
  simp [Words.step, value, value_append_zero, h]

private def afterWords (n : ℕ) := (Words.step^[n]) firstWords

private theorem afterWords_invariant (n : ℕ) :
    (afterWords n).numeric = rootPrefix n ∧
      (afterWords n).remainder.length = (afterWords n).root.length ∧
      (afterWords n).digits.length = n + 1 ∧
      value (afterWords n).digits = (afterWords n).numeric.root := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hValue, hWidth, hDigits, hDigitsValue⟩ := ih
    have hStep : afterWords (n + 1) = (afterWords n).step := Function.iterate_succ_apply' ..
    have hNext := (afterWords n).step_width hWidth
    rw [hStep, rootPrefix, (afterWords n).step_numeric hWidth, hValue]
    exact ⟨rfl, hNext.2.1.trans hNext.1.symm, hNext.2.2.trans (by omega),
      by
        rw [← hValue, ← (afterWords n).step_numeric hWidth]
        exact (afterWords n).step_digits hDigitsValue⟩

/-- The comparator and stack arithmetic interpret their little-endian inputs identically. -/
theorem thresholdNumber_eq_value (xs : List Bool) : thresholdNumber xs = value xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [thresholdNumber, value, ih]

private theorem afterWords_digits (n : ℕ) :
    (afterWords n).digits = thresholdBits (n + 1) (powerInverseSqrtTwoFloor (n + 1)) := by
  obtain ⟨hValue, _, hLength, hDigits⟩ := afterWords_invariant n
  rw [hValue] at hDigits
  apply eq_of_length_eq_value_eq (hLength.trans (thresholdBits_length _ _).symm)
  rw [← thresholdNumber_eq_value (thresholdBits _ _), thresholdNumber_thresholdBits]
  · exact hDigits
  · exact (rootPrefix_bounds n).1

private inductive Stack where
  | input | root | remainder | output | rootRev | remainderRev | diffRev
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .root, .remainder, .output, .rootRev, .remainderRev, .diffRev}
  complete s := by cases s <;> decide

private inductive Label where
  | main | loop | subtract (borrow : Bool) | restoreRoot (borrow : Bool)
  | restoreRemainder (borrow : Bool) | discardRemainder (borrow : Bool)
  | finishRoot | finishRemainder
  deriving DecidableEq

private instance : Fintype Label where
  elems := {.main, .loop, .subtract false, .subtract true, .restoreRoot false,
    .restoreRoot true, .restoreRemainder false, .restoreRemainder true,
    .discardRemainder false, .discardRemainder true, .finishRoot, .finishRemainder}
  complete l := by cases l <;> first | decide | rename_i b; cases b <;> decide

private def savedRemainder (borrow : Bool) : Stack :=
  if borrow then .remainderRev else .diffRev

private def leftover (borrow : Bool) : Stack :=
  if borrow then .diffRev else .remainderRev

private def initialWrites : List (Stack × Bool) :=
  [(.root, false), (.root, true), (.remainder, false), (.remainder, true), (.output, true)]

private def rootWrites (borrow : Bool) : List (Stack × Bool) :=
  [(.root, !borrow), (.output, !borrow)]

private def remainderWrites (borrow : Bool) : List (Stack × Bool) :=
  [(.remainder, !borrow), (.remainder, !borrow)]

private def program : Label → Stmt Stack Label
  | .main => onPop .input (fun _ => write initialWrites (jump .loop)) .halt
  | .loop => onPop .input (fun _ => jump (.subtract true)) (jump .finishRoot)
  | .subtract b => subtractLoop .remainder .root .remainderRev .rootRev .diffRev
      .subtract (fun b => write [(.root, false)] (jump (.restoreRoot b))) b
  | .restoreRoot b => sweep .rootRev (fun bit => [(.root, bit)]) (.restoreRoot b)
      (write (rootWrites b) (jump (.restoreRemainder b)))
  | .restoreRemainder b => sweep (savedRemainder b) (fun bit => [(.remainder, bit)])
      (.restoreRemainder b) (write (remainderWrites b) (jump (.discardRemainder b)))
  | .discardRemainder b => sweep (leftover b) (fun _ => []) (.discardRemainder b) (jump .loop)
  | .finishRoot => sweep .root (fun _ => []) .finishRoot (jump .finishRemainder)
  | .finishRemainder => sweep .remainder (fun _ => []) .finishRemainder .halt

private abbrev Config := Cfg Stack Label
private abbrev Run (a b : Config) (t : ℕ) := EvalsToInTime (TM2.step program) a (some b) t

private def store (input root remainder digits rootRev remainderRev diffRev : List Bool) :
    Stacks Stack
  | .input => input
  | .root => root
  | .remainder => remainder
  | .output => digits
  | .rootRev => rootRev
  | .remainderRev => remainderRev
  | .diffRev => diffRev

private def live (input : List Bool) (s : Words) : Stacks Stack :=
  store input s.root s.remainder s.digits [] [] []

private def finish (digits : List Bool) : Config := ⟨none, none, store [] [] [] digits [] [] []⟩

private def initial (input : List Bool) : Config := cfg .main (store input [] [] [] [] [] [])

private def enter (bit : Bool) (input : List Bool) :
    Run (initial (bit :: input)) (cfg .loop (live input firstWords)) 1 := by
  apply oneStep
  change some (stepAux (program .main) none _) = _
  rw [program, stepAux_onPop]
  change some (stepAux (write initialWrites (jump Label.loop)) (some bit) _) = _
  rw [stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> rfl

private def enterIteration (bit : Bool) (input : List Bool) (s : Words) :
    Run (cfg .loop (live (bit :: input) s)) (cfg (.subtract true) (live input s)) 1 := by
  apply oneStep
  change some (stepAux (program .loop) none _) = _
  rw [program, stepAux_onPop]
  change some (stepAux (jump (Label.subtract true)) (some bit) _) = _
  rw [stepAux_jump]
  congr 2
  funext k
  cases k <;> rfl

private def scratchAfterSubtract (input : List Bool) (s : Words) : Stacks Stack :=
  store input [false] [] s.digits s.root.reverse s.remainder.reverse
    (subtract s.remainder s.root true).1.reverse

private def runSubtract (input : List Bool) (s : Words) (h : s.remainder.length = s.root.length) :
    Run (cfg (.subtract true) (live input s))
      (cfg (.restoreRoot (subtract s.remainder s.root true).2) (scratchAfterSubtract input s))
      (s.root.length + 1) := by
  let S := live input s
  let d := subtract s.remainder s.root true
  have hRun := subtractExecution program Stack.remainder Stack.root
    Stack.remainderRev Stack.rootRev Stack.diffRev Label.subtract
    (fun b => write [(.root, false)] (jump (.restoreRoot b))) (fun _ => rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    true S h
  have hStore :
      deposit (subtractWrites Stack.remainderRev Stack.rootRev Stack.diffRev s.remainder s.root true)
        (clearInputs S .remainder .root) =
      store input [] [] s.digits s.root.reverse s.remainder.reverse d.1.reverse := by
    funext k
    rw [deposit_apply, subtractWrites_filter _ _ _ (by decide) (by decide) (by decide) _ _ h]
    cases k <;> simp [S, live, store, clearInputs, d]
  change Run _ (stepAux (write [(.root, false)] (jump (.restoreRoot d.2))) none
    (deposit (subtractWrites Stack.remainderRev Stack.rootRev Stack.diffRev s.remainder s.root true)
      (clearInputs S .remainder .root))) (s.remainder.length + 1) at hRun
  rw [hStore, stepAux_write, stepAux_jump] at hRun
  have hOut : deposit [(Stack.root, false)]
      (store input [] [] s.digits s.root.reverse s.remainder.reverse d.1.reverse) =
      scratchAfterSubtract input s := by
    funext k
    cases k <;> rfl
  rwa [hOut, h] at hRun

private def rootAfterRestore (input : List Bool) (s : Words) (borrow : Bool) (d : List Bool) :
    Stacks Stack :=
  store input ((!borrow) :: (s.root ++ [false])) [] ((!borrow) :: s.digits)
    [] s.remainder.reverse d.reverse

private def runRestoreRoot (input : List Bool) (s : Words) (b : Bool) (d : List Bool) :
    Run (cfg (.restoreRoot b) (store input [false] [] s.digits s.root.reverse s.remainder.reverse
      d.reverse)) (cfg (.restoreRemainder b) (rootAfterRestore input s b d)) (s.root.length + 1) := by
  let S := store input [false] [] s.digits s.root.reverse s.remainder.reverse d.reverse
  have hRun := transferExecution program Stack.rootRev Stack.root (.restoreRoot b)
    (write (rootWrites b) (jump (.restoreRemainder b))) rfl (by decide) S
  have hStore : Function.update (Function.update S .rootRev []) .root
      ((S .rootRev).reverse ++ S .root) =
      store input (s.root ++ [false]) [] s.digits [] s.remainder.reverse d.reverse := by
    funext k
    cases k <;> simp [S, store]
  rw [hStore, stepAux_write, stepAux_jump] at hRun
  have hOut : deposit (rootWrites b) (store input (s.root ++ [false]) [] s.digits
      [] s.remainder.reverse d.reverse) = rootAfterRestore input s b d := by
    funext k
    cases k <;> rfl
  rw [hOut] at hRun
  simpa [S, store] using hRun

private def remainderAfterRestore (input : List Bool) (s : Words) (b : Bool) (d : List Bool) :
    Stacks Stack :=
  let r := (!b) :: (!b) :: (if b then s.remainder else d)
  store input ((!b) :: (s.root ++ [false])) r ((!b) :: s.digits) []
    (if b then [] else s.remainder.reverse) (if b then d.reverse else [])

private def runRestoreRemainder (input : List Bool) (s : Words) (b : Bool) (d : List Bool)
    (hR : s.remainder.length = s.root.length) (hD : d.length = s.remainder.length) :
    Run (cfg (.restoreRemainder b) (rootAfterRestore input s b d))
      (cfg (.discardRemainder b) (remainderAfterRestore input s b d)) (s.root.length + 1) := by
  let S := rootAfterRestore input s b d
  have hRun := transferExecution program (savedRemainder b) Stack.remainder (.restoreRemainder b)
    (write (remainderWrites b) (jump (.discardRemainder b))) rfl
    (by cases b <;> decide) S
  rw [stepAux_write, stepAux_jump] at hRun
  have hOut : deposit (remainderWrites b)
      (Function.update (Function.update S (savedRemainder b) []) .remainder
        ((S (savedRemainder b)).reverse ++ S .remainder)) =
      remainderAfterRestore input s b d := by
    funext k
    cases b <;> cases k <;>
      simp [S, rootAfterRestore, remainderAfterRestore, savedRemainder, remainderWrites, store,
        deposit]
  rw [hOut] at hRun
  cases b <;> simpa [S, rootAfterRestore, store, savedRemainder, hR, hD] using hRun

private def runDiscardRemainder (input : List Bool) (s : Words) (b : Bool) (d : List Bool)
    (hR : s.remainder.length = s.root.length) (hD : d.length = s.remainder.length) :
    Run (cfg (.discardRemainder b) (remainderAfterRestore input s b d))
      (cfg .loop (store input ((!b) :: (s.root ++ [false]))
        ((!b) :: (!b) :: (if b then s.remainder else d)) ((!b) :: s.digits) [] [] []))
      (s.root.length + 1) := by
  let S := remainderAfterRestore input s b d
  have hRun := discardExecution program (leftover b) (.discardRemainder b) (jump .loop) rfl S
  rw [stepAux_jump] at hRun
  have hOut : Function.update S (leftover b) [] =
      store input ((!b) :: (s.root ++ [false])) ((!b) :: (!b) :: (if b then s.remainder else d))
        ((!b) :: s.digits) [] [] [] := by
    funext k
    cases b <;> cases k <;> rfl
  rw [hOut] at hRun
  cases b <;>
    simpa [S, remainderAfterRestore, store, leftover, hR, hD] using hRun

private def iterationRun (bit : Bool) (input : List Bool) (s : Words)
    (h : s.remainder.length = s.root.length) :
    Run (cfg .loop (live (bit :: input) s)) (cfg .loop (live input s.step))
      (4 * (s.root.length + 1) + 1) := by
  let d := subtract s.remainder s.root true
  have hLen := subtract_length h true
  have hRun := thenRun (enterIteration bit input s)
    (thenRun (runSubtract input s h)
      (thenRun (runRestoreRoot input s d.2 d.1)
        (thenRun (runRestoreRemainder input s d.2 d.1 h hLen)
          (runDiscardRemainder input s d.2 d.1 h hLen))))
  change Run _ (cfg .loop (live input s.step)) _ at hRun
  exact weaken hRun (by omega)

private def finishRun (s : Words) :
    Run (cfg .loop (live [] s)) (finish s.digits) (1 + (s.root.length + 1) + (s.remainder.length + 1)) := by
  let S := live [] s
  let S' := store [] [] s.remainder s.digits [] [] []
  have hBegin : Run (cfg .loop S) (cfg .finishRoot S) 1 := by
    apply oneStep
    change some (stepAux (program .loop) none S) = _
    rw [program, stepAux_onPop]
    rfl
  have hRoot := discardExecution program Stack.root .finishRoot (jump .finishRemainder) rfl S
  rw [stepAux_jump] at hRoot
  have hS' : Function.update S .root [] = S' := by
    funext k
    cases k <;> rfl
  rw [hS'] at hRoot
  have hRem := discardExecution program Stack.remainder .finishRemainder .halt rfl S'
  have hFinal : Function.update S' .remainder [] = store [] [] [] s.digits [] [] [] := by
    funext k
    cases k <;> rfl
  rw [hFinal] at hRem
  exact thenRun (thenRun hBegin hRoot) hRem

private def loopRun (input : List Bool) (s : Words) (cap : ℕ)
    (hWidth : s.remainder.length = s.root.length) (hCap : s.root.length + 2 * input.length ≤ cap) :
    Run (cfg .loop (live input s)) (finish ((Words.step^[input.length]) s).digits)
      (input.length * (4 * (cap + 1) + 1) + (2 * (cap + 1) + 1)) := by
  induction input generalizing s with
  | nil =>
    simp only [List.length_nil, Function.iterate_zero, id_eq, Nat.zero_mul, Nat.zero_add] at *
    exact weaken (finishRun s) (by omega)
  | cons bit input ih =>
    have hNext := s.step_width hWidth
    have hCap' : s.step.root.length + 2 * input.length ≤ cap := by
      simp only [List.length_cons] at hCap
      omega
    have hTail := ih s.step (hNext.2.1.trans hNext.1.symm) hCap'
    have hRun := thenRun (iterationRun bit input s hWidth) hTail
    rw [List.length_cons, Function.iterate_succ_apply]
    apply weaken hRun
    rw [Nat.add_mul]
    simp only [Nat.one_mul]
    simp only [List.length_cons] at hCap
    omega

/-- The finite-stack machine underlying the binary root computation. -/
def binaryRootMachine : FinTM2 where
  K := Stack
  Γ _ := Bool
  k₀ := .input
  k₁ := .output
  Λ := Label
  main := .main
  σ := Option Bool
  initialState := none
  m := program

private abbrev machine : FinTM2 := binaryRootMachine

private theorem initList_machine (input : Str) : initList machine input = initial input := by
  change (⟨some Label.main, none, (initList machine input).stk⟩ : Config) =
    ⟨some Label.main, none, store input [] [] [] [] [] []⟩
  congr 1
  funext k
  cases k <;> rfl

private theorem haltList_machine (output : Str) : haltList machine output = finish output := by
  change (⟨none, none, (haltList machine output).stk⟩ : Config) =
    ⟨none, none, store [] [] [] output [] [] []⟩
  congr 1
  funext k
  cases k <;> rfl

private def machineRun (input : Str) :
    Run (initial input)
      (finish (thresholdBits input.length (powerInverseSqrtTwoFloor input.length)))
      (10 * (input.length + 2) ^ 2) := by
  cases input with
  | nil =>
    have hStep : Run (initial []) (finish []) 1 := by
      apply oneStep
      change some (stepAux (program .main) none _) = _
      rw [program, stepAux_onPop]
      rfl
    exact weaken hStep (by decide)
  | cons bit input =>
    let N := input.length
    let cap := 2 * (N + 1)
    have hLoop := loopRun input firstWords cap rfl (by simp [cap, N, firstWords]; omega)
    have hExec := thenRun (enter bit input) hLoop
    have hTime : 1 + (N * (4 * (cap + 1) + 1) + (2 * (cap + 1) + 1)) ≤
        10 * ((bit :: input).length + 2) ^ 2 := by
      change _ ≤ 10 * (N + 1 + 2) ^ 2
      dsimp [cap]
      nlinarith
    have hDigits := afterWords_digits N
    change Run _ (finish (afterWords N).digits) _ at hExec
    rw [hDigits] at hExec
    exact weaken hExec hTime

/-- Compute the binary digits of `floor(2^precision / √2)` from a string of length
`precision` in polynomial time. The machine depends only on the length of its input,
and writes its result in little-endian order with exactly that length. -/
noncomputable def binaryRootComputation :
    TM2ComputableInPolyTime (id : Str → Str) id (fun input : Str =>
      thresholdBits input.length (powerInverseSqrtTwoFloor input.length)) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 10 * (Polynomial.X + 2) ^ 2
  outputsFun input := by
    change Run (initList machine (input.map id))
      (haltList machine ((thresholdBits input.length (powerInverseSqrtTwoFloor input.length)).map id))
      ((10 * (Polynomial.X + 2) ^ 2 : Polynomial ℕ).eval input.length)
    simpa [id, initList_machine, haltList_machine] using machineRun input

theorem binaryRoot_polytime :
    PolyTimeComputable (fun input : Str =>
      thresholdBits input.length (powerInverseSqrtTwoFloor input.length)) :=
  ⟨binaryRootComputation⟩

end QSampVerif.DyadicTickets
