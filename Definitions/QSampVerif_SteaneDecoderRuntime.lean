import Definitions.QSampVerif_SteaneStrictDecoder

/-!
# Polynomial-time strict Steane decoder

The stack machine evaluates the concatenation tree from left to right. Each
frame stores the child position and the parity bits already received. The
same machine implements both measurements because their check spaces agree.
The runtime proof includes malformed inputs, as required by `PolyTimeComputable`.
-/

set_option autoImplicit false

namespace QSampVerif.Steane

open QAlgorithms.Complexity

namespace DecoderRuntime

open StateTransition Turing Turing.TM2

private abbrev Frame := Fin 7 × (Fin 7 → Bool)

private def emptyFrame : Frame := (0, fun _ => false)

private def writeFrame (frame : Frame) (bit : Bool) : Fin 7 → Bool :=
  Function.update frame.2 frame.1 bit

private def nextFrame (frame : Frame) (bit : Bool) : Frame :=
  (frame.1 + 1, writeFrame frame bit)

private def finishFrame (frame : Frame) (bit : Bool) : Option Bool :=
  decodeSeven (List.ofFn (writeFrame frame bit))

private inductive Stack where
  | input | word | depth | frames | scratch | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .word, .depth, .frames, .scratch, .output}
  complete stack := by cases stack <;> decide

private abbrev alphabet : Stack → Type
  | .frames => Frame
  | _ => Bool

private inductive Label where
  | scanDepth | scanWord | clearInput | reverseWord
  | descend | returnBit | clearWord | clearDepth | clearFrames | halt
  deriving DecidableEq

private instance : Fintype Label where
  elems := {.scanDepth, .scanWord, .clearInput, .reverseWord, .descend, .returnBit,
    .clearWord, .clearDepth, .clearFrames, .halt}
  complete label := by cases label <;> decide

private abbrev State := Option Bool × Option Frame
private abbrev Stacks := (stack : Stack) → List (alphabet stack)
private abbrev Stmt := TM2.Stmt alphabet Label State

private def goto (label : Label) (bit : Option Bool := none) : Stmt :=
  .load (fun _ => (bit, none)) (.goto fun _ => label)

private def failure : Stmt :=
  .push .output (fun _ => false) (goto .clearWord)

private def onReturn : Stmt :=
  .pop .frames (fun s frame => (s.1, frame)) <|
    .branch (fun s => s.2.isSome)
      (.branch (fun s => (s.2.getD emptyFrame).1 == 6)
        (.load (fun s => (finishFrame (s.2.getD emptyFrame) (s.1.getD false), none))
          (.branch (fun s => s.1.isSome)
            (.push .depth (fun _ => true) (.goto fun _ => .returnBit))
            failure))
        (.push .frames (fun s => nextFrame (s.2.getD emptyFrame) (s.1.getD false))
          (goto .descend)))
      (.push .output (fun s => s.1.getD false)
        (.push .output (fun _ => true) (goto .clearWord)))

private def drain (stack : Stack) (again next : Label) : Stmt :=
  .pop stack (fun _ seen => (some seen.isSome, none)) <|
    .branch (fun s => s.1.getD false) (goto again) (goto next)

private def scanField (target : Stack) (token : Bool → alphabet target)
    (again next : Label) : Stmt :=
  .pop .input (fun _ bit => (bit, none)) <|
    .branch (fun s => s.1 == some true)
      (.pop .input (fun _ bit => (bit, none)) <|
        .branch (fun s => s.1.isSome) (.push target (fun s => token (s.1.getD false)) (goto again))
          (goto next))
      (goto next)

private def reverseWord : Stmt :=
  .pop .scratch (fun _ bit => (bit, none)) <|
    .branch (fun s => s.1.isSome)
      (.push .word (fun s => s.1.getD false) (goto .reverseWord))
      (goto .descend)

private def program : Label → Stmt
  | .scanDepth => scanField .depth (fun _ => true) .scanDepth .scanWord
  | .scanWord => scanField .scratch id .scanWord .clearInput
  | .clearInput => drain .input .clearInput .reverseWord
  | .reverseWord => reverseWord
  | .descend =>
    .pop .depth (fun _ bit => (bit, none)) <|
      .branch (fun s => s.1.isSome)
        (.push .frames (fun _ => emptyFrame) (goto .descend))
        (.pop .word (fun _ bit => (bit, none)) <|
          .branch (fun s => s.1.isSome) (.goto fun _ => .returnBit) failure)
  | .returnBit => onReturn
  | .clearWord => drain .word .clearWord .clearDepth
  | .clearDepth => drain .depth .clearDepth .clearFrames
  | .clearFrames => drain .frames .clearFrames .halt
  | .halt => .load (fun _ => (none, none)) .halt

private def machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := alphabet
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  Λ := Label
  main := .scanDepth
  σ := State
  initialState := (none, none)
  m := program

private abbrev Cfg := machine.Cfg

private def stackData (depth : Str) (frames : List Frame) (word output : Str) : Stacks
  | .word => word
  | .depth => depth
  | .frames => frames
  | .output => output
  | _ => []

private def config (label : Label) (bit : Option Bool) (depth : Str)
    (frames : List Frame) (word : Str) (output : Str := []) : Cfg :=
  ⟨some label, (bit, none), stackData depth frames word output⟩

private theorem set_word (depth : Str) (frames : List Frame) (word out next : Str) :
    Function.update (stackData depth frames word out) .word next = stackData depth frames next out := by
  funext k
  cases k <;> rfl

private theorem set_depth (depth : Str) (frames : List Frame) (word out next : Str) :
    Function.update (stackData depth frames word out) .depth next = stackData next frames word out := by
  funext k
  cases k <;> rfl

private theorem set_frames (depth : Str) (frames : List Frame) (word out : Str) (next : List Frame) :
    Function.update (stackData depth frames word out) .frames next = stackData depth next word out := by
  funext k
  cases k <;> rfl

private theorem set_output (depth : Str) (frames : List Frame) (word out next : Str) :
    Function.update (stackData depth frames word out) .output next = stackData depth frames word next := by
  funext k
  cases k <;> rfl

private theorem descend_more (depth : Str) (frames : List Frame) (word : Str) :
    machine.step (config .descend none (true :: depth) frames word) =
      some (config .descend none depth (emptyFrame :: frames) word) := by
  change some (stepAux (program .descend) (none, none) (stackData (true :: depth) frames word [])) = _
  simp [program, stackData, set_depth, set_frames, goto, config]
  rfl

private theorem descend_leaf (frames : List Frame) (bit : Bool) (word : Str) :
    machine.step (config .descend none [] frames (bit :: word)) =
      some (config .returnBit (some bit) [] frames word) := by
  change some (stepAux (program .descend) (none, none) (stackData [] frames (bit :: word) [])) = _
  simp [program, stackData, set_word, set_depth, config]
  rfl

private theorem return_child (depth : Str) (frame : Frame) (frames : List Frame)
    (bit : Bool) (word : Str) (hFrame : frame.1 ≠ 6) :
    machine.step (config .returnBit (some bit) depth (frame :: frames) word) =
      some (config .descend none depth (nextFrame frame bit :: frames) word) := by
  change some (stepAux (program .returnBit) (some bit, none) (stackData depth (frame :: frames) word [])) = _
  have hMore : (frame.1 == 6) = false := by simp [hFrame]
  simp [program, onReturn, stackData, set_frames, goto, config, hMore]
  rfl

private theorem return_checked (depth : Str) (frame : Frame) (frames : List Frame)
    (bit parentBit : Bool) (word : Str) (hFrame : frame.1 = 6)
    (hCheck : finishFrame frame bit = some parentBit) :
    machine.step (config .returnBit (some bit) depth (frame :: frames) word) =
      some (config .returnBit (some parentBit) (true :: depth) frames word) := by
  change some (stepAux (program .returnBit) (some bit, none) (stackData depth (frame :: frames) word [])) = _
  simp [program, onReturn, stackData, set_frames, set_depth, config, hFrame, hCheck]
  rfl

private theorem return_rejected (depth : Str) (frame : Frame) (frames : List Frame)
    (bit : Bool) (word : Str) (hFrame : frame.1 = 6)
    (hCheck : finishFrame frame bit = none) :
    machine.step (config .returnBit (some bit) depth (frame :: frames) word) =
      some (config .clearWord none depth frames word [false]) := by
  change some (stepAux (program .returnBit) (some bit, none) (stackData depth (frame :: frames) word [])) = _
  simp [program, onReturn, stackData, set_frames, set_output, config, hFrame, hCheck, failure, goto]
  rfl

private theorem return_root (depth : Str) (bit : Bool) (word : Str) :
    machine.step (config .returnBit (some bit) depth [] word) =
      some (config .clearWord none depth [] word [true, bit]) := by
  change some (stepAux (program .returnBit) (some bit, none) (stackData depth [] word [])) = _
  simp [program, onReturn, stackData, set_frames, set_output, config, goto]
  rfl

private def frameOf (bits : Str) (h : bits.length < 7) : Frame :=
  (⟨bits.length, h⟩, fun i => bits.getD i.val false)

private theorem writeFrame_frameOf (bits : Str) (h : bits.length < 7) (bit : Bool) :
    writeFrame (frameOf bits h) bit = fun i => (bits ++ [bit]).getD i.val false := by
  funext i
  change Function.update (fun j : Fin 7 => bits.getD j.val false)
    (⟨bits.length, h⟩ : Fin 7) bit i = _
  by_cases hi : i.val < bits.length
  · have hNe : i ≠ (⟨bits.length, h⟩ : Fin 7) := by
      intro hEq
      exact (Nat.ne_of_lt hi) (Fin.ext_iff.mp hEq)
    rw [Function.update_of_ne hNe]
    exact (List.getD_append bits [bit] false i.val hi).symm
  · have hLarge : bits.length ≤ i.val := by omega
    rw [List.getD_append_right bits [bit] false i.val hLarge]
    by_cases hEq : i.val = bits.length
    · have hk : i = (⟨bits.length, h⟩ : Fin 7) := Fin.ext hEq
      rw [hk, Function.update_self]
      simp
    · rw [Function.update_of_ne (fun h => hEq (Fin.ext_iff.mp h)),
        List.getD_eq_default _ _ (by omega)]
      exact (List.getD_eq_default _ _ (by simp; omega)).symm

private theorem nextFrame_frameOf (bits : Str) (h : bits.length < 7) (bit : Bool)
    (hNext : (bits ++ [bit]).length < 7) :
    nextFrame (frameOf bits h) bit = frameOf (bits ++ [bit]) hNext := by
  apply Prod.ext
  · apply Fin.ext
    change (bits.length + 1) % 7 = (bits ++ [bit]).length
    simp only [List.length_append, List.length_cons, List.length_nil]
    exact Nat.mod_eq_of_lt (by simpa using hNext)
  · exact writeFrame_frameOf bits h bit

private theorem finishFrame_frameOf (bits : Str) (h : bits.length < 7) (bit : Bool)
    (hLength : (bits ++ [bit]).length = 7) :
    finishFrame (frameOf bits h) bit = decodeSeven (bits ++ [bit]) := by
  unfold finishFrame
  rw [writeFrame_frameOf]
  congr 1
  apply List.ext_getElem
  · simp [hLength]
  · intro i hi hj
    rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hj]

private abbrev Execution (start finish : Cfg) (time : ℕ) :=
  EvalsToInTime machine.step start (some finish) time

private def oneStep {a b : Cfg} (h : machine.step a = some b) : Execution a b 1 where
  steps := 1
  evals_in_steps := h
  steps_le_m := le_rfl

private def thenRun {a b c : Cfg} {m n : ℕ}
    (first : Execution a b m) (second : Execution b c n) : Execution a c (m + n) := by
  rw [Nat.add_comm]
  exact EvalsToInTime.trans _ _ _ _ _ _ first second

private def weaken {a b : Cfg} {m n : ℕ} (execution : Execution a b m) (h : m ≤ n) :
    Execution a b n :=
  ⟨execution.toEvalsTo, execution.steps_le_m.trans h⟩

private def executeChildrenSuccess (decode : Str → Option (Bool × Str)) (depth : Str)
    (budget : ℕ)
    (hChild : ∀ (frames : List Frame) (input : Str) (bit : Bool) (rest : Str),
      decode input = some (bit, rest) →
      Execution (config .descend none depth frames input)
        (config .returnBit (some bit) depth frames rest) budget)
    (frames : List Frame) (count : ℕ) (prior input bits rest : Str)
    (hPrior : prior.length < 7) (hCount : prior.length + count = 7)
    (hRead : readChildren decode count input = some (bits, rest))
    (parentBit : Bool) (hCheck : decodeSeven (prior ++ bits) = some parentBit) :
    Execution (config .descend none depth (frameOf prior hPrior :: frames) input)
      (config .returnBit (some parentBit) (true :: depth) frames rest) (count * (budget + 1)) := by
  induction count generalizing prior input bits rest with
  | zero => omega
  | succ count ih =>
    cases hb : decode input with
    | none => simp [readChildren, hb] at hRead
    | some result =>
      rcases result with ⟨bit, mid⟩
      cases ht : readChildren decode count mid with
      | none => simp [readChildren, hb, ht] at hRead
      | some children =>
        rcases children with ⟨bits', rest'⟩
        have hOut : bit :: bits' = bits ∧ rest' = rest := by
          simpa [readChildren, hb, ht] using hRead
        rcases hOut with ⟨rfl, rfl⟩
        have hExec := hChild (frameOf prior hPrior :: frames) input bit mid hb
        cases count with
        | zero =>
          have hTail : bits' = [] ∧ rest' = mid := by simpa [readChildren] using ht.symm
          rcases hTail with ⟨hBits, hRest⟩
          subst bits'
          subst rest'
          have hFrame : (frameOf prior hPrior).1 = 6 := by
            apply Fin.ext
            change prior.length = 6
            omega
          have hFinal : finishFrame (frameOf prior hPrior) bit = some parentBit := by
            rw [finishFrame_frameOf prior hPrior bit (by simp; omega)]
            exact hCheck
          have hReturn := oneStep (return_checked depth _ frames bit parentBit mid hFrame hFinal)
          simpa only [Nat.zero_add, Nat.one_mul] using thenRun hExec hReturn
        | succ count =>
          have hFrame : (frameOf prior hPrior).1 ≠ 6 := by
            intro h
            have hi := Fin.ext_iff.mp h
            change prior.length = 6 at hi
            omega
          have hContinue := oneStep (return_child depth _ frames bit mid hFrame)
          have hNew : (prior ++ [bit]).length < 7 := by simp; omega
          rw [nextFrame_frameOf prior hPrior bit hNew] at hContinue
          have hExecRest := ih (prior ++ [bit]) mid bits' rest' hNew
            (by simp; omega) ht (by simpa [List.append_assoc] using hCheck)
          have hBoth := thenRun (thenRun hExec hContinue) hExecRest
          rw [Nat.succ_mul, Nat.add_comm]
          exact hBoth

private def executeSuccess (v : ℕ) (frames : List Frame) (input : Str) (bit : Bool)
    (rest : Str) (hDecode : decodePrefix v input = some (bit, rest)) :
    Execution (config .descend none (List.replicate v true) frames input)
      (config .returnBit (some bit) (List.replicate v true) frames rest) (3 * 7 ^ v - 2) := by
  induction v generalizing frames input bit rest with
  | zero =>
    cases input with
    | nil => simp [decodePrefix] at hDecode
    | cons bit' rest' =>
      have hOut : bit' = bit ∧ rest' = rest := by simpa [decodePrefix] using hDecode
      rcases hOut with ⟨rfl, rfl⟩
      exact oneStep (descend_leaf frames bit' rest')
  | succ v ih =>
    cases hc : readChildren (decodePrefix v) 7 input with
    | none => simp [decodePrefix, hc] at hDecode
    | some children =>
      rcases children with ⟨bits, tail⟩
      cases hb : decodeSeven bits with
      | none => simp [decodePrefix, hc, hb] at hDecode
      | some result =>
        have hOut : result = bit ∧ tail = rest := by simpa [decodePrefix, hc, hb] using hDecode
        rcases hOut with ⟨rfl, rfl⟩
        have hCall := oneStep (descend_more (List.replicate v true) frames input)
        have hChildren := executeChildrenSuccess (decodePrefix v) (List.replicate v true)
          (3 * 7 ^ v - 2) ih frames 7 [] input bits tail (by decide) (by decide) hc result
          (by simpa using hb)
        have h := thenRun hCall hChildren
        change Execution _ _ (3 * 7 ^ (v + 1) - 2)
        apply weaken h
        rw [pow_succ']
        have hPos : 0 < 7 ^ v := by positivity
        omega

private theorem descend_empty (frames : List Frame) :
    machine.step (config .descend none [] frames []) =
      some (config .clearWord none [] frames [] [false]) := by
  change some (stepAux (program .descend) (none, none) (stackData [] frames [] [])) = _
  simp [program, stackData, set_word, set_depth, set_output, failure, goto, config]
  rfl

private def cleanConfig (label : Label) (data : Stacks) : Cfg :=
  ⟨some label, (none, none), data⟩

private theorem drain_empty_step (stack : Stack) (again next : Label)
    (hProgram : program again = drain stack again next) (S : Stacks)
    (hData : S stack = []) :
    machine.step (cleanConfig again S) =
      some (cleanConfig next (Function.update S stack [])) := by
  change some (stepAux (program again) (none, none) S) = _
  rw [hProgram]
  simp [drain, hData, goto, cleanConfig]
  rfl

private theorem drain_cons_step (stack : Stack) (again next : Label)
    (hProgram : program again = drain stack again next) (S : Stacks)
    (head : alphabet stack) (tail : List (alphabet stack))
    (hData : S stack = head :: tail) :
    machine.step (cleanConfig again S) =
      some (cleanConfig again (Function.update S stack tail)) := by
  change some (stepAux (program again) (none, none) S) = _
  rw [hProgram]
  simp [drain, hData, goto, cleanConfig]
  rfl

private def executeDrain (stack : Stack) (again next : Label)
    (hProgram : program again = drain stack again next) (S : Stacks)
    (data : List (alphabet stack)) (hData : S stack = data) :
    Execution (cleanConfig again S) (cleanConfig next (Function.update S stack []))
      (data.length + 1) := by
  induction data generalizing S with
  | nil => exact oneStep (drain_empty_step stack again next hProgram S hData)
  | cons head tail ih =>
    have hStep := oneStep (drain_cons_step stack again next hProgram S head tail hData)
    have hRest := ih (Function.update S stack tail) (Function.update_self _ _ _)
    simpa only [Function.update_idem, List.length_cons, Nat.add_comm 1] using thenRun hStep hRest

private theorem halt_clean (output : Str) :
    machine.step (config .halt none [] [] [] output) = some (haltList machine output) := by
  change some (⟨none, (none, none), stackData [] [] [] output⟩ : Cfg) = _
  congr 1
  have hStack : stackData [] [] [] output = (haltList machine output).stk := by
    funext stack
    cases stack <;> rfl
  rw [hStack]
  rfl

private def executeCleanup (depth : Str) (frames : List Frame) (word output : Str) :
    Execution (config .clearWord none depth frames word output) (haltList machine output)
      (word.length + depth.length + frames.length + 4) := by
  have hWord := executeDrain .word .clearWord .clearDepth rfl
    (stackData depth frames word output) word rfl
  have hDepth := executeDrain .depth .clearDepth .clearFrames rfl
    (stackData depth frames [] output) depth rfl
  have hFrames := executeDrain .frames .clearFrames .halt rfl
    (stackData [] frames [] output) frames rfl
  rw [set_word] at hWord
  rw [set_depth] at hDepth
  rw [set_frames] at hFrames
  have h := thenRun (thenRun (thenRun hWord hDepth) hFrames) (oneStep (halt_clean output))
  have hTime : word.length + 1 + (depth.length + 1) + (frames.length + 1) + 1 =
      word.length + depth.length + frames.length + 4 := by omega
  rw [hTime] at h
  exact h

-- A rejected subtree can terminate with part of its input unconsumed.
private def rejectTime (depth : ℕ) (frames : List Frame) (word : Str) : ℕ :=
  8 * (depth + frames.length + 1) * (word.length + 1) + 2 * depth

private theorem rejectTime_afterSuccess (v : ℕ) (frames : List Frame) (before after : Frame)
    (word rest : Str) (hSize : rest.length + 7 ^ v = word.length) :
    (3 * 7 ^ v - 2) + 1 + rejectTime v (after :: frames) rest ≤
      rejectTime v (before :: frames) word := by
  let coeff := 8 * (v + (frames.length + 1) + 1)
  change (3 * 7 ^ v - 2) + 1 + (coeff * (rest.length + 1) + 2 * v) ≤
    coeff * (word.length + 1) + 2 * v
  rw [← hSize, show rest.length + 7 ^ v + 1 = (rest.length + 1) + 7 ^ v by omega,
    Nat.mul_add coeff (rest.length + 1) (7 ^ v)]
  have hCoeff : 3 ≤ coeff := by dsimp [coeff]; omega
  have hProd := Nat.mul_le_mul_right (7 ^ v) hCoeff
  have hPos : 0 < 7 ^ v := by positivity
  omega

private theorem rejectTime_cleanup (v : ℕ) (frames : List Frame) (before : Frame)
    (word rest : Str) (hSize : rest.length + 7 ^ v = word.length) :
    (3 * 7 ^ v - 2) + 1 + (rest.length + v + frames.length + 4) ≤
      rejectTime v (before :: frames) word := by
  let coeff := 8 * (v + (frames.length + 1) + 1)
  change (3 * 7 ^ v - 2) + 1 + (rest.length + v + frames.length + 4) ≤
    coeff * (word.length + 1) + 2 * v
  rw [← hSize, Nat.mul_add coeff _ 1, Nat.mul_add coeff _ (7 ^ v), Nat.mul_one]
  have hCoeff : 3 ≤ coeff := by dsimp [coeff]; omega
  have hRest := Nat.mul_le_mul_right rest.length (show 1 ≤ coeff by omega)
  have hProd := Nat.mul_le_mul_right (7 ^ v) hCoeff
  rw [one_mul] at hRest
  dsimp [coeff] at *
  omega

private def executeChildrenReject (v : ℕ)
    (hChild : ∀ (frames : List Frame) (input : Str), decodePrefix v input = none →
      Execution (config .descend none (List.replicate v true) frames input)
        (haltList machine [false]) (rejectTime v frames input))
    (frames : List Frame) (count : ℕ) (prior input : Str)
    (hPrior : prior.length < 7) (hCount : prior.length + count = 7)
    (hReject : ((readChildren (decodePrefix v) count input).bind
      fun p => decodeSeven (prior ++ p.1)) = none) :
    Execution (config .descend none (List.replicate v true) (frameOf prior hPrior :: frames) input)
      (haltList machine [false]) (rejectTime v (frameOf prior hPrior :: frames) input) := by
  induction count generalizing prior input with
  | zero => omega
  | succ count ih =>
    cases hb : decodePrefix v input with
    | none => exact hChild (frameOf prior hPrior :: frames) input hb
    | some result =>
      rcases result with ⟨bit, mid⟩
      have hSize := decodePrefix_length hb
      have hExec := executeSuccess v (frameOf prior hPrior :: frames) input bit mid hb
      have hAfter : ((readChildren (decodePrefix v) count mid).bind
          fun p => decodeSeven ((prior ++ [bit]) ++ p.1)) = none := by
        cases hc : readChildren (decodePrefix v) count mid with
        | none => rfl
        | some children =>
          rcases children with ⟨bits, rest⟩
          simpa [readChildren, hb, hc, List.append_assoc] using hReject
      cases count with
      | zero =>
        have hFrame : (frameOf prior hPrior).1 = 6 := by
          apply Fin.ext
          change prior.length = 6
          omega
        have hFinal : finishFrame (frameOf prior hPrior) bit = none := by
          rw [finishFrame_frameOf prior hPrior bit (by simp; omega)]
          simpa [readChildren] using hAfter
        have hReturn := oneStep (return_rejected (List.replicate v true) _ frames bit mid hFrame hFinal)
        have hClean := executeCleanup (List.replicate v true) frames mid [false]
        have hBoth := thenRun (thenRun hExec hReturn) hClean
        apply weaken hBoth
        rw [List.length_replicate]
        exact rejectTime_cleanup v frames _ input mid hSize
      | succ count =>
        have hFrame : (frameOf prior hPrior).1 ≠ 6 := by
          intro h
          have hi := Fin.ext_iff.mp h
          change prior.length = 6 at hi
          omega
        have hContinue := oneStep (return_child (List.replicate v true) _ frames bit mid hFrame)
        have hNew : (prior ++ [bit]).length < 7 := by simp; omega
        rw [nextFrame_frameOf prior hPrior bit hNew] at hContinue
        have hRest := ih (prior ++ [bit]) mid hNew (by simp; omega) hAfter
        exact weaken (thenRun (thenRun hExec hContinue) hRest)
          (rejectTime_afterSuccess v frames _ _ input mid hSize)

private def executeReject (v : ℕ) (frames : List Frame) (word : Str)
    (hReject : decodePrefix v word = none) :
    Execution (config .descend none (List.replicate v true) frames word)
      (haltList machine [false]) (rejectTime v frames word) := by
  induction v generalizing frames word with
  | zero =>
    cases word with
    | nil =>
      have hStart := oneStep (descend_empty frames)
      have hClear := executeCleanup [] frames [] [false]
      apply weaken (thenRun hStart hClear)
      simp [rejectTime]
      omega
    | cons bit tail => simp [decodePrefix] at hReject
  | succ v ih =>
    have hStart := oneStep (descend_more (List.replicate v true) frames word)
    have hChildrenReject : ((readChildren (decodePrefix v) 7 word).bind
        fun p => decodeSeven (([] : Str) ++ p.1)) = none := by
      cases hRead : readChildren (decodePrefix v) 7 word with
      | none => rfl
      | some result =>
        rcases result with ⟨bits, tail⟩
        cases hCheck : decodeSeven bits with
        | none => exact hCheck
        | some bit => simp [decodePrefix, hRead, hCheck] at hReject
    have hEnd := executeChildrenReject v ih frames 7 [] word (by decide) (by decide) hChildrenReject
    apply weaken (thenRun hStart hEnd)
    simp only [rejectTime, List.length_cons]
    rw [show v + (frames.length + 1) + 1 = (v + 1) + frames.length + 1 by omega]
    omega

-- Read the machine'/s self-delimited depth and word fields.
private def splitField : Str → Str × Str
  | true :: bit :: remainder =>
      let (bits, next) := splitField remainder
      (bit :: bits, next)
  | false :: remainder => ([], remainder)
  | _ => ([], [])

private theorem splitField_selfDelim (bits rest : Str) :
    splitField (selfDelim bits ++ rest) = (bits, rest) := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
    change splitField (true :: bit :: (selfDelim bits ++ rest)) = _
    simp [splitField, ih]

private theorem splitField_length (input : Str) :
    (splitField input).1.length + (splitField input).2.length ≤ input.length := by
  fun_induction splitField <;> (simp_all <;> omega)

private def scanNext (target : Stack) (token : Bool → alphabet target) (again next : Label)
    (S : Stacks) : Str → Cfg
  | true :: bit :: rest =>
    cleanConfig again (Function.update (Function.update S .input rest) target
      (token bit :: S target))
  | false :: rest => cleanConfig next (Function.update S .input rest)
  | _ => cleanConfig next (Function.update S .input [])

private theorem scan_step (target : Stack) (token : Bool → alphabet target) (again next : Label)
    (hProgram : program again = scanField target token again next) (hTarget : target ≠ .input)
    (S : Stacks) (input : Str) (hInput : S .input = input) :
    machine.step (cleanConfig again S) = some (scanNext target token again next S input) := by
  change some (stepAux (program again) (none, none) S) = _
  rw [hProgram]
  cases input with
  | nil =>
    simp [scanField, scanNext, hInput, goto, cleanConfig]
    rfl
  | cons b tail =>
    cases b with
    | false =>
      simp [scanField, scanNext, hInput, goto, cleanConfig]
      rfl
    | true =>
      cases tail with
      | nil =>
        simp [scanField, scanNext, hInput, goto, cleanConfig, Function.update_idem]
        rfl
      | cons b rest =>
        simp [scanField, scanNext, hInput, goto, cleanConfig, Function.update_idem,
          Function.update_of_ne hTarget]
        rfl

private def scanExecution (target : Stack) (token : Bool → alphabet target) (again next : Label)
    (hProgram : program again = scanField target token again next) (hTarget : target ≠ .input)
    (S : Stacks) (input : Str) (hInput : S .input = input) :
    Execution (cleanConfig again S) (cleanConfig next
      (Function.update (Function.update S .input (splitField input).2) target
        (((splitField input).1.map token).reverse ++ S target)))
      ((splitField input).1.length + 1) := by
  have hStep := scan_step target token again next hProgram hTarget S input hInput
  cases input with
  | nil =>
    apply oneStep
    rw [hStep]
    change some (cleanConfig next (Function.update S .input [])) = _
    have hUpdate : Function.update (Function.update S .input []) target (S target) =
        Function.update S .input [] :=
      Function.update_eq_self_iff.mpr (Function.update_of_ne hTarget [] S).symm
    exact congrArg (fun data => some (cleanConfig next data)) hUpdate.symm
  | cons marker tail =>
    cases marker with
    | false =>
      apply oneStep
      rw [hStep]
      change some (cleanConfig next (Function.update S .input tail)) = _
      have hUpdate : Function.update (Function.update S .input tail) target (S target) =
          Function.update S .input tail :=
        Function.update_eq_self_iff.mpr (Function.update_of_ne hTarget tail S).symm
      exact congrArg (fun data => some (cleanConfig next data)) hUpdate.symm
    | true =>
      cases tail with
      | nil =>
        apply oneStep
        rw [hStep]
        change some (cleanConfig next (Function.update S .input [])) = _
        have hUpdate : Function.update (Function.update S .input []) target (S target) =
            Function.update S .input [] :=
          Function.update_eq_self_iff.mpr (Function.update_of_ne hTarget [] S).symm
        exact congrArg (fun data => some (cleanConfig next data)) hUpdate.symm
      | cons bit rest =>
        let S' := Function.update (Function.update S .input rest) target (token bit :: S target)
        have hS' : S' .input = rest := by simp [S', Function.update_of_ne (Ne.symm hTarget)]
        have hStep' : machine.step (cleanConfig again S) = some (cleanConfig again S') := hStep
        have hRest := scanExecution target token again next hProgram hTarget S' rest hS'
        have hBoth := thenRun (oneStep hStep') hRest
        have hStacks : Function.update (Function.update S' .input (splitField rest).2) target
            (((splitField rest).1.map token).reverse ++ S' target) =
            Function.update (Function.update S .input (splitField (true :: bit :: rest)).2) target
              (((splitField (true :: bit :: rest)).1.map token).reverse ++ S target) := by
          simp [S', splitField, Function.update_comm hTarget, Function.update_idem, List.append_assoc]
        rw [hStacks] at hBoth
        simpa only [splitField, List.length_cons, Nat.add_comm 1] using hBoth
termination_by input.length
decreasing_by simp_all

private theorem reverser_step (S : Stacks) :
    machine.step (cleanConfig .reverseWord S) =
      some (match S .scratch with
      | [] => cleanConfig .descend S
      | head :: tail => cleanConfig .reverseWord
          (Function.update (Function.update S .scratch tail) .word (head :: S .word))) := by
  change some (stepAux (program .reverseWord) (none, none) S) = _
  cases hs : S .scratch with
  | nil =>
    have hClear : Function.update S .scratch [] = S := by rw [← hs, Function.update_eq_self]
    simp [program, reverseWord, hs, hClear, goto, cleanConfig]
    rfl
  | cons head tail =>
    simp [program, reverseWord, hs, goto, cleanConfig]
    rfl

private def reverseExecution (S : Stacks) (input : Str) (hInput : S .scratch = input) :
    Execution (cleanConfig .reverseWord S) (cleanConfig .descend
      (Function.update (Function.update S .scratch []) .word (input.reverse ++ S .word)))
      (input.length + 1) := by
  induction input generalizing S with
  | nil =>
    apply oneStep
    rw [reverser_step, hInput]
    have hClear : Function.update S .scratch [] = S := by rw [← hInput, Function.update_eq_self]
    simp [hClear, Function.update_eq_self]
  | cons head tail ih =>
    let S' := Function.update (Function.update S .scratch tail) .word (head :: S .word)
    have hStep : machine.step (cleanConfig .reverseWord S) = some (cleanConfig .reverseWord S') := by
      rw [reverser_step, hInput]
    have hRest := ih S' (by simp [S'])
    have hBoth := thenRun (oneStep hStep) hRest
    have hStacks : Function.update (Function.update S' .scratch []) .word
        (tail.reverse ++ S' .word) =
        Function.update (Function.update S .scratch []) .word
          ((head :: tail).reverse ++ S .word) := by
      simp [S', Function.update_comm (show Stack.word ≠ .scratch by decide),
        Function.update_idem, List.append_assoc]
    rw [hStacks] at hBoth
    simpa only [List.length_cons, Nat.add_comm 1] using hBoth

private def parse (input : Str) : Str × Str × Str :=
  let (depth, next) := splitField input
  let (word, rest) := splitField next
  (depth, word, rest)

private theorem parse_length (input : Str) :
    (parse input).1.length + (parse input).2.1.length + (parse input).2.2.length ≤ input.length := by
  rcases hDepth : splitField input with ⟨depth, next⟩
  rcases hWord : splitField next with ⟨word, rest⟩
  have h₁ := splitField_length input
  have h₂ := splitField_length next
  rw [hDepth] at h₁
  rw [hWord] at h₂
  change depth.length + next.length ≤ input.length at h₁
  change word.length + rest.length ≤ next.length at h₂
  simp only [parse, hDepth, hWord]
  omega

private theorem parse_encoded (depth word : Str) :
    parse (tup [depth, word]) = (depth, word, []) := by
  change parse (selfDelim depth ++ (selfDelim word ++ [])) = _
  simp only [parse, splitField_selfDelim]

private def initialData (input : Str) : Stacks
  | .input => input
  | _ => []

private theorem initList_config (input : Str) :
    initList machine input = cleanConfig .scanDepth (initialData input) := by
  change cleanConfig .scanDepth (initList machine input).stk = _
  congr 1
  funext stack
  cases stack <;> rfl

private def parseExecution (input : Str) :
    let (depth, word, rest) := parse input
    Execution (initList machine input)
      (config .descend none (List.replicate depth.length true) [] word)
      (depth.length + 1 + (word.length + 1) + (rest.length + 1) + (word.length + 1)) := by
  rcases hDepth : splitField input with ⟨depth, next⟩
  rcases hWord : splitField next with ⟨word, rest⟩
  simp only [parse, hDepth, hWord]
  let S₀ := initialData input
  let S₁ := Function.update (Function.update S₀ .input next) .depth
    (List.replicate depth.length true)
  let S₂ := Function.update (Function.update S₁ .input rest) .scratch word.reverse
  let S₃ := Function.update S₂ .input []
  have h₁ := scanExecution .depth (fun _ => true) .scanDepth .scanWord rfl (by decide)
    S₀ input rfl
  have h₂ := scanExecution .scratch id .scanWord .clearInput rfl (by decide)
    S₁ next (by simp [S₁])
  rw [hDepth] at h₁
  rw [hWord] at h₂
  have hEq₁ :
      Function.update (Function.update S₀ .input next) .depth
        ((depth.map (fun _ => true)).reverse ++ S₀ .depth) = S₁ := by
    simp [S₁, S₀, initialData]
  have hEq₂ :
      Function.update (Function.update S₁ .input rest) .scratch
        ((word.map id).reverse ++ S₁ .scratch) = S₂ := by
    simp [S₂, S₁, S₀, initialData]
  rw [hEq₁] at h₁
  rw [hEq₂] at h₂
  have h₃ := executeDrain .input .clearInput .reverseWord rfl S₂ rest (by simp [S₂])
  have h₄ := reverseExecution S₃ word.reverse (by simp [S₃, S₂])
  have hBoth := thenRun (thenRun (thenRun h₁ h₂) h₃) h₄
  have hData : Function.update (Function.update S₃ .scratch []) .word
      (word.reverse.reverse ++ S₃ .word) = stackData (List.replicate depth.length true) [] word [] := by
    funext stack
    cases stack <;> simp [S₃, S₂, S₁, S₀, initialData, stackData]
  rw [initList_config]
  rw [hData, List.length_reverse] at hBoth
  exact hBoth

private def compile (input : Str) : Str :=
  let (depth, word, _) := parse input
  encOptBool ((decodePrefix depth.length word).map Prod.fst)

private def compileExecution (input : Str) :
    TM2OutputsInTime machine input (some (compile input)) (20 * (input.length + 1) ^ 2) := by
  rcases hp : parse input with ⟨depth, word, rest⟩
  have hParse := parseExecution input
  rw [hp] at hParse
  have hLen := parse_length input
  rw [hp] at hLen
  change depth.length + word.length + rest.length ≤ input.length at hLen
  let n := depth.length
  have hn : n ≤ input.length := by dsimp [n]; omega
  have hw : word.length ≤ input.length := by omega
  have hSquare : input.length + 1 ≤ (input.length + 1) ^ 2 := by
    rw [pow_two]
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_left (input.length + 1) (Nat.le_add_left 1 input.length)
  cases hd : decodePrefix n word with
  | none =>
    have hOutput : compile input = [false] := by simp [compile, hp, encOptBool, ← show n = depth.length from rfl, hd]
    rw [hOutput]
    have hEnd := executeReject n [] word hd
    have hBoth := thenRun hParse hEnd
    have hProd : 8 * (n + 1) * (word.length + 1) ≤ 8 * (input.length + 1) ^ 2 := by
      rw [pow_two, ← Nat.mul_assoc]
      exact Nat.mul_le_mul (by omega) (by omega)
    refine ⟨hBoth.toEvalsTo, hBoth.steps_le_m.trans ?_⟩
    simp only [rejectTime, List.length_nil, Nat.add_zero]
    omega
  | some result =>
    rcases result with ⟨bit, tail⟩
    have hOutput : compile input = [true, bit] := by
      simp [compile, hp, encOptBool, ← show n = depth.length from rfl, hd]
    rw [hOutput]
    have hEval := executeSuccess n [] word bit tail hd
    have hFinish := oneStep (return_root (List.replicate n true) bit tail)
    have hClear := executeCleanup (List.replicate n true) [] tail [true, bit]
    have hBoth := thenRun (thenRun (thenRun hParse hEval) hFinish) hClear
    have hConsumed := decodePrefix_length hd
    refine ⟨hBoth.toEvalsTo, hBoth.steps_le_m.trans ?_⟩
    simp only [List.length_replicate, List.length_nil, Nat.add_zero]
    omega

private noncomputable def computation : TM2ComputableInPolyTime (id : Str → Str) id compile where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 20 * (Polynomial.X + 1) ^ 2
  outputsFun input := by
    let Runs (i o : Str) (time : ℕ) := TM2OutputsInTime machine i (some o) time
    change Runs (input.map id) ((compile input).map id)
      ((Polynomial.C 20 * (Polynomial.X + 1) ^ 2).eval input.length)
    rw [List.map_id, List.map_id, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact compileExecution input

private theorem compile_target (v : ℕ) (word : Fin (7 ^ v) → ZMod 2) :
    compile (tup [unary v, wordStr word]) = encOptBool (strictDecZ (checks v) word) := by
  have h := decodePrefix_strictDecZ v word []
  rw [List.append_nil] at h
  cases caseResult : strictDecZ (checks v) word <;>
    simp [compile, parse_encoded, unary, h, caseResult]

end DecoderRuntime

/-- The common strict Steane X and Z decoder has a polynomial-time implementation in the
published string machine model. -/
theorem strictDecoder_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (v : ℕ) (word : Fin (7 ^ v) → ZMod 2),
        f (tup [unary v, wordStr word]) = encOptBool (strictDecZ (checks v) word) ∧
        f (tup [unary v, wordStr word]) = encOptBool (strictDecX (checks v) word) :=
  ⟨DecoderRuntime.compile, ⟨DecoderRuntime.computation⟩, fun v word =>
    ⟨DecoderRuntime.compile_target v word, DecoderRuntime.compile_target v word⟩⟩
end QSampVerif.Steane
