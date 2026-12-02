import Definitions.QSampVerif_SteaneCompiler
import Definitions.QSampVerif_UnaryTM2
import Theorems.Thm_QAlgorithms_DeWolf_clocked_tm2_polytime

/-!
# A polynomial-time machine for the Steane encoder description

The machine represents counters in unary. A preorder traversal stores the
width and number of unvisited siblings in a delimited frame. The running
wire offset counts visited leaves. Each node writes the eighteen relocated
base gates. To write a wire index, the machine emits the offset, a small
fixed multiple of the child width, and the input-wire shift, preserving the
three counters. The proof bounds valid traversals and uses a verified clock
to obtain a total polynomial-time computation on binary strings.
-/

set_option autoImplicit false

namespace QSampVerif.Steane.CompilerMachine

open QAlgorithms QAlgorithms.Complexity StateTransition Turing Turing.TM2 UnaryTM2

inductive Stack where
  | input | output | wireCode | circCode | width | stride | offset | shift | scratch
  | headerFuel | wireFuel | frames
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .output, .wireCode, .circCode, .width, .stride, .offset, .shift,
    .scratch, .headerFuel, .wireFuel, .frames}
  complete x := by cases x <;> decide

inductive Label where
  | start | countInput | countWire | emitHeader
  | enter | testStride | copyStride | makeShift | emitGate (g : Fin 18)
  | arg (g : Fin 18) (second : Bool) (stage : Fin 6)
  | clearShift | copyWidth | restoreWidth
  | returnCount (r : Fin 7) | returnDiscard | returnWidth (r : Fin 7) | returnRestore (r : Fin 7)
  | reverseCircuit | reverseWire | halt
  deriving DecidableEq, Fintype

private abbrev Cmd := UnaryTM2.Stmt Stack Label
private abbrev Config := UnaryTM2.Cfg Stack Label
private abbrev Store := UnaryTM2.Stacks Stack

private def bitsAt (dest : Stack) (s : Str) : List (Stack × Bool) := s.map fun b => (dest, b)

private def trueAt (dest : Stack) (n : ℕ) : List (Stack × Bool) := List.replicate n (dest, true)

private def gate (g : Fin 18) : Instr 7 :=
  (baseEncoder.get (Fin.cast (show 18 = baseEncoder.length by decide) g)).headD (.h 0)

private def tag (g : Fin 18) : ℕ :=
  match gate g with
  | .h _ => 0
  | .s _ => 1
  | .t _ => 2
  | .x _ => 3
  | .cnot .. => 4

private def argumentWire (g : Fin 18) (second : Bool) : Fin 7 :=
  match gate g with
  | .h i | .s i | .t i | .x i => i
  | .cnot i j _ => if second then j else i

private def returnForArgument (g : Fin 18) (second : Bool) : Label :=
  if tag g = 4 ∧ second = false then .arg g true 0
  else if h : g.val + 1 < 18 then .emitGate ⟨g.val + 1, h⟩ else .clearShift

private def beginFrame (r : ℕ) (next : Label) : Cmd :=
  write ((.frames, false) :: trueAt .frames r) (jump next)

private def argSource (s : Fin 6) : Stack :=
  if s = 0 then .offset else if s = 2 then .width else if s = 4 then .shift else .scratch

private def argWrites (g : Fin 18) (second : Bool) (s : Fin 6) : List (Stack × Bool) :=
  if s = 0 ∨ s = 4 then (.scratch, true) :: trueAt .circCode 2
  else if s = 1 then [(.offset, true)]
  else if s = 2 then (.scratch, true) :: trueAt .circCode (2 * (argumentWire g second).val)
  else if s = 3 then [(.width, true)]
  else [(.shift, true)]

private def argDone (g : Fin 18) (second : Bool) (s : Fin 6) : Cmd :=
  if h : s.val + 1 < 6 then jump (.arg g second ⟨s.val + 1, h⟩)
  else write (bitsAt .circCode [true, false]) (jump (returnForArgument g second))

private def program : Label → Cmd
  | .start => onPop .input (fun _ => write [(.width, true)] (jump .countInput)) (jump .countInput)
  | .countInput => sweep .input (fun _ => [(.width, true), (.headerFuel, true), (.wireFuel, true)])
      .countInput (jump .countWire)
  | .countWire => divide .wireFuel 3 (trueAt .wireCode 2) .countWire
      (write [(.wireCode, false)] (jump .emitHeader))
  | .emitHeader => sweep .headerFuel (fun _ => trueAt .circCode 6) .emitHeader
      (write (bitsAt .circCode [true, false]) (jump .enter))
  | .enter => divide .width 7 [(.stride, true)] .enter (jump .testStride)
  | .testStride => .peek .stride (fun _ x => x) (.branch Option.isSome (jump .copyStride)
      (write [(.offset, true)] (jump (.returnCount 0))))
  | .copyStride => sweep .stride (fun _ => [(.width, true), (.scratch, true)]) .copyStride
      (onPop .scratch (fun _ => jump .makeShift) (jump .makeShift))
  | .makeShift => divide .scratch 3 [(.shift, true)] .makeShift (jump (.emitGate 0))
  | .emitGate g => write (bitsAt .circCode (padEnc (encNat 1 ++ encNat (tag g))))
      (jump (.arg g false 0))
  | .arg g second stage => sweep (argSource stage) (fun _ => argWrites g second stage)
      (.arg g second stage) (argDone g second stage)
  | .clearShift => sweep .shift (fun _ => []) .clearShift
      (write [(.frames, false)] (jump .copyWidth))
  | .copyWidth => sweep .width (fun _ => [(.frames, true), (.scratch, true)]) .copyWidth
      (beginFrame 6 .restoreWidth)
  | .restoreWidth => sweep .scratch (fun _ => [(.width, true)]) .restoreWidth (jump .enter)
  | .returnCount r => countUnary .frames Label.returnCount (fun r => r + 1)
      (fun r => if r = 0 then jump .returnDiscard else jump (.returnWidth r))
      (fun _ => write [(.circCode, false)] (jump .reverseCircuit)) r
  | .returnDiscard => scanUnary .frames [] .returnDiscard (jump (.returnCount 0))
  | .returnWidth r => scanUnary .frames [(.width, true), (.scratch, true)] (.returnWidth r)
      (write [(.frames, false)] (jump (.returnRestore r)))
  | .returnRestore r => sweep .scratch (fun _ => [(.frames, true)]) (.returnRestore r)
      (beginFrame (r.val - 1) .enter)
  | .reverseCircuit => sweep .circCode (fun bit => [(.output, bit)]) .reverseCircuit (jump .reverseWire)
  | .reverseWire => sweep .wireCode (fun bit => [(.output, bit)]) .reverseWire (jump .halt)
  | .halt => .load (fun _ => none) .halt

private def initial (s : Str) : Config := cfg .start (Function.update (fun _ => []) .input s)

private abbrev Run (a b : Config) (time : ℕ) :=
  EvalsToInTime (TM2.step program) a (some b) time

private def appendCircuit (S : Store) (bits : Str) : Store :=
  Function.update S .circCode (bits.reverse ++ S .circCode)

private lemma appendCircuit_append (S : Store) (a b : Str) :
    appendCircuit (appendCircuit S a) b = appendCircuit S (a ++ b) := by
  funext key
  by_cases h : key = .circCode <;> simp [appendCircuit, h, List.reverse_append, List.append_assoc]

private lemma deposit_bitsAt (dest : Stack) (bits : Str) (S : Store) :
    deposit (bitsAt dest bits) S = Function.update S dest (bits.reverse ++ S dest) := by
  funext k
  by_cases h : k = dest
  · subst k
    simp [bitsAt, deposit_apply, List.filterMap_map]
  · simp [bitsAt, deposit_apply, List.filterMap_map, h, Ne.symm h]

private def frame (remaining width : ℕ) (tail : Str) : Str :=
  unary remaining ++ false :: (unary width ++ false :: tail)

private lemma beginFrame_stepAux (r : ℕ) (next : Label) (localState : Option Bool) (S : Store) :
    stepAux (beginFrame r next) localState S =
      cfg next (Function.update S .frames (unary r ++ false :: S .frames)) := by
  have hBits : ((Stack.frames, false) :: trueAt .frames r) = bitsAt .frames (false :: unary r) := by
    simp [trueAt, bitsAt, unary]
  rw [beginFrame, hBits, stepAux_write, stepAux_jump, deposit_bitsAt]
  simp [unary, List.append_assoc]

private lemma iterate_returnCount (r : ℕ) (h : r < 7) :
    (fun x : Fin 7 => x + 1)^[r] 0 = ⟨r, h⟩ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    apply Fin.ext
    exact Nat.mod_eq_of_lt h

private def countFrameRun (remaining width : ℕ) (bound : remaining < 7)
    (tail : Str) (S : Store) (hFrames : S .frames = frame remaining width tail) :
    Run (cfg (.returnCount 0) S)
      (cfg (if remaining = 0 then .returnDiscard else .returnWidth ⟨remaining, bound⟩)
        (Function.update S .frames (unary width ++ false :: tail))) (remaining + 1) := by
  let done (r : Fin 7) : Cmd := if r = 0 then jump .returnDiscard else jump (.returnWidth r)
  let exhausted (_ : Fin 7) : Cmd := write [(.circCode, false)] (jump .reverseCircuit)
  have h := countUnaryExecution program .frames Label.returnCount (fun r => r + 1)
    done exhausted (fun r => by rfl) 0 S remaining (unary width ++ false :: tail) hFrames
  rw [iterate_returnCount remaining bound] at h
  have hZero : (⟨remaining, bound⟩ : Fin 7) = 0 ↔ remaining = 0 := Fin.ext_iff
  by_cases hr : remaining = 0
  · simpa only [done, hZero, if_pos hr, stepAux_jump] using h
  · simpa only [done, hZero, if_neg hr, stepAux_jump] using h

private def discardFrameRun (width : ℕ) (tail : Str) (S : Store)
    (hFrames : S .frames = unary width ++ false :: tail) :
    Run (cfg .returnDiscard S) (cfg (.returnCount 0) (Function.update S .frames tail)) (width + 1) := by
  have h := scanUnaryExecution program .frames [] .returnDiscard (jump (.returnCount 0))
    rfl (by simp) S width tail hFrames
  simpa only [List.flatten_replicate_nil, deposit, List.foldl_nil, stepAux_jump] using h

private def returnWidthData (S : Store) (width : ℕ) (tail : Str) : Store :=
  Function.update (Function.update (Function.update S .frames (false :: tail))
    .width (unary width)) .scratch (unary width)

private def readFrameWidthRun (r : Fin 7) (width : ℕ) (tail : Str) (S : Store)
    (hFrames : S .frames = unary width ++ false :: tail) (hWidth : S .width = [])
    (hScratch : S .scratch = []) :
    Run (cfg (.returnWidth r) S) (cfg (.returnRestore r) (returnWidthData S width tail)) (width + 1) := by
  let letters : List (Stack × Bool) := [(.width, true), (.scratch, true)]
  let done : Cmd := write [(.frames, false)] (jump (.returnRestore r))
  have hLetters : ∀ lt ∈ letters, lt.1 ≠ Stack.frames := by
    simp [letters]
  have h := scanUnaryExecution program .frames letters (.returnWidth r) done
    rfl hLetters S width tail hFrames
  let S' := deposit (List.replicate width letters).flatten (Function.update S .frames tail)
  change Run (cfg (.returnWidth r) S) (stepAux done (some false) S') (width + 1) at h
  have hData : deposit [(.frames, false)] S' = returnWidthData S width tail := by
    change Function.update S' .frames (false :: S' .frames) = returnWidthData S width tail
    funext stack
    cases stack <;>
      simp [S', letters, returnWidthData, deposit_replicate_apply, hWidth, hScratch, unary]
  rw [show stepAux done (some false) S' =
      cfg (.returnRestore r) (deposit [(.frames, false)] S') by
    simp [done, stepAux_write, stepAux_jump], hData] at h
  exact h

private def returnedFrameData (S : Store) (remaining width : ℕ) (tail : Str) : Store :=
  Function.update (Function.update S .frames (frame remaining width tail)) .width (unary width)

private def restoreFrameRun (r : Fin 7) (width : ℕ) (tail : Str) (S : Store)
    (hScratch : S .scratch = []) :
    Run (cfg (.returnRestore r) (returnWidthData S width tail))
      (cfg .enter (returnedFrameData S (r.val - 1) width tail)) (width + 1) := by
  let S₀ := returnWidthData S width tail
  let letters : Bool → List (Stack × Bool) := fun _ => [(.frames, true)]
  have hLetters : ∀ b lt, lt ∈ letters b → lt.1 ≠ Stack.scratch := by
    simp [letters]
  have h := sweepExecution program .scratch letters (.returnRestore r) (beginFrame (r.val - 1) .enter)
    rfl hLetters S₀
  have hSrc : S₀ .scratch = unary width := by simp [S₀, returnWidthData]
  rw [hSrc] at h
  let S' := deposit ((unary width).flatMap letters) (Function.update S₀ .scratch [])
  have hStore : S' = Function.update (Function.update S .width (unary width))
      .frames (unary width ++ false :: tail) := by
    funext stack
    unfold S'
    rw [deposit_flatMap_apply]
    cases stack <;> simp [S₀, letters, returnWidthData, unary, hScratch, List.flatMap_replicate]
  have hData : Function.update S' .frames (unary (r.val - 1) ++ false :: S' .frames) =
      returnedFrameData S (r.val - 1) width tail := by
    rw [hStore]
    funext stack
    cases stack <;> simp [returnedFrameData, frame]
  change Run (cfg (.returnRestore r) S₀)
    (stepAux (beginFrame (r.val - 1) .enter) none S') ((unary width).length + 1) at h
  rw [beginFrame_stepAux, hData] at h
  simpa only [unary, List.length_replicate] using h

/-- Return to the next sibling, or remove a frame when its last child has returned. -/
private def frameReturnRun (remaining width : ℕ) (bound : remaining < 7)
    (tail : Str) (S : Store) (hFrames : S .frames = frame remaining width tail)
    (hWidth : S .width = []) (hScratch : S .scratch = []) :
    Run (cfg (.returnCount 0) S)
      (if remaining = 0 then cfg (.returnCount 0) (Function.update S .frames tail)
        else cfg .enter (returnedFrameData S (remaining - 1) width tail))
      (remaining + 1 + 2 * (width + 1)) := by
  have hCount := countFrameRun remaining width bound tail S hFrames
  let S₀ := Function.update S .frames (unary width ++ false :: tail)
  by_cases hLast : remaining = 0
  · simp only [hLast, if_true] at hCount ⊢
    have hDiscard := discardFrameRun width tail S₀ (Function.update_self _ _ _)
    have hData : Function.update S₀ .frames tail = Function.update S .frames tail :=
      Function.update_idem _ _ _
    rw [hData] at hDiscard
    exact weaken (thenRun hCount hDiscard) (by omega)
  · simp only [hLast, if_false] at hCount ⊢
    let r : Fin 7 := ⟨remaining, bound⟩
    have hRead := readFrameWidthRun r width tail S₀ (Function.update_self _ _ _)
      (by simpa [S₀] using hWidth) (by simpa [S₀] using hScratch)
    have hRestore := restoreFrameRun r width tail S₀ (by simpa [S₀] using hScratch)
    have hData : returnedFrameData S₀ (r.val - 1) width tail =
        returnedFrameData S (remaining - 1) width tail := by
      simp [returnedFrameData, S₀, r, Function.update_idem]
    rw [hData] at hRestore
    exact weaken (thenRun (thenRun hCount hRead) hRestore) (by omega)

/-- Save a child's width and six remaining sibling jobs, then enter the first child. -/
private def pushFrameRun (width : ℕ) (tail : Str) (S : Store)
    (hFrames : S .frames = false :: tail) (hWidth : S .width = unary width)
    (hScratch : S .scratch = []) :
    Run (cfg .copyWidth S) (cfg .enter (Function.update S .frames (frame 6 width tail)))
      (2 * (width + 1)) := by
  let letters : Bool → List (Stack × Bool) := fun _ => [(.frames, true), (.scratch, true)]
  have hLetters : ∀ bit lt, lt ∈ letters bit → lt.1 ≠ Stack.width := by simp [letters]
  have hFirst := sweepExecution program .width letters .copyWidth (beginFrame 6 .restoreWidth)
    rfl hLetters S
  rw [hWidth] at hFirst
  let S' := deposit ((unary width).flatMap letters) (Function.update S .width [])
  let S₁ := Function.update (Function.update (Function.update S .width [])
    .frames (frame 6 width tail)) .scratch (unary width)
  have hStore : S' = Function.update (Function.update (Function.update S .width [])
      .frames (unary width ++ false :: tail)) .scratch (unary width) := by
    funext stack
    unfold S'
    rw [deposit_flatMap_apply]
    cases stack <;> simp [letters, unary, hFrames, hScratch, List.flatMap_replicate]
  have hFirstData : Function.update S' .frames (unary 6 ++ false :: S' .frames) = S₁ := by
    rw [hStore]
    funext stack
    cases stack <;> simp [S₁, frame]
  change Run (cfg .copyWidth S)
    (stepAux (beginFrame 6 .restoreWidth) none S') ((unary width).length + 1) at hFirst
  rw [beginFrame_stepAux, hFirstData] at hFirst
  let restoreLetters : Bool → List (Stack × Bool) := fun _ => [(.width, true)]
  have hRestoreLetters : ∀ bit lt, lt ∈ restoreLetters bit → lt.1 ≠ Stack.scratch := by
    simp [restoreLetters]
  have hRestore := sweepExecution program .scratch restoreLetters .restoreWidth (jump .enter)
    rfl hRestoreLetters S₁
  have hSrc : S₁ .scratch = unary width := by simp [S₁]
  rw [hSrc] at hRestore
  let S₂ := deposit ((unary width).flatMap restoreLetters) (Function.update S₁ .scratch [])
  have hRestoreData : S₂ = Function.update S .frames (frame 6 width tail) := by
    funext stack
    unfold S₂
    rw [deposit_flatMap_apply]
    cases stack <;> simp [S₁, restoreLetters, unary, hWidth, hScratch, List.flatMap_replicate]
  change Run (cfg .restoreWidth S₁) (stepAux (jump .enter) none S₂) ((unary width).length + 1) at hRestore
  rw [stepAux_jump, hRestoreData] at hRestore
  simpa only [unary, List.length_replicate, Nat.two_mul] using thenRun hFirst hRestore

/-- After returning from the entire tree, terminate the second tuple field. -/
private def emptyFramesRun (S : Store) (hFrames : S .frames = []) :
    Run (cfg (.returnCount 0) S)
      (cfg .reverseCircuit (Function.update S .circCode (false :: S .circCode))) 1 := by
  apply oneStep
  change some (stepAux (program (.returnCount 0)) none S) = _
  rw [program, countUnary, stepAux_onPop, hFrames, stepAux_write, stepAux_jump]
  rfl

private def reverseFieldRun (source : Stack) (hSource : source ≠ .output)
    (again next : Label) (hProgram : program again =
      sweep source (fun bit => [(.output, bit)]) again (jump next)) (S : Store) :
    Run (cfg again S) (cfg next
      (Function.update (Function.update S source []) .output ((S source).reverse ++ S .output)))
      ((S source).length + 1) := by
  let letters : Bool → List (Stack × Bool) := fun bit => [(.output, bit)]
  have hLetters : ∀ bit lt, lt ∈ letters bit → lt.1 ≠ source := by
    simp [letters, Ne.symm hSource]
  have h := sweepExecution program source letters again (jump next) hProgram hLetters S
  rw [stepAux_jump] at h
  have hData : deposit ((S source).flatMap letters) (Function.update S source []) =
      Function.update (Function.update S source []) .output ((S source).reverse ++ S .output) := by
    funext key
    rw [deposit_flatMap_apply]
    by_cases hk : key = .output
    · subst key
      simp [letters, Ne.symm hSource]
    · simp [letters, hk, Ne.symm hk]
  rw [hData] at h
  exact h

private def finished (S : Store) : Config :=
  ⟨none, none, Function.update (Function.update (Function.update S .circCode []) .wireCode [])
    .output ((S .wireCode).reverse ++ (S .circCode).reverse ++ S .output)⟩

/-- Restore both fields to forward order and halt. -/
private def finishEncoderRun (S : Store) :
    Run (cfg .reverseCircuit S) (finished S)
      ((S .circCode).length + 1 + ((S .wireCode).length + 1) + 1) := by
  let S₁ := Function.update (Function.update S .circCode []) .output
    ((S .circCode).reverse ++ S .output)
  let S₂ := Function.update (Function.update S₁ .wireCode []) .output
    ((S₁ .wireCode).reverse ++ S₁ .output)
  have hCircuit := reverseFieldRun .circCode (by decide) .reverseCircuit .reverseWire rfl S
  have hWire := reverseFieldRun .wireCode (by decide) .reverseWire .halt rfl S₁
  have hWireSize : S₁ .wireCode = S .wireCode := by simp [S₁]
  have hData : S₂ = (finished S).stk := by
    funext stack
    cases stack <;> simp [S₂, S₁, finished, List.append_assoc]
  have hHalt : TM2.step program (cfg .halt S₂) = some (finished S) := by
    change some (⟨none, none, S₂⟩ : Config) = _
    rw [hData]
    rfl
  have h := thenRun (thenRun hCircuit hWire) (oneStep hHalt)
  simpa only [hWireSize] using h

private def closedFields (S : Store) : Config :=
  finished (Function.update S .circCode (false :: S .circCode))

private lemma closedFields_output (S : Store) (hOutput : S .output = []) :
    (closedFields S).stk .output =
      (S .wireCode).reverse ++ (S .circCode).reverse ++ [false] := by
  simp [closedFields, finished, hOutput, List.append_assoc]

/-- Finish after the root has returned. The remaining work is proportional to the output. -/
private def finishRootRun (S : Store) (hEmpty : S .frames = []) (hOutput : S .output = []) :
    Run (cfg (.returnCount 0) S) (closedFields S) (((closedFields S).stk .output).length + 4) := by
  let S₁ := Function.update S .circCode (false :: S .circCode)
  have hStart := emptyFramesRun S hEmpty
  have hEnd := finishEncoderRun S₁
  have h := thenRun hStart hEnd
  change Run _ (closedFields S) _ at h
  apply weaken h
  rw [closedFields_output S hOutput]
  simp [S₁]
  omega

/-- Convert a bounded run to the witness shape used by the clocking theorem. -/
private theorem runClockWitness {start stop : Config} {bound : ℕ}
    (hRun : Run start stop bound) (hStart : start.l.isSome = true) (hStop : stop.l = none) :
    ∃ t ≤ bound, (flip bind (TM2.step program))^[t + 1] (some start) = some stop := by
  have hPos : hRun.steps ≠ 0 := by
    intro hZero
    have hSame : start = stop := by
      have he := hRun.evals_in_steps
      rw [hZero] at he
      exact Option.some.inj he
    simp [hSame, hStop] at hStart
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
  refine ⟨t, ?_, ?_⟩
  · have hB := hRun.steps_le_m
    omega
  · have he := hRun.evals_in_steps
    rw [ht] at he
    exact he

private def fixedWrite (label next : Label) (letters : List (Stack × Bool))
    (hProg : program label = write letters (jump next)) (S : Store) :
    Run (cfg label S) (cfg next (deposit letters S)) 1 := by
  apply oneStep
  change some (stepAux (program label) none S) = _
  rw [hProg, stepAux_write, stepAux_jump]

private def fixedSweep (source : Stack) (letters : List (Stack × Bool)) (again done : Label)
    (tail : List (Stack × Bool)) (hProg : program again = sweep source (fun _ => letters) again
      (write tail (jump done))) (hLetters : ∀ x ∈ letters, x.1 ≠ source)
    (S : Store) (n : ℕ) (hS : S source = unary n) :
    Run (cfg again S) (cfg done (deposit tail
      (deposit (List.replicate n letters).flatten (Function.update S source [])))) (n + 1) := by
  have h := sweepExecution program source (fun _ => letters) again (write tail (jump done))
    hProg (fun _ => hLetters) S
  simpa only [hS, unary, List.length_replicate, List.flatMap_replicate, stepAux_write, stepAux_jump] using h

private lemma componentLetters_mem (copies : ℕ) (x : Stack × Bool)
    (hx : x ∈ (.scratch, true) :: trueAt .circCode copies) : x.1 = .scratch ∨ x.1 = .circCode := by
  have h := List.mem_cons.1 hx
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (congrArg Prod.fst (List.eq_of_mem_replicate h))

private lemma componentDeposit (src : Stack) (hScratch : src ≠ .scratch) (hCircuit : src ≠ .circCode)
    (copies n : ℕ) (S : Store) (hs : S .scratch = []) :
    deposit (List.replicate n ((.scratch, true) :: trueAt .circCode copies)).flatten
      (Function.update S src []) =
      Function.update (Function.update (appendCircuit S (unary (n * copies))) src []) .scratch (unary n) := by
  funext k
  rw [deposit_replicate_apply]
  by_cases hS : k = .scratch
  · subst k
    simp [appendCircuit, trueAt, Ne.symm hScratch, hs, unary]
  · by_cases hC : k = .circCode
    · subst k
      simp [appendCircuit, trueAt, Ne.symm hCircuit, unary]
    · by_cases hk : k = src
      · subst k
        simp [appendCircuit, trueAt, hScratch, Ne.symm hScratch, Ne.symm hCircuit]
      · simp [appendCircuit, trueAt, hk, hS, hC, Ne.symm hS, Ne.symm hC]

private lemma componentRestore (src : Stack) (hScratch : src ≠ .scratch)
    (n : ℕ) (S : Store) (hsrc : S src = unary n) (hs : S .scratch = []) :
    deposit (List.replicate n [(src, true)]).flatten
      (Function.update (Function.update (Function.update S src []) .scratch (unary n)) .scratch []) = S := by
  funext k
  rw [deposit_replicate_apply]
  by_cases hk : k = src
  · subst k
    simp [hScratch, hsrc, unary]
  · by_cases hks : k = .scratch
    · subst k
      simp [hScratch, hs]
    · simp [hk, hks, Ne.symm hk]

private def componentRun (src : Stack) (hScratch : src ≠ .scratch) (hCircuit : src ≠ .circCode)
    (copies : ℕ) (emitting restore next : Label) (tail : Str)
    (hEmit : program emitting = sweep src (fun _ => (.scratch, true) :: trueAt .circCode copies)
      emitting (jump restore))
    (hRestore : program restore = sweep .scratch (fun _ => [(src, true)]) restore
      (write (bitsAt .circCode tail) (jump next)))
    (S : Store) (n : ℕ) (hsrc : S src = unary n) (hs : S .scratch = []) :
    Run (cfg emitting S) (cfg next (appendCircuit S (unary (n * copies) ++ tail)))
      ((n + 1) + (n + 1)) := by
  let S' := appendCircuit S (unary (n * copies))
  let S₁ := Function.update (Function.update S' src []) .scratch (unary n)
  have hFirst := fixedSweep src ((.scratch, true) :: trueAt .circCode copies) emitting restore []
    hEmit (fun x hx => (componentLetters_mem copies x hx).elim (fun h => by simpa [h] using hScratch.symm)
      (fun h => by simpa [h] using hCircuit.symm)) S n hsrc
  change Run (cfg emitting S) (cfg restore
    (deposit (List.replicate n ((.scratch, true) :: trueAt .circCode copies)).flatten
      (Function.update S src []))) (n + 1) at hFirst
  rw [componentDeposit src hScratch hCircuit copies n S hs] at hFirst
  have hSecond := fixedSweep .scratch [(src, true)] restore next (bitsAt .circCode tail)
    hRestore (fun x hx => by
      have h : x = (src, true) := List.mem_singleton.1 hx
      rw [h]
      exact hScratch) S₁ n (Function.update_self ..)
  have hSrc' : S' src = unary n := by simp [S', appendCircuit, hCircuit, hsrc]
  have hs' : S' .scratch = [] := by simp [S', appendCircuit, hs]
  change Run (cfg restore S₁) (cfg next (deposit (bitsAt .circCode tail)
    (deposit (List.replicate n [(src, true)]).flatten
      (Function.update (Function.update (Function.update S' src []) .scratch (unary n)) .scratch []))))
    (n + 1) at hSecond
  rw [componentRestore src hScratch n S' hSrc' hs', deposit_bitsAt] at hSecond
  change Run (cfg restore S₁) (cfg next (appendCircuit S' tail)) (n + 1) at hSecond
  exact (appendCircuit_append S _ tail) ▸ thenRun hFirst hSecond

private lemma padEnc_encNat (n : ℕ) : padEnc (encNat n) = unary (2 * n) ++ [true, false] := by
  simp only [padEnc, encNat, List.flatMap_append, List.flatMap_replicate,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change (List.replicate n (List.replicate 2 true)).flatten ++ [true, false] =
    unary (2 * n) ++ [true, false]
  rw [List.flatten_replicate_replicate, Nat.mul_comm]
  rfl

private lemma argBytes (o k d i : ℕ) :
    unary (o * 2) ++ unary (k * (2 * i)) ++ (unary (d * 2) ++ [true, false]) =
      padEnc (encNat (o + i * k + d)) := by
  simp only [padEnc_encNat, unary, ← List.append_assoc, List.replicate_append_replicate]
  congr 2
  ring

private def argRun (g : Fin 18) (second : Bool) (S : Store) (o k d : ℕ)
    (ho : S .offset = unary o) (hk : S .width = unary k) (hd : S .shift = unary d)
    (hs : S .scratch = []) :
    Run (cfg (.arg g second 0) S)
      (cfg (returnForArgument g second)
        (appendCircuit S (padEnc (encNat (o + (argumentWire g second).val * k + d)))))
      (2 * (o + k + d) + 6) := by
  let S₁ := appendCircuit S (unary (o * 2))
  let S₂ := appendCircuit S₁ (unary (k * (2 * (argumentWire g second).val)))
  have hO := componentRun .offset (by decide) (by decide) 2
    (.arg g second 0) (.arg g second 1) (.arg g second 2) [] rfl rfl S o ho hs
  simp only [List.append_nil] at hO
  have hK := componentRun .width (by decide) (by decide) (2 * (argumentWire g second).val)
    (.arg g second 2) (.arg g second 3) (.arg g second 4) [] rfl rfl S₁ k
    (by simpa [S₁, appendCircuit] using hk) (by simpa [S₁, appendCircuit] using hs)
  simp only [List.append_nil] at hK
  have hD := componentRun .shift (by decide) (by decide) 2
    (.arg g second 4) (.arg g second 5) (returnForArgument g second) [true, false] rfl rfl S₂ d
    (by simpa [S₂, S₁, appendCircuit] using hd) (by simpa [S₂, S₁, appendCircuit] using hs)
  have h := thenRun (thenRun hO hK) hD
  simp only [S₂, S₁, appendCircuit_append, List.append_assoc] at h
  have hBytes := argBytes o k d (argumentWire g second).val
  simp only [List.append_assoc] at hBytes
  rw [hBytes] at h
  exact weaken h (by omega)

private def nextGate (g : Fin 18) : Label :=
  if h : g.val + 1 < 18 then .emitGate ⟨g.val + 1, h⟩ else .clearShift

private def wireEncoding (o k d : ℕ) (q : Fin 7) : Str := encNat (o + q.val * k + d)

private def gateCode (o k d : ℕ) (g : Fin 18) : Str :=
  encNat 1 ++ encNat (tag g) ++ wireEncoding o k d (argumentWire g false) ++
    if tag g = 4 then wireEncoding o k d (argumentWire g true) else []

private lemma padEnc_append (a b : Str) : padEnc (a ++ b) = padEnc a ++ padEnc b :=
  List.flatMap_append

private def gateRun (g : Fin 18) (S : Store) (o k d : ℕ)
    (ho : S .offset = unary o) (hk : S .width = unary k) (hd : S .shift = unary d)
    (hs : S .scratch = []) :
    Run (cfg (.emitGate g) S) (cfg (nextGate g) (appendCircuit S (padEnc (gateCode o k d g))))
      (4 * (o + k + d) + 13) := by
  let headBits := padEnc (encNat 1 ++ encNat (tag g))
  let first := padEnc (wireEncoding o k d (argumentWire g false))
  let second := padEnc (wireEncoding o k d (argumentWire g true))
  let S₁ := appendCircuit S headBits
  let S₂ := appendCircuit S₁ first
  have hHeader := fixedWrite (.emitGate g) (.arg g false 0) (bitsAt .circCode headBits) rfl S
  rw [deposit_bitsAt] at hHeader
  change Run (cfg (.emitGate g) S) (cfg (.arg g false 0) S₁) 1 at hHeader
  have hFirst := argRun g false S₁ o k d (by simpa [S₁, appendCircuit] using ho)
    (by simpa [S₁, appendCircuit] using hk) (by simpa [S₁, appendCircuit] using hd)
    (by simpa [S₁, appendCircuit] using hs)
  change Run (cfg (.arg g false 0) S₁) (cfg (returnForArgument g false) S₂)
    (2 * (o + k + d) + 6) at hFirst
  by_cases hTag : tag g = 4
  · have hNext : returnForArgument g false = .arg g true 0 := by simp [returnForArgument, hTag]
    rw [hNext] at hFirst
    have hSecond := argRun g true S₂ o k d (by simpa [S₂, S₁, appendCircuit] using ho)
      (by simpa [S₂, S₁, appendCircuit] using hk) (by simpa [S₂, S₁, appendCircuit] using hd)
      (by simpa [S₂, S₁, appendCircuit] using hs)
    have hDone : returnForArgument g true = nextGate g := by simp [returnForArgument, nextGate]
    change Run (cfg (.arg g true 0) S₂) (cfg (returnForArgument g true) (appendCircuit S₂ second))
      (2 * (o + k + d) + 6) at hSecond
    rw [hDone] at hSecond
    have h := thenRun (thenRun hHeader hFirst) hSecond
    simp only [S₂, S₁, appendCircuit_append, List.append_assoc] at h
    simp only [headBits, first, second, padEnc_append, gateCode, hTag, if_true, List.append_assoc] at h ⊢
    exact weaken h (by omega)
  · have hDone : returnForArgument g false = nextGate g := by simp [returnForArgument, nextGate, hTag]
    rw [hDone] at hFirst
    have h := thenRun hHeader hFirst
    simp only [S₂, S₁, appendCircuit_append] at h
    simp only [headBits, first, padEnc_append, gateCode, hTag, if_false, List.append_nil, List.append_assoc] at h ⊢
    exact weaken h (by omega)

private def gatesFrom (o k d start : ℕ) : Str :=
  ((List.finRange 18).drop start).flatMap (gateCode o k d)

private lemma gatesFrom_cons (o k d : ℕ) (g : Fin 18) :
    gatesFrom o k d g.val = gateCode o k d g ++ gatesFrom o k d (g.val + 1) := by
  unfold gatesFrom
  rw [List.drop_eq_getElem_cons (show g.val < (List.finRange 18).length by simp),
    List.getElem_finRange, List.flatMap_cons]
  congr 2

private def gateRoundsRun (g : Fin 18) (S : Store) (o k d : ℕ)
    (ho : S .offset = unary o) (hk : S .width = unary k) (hd : S .shift = unary d)
    (hs : S .scratch = []) :
    Run (cfg (.emitGate g) S) (cfg .clearShift (appendCircuit S (padEnc (gatesFrom o k d g.val))))
      ((18 - g.val) * (4 * (o + k + d) + 13)) := by
  let S₁ := appendCircuit S (padEnc (gateCode o k d g))
  have hGate := gateRun g S o k d ho hk hd hs
  by_cases hNext : g.val + 1 < 18
  · let next : Fin 18 := ⟨g.val + 1, hNext⟩
    have hNextEq : nextGate g = .emitGate next := dif_pos hNext
    rw [hNextEq] at hGate
    have hRest := gateRoundsRun next S₁ o k d (by simpa [S₁, appendCircuit] using ho)
      (by simpa [S₁, appendCircuit] using hk) (by simpa [S₁, appendCircuit] using hd)
      (by simpa [S₁, appendCircuit] using hs)
    have h := thenRun hGate hRest
    rw [gatesFrom_cons, padEnc_append, ← appendCircuit_append]
    have hTime : 1 + (18 - next.val) = 18 - g.val := by dsimp [next]; omega
    rw [← hTime, Nat.add_mul, one_mul]
    exact h
  · have hEnd : nextGate g = .clearShift := dif_neg hNext
    rw [hEnd] at hGate
    have hDrop : gatesFrom o k d (g.val + 1) = [] := by
      unfold gatesFrom
      have he : 18 ≤ g.val + 1 := by omega
      have ht : (List.finRange 18).length ≤ g.val + 1 := by simpa using he
      rw [List.drop_eq_nil_of_le ht]
      rfl
    have hg : 18 - g.val = 1 := by omega
    rw [gatesFrom_cons, hDrop, List.append_nil, hg, one_mul]
    exact hGate
termination_by 18 - g.val
decreasing_by omega

private lemma baseLayers : baseEncoder = List.ofFn (fun g : Fin 18 => [gate g]) := by
  have hk (g : Fin 18) : baseEncoder.get (Fin.cast (show 18 = baseEncoder.length by decide) g) =
      [gate g] := by fin_cases g <;> rfl
  have hLen : baseEncoder.length = 18 := by decide
  have he : (List.ofFn fun g : Fin 18 => baseEncoder.get (Fin.cast hLen.symm g)) = baseEncoder := by
    have ho := List.ofFn_get baseEncoder
    exact ho
  simp_rw [hk] at he
  exact he.symm

private lemma compileBody_cons (v o : ℕ) :
    compileBody (v + 1) o = gatesFrom o (7 ^ v) ((7 ^ v - 1) / 3) 0 ++
      (List.ofFn fun i : Fin 7 => compileBody v (o + i.val * 7 ^ v)).flatten := by
  rw [compileBody]
  congr 1
  unfold gatesFrom
  simp only [List.drop_zero]
  change baseEncoder.flatMap (fun l => encStr (l.map fun g => match g with
    | .h i => encNat 0 ++ wireEncoding o (7 ^ v) ((7 ^ v - 1) / 3) i
    | .s i => encNat 1 ++ wireEncoding o (7 ^ v) ((7 ^ v - 1) / 3) i
    | .t i => encNat 2 ++ wireEncoding o (7 ^ v) ((7 ^ v - 1) / 3) i
    | .x i => encNat 3 ++ wireEncoding o (7 ^ v) ((7 ^ v - 1) / 3) i
    | .cnot i j _ => encNat 4 ++ wireEncoding o (7 ^ v) ((7 ^ v - 1) / 3) i ++
        wireEncoding o (7 ^ v) ((7 ^ v - 1) / 3) j)) = _
  rw [baseLayers, List.ofFn_eq_map, List.flatMap_map]
  congr 1
  funext g
  cases he : gate g <;> simp [tag, argumentWire, he, gateCode, encStr, List.append_assoc]

private structure Registers where
  input : Str := []
  output : Str := []
  wireCode : Str := []
  circCode : Str := []
  width : ℕ := 0
  stride : ℕ := 0
  offset : ℕ := 0
  shift : ℕ := 0
  scratch : ℕ := 0
  headerFuel : ℕ := 0
  wireFuel : ℕ := 0
  frames : Str := []

private def Registers.store (R : Registers) : Store
  | .input => R.input
  | .output => R.output
  | .wireCode => R.wireCode
  | .circCode => R.circCode
  | .width => unary R.width
  | .stride => unary R.stride
  | .offset => unary R.offset
  | .shift => unary R.shift
  | .scratch => unary R.scratch
  | .headerFuel => unary R.headerFuel
  | .wireFuel => unary R.wireFuel
  | .frames => R.frames

private def fixedDivide (source : Stack) (d : ℕ) (letters : List (Stack × Bool)) (again done : Label)
    (tail : List (Stack × Bool)) (hProg : program again = divide source d letters again
      (write tail (jump done))) (hd : 0 < d) (hLetters : ∀ x ∈ letters, x.1 ≠ source)
    (S : Store) (n : ℕ) (hS : S source = unary n) :
    Run (cfg again S) (cfg done (deposit tail
      (deposit (List.replicate (n / d) letters).flatten (Function.update S source [])))) (n / d + 1) := by
  have h := divideExecution program source d letters again (write tail (jump done))
    hProg hd hLetters S
  simpa only [hS, unary, List.length_replicate, stepAux_write, stepAux_jump] using h

private def pushedNode (R : Registers) : Registers :=
  {R with shift := 0, frames := frame 6 R.width R.frames}

/-- Clear the shift and install the frame before visiting a node's first child. -/
private def closeNodeRun (R : Registers) (hScratch : R.scratch = 0) :
    Run (cfg .clearShift R.store) (cfg .enter (pushedNode R).store)
      ((R.shift + 1) + 2 * (R.width + 1)) := by
  let R₁ : Registers := {R with shift := 0, frames := false :: R.frames}
  have hClear := fixedSweep .shift [] .clearShift .copyWidth [(.frames, false)] rfl
    (by simp) R.store R.shift rfl
  have hData : deposit [(.frames, false)] (deposit (List.replicate R.shift []).flatten
      (Function.update R.store .shift [])) = R₁.store := by
    simp only [List.flatten_replicate_nil, deposit, List.foldl_nil]
    funext k
    cases k <;> rfl
  rw [hData] at hClear
  have hPush := pushFrameRun R.width R.frames R₁.store rfl rfl
    (by simp [R₁, Registers.store, hScratch, unary])
  have hEnd : Function.update R₁.store .frames (frame 6 R.width R.frames) = (pushedNode R).store := by
    funext k
    cases k <;> rfl
  rw [hEnd] at hPush
  exact thenRun hClear hPush

private def resumedNode (R : Registers) (remaining width : ℕ) (tail : Str) : Registers :=
  { R with
    width := if remaining = 0 then 0 else width
    frames := if remaining = 0 then tail else frame (remaining - 1) width tail }

/-- Resume the parent after a child return. A nonempty sibling queue goes to `enter`. -/
private def resumeFrameRun (R : Registers) (remaining width : ℕ) (hCount : remaining < 7)
    (tail : Str) (hFrames : R.frames = frame remaining width tail)
    (hWidth : R.width = 0) (hScratch : R.scratch = 0) :
    Run (cfg (.returnCount 0) R.store)
      (cfg (if remaining = 0 then .returnCount 0 else .enter)
        (resumedNode R remaining width tail).store) (remaining + 1 + 2 * (width + 1)) := by
  have h := frameReturnRun remaining width hCount tail R.store hFrames
    (by simp [Registers.store, hWidth, unary]) (by simp [Registers.store, hScratch, unary])
  by_cases hLast : remaining = 0
  · rw [if_pos hLast] at h ⊢
    have hData : Function.update R.store .frames tail = (resumedNode R remaining width tail).store := by
      funext k
      cases k <;> simp [Registers.store, resumedNode, hLast, hWidth]
    rw [hData] at h
    exact h
  · rw [if_neg hLast] at h ⊢
    have hData : returnedFrameData R.store (remaining - 1) width tail =
        (resumedNode R remaining width tail).store := by
      funext k
      cases k <;> simp [Registers.store, resumedNode, hLast, returnedFrameData]
    rw [hData] at h
    exact h

private lemma appendCircuit_store (R : Registers) (bits : Str) :
    appendCircuit R.store bits = ({R with circCode := bits.reverse ++ R.circCode} : Registers).store := by
  funext k
  cases k <;> rfl

private lemma selfDelim_unary (n : ℕ) : selfDelim (unary n) = unary (2 * n) ++ [false] := by
  simp only [selfDelim, unary, List.flatMap_replicate]
  change (List.replicate n (List.replicate 2 true)).flatten ++ [false] = _
  rw [List.flatten_replicate_replicate, Nat.mul_comm]

private def rootRec (n : ℕ) : Registers :=
  { width := n, wireCode := (selfDelim (unary ((n - 1) / 3))).reverse,
    circCode := (padEnc (encNat (3 * (n - 1)))).reverse }

private def initialRun (n : ℕ) : Run (initial (unary (n + 1)))
    (cfg .enter (rootRec (n + 1)).store) (1 + (n + 1) + (n / 3 + 1) + (n + 1)) := by
  let R₀ : Registers := { input := unary n, width := 1 }
  let R₁ : Registers := { width := n + 1, wireFuel := n, headerFuel := n }
  let R₂ : Registers := { R₁ with wireFuel := 0, wireCode := false :: unary (2 * (n / 3)) }
  have hStart : Run (initial (unary (n + 1))) (cfg .countInput R₀.store) 1 := by
    apply oneStep
    change some (stepAux (program .start) none (Function.update (fun _ => []) .input (unary (n + 1)))) = _
    rw [program, stepAux_onPop]
    simp only [Function.update_self, unary, List.replicate_succ, stepAux_write, stepAux_jump]
    congr 2
    funext k
    cases k <;> simp [deposit_apply, R₀, Registers.store, unary]
  have hScan := fixedSweep .input [(.width, true), (.headerFuel, true), (.wireFuel, true)]
    .countInput .countWire [] rfl (by simp) R₀.store n rfl
  have hScanStore : deposit (List.replicate n
      [(.width, true), (.headerFuel, true), (.wireFuel, true)]).flatten
      (Function.update R₀.store .input []) = R₁.store := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [R₀, R₁, Registers.store, unary, List.replicate_succ]
    change List.replicate n true ++ List.replicate 1 true = _
    rw [List.replicate_append_replicate, List.replicate_succ]
  change Run (cfg .countInput R₀.store) (cfg .countWire
    (deposit (List.replicate n [(.width, true), (.headerFuel, true), (.wireFuel, true)]).flatten
      (Function.update R₀.store .input []))) (n + 1) at hScan
  rw [hScanStore] at hScan
  have hWire := fixedDivide .wireFuel 3 (trueAt .wireCode 2) .countWire .emitHeader
    [(.wireCode, false)] rfl (by decide) (by decide) R₁.store n rfl
  have hWireStore : deposit [(.wireCode, false)]
      (deposit (List.replicate (n / 3) (trueAt .wireCode 2)).flatten
        (Function.update R₁.store .wireFuel [])) = R₂.store := by
    funext k
    rw [deposit_apply, deposit_replicate_apply]
    cases k <;> simp [R₁, R₂, Registers.store, trueAt, unary]
    change (List.replicate (n / 3) (List.replicate 2 true)).flatten = _
    rw [List.flatten_replicate_replicate, Nat.mul_comm]
  rw [hWireStore] at hWire
  have hHeader := fixedSweep .headerFuel (trueAt .circCode 6) .emitHeader .enter
    (bitsAt .circCode [true, false]) rfl (by decide) R₂.store n rfl
  have hHeaderStore : deposit (bitsAt .circCode [true, false])
      (deposit (List.replicate n (trueAt .circCode 6)).flatten
        (Function.update R₂.store .headerFuel [])) = (rootRec (n + 1)).store := by
    funext k
    rw [deposit_apply, deposit_replicate_apply]
    cases k <;> simp only [rootRec, selfDelim_unary, padEnc_encNat, List.reverse_append] <;>
      simp [R₁, R₂, Registers.store, trueAt, bitsAt, unary]
    change (List.replicate n (List.replicate 6 true)).flatten = List.replicate (2 * (3 * n)) true
    rw [List.flatten_replicate_replicate]
    congr 1
    omega
  rw [hHeaderStore] at hHeader
  exact thenRun (thenRun (thenRun hStart hScan) hWire) hHeader

private def visitedLeaf (R : Registers) : Registers := {R with width := 0, offset := R.offset + 1}

private def leafRun (R : Registers) (hw : R.width = 1) (hs : R.stride = 0) :
    Run (cfg .enter R.store) (cfg (.returnCount 0) (visitedLeaf R).store) 2 := by
  let R₁ : Registers := {R with width := 0}
  have hDivide := fixedDivide .width 7 [(.stride, true)] .enter .testStride [] rfl
    (by decide) (by decide) R.store 1 (by simp [Registers.store, hw])
  have hS : Function.update R.store .width [] = R₁.store := by
    funext k
    cases k <;> rfl
  change Run (cfg .enter R.store) (cfg .testStride (Function.update R.store .width [])) 1 at hDivide
  rw [hS] at hDivide
  have hVisit : Run (cfg .testStride R₁.store) (cfg (.returnCount 0) (visitedLeaf R).store) 1 := by
    apply oneStep
    change some (stepAux (program .testStride) none R₁.store) = _
    have hl : (R₁.store .stride).head? = none := by simp [R₁, Registers.store, hs, unary]
    simp only [program, stepAux.eq_2, hl, stepAux.eq_5, Option.isSome_none, stepAux_write, stepAux_jump]
    change some (cfg (Label.returnCount 0) (deposit [(.offset, true)] R₁.store)) = _
    congr 2
    funext k
    cases k <;> simp [R₁, Registers.store, visitedLeaf, deposit_apply, unary, List.replicate_succ]
  exact thenRun hDivide hVisit

private def prepNode (R : Registers) (k : ℕ) : Registers :=
  { R with width := k, stride := 0, scratch := 0, shift := (k - 1) / 3 }

private def prepareNodeRun (R : Registers) (k : ℕ) (hk : 0 < k)
    (hw : R.width = 7 * k) (hst : R.stride = 0) (hsc : R.scratch = 0) (hsh : R.shift = 0) :
    Run (cfg .enter R.store) (cfg (.emitGate 0) (prepNode R k).store) (4 * (k + 1)) := by
  let R₁ : Registers := {R with width := 0, stride := k}
  let R₂ : Registers := {R₁ with width := k, stride := 0, scratch := k}
  let R₃ : Registers := {R₂ with scratch := k - 1}
  have hDivide := fixedDivide .width 7 [(.stride, true)] .enter .testStride [] rfl
    (by decide) (by decide) R.store (7 * k) (by simp [Registers.store, hw])
  have hDStore : deposit (List.replicate ((7 * k) / 7) [(.stride, true)]).flatten
      (Function.update R.store .width []) = R₁.store := by
    have hMul : (7 * k) / 7 = k := by rw [Nat.mul_comm, Nat.mul_div_cancel _ (by decide)]
    rw [hMul]
    funext s
    rw [deposit_replicate_apply]
    cases s <;> simp [Registers.store, R₁, hst, unary]
  change Run (cfg .enter R.store) (cfg .testStride
    (deposit (List.replicate ((7 * k) / 7) [(.stride, true)]).flatten
      (Function.update R.store .width []))) ((7 * k) / 7 + 1) at hDivide
  rw [hDStore] at hDivide
  have hTest : Run (cfg .testStride R₁.store) (cfg .copyStride R₁.store) 1 := by
    apply oneStep
    change some (stepAux (program .testStride) none R₁.store) = _
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp [program, stepAux, R₁, Registers.store, unary, List.replicate_succ, jump, cfg]
  have hCopy := sweepExecution program .stride (fun _ => [(.width, true), (.scratch, true)])
    .copyStride (onPop .scratch (fun _ => jump .makeShift) (jump .makeShift)) rfl (by decide) R₁.store
  have hCStore : deposit ((R₁.store .stride).flatMap (fun _ => [(.width, true), (.scratch, true)]))
      (Function.update R₁.store .stride []) = R₂.store := by
    simp only [R₁, Registers.store, unary, List.flatMap_replicate]
    funext s
    rw [deposit_replicate_apply]
    cases s <;> simp [Registers.store, R₂, R₁, hsc, unary]
  rw [hCStore, stepAux_onPop] at hCopy
  have hScratch : R₂.store .scratch = true :: unary (k - 1) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp [Registers.store, R₂, unary, List.replicate_succ]
  have hSStore : Function.update R₂.store .scratch (unary (k - 1)) = R₃.store := by
    funext s
    cases s <;> rfl
  simp only [hScratch, stepAux_jump] at hCopy
  rw [hSStore] at hCopy
  have hShift := fixedDivide .scratch 3 [(.shift, true)] .makeShift (.emitGate 0) [] rfl
    (by decide) (by decide) R₃.store (k - 1) rfl
  have hShStore : deposit (List.replicate ((k - 1) / 3) [(.shift, true)]).flatten
      (Function.update R₃.store .scratch []) = (prepNode R k).store := by
    funext s
    rw [deposit_replicate_apply]
    cases s <;> simp [Registers.store, prepNode, R₃, R₂, R₁, hsh, unary]
  change Run (cfg .makeShift R₃.store) (cfg (.emitGate 0)
    (deposit (List.replicate ((k - 1) / 3) [(.shift, true)]).flatten
      (Function.update R₃.store .scratch []))) ((k - 1) / 3 + 1) at hShift
  rw [hShStore] at hShift
  have h := thenRun (thenRun (thenRun hDivide hTest) hCopy) hShift
  simp only [R₁, Registers.store, unary, List.length_replicate] at h
  exact weaken h (by omega)

private def treeBudget (v T : ℕ) : ℕ := 1000 * (2 * 7 ^ v - 1) * (T + 1)

private def treeResult (R : Registers) (v : ℕ) : Registers :=
  { R with
    width := 0
    offset := R.offset + 7 ^ v
    circCode := (padEnc (compileBody v R.offset)).reverse ++ R.circCode }

private def childSeriesBody (v : ℕ) : ℕ → ℕ → Str
  | 0, _ => []
  | r + 1, o => compileBody v o ++ childSeriesBody v r (o + 7 ^ v)

private lemma childSeriesBody_ofFn (v r o : ℕ) :
    childSeriesBody v r o = (List.ofFn fun i : Fin r => compileBody v (o + i.val * 7 ^ v)).flatten := by
  induction r generalizing o with
  | zero => rfl
  | succ r ih =>
    simp only [childSeriesBody, List.ofFn_succ, List.flatten_cons, ih, Fin.val_zero, zero_mul, add_zero,
      Fin.val_succ, Nat.succ_mul]
    congr 2
    apply congrArg (fun f : Fin r → Str => List.ofFn f)
    funext i
    congr 1
    omega

private def seriesResult (R : Registers) (v r : ℕ) (tail : Str) : Registers :=
  { R with
    width := 0
    offset := R.offset + r * 7 ^ v
    frames := tail
    circCode := (padEnc (childSeriesBody v r R.offset)).reverse ++ R.circCode }

private def childSeriesRun (v T : ℕ)
    (runChild : ∀ (R : Registers), R.width = 7 ^ v → R.stride = 0 → R.scratch = 0 → R.shift = 0 →
      R.offset + 7 ^ v ≤ T → Run (cfg .enter R.store)
        (cfg (.returnCount 0) (treeResult R v).store) (treeBudget v T))
    (remaining : ℕ) (R : Registers) (tail : Str) (hRem : remaining < 7)
    (hw : R.width = 7 ^ v) (hst : R.stride = 0) (hsc : R.scratch = 0) (hsh : R.shift = 0)
    (hf : R.frames = frame remaining (7 ^ v) tail) (hCap : R.offset + (remaining + 1) * 7 ^ v ≤ T) :
    Run (cfg .enter R.store) (cfg (.returnCount 0) (seriesResult R v (remaining + 1) tail).store)
      ((remaining + 1) * (treeBudget v T + 7 + 2 * (7 ^ v + 1))) := by
  have hDest : R.offset + 7 ^ v ≤ T := by
    rw [Nat.succ_mul] at hCap
    omega
  have hRun := runChild R hw hst hsc hsh hDest
  have hNext := resumeFrameRun (treeResult R v) remaining (7 ^ v) hRem tail hf rfl hsc
  cases remaining with
  | zero =>
    change Run (cfg (.returnCount 0) (treeResult R v).store)
      (cfg (.returnCount 0) (resumedNode (treeResult R v) 0 (7 ^ v) tail).store) _ at hNext
    have hResult : resumedNode (treeResult R v) 0 (7 ^ v) tail = seriesResult R v 1 tail := by
      simp [resumedNode, treeResult, seriesResult, childSeriesBody]
    rw [hResult] at hNext
    exact weaken (thenRun hRun hNext) (by omega)
  | succ remaining =>
    let next := resumedNode (treeResult R v) (remaining + 1) (7 ^ v) tail
    have hnWidth : next.width = 7 ^ v := by simp [next, resumedNode]
    have hnFrame : next.frames = frame remaining (7 ^ v) tail := by simp [next, resumedNode]
    have hnCap : next.offset + (remaining + 1) * 7 ^ v ≤ T := by
      simp only [next, resumedNode, treeResult]
      rw [Nat.succ_mul (remaining + 1)] at hCap
      omega
    change Run (cfg (.returnCount 0) (treeResult R v).store) (cfg .enter next.store) _ at hNext
    have hTail := childSeriesRun v T runChild remaining next tail (by omega) hnWidth hst hsc hsh hnFrame hnCap
    have hResult : seriesResult next v (remaining + 1) tail = seriesResult R v (remaining + 1 + 1) tail := by
      simp [next, resumedNode, treeResult, seriesResult, childSeriesBody, Nat.succ_mul, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm, List.reverse_append, padEnc_append, List.append_assoc]
    rw [hResult] at hTail
    have h := thenRun (thenRun hRun hNext) hTail
    refine weaken h ?_
    rw [Nat.succ_mul (remaining + 1)]
    omega

private lemma treeBudget_succ (v T : ℕ) :
    treeBudget (v + 1) T = 7 * treeBudget v T + 6000 * (T + 1) := by
  unfold treeBudget
  rw [pow_succ' 7 v]
  have hv : 0 < (7 : ℕ) ^ v := by positivity
  have he : 2 * (7 * 7 ^ v) - 1 = 7 * (2 * 7 ^ v - 1) + 6 := by omega
  rw [he]
  ring

private def treeRun (v T : ℕ) (R : Registers)
    (hw : R.width = 7 ^ v) (hst : R.stride = 0) (hsc : R.scratch = 0) (hsh : R.shift = 0)
    (hCap : R.offset + 7 ^ v ≤ T) :
    Run (cfg .enter R.store) (cfg (.returnCount 0) (treeResult R v).store) (treeBudget v T) := by
  induction v generalizing R with
  | zero =>
    have h := leafRun R hw hst
    have he : visitedLeaf R = treeResult R 0 := by simp [visitedLeaf, treeResult, compileBody, padEnc]
    rw [he] at h
    exact weaken h (by simp [treeBudget]; omega)
  | succ v ih =>
    let k := (7 : ℕ) ^ v
    let R₁ := prepNode R k
    let R₂ : Registers := { R₁ with circCode := (padEnc (gatesFrom R.offset k ((k - 1) / 3) 0)).reverse ++ R.circCode }
    let R₃ := pushedNode R₂
    have hk : 0 < k := by dsimp [k]; positivity
    have hw' : R.width = 7 * k := by rw [hw, pow_succ']
    have hEnter := prepareNodeRun R k hk hw' hst hsc hsh
    have hGates := gateRoundsRun 0 R₁.store R.offset k ((k - 1) / 3) rfl rfl rfl rfl
    rw [appendCircuit_store] at hGates
    change Run (cfg (.emitGate 0) R₁.store) (cfg .clearShift R₂.store)
      (18 * (4 * (R.offset + k + (k - 1) / 3) + 13)) at hGates
    have hFirst := closeNodeRun R₂ rfl
    have hCap' : R₃.offset + (6 + 1) * 7 ^ v ≤ T := by
      change R.offset + 7 * k ≤ T
      rwa [pow_succ'] at hCap
    have hSeries := childSeriesRun v T (fun S hw hst hsc hsh hcap => ih S hw hst hsc hsh hcap)
      6 R₃ R.frames (by decide) rfl rfl rfl rfl rfl hCap'
    have hEq : seriesResult R₃ v (6 + 1) R.frames = treeResult R (v + 1) := by
      simp [seriesResult, R₃, pushedNode, R₂, R₁, prepNode, treeResult, compileBody_cons,
        childSeriesBody_ofFn, padEnc_append, List.reverse_append, List.append_assoc,
        k, pow_succ' 7 v, hst, hsc, hsh]
    rw [hEq] at hSeries
    have hCombined := thenRun (thenRun (thenRun hEnter hGates) hFirst) hSeries
    refine weaken hCombined ?_
    rw [treeBudget_succ]
    change 4 * (k + 1) + 18 * (4 * (R.offset + k + (k - 1) / 3) + 13) +
      (((k - 1) / 3 + 1) + 2 * (k + 1)) +
      (7 * (treeBudget v T + 7 + 2 * (k + 1))) ≤ 7 * treeBudget v T + 6000 * (T + 1)
    change R.offset + 7 * k ≤ T at hCap'
    omega

private def traversedRoot (v : ℕ) : Registers :=
  { rootRec (7 ^ v) with
    width := 0
    offset := 7 ^ v
    circCode := (padEnc (compileBody v 0)).reverse ++ (rootRec (7 ^ v)).circCode }

private lemma traversedRoot_output (v : ℕ) :
    (closedFields (traversedRoot v).store).stk .output = compileEncoder (unary (7 ^ v)) := by
  rw [closedFields_output _ rfl]
  simp only [traversedRoot, rootRec, Registers.store, List.reverse_append, List.reverse_reverse]
  unfold compileEncoder
  rw [show (unary (7 ^ v)).length = 7 ^ v by simp [unary],
    Nat.log_pow (by decide : 1 < (7 : ℕ))]
  change selfDelim (unary ((7 ^ v - 1) / 3)) ++
      (padEnc (encNat (3 * (7 ^ v - 1))) ++ padEnc (compileBody v 0)) ++ [false] =
    selfDelim (unary ((7 ^ v - 1) / 3)) ++
      (selfDelim (encNat (3 * (7 ^ v - 1)) ++ compileBody v 0) ++ [])
  simp [selfDelim, padEnc, List.append_assoc]

private theorem encoder_polytime_of_traversal
    (hInit : ∀ n : ℕ, 0 < n →
      Run (initial (unary n)) (cfg .enter (rootRec n).store) (4 * (n + 1)))
    (hTree : ∀ v : ℕ, 1 ≤ v →
      Run (cfg .enter (rootRec (7 ^ v)).store)
        (cfg (.returnCount 0) (traversedRoot v).store) (10000 * (7 ^ v + 1) ^ 2)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v : ℕ, 1 ≤ v →
      f (unary (7 ^ v)) = tup [unary (encoderInput v).val, encCirc (encoder v)] := by
  let inp (v : {v : ℕ // 1 ≤ v}) := unary (7 ^ v.val)
  let out (v : {v : ℕ // 1 ≤ v}) := compileEncoder (inp v)
  have hClock : ∀ v : {v : ℕ // 1 ≤ v}, ∃ t ≤ ((inp v).length + 20000) ^ 3,
      ∃ cf : Config, (flip bind (TM2.step program))^[t + 1] (some (initial (inp v))) = some cf ∧
        cf.l = none ∧ cf.stk .output = out v := by
    intro v
    let n := 7 ^ v.val
    let S := (traversedRoot v.val).store
    have hn : 0 < n := by dsimp [n]; positivity
    have hStart := hInit n hn
    have hTraverse := hTree v.val v.property
    have hEnd := finishRootRun S rfl rfl
    have hRun := thenRun (thenRun hStart hTraverse) hEnd
    have hValue : (closedFields S).stk .output = out v := traversedRoot_output v.val
    have hSize : (out v).length ≤ 100 * (n + 1) ^ 2 := by
      simpa [out, inp, unary, n] using compileEncoder_length (inp v)
    have hSquare : n + 1 ≤ (n + 1) ^ 2 := by
      rw [pow_two]
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (n + 1) (Nat.le_add_left 1 n)
    have hBound : 4 * (n + 1) + 10000 * (n + 1) ^ 2 + ((closedFields S).stk .output).length + 4 ≤
        11000 * (n + 1) ^ 2 := by
      rw [hValue]
      omega
    have hCompare : 11000 * (n + 1) ^ 2 ≤ (n + 20000) ^ 3 := by
      rw [pow_succ' (n + 20000) 2]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have hClockTime : 4 * (n + 1) + 10000 * (n + 1) ^ 2 + (((closedFields S).stk .output).length + 4) ≤
        ((inp v).length + 20000) ^ 3 := by
      change _ ≤ ((unary n).length + 20000) ^ 3
      rw [show (unary n).length = n by simp [unary]]
      exact (by simpa only [Nat.add_assoc] using hBound : _ ≤ 11000 * (n + 1) ^ 2).trans hCompare
    obtain ⟨t, hTime, hEval⟩ := runClockWitness (weaken hRun hClockTime) rfl rfl
    exact ⟨t, hTime, closedFields S, hEval, rfl, hValue⟩
  obtain ⟨f, hPoly, hEncode⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output program .start 20000 3 none
    (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro v
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, initial, cfg] using hClock v)
  exact ⟨f, hPoly, fun v hv => (hEncode ⟨v, hv⟩).trans (compileEncoder_correct v)⟩


/-- The explicit concatenated Steane encoder has a polynomial-time classical generator. -/
theorem _root_.QSampVerif.Steane.encoder_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v : ℕ, 1 ≤ v →
      f (unary (7 ^ v)) = tup [unary (encoderInput v).val, encCirc (encoder v)] := by
  apply encoder_polytime_of_traversal
  · intro n hn
    cases n with
    | zero => omega
    | succ m => exact weaken (initialRun m) (by omega)
  · intro v _
    let n := 7 ^ v
    let R := rootRec n
    have h := treeRun v n R rfl rfl rfl rfl (by simp [R, rootRec, n])
    have hResult : treeResult R v = traversedRoot v := by
      simp [R, n, treeResult, traversedRoot, rootRec]
    rw [hResult] at h
    apply weaken h
    change 1000 * (2 * n - 1) * (n + 1) ≤ 10000 * (n + 1) ^ 2
    calc
      _ ≤ 2000 * (n + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [Nat.mul_assoc, ← pow_two]; omega

end QSampVerif.Steane.CompilerMachine
