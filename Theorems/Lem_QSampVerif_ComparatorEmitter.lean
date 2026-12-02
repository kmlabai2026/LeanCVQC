import Definitions.Def_QAlgorithms_ClassicalStringComputability
import Definitions.Def_QAlgorithms_ClassicalUnaryInput
import Definitions.QSampVerif_BinaryTM2
import Definitions.QSampVerif_ReversibleComparison
import Theorems.Lem_QSampVerif_DyadicEndpointBits

set_option autoImplicit false

namespace QSampVerif.ComparatorEmitter

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution discardExecution)

/-- A one-bit tag followed by one or three self-delimiting unary wire indices. -/
def encodeGate : ReversibleBitGate → Str
  | .flip t => false :: encNat t
  | .toffoli a b t => true :: (encNat a ++ encNat b ++ encNat t)

/-- Concatenation of individually self-delimiting instructions, in execution order. -/
def encodeWord (word : List ReversibleBitGate) : Str := word.flatMap encodeGate

private def readWire : Str → Option (ℕ × Str)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (readWire rest).map fun (n, tail) => (n + 1, tail)

private theorem readWire_encNat_append (n : ℕ) (rest : Str) :
    readWire (encNat n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change readWire (true :: (encNat n ++ rest)) = _
    simp [readWire, ih]

/-- Consume a single instruction and return the unread suffix. -/
def decodeGate : Str → Option (ReversibleBitGate × Str)
  | [] => none
  | false :: rest => (readWire rest).map fun (n, tail) => (.flip n, tail)
  | true :: rest => do
    let (a, rest) ← readWire rest
    let (b, rest) ← readWire rest
    let (t, rest) ← readWire rest
    return (.toffoli a b t, rest)

theorem decodeGate_encodeGate_append (g : ReversibleBitGate) (rest : Str) :
    decodeGate (encodeGate g ++ rest) = some (g, rest) := by
  cases g <;> simp [decodeGate, encodeGate, List.append_assoc, readWire_encNat_append]

private inductive Counter where
  | ticket | previous
  deriving DecidableEq

private instance : Fintype Counter where
  elems := {.ticket, .previous}
  complete c := by cases c <;> decide

private inductive Field where
  | tag (bit : Bool)
  | wire (counter : Counter) (next : Bool)

private def fieldNumber (x p : ℕ) : Counter → ℕ
  | .ticket => x
  | .previous => p

private def Field.render (x p : ℕ) : Field → Str
  | .tag bit => [bit]
  | .wire c next => encNat (fieldNumber x p c + next.toNat)

private def fields (b : Bool) : List Field :=
  if b then
    [.tag false, .wire .previous false, .tag true, .wire .ticket false, .wire .previous false,
      .wire .previous true, .tag false, .wire .previous false, .tag false, .wire .previous true]
  else
    [.tag false, .wire .ticket false, .tag true, .wire .ticket false, .wire .previous false,
      .wire .previous true, .tag false, .wire .ticket false]

private theorem fields_length (b : Bool) : (fields b).length ≤ 10 := by cases b <;> decide

private theorem fields_render (b : Bool) (x p : ℕ) :
    (fields b).flatMap (Field.render x p) = encodeWord (compareBitGates x p (p + 1) b) := by
  cases b <;> simp [fields, encodeWord, encodeGate, Field.render, fieldNumber, compareBitGates,
    Bool.toNat, List.append_assoc]

private inductive Stack where
  | threshold | ticket | previous | scratch | reversed | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.threshold, .ticket, .previous, .scratch, .reversed, .output}
  complete k := by cases k <;> decide

private def counterStack : Counter → Stack
  | .ticket => .ticket
  | .previous => .previous

private inductive Label where
  | read | readInterval | restoreThreshold | prefix
  | field (bit : Bool) (stage : Fin 11)
  | copy (bit : Bool) (stage : Fin 11) (counter : Counter)
  | restore (bit : Bool) (stage : Fin 11) (counter : Counter)
  | finishTicket | resetTicket | loadUpper | saveUpperCount | finishTail
  | drainTicket | finishPrevious | finishOutput
  deriving DecidableEq, Fintype

private def advance (j : Fin 11) : Fin 11 := j + 1

private theorem advance_val (j : Fin 11) (h : j.val < 10) :
    (advance j).val = j.val + 1 := by
  change (j.val + 1) % 11 = j.val + 1
  exact Nat.mod_eq_of_lt (by omega)

private def readWrites (b : Bool) : List (Stack × Bool) := [(.scratch, b), (.previous, true)]
private def copyWrites : List (Stack × Bool) := [(.scratch, true), (.reversed, true)]
private def prefixAdvance : List (Stack × Bool) := [(.ticket, true), (.previous, true)]
private def writeExtra (next : Bool) : List (Stack × Bool) := if next then [(.reversed, true)] else []
private def intervalReadWrites (lo hi : Bool) : List (Stack × Bool) :=
  [(.scratch, lo), (.output, hi), (.previous, true)]
private def intervalReadStop : Stmt Stack Label :=
  write [(.output, false)] (jump .restoreThreshold)
private def upperWrites (bit : Bool) : List (Stack × Bool) := [(.threshold, bit), (.scratch, true)]

private def program : Label → Stmt Stack Label
  | .read => sweep .threshold readWrites .read (jump .restoreThreshold)
  | .readInterval => onPop .threshold (fun lo =>
      onPop .threshold (fun hi => write (intervalReadWrites lo hi) (jump .readInterval))
        intervalReadStop) intervalReadStop
  | .restoreThreshold => sweep .scratch (fun bit => [(.threshold, bit)]) .restoreThreshold (jump .prefix)
  | .prefix => onPop .threshold (fun bit => jump (.field bit 0)) (jump .finishTicket)
  | .field b j =>
    match (fields b)[j.val]? with
    | none => write prefixAdvance (jump .prefix)
    | some (.tag tag) => write [(.reversed, tag)] (jump (.field b (advance j)))
    | some (.wire c next) => write (writeExtra next) (jump (.copy b j c))
  | .copy b j c => sweep (counterStack c) (fun _ => copyWrites) (.copy b j c)
      (write [(.reversed, false)] (jump (.restore b j c)))
  | .restore b j c => sweep .scratch (fun bit => [(counterStack c, bit)]) (.restore b j c)
      (jump (.field b (advance j)))
  | .finishTicket => onPop .output
      (fun marker => jump (if marker then .finishTail else .resetTicket)) (jump .drainTicket)
  | .resetTicket => sweep .ticket (fun _ => []) .resetTicket (jump .loadUpper)
  | .loadUpper => sweep .output upperWrites .loadUpper
      (write [(.previous, true)] (jump .saveUpperCount))
  | .saveUpperCount => sweep .scratch (fun _ => [(.output, true)]) .saveUpperCount
      (write [(.output, true)] (jump .prefix))
  | .finishTail => sweep .output (fun bit => [(.ticket, bit)]) .finishTail (jump (.field false 0))
  | .drainTicket => sweep .ticket (fun _ => []) .drainTicket (jump .finishPrevious)
  | .finishPrevious => sweep .previous (fun _ => []) .finishPrevious (jump .finishOutput)
  | .finishOutput => sweep .reversed (fun bit => [(.output, bit)]) .finishOutput .halt

private abbrev Config := Cfg Stack Label
private abbrev Run (a b : Config) (n : ℕ) := EvalsToInTime (TM2.step program) a (some b) n

private def store (bits ticket previous scratch reversed output : Str) : Stacks Stack
  | .threshold => bits
  | .ticket => ticket
  | .previous => previous
  | .scratch => scratch
  | .reversed => reversed
  | .output => output

private def live (bits : Str) (x p : ℕ) (rev : Str) (pending : Str := []) : Stacks Stack :=
  store bits (unary x) (unary p) [] rev pending

private def wireScratch (c : Counter) (bits : Str) (x p : ℕ) (rev pending : Str) : Stacks Stack :=
  let n := fieldNumber x p c
  let S := live bits x p rev pending
  Function.update (Function.update S (counterStack c) []) .scratch (unary n)

private theorem counter_value (c : Counter) (bits : Str) (x p : ℕ) (rev pending : Str) :
    live bits x p rev pending (counterStack c) = unary (fieldNumber x p c) := by cases c <;> rfl

@[simp] private theorem unary_zero : unary 0 = [] := rfl

private theorem unary_length (n : ℕ) : (unary n).length = n := by simp [unary]

private theorem unary_append (x y : ℕ) : unary (x + y) = unary x ++ unary y := by
  exact List.replicate_add x y true

private theorem unary_reverse (n : ℕ) : (unary n).reverse = unary n := by simp [unary]

private theorem flatMap_unary_push (bits : Str) :
    (bits.flatMap fun _ => [true]) = unary bits.length := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
    change true :: (bits.flatMap fun _ => [true]) = true :: unary bits.length
    rw [ih]

private theorem wireScratch_restore (c : Counter) (bits : Str) (x p : ℕ) (rev pending : Str) :
    Function.update (Function.update (wireScratch c bits x p rev pending) .scratch []) (counterStack c)
      ((wireScratch c bits x p rev pending .scratch).reverse ++
        wireScratch c bits x p rev pending (counterStack c)) = live bits x p rev pending := by
  funext k
  cases c <;> cases k <;> simp [wireScratch, live, store, counterStack, fieldNumber, unary_reverse]

private def runCopy (b : Bool) (j : Fin 11) (c : Counter) (bits : Str) (x p : ℕ) (rev pending : Str) :
    Run (cfg (.copy b j c) (live bits x p rev pending))
      (cfg (.restore b j c) (wireScratch c bits x p
        (false :: (unary (fieldNumber x p c) ++ rev)) pending)) (fieldNumber x p c + 1) := by
  let S := live bits x p rev pending
  let source := counterStack c
  have hRun := sweepExecution program source (fun _ => copyWrites) (.copy b j c)
    (write [(.reversed, false)] (jump (.restore b j c))) rfl (by
      intro bit s hs
      have hMem : s = (.scratch, true) ∨ s = (.reversed, true) := by simpa [copyWrites] using hs
      rcases hMem with rfl | rfl <;> cases c <;> decide) S
  have hStore : deposit ((S source).flatMap fun _ => copyWrites) (Function.update S source []) =
      wireScratch c bits x p ((unary (fieldNumber x p c)) ++ rev) pending := by
    funext k
    rw [deposit_flatMap_apply]
    cases c <;> cases k <;> simp [S, source, wireScratch, counterStack, copyWrites, live,
      store, fieldNumber, flatMap_unary_push, unary_length, unary_reverse, List.flatMap_eq_nil_iff]
  rw [hStore, stepAux_write, stepAux_jump] at hRun
  have hFinal : deposit [(Stack.reversed, false)] (wireScratch c bits x p
      (unary (fieldNumber x p c) ++ rev) pending) =
      wireScratch c bits x p (false :: (unary (fieldNumber x p c) ++ rev)) pending := by
    funext k
    cases c <;> cases k <;> rfl
  rw [hFinal] at hRun
  simpa [S, source, counter_value, unary_length] using hRun

private def runRestore (b : Bool) (j : Fin 11) (c : Counter) (bits : Str) (x p : ℕ) (rev pending : Str) :
    Run (cfg (.restore b j c) (wireScratch c bits x p rev pending))
      (cfg (.field b (advance j)) (live bits x p rev pending)) (fieldNumber x p c + 1) := by
  have hRun := transferExecution program Stack.scratch (counterStack c) (.restore b j c)
    (jump (.field b (advance j))) rfl (by cases c <;> decide) (wireScratch c bits x p rev pending)
  rw [wireScratch_restore, stepAux_jump] at hRun
  simpa [wireScratch, unary_length] using hRun

private def fieldBudget (cap : ℕ) : ℕ := 2 * cap + 3

private def runField (b : Bool) (j : Fin 11) (f : Field) (hf : (fields b)[j.val]? = some f)
    (bits : Str) (x p : ℕ) (rev pending : Str) (cap : ℕ) (hx : x ≤ cap) (hp : p ≤ cap) :
    Run (cfg (.field b j) (live bits x p rev pending))
      (cfg (.field b (advance j)) (live bits x p ((f.render x p).reverse ++ rev) pending))
      (fieldBudget cap) := by
  cases f with
  | tag bit =>
    have hStep : Run (cfg (.field b j) (live bits x p rev pending))
        (cfg (.field b (advance j)) (live bits x p (bit :: rev) pending)) 1 := by
      apply oneStep
      change some (stepAux (program (.field b j)) none _) = _
      rw [program, hf, stepAux_write, stepAux_jump]
      congr 2
      funext k
      cases k <;> rfl
    exact weaken hStep (by unfold fieldBudget; omega)
  | wire c next =>
    let acc := if next then true :: rev else rev
    let n := fieldNumber x p c
    have hn : n ≤ cap := by cases c <;> assumption
    have hEnter : Run (cfg (.field b j) (live bits x p rev pending))
        (cfg (.copy b j c) (live bits x p acc pending)) 1 := by
      apply oneStep
      change some (stepAux (program (.field b j)) none _) = _
      rw [program, hf, stepAux_write, stepAux_jump]
      congr 2
      funext k
      cases next <;> cases k <;> rfl
    have hRun := thenRun hEnter (thenRun (runCopy b j c bits x p acc pending)
      (runRestore b j c bits x p (false :: (unary n ++ acc)) pending))
    have hOut : (Field.render x p (.wire c next)).reverse ++ rev =
        false :: (unary n ++ acc) := by
      change (encNat (n + next.toNat)).reverse ++ rev = _
      change (unary (n + next.toNat) ++ [false]).reverse ++ rev = _
      rw [List.reverse_append, unary_reverse, unary_append]
      have hAcc : unary next.toNat ++ rev = acc := by cases next <;> rfl
      simp only [List.reverse_singleton, List.cons_append, List.nil_append, List.append_assoc, hAcc]
    rw [hOut]
    exact weaken hRun (by unfold fieldBudget; omega)

private def runFields (b : Bool) (j : Fin 11) (todo : List Field)
    (hTodo : (fields b).drop j.val = todo)
    (bits : Str) (x p : ℕ) (rev pending : Str) (cap : ℕ) (hx : x ≤ cap) (hp : p ≤ cap) :
    Run (cfg (.field b j) (live bits x p rev pending))
      (cfg .prefix (live bits (x + 1) (p + 1)
        ((todo.flatMap (Field.render x p)).reverse ++ rev) pending))
      (todo.length * fieldBudget cap + 1) := by
  induction todo generalizing j rev with
  | nil =>
    have hField : (fields b)[j.val]? = none := by rw [← List.head?_drop, hTodo]; rfl
    simp only [List.flatMap_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_mul,
      Nat.zero_add]
    apply oneStep
    change some (stepAux (program (.field b j)) none _) = _
    rw [program, hField, stepAux_write, stepAux_jump]
    congr 2
    funext k
    cases k <;> rfl
  | cons f rest ih =>
    have hField : (fields b)[j.val]? = some f := by rw [← List.head?_drop, hTodo]; rfl
    have hLt : j.val < 10 :=
      (List.getElem?_eq_some_iff.mp hField).choose.trans_le (fields_length b)
    have hRest : (fields b).drop (advance j).val = rest := by
      rw [advance_val j hLt, ← List.drop_drop, hTodo]
      rfl
    have hHead := runField b j f hField bits x p rev pending cap hx hp
    have hTail := ih (advance j) hRest ((f.render x p).reverse ++ rev)
    have hRun := thenRun hHead hTail
    simp only [List.flatMap_cons, List.reverse_append, List.append_assoc, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    exact weaken hRun (by omega)

private def encodePrefix (width start : ℕ) (bits : Str) : Str :=
  encodeWord (comparePrefixGates width start bits)

/-- The fixed-width comparator serialization on an arbitrary little-endian threshold. -/
def encodeComparator (bits : Str) : Str := encodePrefix bits.length 0 bits

theorem encodeComparator_eq (bits : Str) :
    encodeComparator bits = encodeWord (comparePrefixGates bits.length 0 bits) := rfl

private theorem encodePrefix_cons (width start : ℕ) (bit : Bool) (bits : Str) :
    encodePrefix width start (bit :: bits) =
      encodeWord (compareBitGates start (width + start) (width + start + 1) bit) ++
        encodePrefix width (start + 1) bits := List.flatMap_append

private def prefixBudget (cap : ℕ) : ℕ := 10 * fieldBudget cap + 2

private def runPrefix (bits : Str) (width start : ℕ) (rev : Str) (cap : ℕ)
    (hCap : width + start + bits.length ≤ cap) (pending : Str := []) :
    Run (cfg .prefix (live bits start (width + start) rev pending))
      (cfg .finishTicket (live [] (start + bits.length) (width + start + bits.length)
        ((encodePrefix width start bits).reverse ++ rev) pending)) (bits.length * prefixBudget cap + 1) := by
  induction bits generalizing start rev with
  | nil =>
    simp only [encodePrefix, comparePrefixGates, encodeWord, List.flatMap_nil, List.reverse_nil,
      List.nil_append, List.length_nil, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
    apply oneStep
    change some (stepAux (program .prefix) none _) = _
    rw [program, stepAux_onPop]
    rfl
  | cons b bits ih =>
    have hEnter : Run (cfg .prefix (live (b :: bits) start (width + start) rev pending))
        (cfg (.field b 0) (live bits start (width + start) rev pending)) 1 := by
      apply oneStep
      change some (stepAux (program .prefix) none _) = _
      rw [program, stepAux_onPop]
      change some (stepAux (jump (Label.field b 0)) (some b) _) = _
      rw [stepAux_jump]
      congr 2
      funext k
      cases k <;> rfl
    simp only [List.length_cons] at hCap
    have hFields := runFields b 0 (fields b) rfl bits start (width + start) rev pending cap
      (by omega) (by omega)
    rw [fields_render] at hFields
    let head := encodeWord (compareBitGates start (width + start) (width + start + 1) b)
    have hFields' : Run (cfg (.field b 0) (live bits start (width + start) rev pending))
        (cfg .prefix (live bits (start + 1) (width + (start + 1)) (head.reverse ++ rev) pending))
        ((fields b).length * fieldBudget cap + 1) := by
      simpa only [head, Nat.add_assoc] using hFields
    have hTail := ih (start + 1) (head.reverse ++ rev) (by omega)
    have hRun := thenRun (thenRun hEnter hFields') hTail
    simp only [List.length_cons, encodePrefix_cons, List.reverse_append, List.append_assoc, Nat.add_mul,
      Nat.one_mul]
    rw [show start + (bits.length + 1) = start + 1 + bits.length by omega,
      show width + start + (bits.length + 1) = width + (start + 1) + bits.length by omega]
    have hBudget := Nat.mul_le_mul_right (fieldBudget cap) (fields_length b)
    exact weaken hRun (by unfold prefixBudget; omega)

private def initial (bits : Str) : Config := cfg .read (store bits [] [] [] [] [])

private def readInput (bits : Str) :
    Run (initial bits) (cfg .prefix (live bits 0 bits.length [])) (2 * (bits.length + 1)) := by
  let S := store bits [] [] [] [] []
  let S' := store [] [] (unary bits.length) bits.reverse [] []
  have hRead := sweepExecution program Stack.threshold readWrites .read
    (jump .restoreThreshold) rfl (by
      intro bit lt hMem
      have he : lt = (.scratch, bit) ∨ lt = (.previous, true) := by simpa [readWrites] using hMem
      rcases he with rfl | rfl
      · change Stack.scratch ≠ Stack.threshold
        decide
      · decide) S
  have hStore : deposit ((S .threshold).flatMap readWrites) (Function.update S .threshold []) = S' := by
    funext k
    rw [deposit_flatMap_apply]
    cases k <;> simp [S, S', store, readWrites, flatMap_unary_push, unary_reverse,
      List.flatMap_eq_nil_iff]
  rw [hStore, stepAux_jump] at hRead
  have hRestore := transferExecution program Stack.scratch Stack.threshold .restoreThreshold
    (jump .prefix) rfl (by decide) S'
  rw [stepAux_jump] at hRestore
  have hFinal : Function.update (Function.update S' .scratch []) .threshold
      ((S' .scratch).reverse ++ S' .threshold) = live bits 0 bits.length [] := by
    funext k
    cases k <;> simp [S', live, store, unary]
  rw [hFinal] at hRestore
  simpa [S, S', store, initial, two_mul] using thenRun hRead hRestore

private def final (out : Str) : Config := ⟨none, none, store [] [] [] [] [] out⟩

private def runFinish (x p : ℕ) (rev : Str) :
    Run (cfg .finishTicket (live [] x p rev)) (final rev.reverse)
      (1 + ((x + 1) + (p + 1) + (rev.length + 1))) := by
  let S := live [] x p rev
  let S' := store [] [] (unary p) [] rev []
  let S'' := store [] [] [] [] rev []
  have hInit : Run (cfg .finishTicket S) (cfg .drainTicket S) 1 := by
    apply oneStep
    change some (stepAux (program .finishTicket) none _) = _
    rw [program, stepAux_onPop]
    rfl
  have hFirst := discardExecution program Stack.ticket .drainTicket (jump .finishPrevious) rfl S
  have hL : Function.update S .ticket [] = S' := by
    funext k
    cases k <;> rfl
  rw [hL, stepAux_jump] at hFirst
  have hSecond := discardExecution program Stack.previous .finishPrevious (jump .finishOutput) rfl S'
  have hP : Function.update S' .previous [] = S'' := by
    funext k
    cases k <;> rfl
  rw [hP, stepAux_jump] at hSecond
  have hLast := transferExecution program Stack.reversed Stack.output .finishOutput .halt rfl
    (by decide) S''
  have hEnd : Function.update (Function.update S'' .reversed []) .output
      ((S'' .reversed).reverse ++ S'' .output) = store [] [] [] [] [] rev.reverse := by
    funext k
    cases k <;> simp [S'', store]
  rw [hEnd] at hLast
  simpa [S, S', S'', store, live, unary_length, final] using
    thenRun hInit (thenRun (thenRun hFirst hSecond) hLast)

private theorem encodeGate_length_le (n : ℕ) (g : ReversibleBitGate)
    (hg : ∀ i ∈ g.wires, i ≤ n) : (encodeGate g).length ≤ 3 * n + 4 := by
  cases g with
  | flip t =>
    have ht := hg t (by simp [ReversibleBitGate.wires])
    simp [encodeGate, encNat]
    omega
  | toffoli a b t =>
    have ha := hg a (by simp [ReversibleBitGate.wires])
    have hb := hg b (by simp [ReversibleBitGate.wires])
    have ht := hg t (by simp [ReversibleBitGate.wires])
    simp [encodeGate, encNat]
    omega

private theorem encodeWord_length_le (n : ℕ) (word : List ReversibleBitGate)
    (h : ∀ g ∈ word, ∀ i ∈ g.wires, i ≤ n) : (encodeWord word).length ≤ word.length * (3 * n + 4) := by
  induction word with
  | nil => simp [encodeWord]
  | cons g gs ih =>
    have hg := encodeGate_length_le n g (h g List.mem_cons_self)
    have hTail := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    change (encodeGate g ++ encodeWord gs).length ≤ (gs.length + 1) * (3 * n + 4)
    rw [List.length_append, Nat.add_mul, Nat.one_mul]
    omega

/-- The serialized comparator has quadratic length, including its unary wire fields. -/
theorem encodeComparator_length (bits : Str) :
    (encodeComparator bits).length ≤ (4 * bits.length) * (6 * bits.length + 4) := by
  let n := bits.length
  let word := comparePrefixGates n 0 bits
  have hWire : ∀ g ∈ word, ∀ j ∈ g.wires, j ≤ 2 * n :=
    comparePrefixGates_wires _ _ _ (by simp [n])
  have hWord := comparePrefixGates_length n 0 bits
  have hBound := (encodeWord_length_le _ _ hWire).trans
    (Nat.mul_le_mul_right (3 * (2 * n) + 4) hWord)
  change (encodeWord word).length ≤ (4 * n) * (6 * n + 4)
  rw [show 3 * (2 * n) + 4 = 6 * n + 4 by omega] at hBound
  exact hBound

private def machineRun (bits : Str) :
    Run (initial bits) (final (encodeComparator bits)) (100 * (bits.length + 1) ^ 2) := by
  let n := bits.length
  let rev := (encodeComparator bits).reverse
  have hRead := readInput bits
  have hPrefix := runPrefix bits n 0 [] (2 * n) (by omega)
  have hPrefix' : Run (cfg .prefix (live bits 0 n []))
      (cfg .finishTicket (live [] n (n + n) rev)) (n * prefixBudget (2 * n) + 1) := by
    simpa [n, rev, encodeComparator] using hPrefix
  have hFinish := runFinish n (n + n) rev
  have hRun := thenRun (thenRun hRead hPrefix') hFinish
  have hCode := encodeComparator_length bits
  have hTime : 2 * (bits.length + 1) + (n * prefixBudget (2 * n) + 1) +
      (1 + ((n + 1) + (n + n + 1) + (rev.length + 1))) ≤ 100 * (bits.length + 1) ^ 2 := by
    simp only [prefixBudget, fieldBudget, rev, n, List.length_reverse]
    nlinarith
  have hOut : rev.reverse = encodeComparator bits := List.reverse_reverse _
  rw [hOut] at hRun
  exact weaken hRun hTime

/-- The finite-stack machine that emits the serialized comparator gates. -/
def comparatorMachine : FinTM2 where
  K := Stack
  Γ _ := Bool
  k₀ := .threshold
  k₁ := .output
  Λ := Label
  main := .read
  σ := Option Bool
  initialState := none
  m := program

private theorem init_machine (bits : Str) : initList comparatorMachine bits = initial bits := by
  change (⟨some Label.read, none, (initList comparatorMachine bits).stk⟩ : Config) =
    ⟨some Label.read, none, store bits [] [] [] [] []⟩
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_machine (out : Str) : haltList comparatorMachine out = final out := by
  change (⟨none, none, (haltList comparatorMachine out).stk⟩ : Config) =
    ⟨none, none, store [] [] [] [] [] out⟩
  congr 1
  funext k
  cases k <;> rfl

/-- A direct polynomial-time witness for comparator serialization on every threshold. -/
noncomputable def comparatorComputation :
    TM2ComputableInPolyTime (id : Str → Str) id encodeComparator where
  tm := comparatorMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 100 * (Polynomial.X + 1) ^ 2
  outputsFun bits := by
    change Run (initList comparatorMachine (bits.map id))
      (haltList comparatorMachine ((encodeComparator bits).map id))
      ((100 * (Polynomial.X + 1) ^ 2 : Polynomial ℕ).eval bits.length)
    simpa [id, init_machine, halt_machine] using machineRun bits

theorem encodeComparator_polytime : PolyTimeComputable encodeComparator :=
  ⟨comparatorComputation⟩

/-- Enter the comparator loop with a preloaded threshold and unary wire counters. -/
def prefixInput (bits : Str) (width start : ℕ) (acc : Str) : comparatorMachine.Cfg :=
  cfg .prefix (live bits start (width + start) acc)

/-- The state after the loop, before cleanup, retaining both advanced counters. -/
def prefixOutput (bits : Str) (width start : ℕ) (acc : Str) : comparatorMachine.Cfg :=
  cfg .finishTicket (live [] (start + bits.length) (width + start + bits.length)
    ((encodeWord (comparePrefixGates width start bits)).reverse ++ acc))

/-- The prefix loop also has a bounded execution from preloaded counters. The same loop
can be reused when an interval places its second comparator on a different scratch block. -/
def prefixExecution (bits : Str) (width start : ℕ) (acc : Str) (cap : ℕ)
    (hCap : width + start + bits.length ≤ cap) :
    EvalsToInTime comparatorMachine.step (prefixInput bits width start acc)
      (some (prefixOutput bits width start acc)) (bits.length * (20 * cap + 32) + 1) := by
  change Run (prefixInput bits width start acc) (prefixOutput bits width start acc) _
  rw [show 20 * cap + 32 = prefixBudget cap by unfold prefixBudget fieldBudget; omega]
  exact runPrefix bits width start acc cap hCap

/-- Moving the scratch block of a comparator only changes its initial scratch index. -/
theorem comparePrefixGates_shift (width shift start : ℕ) (bits : Str)
    (hwidth : start + bits.length ≤ width) :
    (comparePrefixGates width start bits).map
        (ReversibleBitGate.relabel (shiftComparisonScratch width shift)) =
      comparePrefixGates (width + shift) start bits := by
  induction bits generalizing start with
  | nil => rfl
  | cons b bits ih =>
    have hLength : (b :: bits).length = bits.length + 1 := rfl
    have hx : start < width := by omega
    have hp : ¬ width + start < width := by omega
    have ho : ¬ width + start + 1 < width := by omega
    have hPrevious : width + start + shift = width + shift + start := by omega
    have hNext : width + start + 1 + shift = width + shift + start + 1 := by omega
    simp only [comparePrefixGates, List.map_append, ih (start + 1) (by omega)]
    cases b <;> simp [compareBitGates, ReversibleBitGate.relabel, shiftComparisonScratch, hx, hp, ho,
      hPrevious, hNext]

private def intervalTail (w : ℕ) : List ReversibleBitGate :=
  [.flip (2 * w), .toffoli (2 * w) (3 * w + 1) (3 * w + 2), .flip (2 * w)]

/-- Serialize the lower comparator, the upper comparator on a separate scratch block,
and the three instructions that combine the comparison flags. -/
def encodeInterval (lower upper : Str) : Str :=
  let w := lower.length
  encodeComparator lower ++ encodePrefix (2 * w + 1) 0 upper ++
    encodeWord (intervalTail w)

theorem encodeInterval_eq (lower upper : Str) (hWidth : upper.length = lower.length) :
    encodeInterval lower upper = encodeWord (intervalFlagGates lower.length lower upper) := by
  have h := comparePrefixGates_shift lower.length (lower.length + 1) 0 upper (by simp [hWidth])
  have hScratch : lower.length + (lower.length + 1) = 2 * lower.length + 1 := by omega
  rw [hScratch] at h
  simp only [encodeInterval, encodeComparator_eq, intervalFlagGates, intervalTail, h, encodeWord,
    List.flatMap_append, encodePrefix]

theorem encodeInterval_length (lower upper : Str) (hWidth : upper.length = lower.length) :
    (encodeInterval lower upper).length ≤ (8 * lower.length + 3) * (9 * lower.length + 10) := by
  let w := lower.length
  rw [encodeInterval_eq lower upper hWidth]
  have hWires := intervalFlagGates_wires w lower upper (by simp [w]) (by simp [w, hWidth])
  have hWord := intervalFlagGates_length w lower upper
  have hWidth' : upper.length = w := hWidth
  have hCount : (intervalFlagGates w lower upper).length ≤ 8 * w + 3 := by
    rw [hWidth'] at hWord
    omega
  have hField : 3 * (3 * w + 2) + 4 = 9 * w + 10 := by omega
  exact (encodeWord_length_le _ _ hWires).trans
    (by rw [hField]; exact Nat.mul_le_mul_right _ hCount)

/-- Present equal-width thresholds as alternating lower and upper bits. -/
def intervalInput : Str → Str → Str
  | lo :: lower, hi :: upper => lo :: hi :: intervalInput lower upper
  | _, _ => []

/-- Split alternating lower and upper bits, dropping an incomplete last pair. -/
def splitThresholds : Str → Str × Str
  | lo :: hi :: rest => (lo :: (splitThresholds rest).1, hi :: (splitThresholds rest).2)
  | _ => ([], [])

theorem splitThresholds_intervalInput (lower upper : Str) (h : lower.length = upper.length) :
    splitThresholds (intervalInput lower upper) = (lower, upper) := by
  induction lower generalizing upper with
  | nil => cases upper <;> simp_all [intervalInput, splitThresholds]
  | cons lo lower ih =>
    cases upper with
    | nil => simp at h
    | cons hi upper =>
      have hTail : lower.length = upper.length := by simpa using h
      simp [intervalInput, splitThresholds, ih upper hTail]

private theorem splitThresholds_lengths (input : Str) :
    (splitThresholds input).1.length = (splitThresholds input).2.length ∧
      (splitThresholds input).1.length ≤ input.length := by
  cases input with
  | nil => simp [splitThresholds]
  | cons lo tail =>
    cases tail with
    | nil => simp [splitThresholds]
    | cons hi rest =>
      have h := splitThresholds_lengths rest
      simp only [splitThresholds, List.length_cons]
      omega

private def pairStore (input loRev hiRev : Str) (w : ℕ) : Stacks Stack :=
  store input [] (unary w) loRev [] hiRev

private def readPairs (input loRev hiRev : Str) (w : ℕ) :
    let lower := (splitThresholds input).1
    let upper := (splitThresholds input).2
    Run (cfg .readInterval (pairStore input loRev hiRev w))
      (cfg .restoreThreshold (pairStore [] (lower.reverse ++ loRev)
        (false :: (upper.reverse ++ hiRev)) (w + lower.length))) (lower.length + 1) := by
  dsimp only
  induction input using List.twoStepInduction generalizing loRev hiRev w with
  | nil =>
    simp only [splitThresholds, List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero]
    apply oneStep
    change some (stepAux (program .readInterval) none _) = _
    rw [program, stepAux_onPop]
    change some (stepAux intervalReadStop none (pairStore [] loRev hiRev w)) = _
    rw [intervalReadStop, stepAux_write, stepAux_jump]
    congr 2
    funext k
    cases k <;> rfl
  | singleton lo =>
    simp only [splitThresholds, List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero]
    let S := pairStore [lo] loRev hiRev w
    apply oneStep
    change some (stepAux (program .readInterval) none S) = _
    rw [program, stepAux_onPop]
    change some (stepAux (onPop Stack.threshold
      (fun hi => write (intervalReadWrites lo hi) (jump Label.readInterval))
      intervalReadStop) (some lo) _) = _
    rw [stepAux_onPop, Function.update_self]
    change some (stepAux intervalReadStop none (Function.update S .threshold [])) = _
    rw [intervalReadStop, stepAux_write, stepAux_jump]
    congr 2
    funext k
    cases k <;> rfl
  | cons_cons lo hi rest ih _ =>
    let S := pairStore (lo :: hi :: rest) loRev hiRev w
    have hStep : Run (cfg .readInterval S)
        (cfg .readInterval (pairStore rest (lo :: loRev) (hi :: hiRev) (w + 1))) 1 := by
      apply oneStep
      change some (stepAux (program .readInterval) none S) = _
      rw [program, stepAux_onPop]
      change some (stepAux (onPop Stack.threshold
        (fun hi => write (intervalReadWrites lo hi) (jump Label.readInterval))
        intervalReadStop) (some lo) _) = _
      rw [stepAux_onPop, Function.update_self]
      change some (stepAux (write (intervalReadWrites lo hi) (jump Label.readInterval))
        (some hi) (Function.update (Function.update S .threshold _) .threshold rest)) = _
      rw [Function.update_idem, stepAux_write, stepAux_jump]
      congr 2
      funext k
      cases k <;> rfl
    have hTail := ih (lo :: loRev) (hi :: hiRev) (w + 1)
    have hRun := thenRun hStep hTail
    simp only [splitThresholds, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons]
    rw [show w + ((splitThresholds rest).1.length + 1) = w + 1 + (splitThresholds rest).1.length
      by omega]
    exact weaken hRun (by omega)

private def initialInterval (input : Str) : Config := cfg .readInterval (pairStore input [] [] 0)

private def readIntervalInput (input : Str) :
    let lower := (splitThresholds input).1
    let upper := (splitThresholds input).2
    Run (initialInterval input)
      (cfg .prefix (live lower 0 lower.length [] (false :: upper.reverse))) (2 * (lower.length + 1)) := by
  let lower := (splitThresholds input).1
  let upper := (splitThresholds input).2
  let S := pairStore [] lower.reverse (false :: upper.reverse) lower.length
  have hRead : Run (initialInterval input) (cfg .restoreThreshold S) (lower.length + 1) := by
    simpa [initialInterval, S, lower, upper] using readPairs input [] [] 0
  have hRestore := transferExecution program Stack.scratch Stack.threshold .restoreThreshold
    (jump .prefix) rfl (by decide) S
  rw [stepAux_jump] at hRestore
  have hStore : Function.update (Function.update S .scratch []) .threshold
      ((S .scratch).reverse ++ S .threshold) = live lower 0 lower.length [] (false :: upper.reverse) := by
    funext k
    cases k <;> simp [S, pairStore, live, store, unary]
  rw [hStore] at hRestore
  simpa [S, pairStore, store, two_mul] using thenRun hRead hRestore

private def popMarker (marker : Bool) (x p : ℕ) (rev pending : Str) :
    Run (cfg .finishTicket (live [] x p rev (marker :: pending)))
      (cfg (if marker then .finishTail else .resetTicket) (live [] x p rev pending)) 1 := by
  apply oneStep
  change some (stepAux (program .finishTicket) none _) = _
  rw [program, stepAux_onPop]
  change some (stepAux (jump (if marker then Label.finishTail else Label.resetTicket))
    (some marker) _) = _
  rw [stepAux_jump]
  congr 2
  funext k
  cases k <;> rfl

private def loadUpperPrefix (w : ℕ) (upper rev : Str) :
    Run (cfg .finishTicket (live [] w (2 * w) rev (false :: upper.reverse)))
      (cfg .prefix (live upper 0 (2 * w + 1) rev (true :: unary upper.length)))
      (1 + (w + 1) + (upper.length + 1) + (upper.length + 1)) := by
  let S := live [] w (2 * w) rev upper.reverse
  let S' := live [] 0 (2 * w) rev upper.reverse
  let S'' := store upper [] (unary (2 * w + 1)) (unary upper.length) rev []
  have hPop := popMarker false w (2 * w) rev upper.reverse
  have hDiscard := discardExecution program Stack.ticket .resetTicket (jump .loadUpper) rfl S
  have hReset : Function.update S .ticket [] = S' := by funext k; cases k <;> rfl
  rw [hReset, stepAux_jump] at hDiscard
  have hClear : Run (cfg .resetTicket S) (cfg .loadUpper S') (w + 1) := by
    simpa [S, live, store, unary_length] using hDiscard
  have hLoad := sweepExecution program Stack.output upperWrites .loadUpper
    (write [(.previous, true)] (jump .saveUpperCount)) rfl (by
      intro bit k hk
      have he : k = (.threshold, bit) ∨ k = (.scratch, true) := by simpa [upperWrites] using hk
      rcases he with rfl | rfl
      · change Stack.threshold ≠ Stack.output
        decide
      · decide) S'
  have hLoaded : deposit ((S' .output).flatMap upperWrites) (Function.update S' .output []) =
      store upper [] (unary (2 * w)) (unary upper.length) rev [] := by
    funext k
    rw [deposit_flatMap_apply]
    cases k <;> simp [S', live, store, upperWrites, flatMap_unary_push, unary_reverse,
      List.flatMap_eq_nil_iff]
  rw [hLoaded, stepAux_write, stepAux_jump] at hLoad
  have hBump : deposit [(Stack.previous, true)]
      (store upper [] (unary (2 * w)) (unary upper.length) rev []) = S'' := by
    funext k
    cases k <;> rfl
  rw [hBump] at hLoad
  have hLoaded' : Run (cfg .loadUpper S') (cfg .saveUpperCount S'') (upper.length + 1) := by
    simpa [S', live, store] using hLoad
  have hSave := sweepExecution program Stack.scratch (fun _ => [(Stack.output, true)])
    .saveUpperCount (write [(.output, true)] (jump .prefix)) rfl (by simp) S''
  have hSaved : deposit ((S'' .scratch).flatMap fun _ => [(Stack.output, true)])
      (Function.update S'' .scratch []) =
      live upper 0 (2 * w + 1) rev (unary upper.length) := by
    funext k
    rw [deposit_flatMap_apply]
    cases k <;> simp [S'', live, store, flatMap_unary_push, unary_length, unary_reverse,
      List.flatMap_eq_nil_iff]
  rw [hSaved, stepAux_write, stepAux_jump] at hSave
  have hMark : deposit [(Stack.output, true)] (live upper 0 (2 * w + 1) rev (unary upper.length)) =
      live upper 0 (2 * w + 1) rev (true :: unary upper.length) := by funext k; cases k <;> rfl
  rw [hMark] at hSave
  have hSaved' : Run (cfg .saveUpperCount S'')
      (cfg .prefix (live upper 0 (2 * w + 1) rev (true :: unary upper.length))) (upper.length + 1) := by
    simpa [S'', store, unary_length] using hSave
  exact thenRun (thenRun (thenRun hPop hClear) hLoaded') hSaved'

private def setupIntervalTail (w : ℕ) (rev : Str) :
    Run (cfg .finishTicket (live [] w (3 * w + 1) rev (true :: unary w)))
      (cfg (.field false 0) (live [] (2 * w) (3 * w + 1) rev)) (1 + (w + 1)) := by
  let S := live [] w (3 * w + 1) rev (unary w)
  have hPop := popMarker true w (3 * w + 1) rev (unary w)
  have hTransfer := transferExecution program Stack.output Stack.ticket .finishTail
    (jump (.field false 0)) rfl (by decide) S
  rw [stepAux_jump] at hTransfer
  have hStore : Function.update (Function.update S .output []) .ticket
      ((S .output).reverse ++ S .ticket) = live [] (2 * w) (3 * w + 1) rev := by
    funext k
    cases k <;> simp [S, live, store, unary_reverse, two_mul, unary_append]
  rw [hStore] at hTransfer
  have hTail : Run (cfg .finishTail S)
      (cfg (.field false 0) (live [] (2 * w) (3 * w + 1) rev)) (w + 1) := by
    simpa [S, live, store, unary_length] using hTransfer
  exact thenRun hPop hTail

private def emitIntervalTail (w : ℕ) (rev : Str) :
    Run (cfg (.field false 0) (live [] (2 * w) (3 * w + 1) rev))
      (cfg .finishTicket (live [] (2 * w + 1) (3 * w + 2)
        ((encodeWord (intervalTail w)).reverse ++ rev))) (8 * fieldBudget (3 * w + 2) + 2) := by
  let r := (encodeWord (intervalTail w)).reverse ++ rev
  have hFields := runFields false 0 (fields false) rfl [] (2 * w) (3 * w + 1) rev []
    (3 * w + 2) (by omega) (by omega)
  have hTail : compareBitGates (2 * w) (3 * w + 1) (3 * w + 1 + 1) false = intervalTail w := rfl
  rw [fields_render, hTail, show (fields false).length = 8 by decide] at hFields
  have hWidth : w + 1 + (2 * w + 1) = 3 * w + 2 := by omega
  have hStop := runPrefix [] (w + 1) (2 * w + 1) r (3 * w + 2) (by simp [hWidth])
  simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero, hWidth, encodePrefix,
    comparePrefixGates, encodeWord, List.flatMap_nil, List.reverse_nil, List.nil_append] at hStop
  exact weaken (thenRun hFields hStop) (by omega)

/-- Serialize a complete interval from alternating lower and upper input bits. -/
def encodeInterleavedInterval (input : Str) : Str :=
  encodeInterval (splitThresholds input).1 (splitThresholds input).2

theorem encodeInterleavedInterval_spec (lower upper : Str) (h : lower.length = upper.length) :
    encodeInterleavedInterval (intervalInput lower upper) =
      encodeWord (intervalFlagGates lower.length lower upper) := by
  rw [encodeInterleavedInterval, splitThresholds_intervalInput _ _ h]
  exact encodeInterval_eq lower upper h.symm

private def intervalMachineRun (input : Str) :
    Run (initialInterval input) (final (encodeInterleavedInterval input))
      (400 * (input.length + 1) ^ 2) := by
  let lo := (splitThresholds input).1
  let hi := (splitThresholds input).2
  let w := lo.length
  have hWidth : hi.length = w := (splitThresholds_lengths input).1.symm
  have hInput : w ≤ input.length := (splitThresholds_lengths input).2
  let cap := 3 * w + 2
  let r₁ := (encodeComparator lo).reverse
  let r₂ := (encodePrefix (2 * w + 1) 0 hi).reverse ++ r₁
  let rev := (encodeInterleavedInterval input).reverse
  have hRead := readIntervalInput input
  have hFirst := runPrefix lo w 0 [] cap (by dsimp [cap, w]; omega) (false :: hi.reverse)
  have hFirst' : Run (cfg .prefix (live lo 0 w [] (false :: hi.reverse)))
      (cfg .finishTicket (live [] w (2 * w) r₁ (false :: hi.reverse)))
      (w * prefixBudget cap + 1) := by
    simpa [w, r₁, encodeComparator, two_mul] using hFirst
  have hLoad := loadUpperPrefix w hi r₁
  have hSecond := runPrefix hi (2 * w + 1) 0 r₁ cap
    (by simp only [Nat.add_zero, hWidth, cap]; omega) (true :: unary hi.length)
  have hPrevious : 2 * w + 1 + w = 3 * w + 1 := by omega
  have hSecond' : Run (cfg .prefix (live hi 0 (2 * w + 1) r₁ (true :: unary hi.length)))
      (cfg .finishTicket (live [] w (3 * w + 1) r₂ (true :: unary w))) (w * prefixBudget cap + 1) := by
    simpa only [Nat.add_zero, Nat.zero_add, r₂, hWidth, hPrevious] using hSecond
  have hSetup := setupIntervalTail w r₂
  have hTail := emitIntervalTail w r₂
  have hRev : (encodeWord (intervalTail w)).reverse ++ r₂ = rev := by
    simp [rev, encodeInterleavedInterval, encodeInterval, r₂, r₁, lo, hi, w,
      List.append_assoc]
  rw [hRev] at hTail
  have hFinish := runFinish (2 * w + 1) (3 * w + 2) rev
  have hRun := thenRun (thenRun (thenRun (thenRun (thenRun (thenRun hRead hFirst') hLoad)
    hSecond') hSetup) hTail) hFinish
  have hOut : rev.reverse = encodeInterleavedInterval input := List.reverse_reverse _
  rw [hOut] at hRun
  have hCode : (encodeInterleavedInterval input).length ≤ (8 * w + 3) * (9 * w + 10) :=
    encodeInterval_length lo hi hWidth
  apply weaken hRun
  calc
    _ ≤ 400 * (w + 1) ^ 2 := by
      change 2 * (w + 1) + (w * prefixBudget cap + 1) +
        (1 + (w + 1) + (hi.length + 1) + (hi.length + 1)) +
        (w * prefixBudget cap + 1) + (1 + (w + 1)) + (8 * fieldBudget (3 * w + 2) + 2) +
        (1 + ((2 * w + 1 + 1) + (3 * w + 2 + 1) + (rev.length + 1))) ≤ _
      simp only [prefixBudget, fieldBudget, cap, hWidth, rev, List.length_reverse]
      nlinarith
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)

/-- The finite-stack machine that emits both serialized comparators and their finish word. -/
def intervalMachine : FinTM2 where
  K := Stack
  Γ _ := Bool
  k₀ := .threshold
  k₁ := .output
  Λ := Label
  main := .readInterval
  σ := Option Bool
  initialState := none
  m := program

private theorem init_intervalMachine (input : Str) :
    initList intervalMachine input = initialInterval input := by
  change (⟨some Label.readInterval, none, (initList intervalMachine input).stk⟩ : Config) =
    ⟨some Label.readInterval, none, store input [] [] [] [] []⟩
  congr 1
  funext k
  cases k <;> rfl

/-- A direct polynomial-time witness for the full interleaved interval emitter. -/
noncomputable def intervalComputation :
    TM2ComputableInPolyTime (id : Str → Str) id encodeInterleavedInterval where
  tm := intervalMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 400 * (Polynomial.X + 1) ^ 2
  outputsFun input := by
    change Run (initList intervalMachine (input.map id))
      (haltList comparatorMachine ((encodeInterleavedInterval input).map id))
      ((400 * (Polynomial.X + 1) ^ 2 : Polynomial ℕ).eval input.length)
    simpa [id, init_intervalMachine, halt_machine] using intervalMachineRun input

theorem encodeInterleavedInterval_polytime : PolyTimeComputable encodeInterleavedInterval :=
  ⟨intervalComputation⟩

/-- Serialize one of the six interval tests directly from the binary root digits. -/
def encodeTicketInterval (rootDigits : Str) (i : Fin 6) : Str :=
  encodeInterval (DyadicTickets.lowerBitsFromRoot rootDigits i)
    (DyadicTickets.upperBitsFromRoot rootDigits i)

theorem encodeTicketInterval_eq (bits : ℕ) (hbits : 3 ≤ bits) (i : Fin 6) :
    let ds := thresholdBits (bits - 3) (DyadicTickets.powerInverseSqrtTwoFloor (bits - 3))
    encodeTicketInterval ds i =
      encodeWord (intervalFlagGates (bits + 1)
        (DyadicTickets.lowerBits bits i) (DyadicTickets.upperBits bits i)) := by
  let ds := thresholdBits (bits - 3) (DyadicTickets.powerInverseSqrtTwoFloor (bits - 3))
  obtain ⟨hLo, hUp⟩ := DyadicTickets.endpoints_eq_fromRoot bits hbits i
  change encodeInterval (DyadicTickets.lowerBitsFromRoot ds i)
      (DyadicTickets.upperBitsFromRoot ds i) = _
  rw [← hLo, ← hUp, encodeInterval_eq]
  · rw [DyadicTickets.lowerBits_length]
  · rw [DyadicTickets.lowerBits_length, DyadicTickets.upperBits_length]

end QSampVerif.ComparatorEmitter
