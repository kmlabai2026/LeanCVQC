import Theorems.Lem_QSampVerif_CircuitCodeParser

set_option autoImplicit false

namespace QSampVerif.SourceGateRecords

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution)

/-- A normalized source record consists of its opcode and two unary operands.
The second operand is zero for a single-wire instruction. -/
def record (op i j : ℕ) : Str := tup [unary op, unary i, unary j]

/-- Normalize the source instruction fields before compiling each gate. -/
def gateRecord {n : ℕ} : Instr n → Str
  | .h i => record 0 i.val 0
  | .s i => record 1 i.val 0
  | .t i => record 2 i.val 0
  | .x i => record 3 i.val 0
  | .cnot i j _ => record 4 i.val j.val

private inductive Stack where
  | input | reversed | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .reversed, .output}
  complete k := by cases k <;> decide

private inductive Label where
  | tag (code : Fin 5) | first (hasSecond : Bool) | second | finish
  deriving DecidableEq, Fintype

private def writeReverse (bytes : Str) : List (Stack × Bool) := bytes.map fun b => (.reversed, b)

private def firstSuffix (hasSecond : Bool) : Str := if hasSecond then [true, false] else [true, false, true, false, false]

private def fieldBytes (i : ℕ) : Str := unary (4 * i) ++ [true, false]

private def tagDone (tag : Fin 5) : Stmt Stack Label :=
  write (writeReverse (fieldBytes tag.val)) (jump (.first (decide (tag = 4))))

private def fieldWrites : List (Stack × Bool) := List.replicate 4 (.reversed, true)

private def afterFirst (hasSecond : Bool) : Label := if hasSecond then .second else .tag 0

private def program : Label → Stmt Stack Label
  | .tag op => countUnary .input Label.tag (fun t => t + 1) tagDone (fun _ => jump .finish) op
  | .first hasSecond => scanUnary .input fieldWrites (.first hasSecond)
      (write (writeReverse (firstSuffix hasSecond)) (jump (afterFirst hasSecond)))
  | .second => scanUnary .input fieldWrites .second (write (writeReverse [true, false, false]) (jump (.tag 0)))
  | .finish => sweep .reversed (fun b => [(.output, b)]) .finish .halt

private abbrev Config := Cfg Stack Label
private abbrev Run (a b : Config) (t : ℕ) := EvalsToInTime (TM2.step program) a (some b) t

private def store (input rev out : Str) : Stacks Stack
  | .input => input
  | .reversed => rev
  | .output => out

private def live (l : Label) (input rev : Str) : Config := cfg l (store input rev [])

private def final (out : Str) : Config := ⟨none, none, store [] [] out⟩

private theorem update_input (input rest rev : Str) :
    Function.update (store input rev []) .input rest = store rest rev [] := by
  funext k
  cases k <;> rfl

private theorem write_store (bytes input rev : Str) :
    deposit (writeReverse bytes) (store input rev []) = store input (bytes.reverse ++ rev) [] := by
  funext k
  rw [deposit_apply]
  cases k <;> simp [writeReverse, store, List.filterMap_map]

private theorem flatten_unary_multiple (k n : ℕ) : (List.replicate n (unary k)).flatten = unary (k * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.mul_succ, Nat.add_comm]
    exact (List.replicate_add k (k * n) true).symm

private theorem frame_unary (n : ℕ) : (unary n).flatMap (fun b => [true, b]) = unary (2 * n) := by
  simpa [unary, List.flatMap_replicate, Nat.mul_comm] using flatten_unary_multiple 2 n

private theorem frame_record (op i j : ℕ) : selfDelim (record op i j) =
    fieldBytes op ++ (fieldBytes i ++ (fieldBytes j ++ [false])) := by
  simp only [selfDelim, record, tup, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.flatMap_append, frame_unary, fieldBytes, List.append_assoc]
  rw [show 2 * (2 * op) = 4 * op by omega, show 2 * (2 * i) = 4 * i by omega, show 2 * (2 * j) = 4 * j by omega]

private def tagRun (tag : Fin 5) (input rev : Str) :
    Run (live (.tag 0) (encNat tag.val ++ input) rev)
      (live (.first (decide (tag = 4))) input ((fieldBytes tag.val).reverse ++ rev)) (tag.val + 1) := by
  let S := store (encNat tag.val ++ input) rev []
  have h := countUnaryExecution program Stack.input Label.tag (fun x => x + 1) tagDone (fun _ => jump .finish)
    (fun _ => rfl) 0 S tag.val input (by simp [S, store, encNat])
  have hTag : ((fun x : Fin 5 => x + 1)^[tag.val]) 0 = tag := by fin_cases tag <;> decide
  rwa [hTag, update_input, tagDone, stepAux_write, stepAux_jump, write_store] at h

private def fieldRun (label next : Label) (suffix : Str) (j : ℕ) (input rev : Str)
    (hProg : program label = scanUnary .input fieldWrites label (write (writeReverse suffix) (jump next))) :
    Run (live label (encNat j ++ input) rev)
      (live next input ((unary (4 * j) ++ suffix).reverse ++ rev)) (j + 1) := by
  let S := store (encNat j ++ input) rev []
  have h := scanUnaryExecution program Stack.input fieldWrites label (write (writeReverse suffix) (jump next))
    hProg (by decide) S j input (by simp [S, store, encNat])
  have hStore : deposit (List.replicate j fieldWrites).flatten (Function.update S .input input) =
      store input (unary (4 * j) ++ rev) [] := by
    rw [update_input]
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [store, fieldWrites]
    exact flatten_unary_multiple 4 j
  rw [hStore, stepAux_write, stepAux_jump, write_store] at h
  simpa [live, S, List.reverse_append, List.append_assoc, unary] using h

private def oneGateRun (op : Fin 5) (hOp : op ≠ 4) (i : ℕ) (input rev : Str) :
    Run (live (.tag 0) ((encNat op.val ++ encNat i) ++ input) rev)
      (live (.tag 0) input ((selfDelim (record op.val i 0)).reverse ++ rev))
      ((encNat op.val ++ encNat i).length) := by
  have hTag := tagRun op (encNat i ++ input) rev
  rw [decide_eq_false hOp] at hTag
  have hWire := fieldRun (.first false) (.tag 0) (firstSuffix false) i input
    ((fieldBytes op.val).reverse ++ rev) rfl
  have h := thenRun hTag hWire
  rw [frame_record]
  simpa [fieldBytes, firstSuffix, encNat, unary, List.reverse_append, List.append_assoc,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

private def twoGateRun (i j : ℕ) (input rev : Str) :
    Run (live (.tag 0) ((encNat 4 ++ encNat i ++ encNat j) ++ input) rev)
      (live (.tag 0) input ((selfDelim (record 4 i j)).reverse ++ rev))
      ((encNat 4 ++ encNat i ++ encNat j).length) := by
  have hTag := tagRun 4 (encNat i ++ (encNat j ++ input)) rev
  have hFirst := fieldRun (.first true) .second (firstSuffix true) i (encNat j ++ input)
    ((fieldBytes 4).reverse ++ rev) rfl
  have hSecond := fieldRun .second (.tag 0) [true, false, false] j input
    ((fieldBytes i).reverse ++ ((fieldBytes 4).reverse ++ rev)) rfl
  have h := thenRun (thenRun hTag hFirst) hSecond
  rw [frame_record]
  simpa [firstSuffix, fieldBytes, encNat, unary, List.reverse_append, List.append_assoc,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, show ((4 : Fin 5).val = 4) from rfl] using h

private def gateRun {n : ℕ} (g : Instr n) (input rev : Str) :
    Run (live (.tag 0) (encInstr g ++ input) rev)
      (live (.tag 0) input ((selfDelim (gateRecord g)).reverse ++ rev)) (encInstr g).length := by
  cases g with
  | h i => exact oneGateRun 0 (by decide) i.val input rev
  | s i => exact oneGateRun 1 (by decide) i.val input rev
  | t i => exact oneGateRun 2 (by decide) i.val input rev
  | x i => exact oneGateRun 3 (by decide) i.val input rev
  | cnot i j _ => exact twoGateRun i.val j.val input rev

private def wordRun {n : ℕ} (gates : List (Instr n)) (rev : Str) :
    Run (live (.tag 0) (gates.flatMap encInstr) rev)
      (live (.tag 0) [] ((tup (gates.map gateRecord)).reverse ++ rev)) (gates.flatMap encInstr).length := by
  induction gates generalizing rev with
  | nil =>
    simpa [tup] using EvalsToInTime.refl (TM2.step program) (live (.tag 0) [] rev)
  | cons g gs ih =>
    have h := thenRun (gateRun g (gs.flatMap encInstr) rev) (ih ((selfDelim (gateRecord g)).reverse ++ rev))
    simpa only [tup, List.map_cons, List.flatMap_cons, List.reverse_append, List.append_assoc, List.length_append] using h

private def finishRun (out : Str) :
    Run (live (.tag 0) [] out.reverse) (final out) (1 + (out.length + 1)) := by
  let S := store [] out.reverse []
  have hStart : Run (live (.tag 0) [] out.reverse) (cfg .finish S) 1 := by
    apply oneStep
    change some (stepAux (program (.tag 0)) none _) = _
    rw [program, countUnary, stepAux_onPop]
    rfl
  have h := transferExecution program Stack.reversed .output .finish .halt rfl (by decide) S
  have hStore : Function.update (Function.update S .reversed []) Stack.output
      ((S .reversed).reverse ++ S .output) = store [] [] out := by
    funext k
    cases k <;> simp [S, store]
  rw [hStore] at h
  simpa [S, store, final] using thenRun hStart h

private theorem outputLength {n : ℕ} (gates : List (Instr n)) :
    (tup (gates.map gateRecord)).length ≤ 5 * (gates.flatMap encInstr).length := by
  have hGate (g : Instr n) : (selfDelim (gateRecord g)).length ≤ 5 * (encInstr g).length := by
    cases g <;> simp [encInstr, encNat, gateRecord, frame_record, fieldBytes, unary] <;> omega
  induction gates with
  | nil => simp [tup]
  | cons g gs ih =>
    have h := hGate g
    simp only [tup, List.map_cons, List.flatMap_cons, List.length_append, Nat.mul_add] at *
    omega

private def totalRun {n : ℕ} (gates : List (Instr n)) :
    let input := gates.flatMap encInstr
    let out := tup (gates.map gateRecord)
    Run (live (.tag 0) input []) (final out) (6 * (input.length + 1)) := by
  have hWord := wordRun gates []
  rw [List.append_nil] at hWord
  have h := thenRun hWord (finishRun (tup (gates.map gateRecord)))
  have hLength := outputLength gates
  exact weaken h (by omega)

/-- Emit normalized gate records for arbitrary layered source circuits. -/
theorem normalizedRecords_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n : ℕ) (gates : List (Instr n)), f (gates.flatMap encInstr) = tup (gates.map gateRecord) := by
  let I := (n : ℕ) × List (Instr n)
  let inp (p : I) := p.2.flatMap encInstr
  let out (p : I) := tup (p.2.map gateRecord)
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 6) ^ 2, ∃ cf : Config,
        (flip bind (TM2.step program))^[t + 1] (some (live (.tag 0) (inp p) [])) = some cf ∧
          cf.l = none ∧ cf.stk .output = out p := by
    let L := (inp p).length
    have hBound : 6 * (L + 1) ≤ (L + 6) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    let h := weaken (totalRun p.2) hBound
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hTime : h.steps ≤ ((inp p).length + 6) ^ 2 := h.steps_le_m
    exact ⟨t, by omega, final (out p), he, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output program (.tag 0)
    6 2 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input (inp p) = store (inp p) [] [] := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, live, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun n word => hs ⟨n, word⟩⟩

/-- Emit all source instruction records directly from the verifier's published input. -/
theorem normalizedCommonInput_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (lam : ℕ) (C : TargetCircuit), f (commonInput lam C) = tup (C.circ.flatten.map gateRecord) := by
  obtain ⟨parse, hParse, hp⟩ := CircuitCodeParser.flattenCommonInput_polytime
  obtain ⟨emit, hEmit, he⟩ := normalizedRecords_polytime
  refine ⟨emit ∘ parse, hEmit.comp hParse, fun lam C => ?_⟩
  change emit (parse (commonInput lam C)) = _
  rw [hp, CircuitCodeParser.flattenCode, he]

end QSampVerif.SourceGateRecords
