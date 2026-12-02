import Theorems.Lem_QSampVerif_TicketWordAssembly
import Theorems.Lem_QSampVerif_TupleFieldEmitter

set_option autoImplicit false

namespace QSampVerif.TicketRows

open QAlgorithms.Complexity RealCompilerLayout
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution discardExecution)

/-- Each row carries the original width and its index, both in unary. -/
def rowInput (width index : ℕ) : Str := tup [unary width, unary index]

/-- Store the row records in index order, from zero through `width - 1`. -/
def rowInputs (width : ℕ) : List Str := (List.range width).map (rowInput width)

private inductive Stack where
  | input | width | pending | index | scratch | reversed | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .width, .pending, .index, .scratch, .reversed, .output}
  complete k := by cases k <;> decide

private inductive Label where
  | initialize | next | field (index : Bool) | restore (index : Bool) | advance
  | discardWidth | discardIndex | finish
  deriving DecidableEq, Fintype

private def register (index : Bool) : Stack := if index then .index else .width

private def initWrites : List (Stack × Bool) := [(.width, true), (.pending, true)]

private def fieldWrites : List (Stack × Bool) := (.scratch, true) :: List.replicate 4 (.reversed, true)

private def terminator (index : Bool) : Str := if index then [true, false, false] else [true, false]

private def afterField (index : Bool) : Label := if index then .advance else .field true

private def program : Label → Stmt Stack Label
  | .initialize => sweep .input (fun _ => initWrites) .initialize (jump .next)
  | .next => onPop .pending (fun _ => jump (.field false)) (jump .discardWidth)
  | .field index => sweep (register index) (fun _ => fieldWrites) (.field index)
      (write ((terminator index).map (fun b => (.reversed, b))) (jump (.restore index)))
  | .restore index => sweep .scratch (fun b => [(register index, b)]) (.restore index) (jump (afterField index))
  | .advance => write [(.index, true)] (jump .next)
  | .discardWidth => sweep .width (fun _ => []) .discardWidth (jump .discardIndex)
  | .discardIndex => sweep .index (fun _ => []) .discardIndex (jump .finish)
  | .finish => sweep .reversed (fun b => [(.output, b)]) .finish .halt

private abbrev Config := Cfg Stack Label
private abbrev Run (a b : Config) (t : ℕ) := EvalsToInTime (TM2.step program) a (some b) t

private structure Registers where
  inp : Str := []
  width : ℕ := 0
  pending : ℕ := 0
  index : ℕ := 0
  scratch : ℕ := 0
  rev : Str := []
  out : Str := []

private def Registers.store (r : Registers) : Stacks Stack
  | .input => r.inp
  | .width => unary r.width
  | .pending => unary r.pending
  | .index => unary r.index
  | .scratch => unary r.scratch
  | .reversed => r.rev
  | .output => r.out

private def live (l : Label) (w j p : ℕ) (rev : Str) : Config :=
  cfg l ({ width := w, pending := p, index := j, rev := rev } : Registers).store

private def initial (inp : Str) : Config := cfg .initialize ({ inp := inp } : Registers).store

private def final (out : Str) : Config := ⟨none, none, ({ out := out } : Registers).store⟩

private theorem flattenUnary (k n : ℕ) : (List.replicate n (unary k)).flatten = unary (k * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.mul_succ, Nat.add_comm]
    exact (List.replicate_add k (k * n) true).symm

private theorem frame_unary (n : ℕ) : (unary n).flatMap (fun b => [true, b]) = unary (2 * n) := by
  simpa [unary, List.flatMap_replicate, Nat.mul_comm] using flattenUnary 2 n

private def fieldBytes (index : Bool) (n : ℕ) : Str := unary (4 * n) ++ terminator index

private theorem rowBytes (w j : ℕ) : selfDelim (rowInput w j) = fieldBytes false w ++ fieldBytes true j := by
  simp only [rowInput, tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, selfDelim, frame_unary,
    List.flatMap_append, fieldBytes, terminator, ↓reduceIte, Bool.false_eq_true, List.append_assoc]
  rw [show 2 * (2 * w) = 4 * w by omega, show 2 * (2 * j) = 4 * j by omega]
  rfl

private def initializeRun (w : ℕ) : Run (initial (unary w)) (live .next w 0 w []) (w + 1) := by
  let R : Registers := {inp := unary w}
  have h := sweepExecution program Stack.input (fun _ => initWrites) .initialize (jump .next)
    rfl (by decide) R.store
  have hIn : R.store .input = unary w := rfl
  rw [hIn, stepAux_jump] at h
  have hWords : (unary w).flatMap (fun _ => initWrites) = (List.replicate w initWrites).flatten := by
    simp [unary, List.flatMap_replicate]
  rw [hWords] at h
  have hStore : deposit (List.replicate w initWrites).flatten (Function.update R.store .input []) =
      ({ width := w, pending := w } : Registers).store := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [R, Registers.store, initWrites, unary]
  rw [hStore] at h
  simpa [R, initial, live, unary] using h

private def param (R : Registers) (index : Bool) : ℕ := if index then R.index else R.width

private def setParam (R : Registers) (index : Bool) (n : ℕ) : Registers :=
  if index then {R with index := n} else {R with width := n}

private def fieldRun (index : Bool) (R : Registers) (hScratch : R.scratch = 0) :
    let n := param R index
    Run (cfg (.field index) R.store)
      (cfg (afterField index) {R with rev := (fieldBytes index n).reverse ++ R.rev}.store) (2 * (n + 1)) := by
  let n := param R index
  let R₁ := {setParam R index 0 with scratch := n, rev := unary (4 * n) ++ R.rev}
  let out := (fieldBytes index n).reverse ++ R.rev
  let R₂ := {R₁ with rev := out}
  let destination := register index
  let finish : Stmt Stack Label :=
    write ((terminator index).map (fun b => (Stack.reversed, b))) (jump (.restore index))
  have h := sweepExecution program destination (fun _ => fieldWrites) (.field index) finish
    rfl (by cases index <;> decide) R.store
  have hParam : R.store destination = unary n := by cases index <;> rfl
  rw [hParam] at h
  have hWords : (unary n).flatMap (fun _ => fieldWrites) = (List.replicate n fieldWrites).flatten := by
    simp [unary, List.flatMap_replicate]
  rw [hWords] at h
  have hStore : deposit (List.replicate n fieldWrites).flatten
      (Function.update R.store destination []) = R₁.store := by
    funext k
    rw [deposit_replicate_apply]
    cases index <;> cases k <;> simp [R₁, n, param, setParam, destination, register, Registers.store,
      fieldWrites, unary, hScratch]
    all_goals exact flattenUnary 4 _
  rw [hStore] at h
  dsimp only [finish] at h
  rw [stepAux_write, stepAux_jump] at h
  have hTerm : deposit ((terminator index).map (fun b => (Stack.reversed, b))) R₁.store = R₂.store := by
    have hOut : out = (terminator index).reverse ++ (unary (4 * n) ++ R.rev) := by
      simp [out, fieldBytes, List.reverse_append, List.append_assoc, unary]
    funext k
    rw [deposit_apply]
    cases index <;> cases k <;> simp [R₁, R₂, Registers.store, terminator, hOut]
  rw [hTerm] at h
  have hR := transferExecution program Stack.scratch destination (.restore index)
    (jump (afterField index)) rfl (by cases index <;> decide) R₂.store
  rw [stepAux_jump] at hR
  have hRestore : Function.update (Function.update R₂.store .scratch []) destination
      ((R₂.store .scratch).reverse ++ R₂.store destination) = {R with rev := out}.store := by
    funext k
    cases index <;> cases k <;> simp [R₁, R₂, n, param, setParam, destination, register, Registers.store,
      unary, hScratch]
  rw [hRestore] at hR
  simpa [R₁, R₂, out, Registers.store, unary, two_mul] using thenRun h hR

private def rowRun (w j p : ℕ) (rev : Str) :
    Run (live .next w j (p + 1) rev) (live .next w (j + 1) p ((selfDelim (rowInput w j)).reverse ++ rev))
      (2 * (w + 1) + 2 * (j + 1) + 2) := by
  let R : Registers := {width := w, pending := p, index := j, rev := rev}
  let S : Registers := {R with rev := (fieldBytes false w).reverse ++ rev}
  let T : Registers := {S with rev := (fieldBytes true j).reverse ++ S.rev}
  have hBegin : Run (live .next w j (p + 1) rev) (cfg (.field false) R.store) 1 := by
    apply oneStep
    change some (stepAux (program .next) none _) = _
    rw [program, stepAux_onPop]
    change some (stepAux (jump (Label.field false)) (some true)
      (Function.update ({R with pending := p + 1}.store) .pending (unary p))) = _
    rw [stepAux_jump]
    congr 2
    funext k
    cases k <;> rfl
  have hA := fieldRun false R rfl
  have hB := fieldRun true S rfl
  have hAdvance : Run (cfg .advance T.store) (live .next w (j + 1) p T.rev) 1 := by
    apply oneStep
    change some (stepAux (program .advance) none _) = _
    rw [program, stepAux_write, stepAux_jump]
    congr 2
    funext k
    cases k <;> rfl
  have h := thenRun (thenRun (thenRun hBegin hA) hB) hAdvance
  rw [rowBytes, List.reverse_append, List.append_assoc]
  have hTime : 1 + (2 * (w + 1)) + (2 * (j + 1)) + 1 = 2 * (w + 1) + 2 * (j + 1) + 2 := by omega
  rw [← hTime]
  exact h

private def rowsRun (w j p : ℕ) (rev : Str) (hBound : j + p ≤ w) :
    let bytes := tup ((List.range' j p).map (rowInput w))
    Run (live .next w j p rev) (live .next w (j + p) 0 (bytes.reverse ++ rev)) (10 * (w + 1) * p) := by
  induction p generalizing j rev with
  | zero =>
    simp only [List.range'_zero, List.map_nil, tup, List.flatMap_nil, List.reverse_nil, List.nil_append,
      Nat.add_zero, Nat.mul_zero]
    exact EvalsToInTime.refl _ _
  | succ p ih =>
    have hRow := rowRun w j p rev
    have hTail := ih (j + 1) ((selfDelim (rowInput w j)).reverse ++ rev) (by omega)
    have h := thenRun hRow hTail
    have hCount : j + 1 + p = j + (p + 1) := by omega
    have hTime : 2 * (w + 1) + 2 * (j + 1) + 2 + 10 * (w + 1) * p ≤ 10 * (w + 1) * (p + 1) := by
      rw [Nat.mul_add (10 * (w + 1)) p 1, Nat.mul_one]
      omega
    simpa only [List.range'_succ, List.map_cons, tup, List.flatMap_cons, List.reverse_append,
      List.append_assoc, hCount] using weaken h hTime

private def finishRun (w j : ℕ) (out : Str) :
    Run (live .next w j 0 out.reverse) (final out) (1 + (w + 1) + (j + 1) + (out.length + 1)) := by
  let R : Registers := {width := w, index := j, rev := out.reverse}
  let S : Registers := {R with width := 0}
  let T : Registers := {S with index := 0}
  have hFirst : Run (live .next w j 0 out.reverse) (cfg .discardWidth R.store) 1 := by
    apply oneStep
    change some (stepAux (program .next) none _) = _
    rw [program, stepAux_onPop]
    rfl
  have hWidth := discardExecution program Stack.width .discardWidth (jump .discardIndex) rfl R.store
  have hIndex := discardExecution program Stack.index .discardIndex (jump .finish) rfl S.store
  have hOutput := transferExecution program Stack.reversed .output .finish .halt rfl (by decide) T.store
  have hWidthStore : Function.update R.store .width [] = S.store := by funext k; cases k <;> rfl
  have hIndexStore : Function.update S.store .index [] = T.store := by funext k; cases k <;> rfl
  have hOutputStore : Function.update (Function.update T.store .reversed []) Stack.output
      ((T.store .reversed).reverse ++ T.store .output) = ({out := out} : Registers).store := by
    funext k
    cases k <;> simp [T, S, R, Registers.store]
  rw [hWidthStore, stepAux_jump] at hWidth
  rw [hIndexStore, stepAux_jump] at hIndex
  rw [hOutputStore] at hOutput
  simpa [R, S, T, Registers.store, final, unary] using thenRun (thenRun (thenRun hFirst hWidth) hIndex) hOutput

private theorem rowsSize (w j p : ℕ) (hBound : j + p ≤ w) :
    (tup ((List.range' j p).map (rowInput w))).length ≤ (8 * w + 5) * p := by
  induction p generalizing j with
  | zero => simp [tup]
  | succ p ih =>
    have hTail := ih (j + 1) (by omega)
    have hHead : (selfDelim (rowInput w j)).length ≤ 8 * w + 5 := by
      rw [rowBytes]
      simp [fieldBytes, terminator, unary]
      omega
    simp only [List.range'_succ, List.map_cons, tup, List.flatMap_cons, List.length_append, Nat.mul_succ]
    exact (Nat.add_le_add hHead hTail).trans_eq (Nat.add_comm ..)

private def compilerRun (w : ℕ) :
    Run (initial (unary w)) (final (tup (rowInputs w))) (30 * (w + 1) ^ 2) := by
  let out := tup (rowInputs w)
  have hRows := rowsRun w 0 w [] (by omega)
  simp only [Nat.zero_add, List.append_nil, ← List.range_eq_range'] at hRows
  have hRun := thenRun (thenRun (initializeRun w) hRows) (finishRun w w out)
  have hSize : out.length ≤ (8 * w + 5) * w := by
    simpa [out, rowInputs, List.range_eq_range'] using rowsSize w 0 w (by omega)
  apply weaken hRun
  nlinarith

/-- Emit one addressed tuple record per unary input symbol in polynomial time. -/
theorem rowInputs_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ w : ℕ, f (unary w) = tup (rowInputs w) := by
  let inp := unary
  let out := fun w : ℕ => tup (rowInputs w)
  have hClock (w : ℕ) :
      ∃ t ≤ ((inp w).length + 30) ^ 3, ∃ cf : Config,
        (flip bind (TM2.step program))^[t + 1] (some (initial (inp w))) = some cf ∧
          cf.l = none ∧ cf.stk .output = out w := by
    have hLen : (inp w).length = w := by simp [inp, unary]
    have hBound : 30 * (w + 1) ^ 2 ≤ ((inp w).length + 30) ^ 3 := by
      rw [hLen, pow_succ' (w + 30) 2]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    let h := weaken (compilerRun w) hBound
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hTime : h.steps ≤ ((inp w).length + 30) ^ 3 := h.steps_le_m
    exact ⟨t, by omega, final (out w), he, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output program .initialize
    30 3 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro w
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input (inp w) =
          ({inp := inp w} : Registers).store := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, initial, cfg, hInit] using hClock w)
  exact ⟨f, hf, hs⟩

/-- The unary values of the increasing finite indices used by the quantum words. -/
theorem finRange_values (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  rw [← List.ofFn_id, List.map_ofFn, List.ofFn_eq_pmap]
  simpa only [Function.comp_apply, List.map_id, id] using
    (List.pmap_eq_map (l := List.range n) (f := id) (fun _ h => List.mem_range.mp h))

/-- The exact ticket-preparation circuit is uniformly serialized from unary precision. -/
theorem prepareCode_polytime : TicketWordAssembly.WordComputable (fun bits => prepareTicketWord (tickets bits)) := by
  obtain ⟨rows, hRows, hs⟩ := rowInputs_polytime
  obtain ⟨index, hIndex, hi⟩ := TupleFieldEmitter.extractField_polytime 1
  let gate := StringTransducers.rewriteBits [false] [false] (fun b => [b])
  have hGate : PolyTimeComputable gate := StringTransducers.rewriteBits_polytime ..
  have hRow (w j : ℕ) : gate (index (rowInput w j)) = false :: encNat j := by
    have hCode : rowInput w j = tup [unary w] ++ selfDelim (unary j) ++ [] := by simp [rowInput, tup]
    rw [hCode, hi [unary w] rfl]
    simp [gate, StringTransducers.rewriteBits, encNat, unary]
  obtain ⟨collect, hCollect, hc⟩ := StackMachineComposition.TupleMap.map_polytime (hGate.comp hIndex)
  refine ⟨collect ∘ rows, hCollect.comp hRows, fun bits _ => ?_⟩
  change collect (rows (unary bits)) = _
  rw [hs, hc, rowInputs, ← finRange_values]
  simp only [List.map_map, List.flatMap_map, Function.comp_apply, hRow, PhysicalEmitter.encodeWord,
    prepareTicketWord, ticketHadamardWord, RealInstr.embed, PhysicalEmitter.encodeGate, ticket_val]

end QSampVerif.TicketRows
