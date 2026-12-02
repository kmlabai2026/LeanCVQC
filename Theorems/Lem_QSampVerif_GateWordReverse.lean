import Theorems.Lem_QSampVerif_PhysicalEmitter

set_option autoImplicit false

namespace QSampVerif.GateWordReverse

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution)

private inductive Stack where
  | input | gate | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .gate, .output}
  complete k := by cases k <;> decide

private inductive Label where
  | tag | field (left : Fin 3) | emit
  deriving DecidableEq, Fintype

private def afterField (left : Fin 3) : Label :=
  if left.val = 0 then .emit else .field ⟨left.val - 1, by have := left.isLt; omega⟩

private def program : Label → Stmt Stack Label
  | .tag => onPop .input (fun b => write [(.gate, b)] (jump (.field (if b then 2 else 0)))) .halt
  | .field left => scanUnary .input [(.gate, true)] (.field left)
      (write [(.gate, false)] (jump (afterField left)))
  | .emit => sweep .gate (fun b => [(.output, b)]) .emit (jump .tag)

private abbrev Config := Cfg Stack Label
private abbrev Run (a b : Config) (t : ℕ) := EvalsToInTime (TM2.step program) a (some b) t

private def store (input gate out : Str) : Stacks Stack
  | .input => input
  | .gate => gate
  | .output => out

private def live (l : Label) (input gate out : Str) : Config := cfg l (store input gate out)

private def final (out : Str) : Config := ⟨none, none, store [] [] out⟩

private def tagRun (tag : Bool) (input out : Str) :
    Run (live .tag (tag :: input) [] out) (live (.field (if tag then 2 else 0)) input [tag] out) 1 := by
  apply oneStep
  change some (stepAux (program .tag) none (store (tag :: input) [] out)) = _
  rw [program, stepAux_onPop]
  change some (stepAux (write [(Stack.gate, tag)] (jump (Label.field (if tag then 2 else 0)))) (some tag)
    (Function.update (store (tag :: input) [] out) .input input)) = _
  rw [stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> rfl

private def fieldRun (left : Fin 3) (index : ℕ) (input gate out : Str) :
    Run (live (.field left) (encNat index ++ input) gate out)
      (live (afterField left) input ((encNat index).reverse ++ gate) out) (index + 1) := by
  let S := store (encNat index ++ input) gate out
  have h := scanUnaryExecution program Stack.input [(Stack.gate, true)] (.field left)
    (write [(Stack.gate, false)] (jump (afterField left))) rfl (by simp) S index input
    (by simp [S, store, encNat])
  rw [stepAux_write, stepAux_jump] at h
  have hStore : deposit (List.replicate index [(Stack.gate, true)]).flatten
      (Function.update S .input input) = store input (unary index ++ gate) out := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [S, store, unary]
  have hWrite : deposit [(Stack.gate, false)] (store input (unary index ++ gate) out) =
      store input ((encNat index).reverse ++ gate) out := by
    funext k
    cases k <;> simp [deposit, store, encNat, unary, List.reverse_append]
  rwa [hStore, hWrite] at h

private def emitRun (input gate out : Str) :
    Run (live .emit input gate.reverse out) (live .tag input [] (gate ++ out)) (gate.length + 1) := by
  let S := store input gate.reverse out
  have h := transferExecution program Stack.gate .output .emit (jump .tag) rfl (by decide) S
  rw [stepAux_jump] at h
  have hStore : Function.update (Function.update S .gate []) Stack.output
      ((S .gate).reverse ++ S .output) = store input [] (gate ++ out) := by
    funext k
    cases k <;> simp [S, store]
  rw [hStore] at h
  simpa [S, store, live] using h

private def gateRun (g : ReversibleBitGate) (input out : Str) :
    let code := ComparatorEmitter.encodeGate g
    Run (live .tag (code ++ input) [] out) (live .tag input [] (code ++ out)) (3 * code.length) := by
  have h0 : afterField (0 : Fin 3) = .emit := by decide
  have h1 : afterField (1 : Fin 3) = .field 0 := by decide
  have h2 : afterField (2 : Fin 3) = .field 1 := by decide
  cases g with
  | flip t =>
    let code := ComparatorEmitter.encodeGate (.flip t)
    have hTag := tagRun false (encNat t ++ input) out
    have hField := fieldRun 0 t input [false] out
    rw [h0] at hField
    have hEmit := emitRun input code out
    have hCode : code.reverse = (encNat t).reverse ++ [false] := by
      simp [code, ComparatorEmitter.encodeGate, List.reverse_cons]
    rw [hCode] at hEmit
    have h := thenRun (thenRun hTag hField) hEmit
    have ht : 1 + (t + 1) + (code.length + 1) ≤ 3 * code.length := by
      simp [code, ComparatorEmitter.encodeGate, encNat]
      omega
    simpa [code, ComparatorEmitter.encodeGate, List.reverse_cons] using weaken h ht
  | toffoli a b t =>
    let code := ComparatorEmitter.encodeGate (.toffoli a b t)
    have hTag := tagRun true (encNat a ++ (encNat b ++ (encNat t ++ input))) out
    have hA := fieldRun 2 a (encNat b ++ (encNat t ++ input)) [true] out
    have hB := fieldRun 1 b (encNat t ++ input) ((encNat a).reverse ++ [true]) out
    have hT := fieldRun 0 t input ((encNat b).reverse ++ ((encNat a).reverse ++ [true])) out
    rw [h2] at hA
    rw [h1] at hB
    rw [h0] at hT
    have hEmit := emitRun input code out
    have hCode : code.reverse = (encNat t).reverse ++ ((encNat b).reverse ++ ((encNat a).reverse ++ [true])) := by
      simp [code, ComparatorEmitter.encodeGate, List.reverse_cons, List.reverse_append, List.append_assoc]
    rw [hCode] at hEmit
    have h := thenRun (thenRun (thenRun (thenRun hTag hA) hB) hT) hEmit
    have ht : 1 + (a + 1) + (b + 1) + (t + 1) + (code.length + 1) ≤ 3 * code.length := by
      simp [code, ComparatorEmitter.encodeGate, encNat]
      omega
    simpa only [code, ComparatorEmitter.encodeGate, List.cons_append, List.append_assoc] using weaken h ht

private def wordRun (word : List ReversibleBitGate) (out : Str) :
    Run (live .tag (ComparatorEmitter.encodeWord word) [] out)
      (live .tag [] [] (ComparatorEmitter.encodeWord word.reverse ++ out))
      (3 * (ComparatorEmitter.encodeWord word).length) := by
  induction word generalizing out with
  | nil =>
    simpa [ComparatorEmitter.encodeWord] using EvalsToInTime.refl (TM2.step program) (live .tag [] [] out)
  | cons g gs ih =>
    have h := thenRun (gateRun g (ComparatorEmitter.encodeWord gs) out)
      (ih (ComparatorEmitter.encodeGate g ++ out))
    simpa only [ComparatorEmitter.encodeWord, List.flatMap_cons, List.reverse_cons,
      List.flatMap_append, List.flatMap_singleton, List.flatMap_nil, List.nil_append, List.append_assoc,
      List.length_append, Nat.mul_add] using h

private def allRun (word : List ReversibleBitGate) :
    Run (live .tag (ComparatorEmitter.encodeWord word) [] []) (final (ComparatorEmitter.encodeWord word.reverse))
      (3 * (ComparatorEmitter.encodeWord word).length + 1) := by
  have hStop : Run (live .tag [] [] (ComparatorEmitter.encodeWord word.reverse))
      (final (ComparatorEmitter.encodeWord word.reverse)) 1 := by
    apply oneStep
    change some (stepAux (program .tag) none _) = _
    rw [program, stepAux_onPop]
    rfl
  have h := wordRun word []
  rw [List.append_nil] at h
  exact thenRun h hStop

/-- Reverse the records of a serialized reversible circuit, preserving each gate's wire order. -/
theorem reverseReversible_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ word : List ReversibleBitGate,
      f (ComparatorEmitter.encodeWord word) = ComparatorEmitter.encodeWord word.reverse := by
  let inp := ComparatorEmitter.encodeWord
  let out := fun word : List ReversibleBitGate => ComparatorEmitter.encodeWord word.reverse
  have hClock (word : List ReversibleBitGate) :
      ∃ t ≤ ((inp word).length + 3) ^ 2, ∃ cf : Config,
        (flip bind (TM2.step program))^[t + 1] (some (live .tag (inp word) [] [])) = some cf ∧
          cf.l = none ∧ cf.stk .output = out word := by
    let L := (inp word).length
    have hBound : 3 * L + 1 ≤ (L + 3) ^ 2 := by
      rw [pow_two]
      have h := Nat.mul_le_mul (show 3 ≤ L + 3 by omega) (show L + 1 ≤ L + 3 by omega)
      omega
    let h := weaken (allRun word) hBound
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hTime : h.steps ≤ ((inp word).length + 3) ^ 2 := h.steps_le_m
    exact ⟨t, by omega, final (out word), he, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output program .tag
    3 2 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro word
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input (inp word) = store (inp word) [] [] := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, live, cfg, hInit] using hClock word)
  exact ⟨f, hf, hs⟩

private theorem encodeShared {n : ℕ} (word : List (RealInstr n)) :
    PhysicalEmitter.encodeWord word = ComparatorEmitter.encodeWord (word.map PhysicalEmitter.wireFields) := by
  induction word with
  | nil => rfl
  | cons g gs ih =>
    have hg : PhysicalEmitter.encodeGate g = ComparatorEmitter.encodeGate (PhysicalEmitter.wireFields g) := by
      cases g <;> rfl
    simp only [PhysicalEmitter.encodeWord, ComparatorEmitter.encodeWord, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [hg, ih]

/-- The same record format also reverses serialized physical H/CCZ words at every width. -/
theorem reverseReal_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n : ℕ) (word : List (RealInstr n)),
      f (PhysicalEmitter.encodeWord word) = PhysicalEmitter.encodeWord word.reverse := by
  obtain ⟨f, hf, hs⟩ := reverseReversible_polytime
  refine ⟨f, hf, fun n word => ?_⟩
  rw [encodeShared, hs, encodeShared, List.map_reverse]

end QSampVerif.GateWordReverse
