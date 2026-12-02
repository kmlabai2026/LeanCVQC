import Theorems.Lem_QSampVerif_PhysicalEmitter
import Theorems.Lem_QSampVerif_RealCompilerNativeEncoding
import Theorems.Lem_QSampVerif_StackMachineComposition

set_option autoImplicit false

namespace QSampVerif.NativeCircuitEmitter

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution discardExecution)

private inductive Field where
  | literal (bits : Str)
  | wire (i : Fin 3)

private def header (tag : ℕ) : Str := encNat 1 ++ encNat tag

private def fieldsOf : Instr 3 → List Field
  | .h i => [.literal (header 0), .wire i]
  | .s i => [.literal (header 1), .wire i]
  | .t i => [.literal (header 2), .wire i]
  | .x i => [.literal (header 3), .wire i]
  | .cnot i j _ => [.literal (header 4), .wire i, .wire j]

private def symbolic : Bool → List (Instr 3)
  | false => [.h 0]
  | true => nativeCCZWord 0 1 2 (by decide) (by decide) (by decide)

private def fields (mode : Bool) : List Field := (symbolic mode).flatMap fieldsOf

private def Field.render (values : Fin 3 → ℕ) : Field → Str
  | .literal bits => bits
  | .wire i => encNat (values i)

private def Field.LiteralBound : Field → Prop
  | .literal bits => bits.length ≤ 7
  | .wire _ => True

private instance (f : Field) : Decidable f.LiteralBound := by
  cases f
  · exact inferInstanceAs (Decidable (_ ≤ _))
  · exact isTrue True.intro

private theorem fields_length (b : Bool) : (fields b).length ≤ 105 := by cases b <;> decide

private theorem fields_literal_bound (b : Bool) :
    ∀ f ∈ fields b, f.LiteralBound := by
  have h : ((fields b).all (fun f => decide f.LiteralBound)) = true := by cases b <;> decide
  simpa [List.all_eq_true] using h

private def mode {n : ℕ} : RealInstr n → Bool
  | .h _ => false
  | .ccz .. => true

private def values {n : ℕ} : RealInstr n → Fin 3 → ℕ
  | .h i => ![i.val, 0, 0]
  | .ccz i j k => ![i.val, j.val, k.val]

private def layerCount (b : Bool) : ℕ := if b then 35 else 1

private def emitGate {n : ℕ} (g : RealInstr n) : Str :=
  (fields (mode g)).flatMap (Field.render (values g))

private def body {n : ℕ} (word : List (RealInstr n)) : Str := word.flatMap emitGate

private def count {n : ℕ} (word : List (RealInstr n)) : ℕ :=
  (word.map fun g => layerCount (mode g)).sum

private def renameInstr {n : ℕ} (w : Fin 3 ↪ Fin n) : Instr 3 → Instr n
  | .h i => .h (w i)
  | .s i => .s (w i)
  | .t i => .t (w i)
  | .x i => .x (w i)
  | .cnot i j h => .cnot (w i) (w j) (w.injective.ne h)

private theorem fieldsOf_correct {n : ℕ} (w : Fin 3 ↪ Fin n) (g : Instr 3) :
    (fieldsOf g).flatMap (Field.render (fun j => (w j).val)) = encLayer [renameInstr w g] := by
  cases g <;> simp [fieldsOf, Field.render, header, encLayer, encStr, encInstr, renameInstr,
    List.append_assoc]

private theorem emitCCZ_eq {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    emitGate (.ccz i j k) = (nativeCCZWord i j k hij hik hjk).flatMap (fun g => encLayer [g]) := by
  let vals : Fin 3 → Fin n := ![i, j, k]
  have hInj : Function.Injective vals := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [vals, hij.symm, hik.symm, hjk.symm]
  let w : Fin 3 ↪ Fin n := ⟨vals, hInj⟩
  have hVals : values (.ccz i j k) = fun l => (w l).val := by
    funext l
    fin_cases l <;> rfl
  have hWord : (symbolic true).map (renameInstr w) = nativeCCZWord i j k hij hik hjk := rfl
  have hFn :
      ((symbolic true).flatMap fieldsOf).flatMap (Field.render (fun l => (w l).val)) =
        ((symbolic true).map (renameInstr w)).flatMap (fun g => encLayer [g]) := by
    rw [List.flatMap_assoc, List.flatMap_map]
    exact congrArg (fun f => (symbolic true).flatMap f) (funext (fieldsOf_correct w))
  rw [hWord] at hFn
  simpa only [emitGate, fields, mode, hVals] using hFn

private theorem emitGate_eq {n : ℕ} (g : RealInstr n) (h : g.DistinctWires) :
    emitGate g = (nativeGateWord g).flatMap (fun g => encLayer [g]) := by
  cases g with
  | h i =>
    simp [emitGate, fields, symbolic, fieldsOf, mode, values, Field.render, header, encLayer, encStr,
      encInstr, nativeGateWord, List.append_assoc]
  | ccz i j k =>
    have h' : i ≠ j ∧ i ≠ k ∧ j ≠ k := h
    rw [nativeGateWord, dif_pos h']
    exact emitCCZ_eq i j k h'.1 h'.2.1 h'.2.2

private theorem layerCount_eq {n : ℕ} (g : RealInstr n) (h : g.DistinctWires) :
    layerCount (mode g) = (nativeGateWord g).length := by
  cases g with
  | h i => rfl
  | ccz i j k =>
    have h' : i ≠ j ∧ i ≠ k ∧ j ≠ k := h
    rw [nativeGateWord, dif_pos h', nativeCCZWord_length]
    rfl

private theorem count_eq {n : ℕ} (word : List (RealInstr n)) (h : ∀ g ∈ word, g.DistinctWires) :
    count word = (word.flatMap nativeGateWord).length := by
  induction word with
  | nil => rfl
  | cons g gs ih =>
    simp only [count, List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
    rw [layerCount_eq g (h g List.mem_cons_self)]
    exact congrArg ((nativeGateWord g).length + ·) (ih (fun k hk => h k (List.mem_cons_of_mem _ hk)))

private theorem body_eq {n : ℕ} (word : List (RealInstr n)) (h : ∀ g ∈ word, g.DistinctWires) :
    body word = (word.flatMap nativeGateWord).flatMap (fun g => encLayer [g]) := by
  induction word with
  | nil => rfl
  | cons g gs ih =>
    simp only [body, List.flatMap_cons, List.flatMap_append]
    rw [emitGate_eq g (h g List.mem_cons_self)]
    exact congrArg (((nativeGateWord g).flatMap (fun k => encLayer [k])) ++ ·)
      (ih (fun k hk => h k (List.mem_cons_of_mem _ hk)))

private theorem flatMap_eq_flatten {α β : Type} (xs : List α) (f : α → List β) :
    xs.flatMap f = (xs.map f).flatten := by induction xs <;> simp_all

private theorem output_eq {n : ℕ} (word : List (RealInstr n)) (h : ∀ g ∈ word, g.DistinctWires) :
    encNat (count word) ++ body word = encCirc (nativeLayeredWord word) := by
  simp [count_eq word h, body_eq word h, encCirc, encStr, nativeLayeredWord, singletonLayers,
    flatMap_eq_flatten, List.map_map, Function.comp_def]

private abbrev Stack := Fin 3 ⊕ Fin 5
private def arg (i : Fin 3) : Stack := .inl i
private def source : Stack := .inr 0
private def scratch : Stack := .inr 1
private def reversed : Stack := .inr 2
private def counter : Stack := .inr 3
private def output : Stack := .inr 4

private inductive Label where
  | scan | read (mode : Bool) (i : Fin 3)
  | emit (mode : Bool) (j : Fin 106)
  | copy (mode : Bool) (j : Fin 106) (i : Fin 3)
  | restore (mode : Bool) (j : Fin 106) (i : Fin 3)
  | clear (i : Fin 3) | reverseOutput | prefixCount
  deriving DecidableEq, Fintype

private def readNext (mode : Bool) (i : Fin 3) : Label :=
  if mode && i.val < 2 then .read mode (i + 1) else .emit mode 0

private def clearNext (i : Fin 3) : Label := if i.val < 2 then .clear (i + 1) else .scan

private def copyWrites : List (Stack × Bool) := [(scratch, true), (reversed, true)]

private def countWrites (b : Bool) : List (Stack × Bool) :=
  List.replicate (layerCount b) (counter, true)

private def program : Label → Stmt Stack Label
  | .scan => onPop source (fun b => write (countWrites b) (jump (.read b 0))) (jump .reverseOutput)
  | .read b i => scanUnary source [(arg i, true)] (.read b i) (jump (readNext b i))
  | .emit b j =>
    match (fields b)[j.val]? with
    | none => jump (.clear 0)
    | some (.literal bits) => write (bits.map fun x => (reversed, x)) (jump (.emit b (j + 1)))
    | some (.wire i) => jump (.copy b j i)
  | .copy b j i => sweep (arg i) (fun _ => copyWrites) (.copy b j i)
      (write [(reversed, false)] (jump (.restore b j i)))
  | .restore b j i => sweep scratch (fun bit => [(arg i, bit)]) (.restore b j i)
      (jump (.emit b (j + 1)))
  | .clear i => sweep (arg i) (fun _ => []) (.clear i) (jump (clearNext i))
  | .reverseOutput => sweep reversed (fun bit => [(output, bit)]) .reverseOutput
      (write [(output, false)] (jump .prefixCount))
  | .prefixCount => sweep counter (fun bit => [(output, bit)]) .prefixCount .halt

private abbrev Config := Cfg Stack Label
private abbrev Run (a b : Config) (t : ℕ) := EvalsToInTime (TM2.step program) a (some b) t

private def store (args : Fin 3 → Str) (inp tmp rev tally out : Str) : Stacks Stack
  | .inl i => args i
  | .inr i => ![inp, tmp, rev, tally, out] i

private def live (args : Fin 3 → ℕ) (inp rev : Str) (tally : ℕ) : Stacks Stack :=
  store (fun i => List.replicate (args i) true) inp [] rev (List.replicate tally true) []

private def emptyArgs : Fin 3 → ℕ := fun _ => 0

private def wireScratch (args : Fin 3 → ℕ) (inp rev : Str) (tally : ℕ) (i : Fin 3) : Stacks Stack :=
  store (Function.update (fun j => List.replicate (args j) true) i [])
    inp (List.replicate (args i) true) rev (List.replicate tally true) []

private theorem store_update_arg (args : Fin 3 → Str) (inp tmp rev tally out : Str)
    (i : Fin 3) (value : Str) :
    Function.update (store args inp tmp rev tally out) (arg i) value =
      store (Function.update args i value) inp tmp rev tally out := by
  funext k
  cases k with
  | inr j => rfl
  | inl j => simp [arg, store, Function.update_apply]

private theorem store_update_input (args : Fin 3 → Str) (inp tmp rev tally out value : Str) :
    Function.update (store args inp tmp rev tally out) source value = store args value tmp rev tally out := by
  funext k
  cases k with
  | inl j => rfl
  | inr j => fin_cases j <;> rfl

private theorem store_update_rev (args : Fin 3 → Str) (inp tmp rev tally out value : Str) :
    Function.update (store args inp tmp rev tally out) reversed value = store args inp tmp value tally out := by
  funext k
  cases k with
  | inl j => rfl
  | inr j => fin_cases j <;> rfl

private theorem store_update_scratch (args : Fin 3 → Str) (inp tmp rev tally out value : Str) :
    Function.update (store args inp tmp rev tally out) scratch value = store args inp value rev tally out := by
  funext k
  cases k with
  | inl j => rfl
  | inr j => fin_cases j <;> rfl

private theorem store_update_output (args : Fin 3 → Str) (inp tmp rev tally out value : Str) :
    Function.update (store args inp tmp rev tally out) output value = store args inp tmp rev tally value := by
  funext k
  cases k with
  | inl j => rfl
  | inr j => fin_cases j <;> rfl

private theorem write_literal (args : Fin 3 → ℕ) (inp rev bits : Str) (tally : ℕ) :
    deposit (bits.map fun x => (reversed, x)) (live args inp rev tally) =
      live args inp (bits.reverse ++ rev) tally := by
  funext k
  rw [deposit_apply]
  cases k with
  | inl k => simp [live, store, reversed, List.filterMap_map]
  | inr k => fin_cases k <;> simp [live, store, reversed, List.filterMap_map]

private def runCopy (args : Fin 3 → ℕ) (inp rev : Str) (tally : ℕ)
    (b : Bool) (j : Fin 106) (i : Fin 3) :
    Run (cfg (.copy b j i) (live args inp rev tally))
      (cfg (.restore b j i) (wireScratch args inp ((encNat (args i)).reverse ++ rev) tally i))
      (args i + 1) := by
  let S := live args inp rev tally
  let q := args i
  have hRun := sweepExecution program (arg i) (fun _ => copyWrites) (.copy b j i)
    (write [(reversed, false)] (jump (.restore b j i))) rfl (by
      intro bit k hk
      have he : k = (scratch, true) ∨ k = (reversed, true) := by simpa [copyWrites] using hk
      rcases he with rfl | rfl <;> simp [arg, scratch, reversed]) S
  have hCount : (S (arg i)).length = q := by simp [S, q, live, store, arg]
  have hWords : ((S (arg i)).flatMap fun _ => copyWrites) = (List.replicate q copyWrites).flatten := by
    simp [S, q, live, store, arg, List.flatMap_replicate]
  rw [hCount, hWords, stepAux_write, stepAux_jump] at hRun
  have hSt : deposit (List.replicate q copyWrites).flatten (Function.update S (arg i) []) =
      wireScratch args inp (List.replicate q true ++ rev) tally i := by
    funext k
    rw [deposit_replicate_apply]
    dsimp only [S, live]
    rw [store_update_arg]
    cases k with
    | inl k => simp [wireScratch, copyWrites, store, scratch, reversed]
    | inr k => fin_cases k <;> simp [wireScratch, copyWrites, store, scratch, reversed, q]
  rw [hSt] at hRun
  have hOut : deposit [(reversed, false)]
      (wireScratch args inp (List.replicate q true ++ rev) tally i) =
      wireScratch args inp ((encNat (args i)).reverse ++ rev) tally i := by
    change Function.update (wireScratch args inp (List.replicate q true ++ rev) tally i) reversed
      (false :: (List.replicate q true ++ rev)) = _
    unfold wireScratch
    rw [store_update_rev]
    simp [encNat, q, List.reverse_append, List.cons_append]
  rwa [hOut] at hRun

private def runRestore (args : Fin 3 → ℕ) (inp rev : Str) (tally : ℕ)
    (b : Bool) (j : Fin 106) (i : Fin 3) :
    Run (cfg (.restore b j i) (wireScratch args inp rev tally i))
      (cfg (.emit b (j + 1)) (live args inp rev tally)) (args i + 1) := by
  let S := wireScratch args inp rev tally i
  have hRun := transferExecution program scratch (arg i) (.restore b j i) (jump (.emit b (j + 1)))
    rfl (by simp [arg, scratch]) S
  have hScratch : S scratch = List.replicate (args i) true := rfl
  have hArg : S (arg i) = [] := by
    change Function.update (fun j : Fin 3 => List.replicate (args j) true) i [] i = _
    rw [Function.update_self]
  have hSt : Function.update (Function.update S scratch []) (arg i)
      ((S scratch).reverse ++ S (arg i)) = live args inp rev tally := by
    rw [hScratch, hArg, List.reverse_replicate, List.append_nil]
    dsimp only [S, wireScratch, live]
    rw [store_update_scratch, store_update_arg, Function.update_idem, Function.update_eq_self]
  rw [hSt, stepAux_jump] at hRun
  simpa only [hScratch, List.length_replicate] using hRun

private def fieldTime (cap : ℕ) : ℕ := 2 * cap + 3

private def runField (args : Fin 3 → ℕ) (inp rev : Str) (tally : ℕ) (b : Bool) (j : Fin 106)
    (f : Field) (hf : (fields b)[j.val]? = some f) (cap : ℕ) (hCap : ∀ i, args i ≤ cap) :
    Run (cfg (.emit b j) (live args inp rev tally))
      (cfg (.emit b (j + 1)) (live args inp ((f.render args).reverse ++ rev) tally)) (fieldTime cap) := by
  cases f with
  | literal bits =>
    have h : Run (cfg (.emit b j) (live args inp rev tally))
        (cfg (.emit b (j + 1)) (live args inp (bits.reverse ++ rev) tally)) 1 := by
      apply oneStep
      change some (stepAux (program (.emit b j)) none _) = _
      rw [program, hf, stepAux_write, stepAux_jump, write_literal]
    exact weaken h (by unfold fieldTime; omega)
  | wire i =>
    have hEnter : Run (cfg (.emit b j) (live args inp rev tally))
        (cfg (.copy b j i) (live args inp rev tally)) 1 := by
      apply oneStep
      change some (stepAux (program (.emit b j)) none _) = _
      rw [program, hf, stepAux_jump]
    have h := thenRun hEnter (thenRun (runCopy args inp rev tally b j i)
      (runRestore args inp ((encNat (args i)).reverse ++ rev) tally b j i))
    exact weaken h (by have := hCap i; unfold fieldTime; omega)

private theorem nextStage_val (j : Fin 106) (h : j.val < 105) : (j + 1).val = j.val + 1 := by
  change (j.val + 1) % 106 = j.val + 1
  exact Nat.mod_eq_of_lt (by omega)

private def runFields (args : Fin 3 → ℕ) (inp rev : Str) (tally : ℕ) (b : Bool) (j : Fin 106)
    (todo : List Field) (hTodo : (fields b).drop j.val = todo)
    (cap : ℕ) (hCap : ∀ i, args i ≤ cap) :
    Run (cfg (.emit b j) (live args inp rev tally))
      (cfg (.clear 0) (live args inp ((todo.flatMap (Field.render args)).reverse ++ rev) tally))
      (todo.length * fieldTime cap + 1) := by
  induction todo generalizing j rev with
  | nil =>
    have hField : (fields b)[j.val]? = none := by rw [← List.head?_drop, hTodo]; rfl
    simp only [List.flatMap_nil, List.reverse_nil, List.nil_append, List.length_nil,
      Nat.zero_mul, Nat.zero_add]
    apply oneStep
    change some (stepAux (program (.emit b j)) none _) = _
    rw [program, hField, stepAux_jump]
  | cons f rest ih =>
    have hField : (fields b)[j.val]? = some f := by rw [← List.head?_drop, hTodo]; rfl
    have hLt : j.val < 105 :=
      (List.getElem?_eq_some_iff.mp hField).choose.trans_le (fields_length b)
    have hRest : (fields b).drop (j + 1).val = rest := by
      rw [nextStage_val j hLt, ← List.drop_drop, hTodo]
      rfl
    have hHead := runField args inp rev tally b j f hField cap hCap
    have hTail := ih ((f.render args).reverse ++ rev) (j + 1) hRest
    have hRun := thenRun hHead hTail
    simp only [List.flatMap_cons, List.reverse_append, List.append_assoc, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    exact weaken hRun (by omega)

private def parseWire (b : Bool) (i : Fin 3) (args : Fin 3 → ℕ) (n : ℕ) (inp rev : Str)
    (tally : ℕ) (hZero : args i = 0) :
    Run (cfg (.read b i) (live args (encNat n ++ inp) rev tally))
      (cfg (readNext b i) (live (Function.update args i n) inp rev tally)) (n + 1) := by
  let S := live args (encNat n ++ inp) rev tally
  have hRun := scanUnaryExecution program source [(arg i, true)] (.read b i)
    (jump (readNext b i)) rfl (by simp [arg, source]) S n inp (by
      change encNat n ++ inp = _
      simp [encNat, List.append_assoc])
  rw [stepAux_jump] at hRun
  have hStore : deposit (List.replicate n [(arg i, true)]).flatten (Function.update S source inp) =
      live (Function.update args i n) inp rev tally := by
    funext k
    rw [deposit_replicate_apply]
    dsimp only [S, live]
    rw [store_update_input]
    cases k with
    | inr j => simp [arg, store]
    | inl j =>
      by_cases h : j = i
      · subst j
        simp [arg, store, hZero]
      · simp [arg, store, h, Ne.symm h]
  rwa [hStore] at hRun

private def clearWire (i : Fin 3) (args : Fin 3 → ℕ) (inp rev : Str) (tally : ℕ) :
    Run (cfg (.clear i) (live args inp rev tally))
      (cfg (clearNext i) (live (Function.update args i 0) inp rev tally)) (args i + 1) := by
  let S := live args inp rev tally
  have hRun := discardExecution program (arg i) (.clear i) (jump (clearNext i)) rfl S
  rw [stepAux_jump] at hRun
  have hStore : Function.update S (arg i) [] = live (Function.update args i 0) inp rev tally := by
    dsimp only [S, live]
    rw [store_update_arg]
    congr 1
    funext j
    by_cases h : j = i <;> simp [h]
  rw [hStore] at hRun
  have hLen : (S (arg i)).length = args i := by simp [S, live, store, arg]
  rwa [hLen] at hRun

private def popTag (b : Bool) (inp rev : Str) (tally : ℕ) :
    Run (cfg .scan (live emptyArgs (b :: inp) rev tally))
      (cfg (.read b 0) (live emptyArgs inp rev (tally + layerCount b))) 1 := by
  apply oneStep
  change some (stepAux (program .scan) none _) = _
  rw [program, stepAux_onPop]
  change some (stepAux (write (countWrites b) (jump (Label.read b 0))) (some b)
    (Function.update (live emptyArgs (b :: inp) rev tally) source inp)) = _
  dsimp only [live]
  rw [store_update_input, stepAux_write, stepAux_jump]
  congr 2
  funext k
  rw [deposit_apply]
  cases k with
  | inl k => simp [countWrites, store, counter]
  | inr k => fin_cases k <;> simp [countWrites, store, counter, Nat.add_comm]

private def parseGate {n : ℕ} (g : RealInstr n) (inp rev : Str) (tally : ℕ) :
    Run (cfg .scan (live emptyArgs (PhysicalEmitter.encodeGate g ++ inp) rev tally))
      (cfg (.emit (mode g) 0) (live (values g) inp rev (tally + layerCount (mode g))))
      (PhysicalEmitter.encodeGate g).length := by
  cases g with
  | h i =>
    let c := tally + layerCount false
    have hStart := popTag false (encNat i.val ++ inp) rev tally
    have hRead := parseWire false 0 emptyArgs i.val inp rev c rfl
    have hArgs : Function.update emptyArgs 0 i.val = values (.h i) := by
      funext j
      fin_cases j <;> rfl
    rw [hArgs] at hRead
    have hRun := thenRun hStart hRead
    simp only [PhysicalEmitter.encodeGate, List.cons_append, mode]
    exact weaken hRun (by simp [encNat]; omega)
  | ccz i j k =>
    let c := tally + layerCount true
    let A₁ := Function.update emptyArgs 0 i.val
    let A₂ := Function.update A₁ 1 j.val
    let A₃ := Function.update A₂ 2 k.val
    have hStart := popTag true (encNat i.val ++ (encNat j.val ++ (encNat k.val ++ inp))) rev tally
    have hRead₁ := parseWire true 0 emptyArgs i.val (encNat j.val ++ (encNat k.val ++ inp)) rev c rfl
    have hRead₂ := parseWire true 1 A₁ j.val (encNat k.val ++ inp) rev c rfl
    have hRead₃ := parseWire true 2 A₂ k.val inp rev c rfl
    have hArgs : A₃ = values (.ccz i j k) := by funext x; fin_cases x <;> rfl
    change Run _ (cfg (.emit true 0) (live A₃ inp rev c)) _ at hRead₃
    rw [hArgs] at hRead₃
    have hRun := thenRun (thenRun (thenRun hStart hRead₁) hRead₂) hRead₃
    simp only [PhysicalEmitter.encodeGate, List.cons_append, List.append_assoc, mode]
    exact weaken hRun (by simp [encNat]; omega)

private def clearOperands (args : Fin 3 → ℕ) (inp rev : Str) (tally : ℕ) :
    Run (cfg (.clear 0) (live args inp rev tally)) (cfg .scan (live emptyArgs inp rev tally))
      ((args 0 + 1) + (args 1 + 1) + (args 2 + 1)) := by
  let A₁ := Function.update args 0 0
  let A₂ := Function.update A₁ 1 0
  let A₃ := Function.update A₂ 2 0
  have hFirst := clearWire 0 args inp rev tally
  have hSecond := clearWire 1 A₁ inp rev tally
  have hThird := clearWire 2 A₂ inp rev tally
  change Run (cfg (.clear 2) (live A₂ inp rev tally)) (cfg .scan (live A₃ inp rev tally))
    (args 2 + 1) at hThird
  have h : A₃ = emptyArgs := by
    funext i
    fin_cases i <;> rfl
  rw [h] at hThird
  exact thenRun (thenRun hFirst hSecond) hThird

private theorem parse_size_bound {n : ℕ} (g : RealInstr n) (cap : ℕ)
    (hCap : ∀ i, values g i ≤ cap) : (PhysicalEmitter.encodeGate g).length ≤ 3 * cap + 4 := by
  have h₀ := hCap 0
  have h₁ := hCap 1
  have h₂ := hCap 2
  cases g with
  | h t =>
    change t.val ≤ cap at h₀
    simp [PhysicalEmitter.encodeGate, encNat]
    omega
  | ccz i j t =>
    change i.val ≤ cap at h₀
    change j.val ≤ cap at h₁
    change t.val ≤ cap at h₂
    simp [PhysicalEmitter.encodeGate, encNat]
    omega

private def gateTime (cap : ℕ) : ℕ := 400 * (cap + 1)

private def runGate {n : ℕ} (g : RealInstr n) (inp rev : Str) (tally cap : ℕ)
    (hCap : ∀ i, values g i ≤ cap) :
    Run (cfg .scan (live emptyArgs (PhysicalEmitter.encodeGate g ++ inp) rev tally))
      (cfg .scan (live emptyArgs inp ((emitGate g).reverse ++ rev) (tally + layerCount (mode g))))
      (gateTime cap) := by
  let t := tally + layerCount (mode g)
  let out := (emitGate g).reverse ++ rev
  have hRead := parseGate g inp rev tally
  have hEmit := runFields (values g) inp rev t (mode g) 0 (fields (mode g)) rfl cap hCap
  change Run _ (cfg (.clear 0) (live (values g) inp out t)) _ at hEmit
  have hClear := clearOperands (values g) inp out t
  have hSize := parse_size_bound g cap hCap
  have hFields := Nat.mul_le_mul_right (fieldTime cap) (fields_length (mode g))
  have h₀ := hCap 0
  have h₁ := hCap 1
  have h₂ := hCap 2
  apply weaken (thenRun (thenRun hRead hEmit) hClear)
  unfold gateTime fieldTime at *
  omega

private def runWord {n : ℕ} (word : List (RealInstr n)) (rev : Str) (tally cap : ℕ)
    (hCap : ∀ g ∈ word, ∀ i, values g i ≤ cap) :
    Run (cfg .scan (live emptyArgs (PhysicalEmitter.encodeWord word) rev tally))
      (cfg .scan (live emptyArgs [] ((body word).reverse ++ rev) (tally + count word)))
      (word.length * gateTime cap) := by
  induction word generalizing rev tally with
  | nil =>
    simp only [PhysicalEmitter.encodeWord, body, count, List.flatMap_nil, List.map_nil,
      List.sum_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_mul, Nat.add_zero]
    exact EvalsToInTime.refl _ _
  | cons g gs ih =>
    have hHead := runGate g (PhysicalEmitter.encodeWord gs) rev tally cap (hCap g (by simp))
    have hTail := ih ((emitGate g).reverse ++ rev) (tally + layerCount (mode g))
      (fun g hg => hCap g (List.mem_cons_of_mem _ hg))
    have hRun := thenRun hHead hTail
    simp only [PhysicalEmitter.encodeWord, body, count, List.flatMap_cons, List.reverse_append,
      List.append_assoc, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [← Nat.add_assoc]
    exact weaken hRun (by omega)

private def initial (inp : Str) : Config := cfg .scan (live emptyArgs inp [] 0)

private def final (out : Str) : Config := ⟨none, none, store (fun _ => []) [] [] [] [] out⟩

private def finishWord (rev : Str) (tally : ℕ) :
    Run (cfg .scan (live emptyArgs [] rev tally)) (final (encNat tally ++ rev.reverse))
      (1 + (rev.length + 1) + (tally + 1)) := by
  let S := live emptyArgs [] rev tally
  let T := store (fun _ => []) [] [] [] (List.replicate tally true) rev.reverse
  let U := store (fun _ => []) [] [] [] (List.replicate tally true) (false :: rev.reverse)
  have hStart : Run (cfg .scan S) (cfg .reverseOutput S) 1 := by
    apply oneStep
    change some (stepAux (program .scan) none _) = _
    rw [program, stepAux_onPop]
    rfl
  have hFirst := transferExecution program reversed output .reverseOutput
    (write [(output, false)] (jump .prefixCount)) rfl (by decide) S
  have hStore : Function.update (Function.update S reversed []) output
      ((S reversed).reverse ++ S output) = T := by
    have hr : S reversed = rev := rfl
    have ho : S output = [] := rfl
    rw [hr, ho, List.append_nil]
    dsimp only [S, T, live]
    rw [store_update_rev, store_update_output]
    rfl
  rw [hStore, stepAux_write, stepAux_jump] at hFirst
  have hWrite : deposit [(output, false)] T = U := by
    change Function.update T output (false :: rev.reverse) = _
    unfold T U
    rw [store_update_output]
  rw [hWrite] at hFirst
  have hLast := transferExecution program counter output .prefixCount .halt rfl (by decide) U
  have hU : Function.update (Function.update U counter []) output
      ((U counter).reverse ++ U output) =
      store (fun _ => []) [] [] [] [] (encNat tally ++ rev.reverse) := by
    funext k
    cases k with
    | inl k => rfl
    | inr k => fin_cases k <;> simp [U, store, output, counter, encNat]
  rw [hU] at hLast
  have hCount : (U counter).length = tally + 0 := List.length_replicate
  rw [hCount, Nat.add_zero] at hLast
  exact thenRun (thenRun hStart hFirst) hLast

private theorem word_size {n : ℕ} (word : List (RealInstr n)) :
    word.length ≤ (PhysicalEmitter.encodeWord word).length := by
  induction word with
  | nil => simp [PhysicalEmitter.encodeWord]
  | cons g gs ih =>
    have hPos : 1 ≤ (PhysicalEmitter.encodeGate g).length := by cases g <;> simp [PhysicalEmitter.encodeGate]
    change gs.length + 1 ≤ (PhysicalEmitter.encodeGate g ++ PhysicalEmitter.encodeWord gs).length
    rw [List.length_append]
    omega

private theorem gate_size_le_word {n : ℕ} {word : List (RealInstr n)} {g : RealInstr n}
    (hg : g ∈ word) : (PhysicalEmitter.encodeGate g).length ≤ (PhysicalEmitter.encodeWord word).length := by
  induction word with
  | nil => simp at hg
  | cons h hs ih =>
    change _ ≤ (PhysicalEmitter.encodeGate h ++ PhysicalEmitter.encodeWord hs).length
    rw [List.length_append]
    rcases List.mem_cons.mp hg with rfl | hg
    · omega
    · have := ih hg
      omega

private theorem operands_bound {n : ℕ} (word : List (RealInstr n))
    (g : RealInstr n) (hg : g ∈ word) (i : Fin 3) :
    values g i ≤ (PhysicalEmitter.encodeWord word).length := by
  have hCode := gate_size_le_word hg
  cases g <;> fin_cases i <;> simp [values] <;>
    simp [PhysicalEmitter.encodeGate, encNat] at hCode <;> omega

private theorem rendered_size (fs : List Field) (args : Fin 3 → ℕ) (cap : ℕ)
    (hCap : ∀ i, args i ≤ cap) (hLit : ∀ f ∈ fs, f.LiteralBound) :
    (fs.flatMap (Field.render args)).length ≤ fs.length * (cap + 7) := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    have hField : (f.render args).length ≤ cap + 7 := by
      cases f with
      | literal word =>
        have h := hLit (.literal word) (by simp)
        change word.length ≤ 7 at h
        change word.length ≤ cap + 7
        omega
      | wire i =>
        have h := hCap i
        simp [Field.render, encNat]
        omega
    have hTail := ih (fun k hk => hLit k (List.mem_cons_of_mem _ hk))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem body_size {n : ℕ} (word : List (RealInstr n)) (cap : ℕ)
    (hCap : ∀ g ∈ word, ∀ i, values g i ≤ cap) :
    (body word).length ≤ word.length * (105 * (cap + 7)) := by
  induction word with
  | nil => simp [body]
  | cons g gs ih =>
    have hGate := (rendered_size (fields (mode g)) (values g) cap (hCap g (by simp))
      (fields_literal_bound (mode g))).trans
      (Nat.mul_le_mul_right (cap + 7) (fields_length (mode g)))
    have hTail := ih (fun k hk => hCap k (List.mem_cons_of_mem _ hk))
    change (emitGate g ++ body gs).length ≤ (gs.length + 1) * (105 * (cap + 7))
    rw [List.length_append, Nat.add_mul, Nat.one_mul]
    change (emitGate g).length ≤ _ at hGate
    omega

private theorem count_bound {n : ℕ} (word : List (RealInstr n)) : count word ≤ 35 * word.length := by
  induction word with
  | nil => simp [count]
  | cons g gs ih =>
    have hLayer : layerCount (mode g) ≤ 35 := by unfold layerCount; split <;> omega
    simp only [count, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    unfold count at ih
    omega

private def compilerRun {n : ℕ} (word : List (RealInstr n)) (h : ∀ g ∈ word, g.DistinctWires) :
    Run (initial (PhysicalEmitter.encodeWord word)) (final (encCirc (nativeLayeredWord word)))
      (1200 * ((PhysicalEmitter.encodeWord word).length + 1) ^ 2) := by
  let cap := (PhysicalEmitter.encodeWord word).length
  let rev := (body word).reverse
  have hCap := operands_bound word
  have hWord := runWord word [] 0 cap hCap
  simp only [List.append_nil, Nat.zero_add] at hWord
  have hRun := thenRun hWord (finishWord rev (count word))
  rw [show rev.reverse = body word from List.reverse_reverse _, output_eq word h] at hRun
  have hLen : word.length ≤ cap := word_size word
  have hBody := (body_size word cap hCap).trans (Nat.mul_le_mul_right _ hLen)
  have hSteps := Nat.mul_le_mul_right (gateTime cap) hLen
  have hHeader := (count_bound word).trans (Nat.mul_le_mul_left 35 hLen)
  apply weaken hRun
  change word.length * gateTime cap + (1 + (rev.length + 1) + (count word + 1)) ≤ 1200 * (cap + 1) ^ 2
  simp only [rev, List.length_reverse]
  unfold gateTime at *
  nlinarith

/-- The finite-stack machine for native circuit serialization. -/
def nativeMachine : FinTM2 where
  K := Stack
  Γ _ := Bool
  k₀ := source
  k₁ := output
  Λ := Label
  main := .scan
  σ := Option Bool
  initialState := none
  m := program

private theorem clockRun {a b : Config} {cap : ℕ} (h : Run a b cap)
    (hStart : a.l.isSome = true) (hStop : b.l = none) :
    ∃ t ≤ cap, (flip bind (TM2.step program))^[t + 1] (some a) = some b := by
  have hPos : h.steps ≠ 0 := by
    intro ht
    have e := h.evals_in_steps
    rw [ht] at e
    have hab : a = b := Option.some.inj e
    simp [hab, hStop] at hStart
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
  have e := h.evals_in_steps
  rw [ht] at e
  exact ⟨t, by have := h.steps_le_m; omega, e⟩

/-- A uniform polynomial-time backend writes the published layer count, singleton
layer prefixes, instruction tags, and wire indices from a valid H/CCZ word. -/
theorem nativeLayeredWord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (n : ℕ) (word : List (RealInstr n)), (∀ g ∈ word, g.DistinctWires) →
        f (PhysicalEmitter.encodeWord word) = encCirc (nativeLayeredWord word) := by
  let I := (n : ℕ) × {word : List (RealInstr n) // ∀ g ∈ word, g.DistinctWires}
  let inp (p : I) := PhysicalEmitter.encodeWord p.2.val
  let out (p : I) := encCirc (nativeLayeredWord p.2.val)
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 1200) ^ 3, ∃ cf : Config,
        (flip bind (TM2.step program))^[t + 1] (some (initial (inp p))) = some cf ∧
          cf.l = none ∧ cf.stk output = out p := by
    let L := (inp p).length
    have hBound : 1200 * (L + 1) ^ 2 ≤ (L + 1200) ^ 3 := by
      rw [pow_succ' (L + 1200) 2]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have h := compilerRun p.2.val p.2.property
    obtain ⟨t, ht, hr⟩ := clockRun (weaken h hBound) rfl rfl
    exact ⟨t, ht, final (out p), hr, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) source output program .scan
    1200 3 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) source (inp p) =
          live emptyArgs (inp p) [] 0 := by
        funext k
        cases k with
        | inl k => rfl
        | inr k => fin_cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, initial, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun n word h => hs ⟨n, word, h⟩⟩

/-- The published output circuit's gate field is computable from the serialized
real word of the verified compiler. The compiler's distinct-wire theorem discharges
the backend's validity premise. -/
theorem compiledTargetGates_polytime_fromRealCode :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (lam : ℕ) (C : TargetCircuit),
        f (PhysicalEmitter.encodeWord (RealCompilerLayout.compiledTargetWord lam C)) =
          encCirc (RealCompilerLayout.compiledTargetCircuit lam C).circ := by
  obtain ⟨f, hf, hs⟩ := nativeLayeredWord_polytime
  exact ⟨f, hf, fun lam C =>
    hs _ _ (RealCompilerLayout.compiledTargetWord_distinct lam C)⟩

/-- A string machine for the exact real compiler word suffices for compiling the
published target's gate field. -/
theorem compiledTargetGates_polytime_ofRealCode
    (hReal : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (lam : ℕ) (C : TargetCircuit), f (commonInput lam C) =
        PhysicalEmitter.encodeWord (RealCompilerLayout.compiledTargetWord lam C)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (lam : ℕ) (C : TargetCircuit), f (commonInput lam C) =
        encCirc (RealCompilerLayout.compiledTargetCircuit lam C).circ := by
  obtain ⟨f, hf, hs⟩ := hReal
  obtain ⟨g, hg, ht⟩ := compiledTargetGates_polytime_fromRealCode
  refine ⟨g ∘ f, hg.comp hf, fun lam C => ?_⟩
  change g (f (commonInput lam C)) = _
  rw [hs lam C, ht lam C]

end QSampVerif.NativeCircuitEmitter
