import Definitions.Def_QSampVerif_TargetCircuit
import Definitions.QSampVerif_BinaryTM2
import Theorems.Lem_QSampVerif_StackMachineComposition
import Theorems.Lem_QSampVerif_TupleFieldEmitter
import Theorems.Thm_QAlgorithms_DeWolf_clocked_tm2_polytime

set_option autoImplicit false

namespace QSampVerif.CircuitCodeParser

open QAlgorithms QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution)

/-- The gate records of the layered circuit, with layer-count fields removed. -/
def flattenCode {n : ℕ} (layers : Layered n) : Str := layers.flatten.flatMap encInstr

private theorem flatMap_eq_flatten {α β : Type} (xs : List α) (f : α → List β) :
    xs.flatMap f = (xs.map f).flatten := by
  induction xs <;> simp_all

private theorem encCirc_eq {n : ℕ} (layers : Layered n) :
    encCirc layers = encNat layers.length ++ layers.flatMap encLayer := by
  simp [encCirc, encStr, flatMap_eq_flatten]

private theorem encLayer_eq {n : ℕ} (gates : List (Instr n)) :
    encLayer gates = encNat gates.length ++ gates.flatMap encInstr := by
  simp [encLayer, encStr, flatMap_eq_flatten]

private inductive Stack where
  | input | layers | gates | reversed | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .layers, .gates, .reversed, .output}
  complete k := by cases k <;> decide

private inductive Label where
  | readCount (layer : Bool) | next (layer : Bool)
  | tag (i : Fin 5) | wire (second : Bool) | finish
  deriving DecidableEq, Fintype

private def counter (layer : Bool) : Stack := if layer then .layers else .gates
private def onCount (layer : Bool) : Label := if layer then .readCount false else .tag 0
private def onExhausted (layer : Bool) : Label := if layer then .finish else .next true
private def wireNext (second : Bool) : Label := if second then .wire false else .next false
private def tagDone (tag : Fin 5) : Stmt Stack Label :=
  write ((encNat tag.val).map fun b => (.reversed, b)) (jump (.wire (decide (tag = 4))))

private def program : Label → Stmt Stack Label
  | .readCount layer => scanUnary .input [(counter layer, true)] (.readCount layer) (jump (.next layer))
  | .next layer => onPop (counter layer) (fun _ => jump (onCount layer)) (jump (onExhausted layer))
  | .tag i => countUnary .input Label.tag (fun i => i + 1) tagDone tagDone i
  | .wire second => scanUnary .input [(.reversed, true)] (.wire second)
      (write [(.reversed, false)] (jump (wireNext second)))
  | .finish => sweep .reversed (fun bit => [(.output, bit)]) .finish .halt

private abbrev Config := Cfg Stack Label
private abbrev Run (a b : Config) (t : ℕ) := EvalsToInTime (TM2.step program) a (some b) t

private def store (inp layers gates rev out : Str) : Stacks Stack
  | .input => inp
  | .layers => layers
  | .gates => gates
  | .reversed => rev
  | .output => out

private def live (inp : Str) (layers gates : ℕ) (rev : Str) : Stacks Stack :=
  store inp (unary layers) (unary gates) rev []

private theorem input_update (inp new : Str) (ls gs : ℕ) (rev : Str) :
    Function.update (live inp ls gs rev) .input new = live new ls gs rev := by
  funext k
  cases k <;> rfl

private theorem write_reversed (word inp : Str) (ls gs : ℕ) (rev : Str) :
    deposit (word.map fun b => (Stack.reversed, b)) (live inp ls gs rev) =
      live inp ls gs (word.reverse ++ rev) := by
  funext k
  rw [deposit_apply]
  cases k <;> simp [live, store, List.filterMap_map]

private def countRun (layer : Bool) (n : ℕ) (inp : Str) (ls gs : ℕ) (rev : Str) :
    Run (cfg (.readCount layer) (live (encNat n ++ inp) ls gs rev))
      (cfg (.next layer) (live inp (ls + (if layer then n else 0))
        (gs + (if layer then 0 else n)) rev)) (n + 1) := by
  let S := live (encNat n ++ inp) ls gs rev
  have h := scanUnaryExecution program Stack.input [(counter layer, true)] (.readCount layer)
    (jump (.next layer)) rfl (by cases layer <;> decide) S n inp (by simp [S, live, store, encNat])
  rw [stepAux_jump] at h
  have hSt : deposit (List.replicate n [(counter layer, true)]).flatten
      (Function.update S .input inp) =
      live inp (ls + (if layer then n else 0)) (gs + (if layer then 0 else n)) rev := by
    funext k
    rw [deposit_replicate_apply]
    cases layer <;> cases k <;> simp [S, live, store, counter, unary, Nat.add_comm]
  rwa [hSt] at h

private def popCounter (layer : Bool) (n ls gs : ℕ) (inp rev : Str) :
    Run (cfg (.next layer) (live inp (ls + (if layer then n + 1 else 0))
      (gs + (if layer then 0 else n + 1)) rev))
      (cfg (onCount layer) (live inp (ls + (if layer then n else 0))
        (gs + (if layer then 0 else n)) rev)) 1 := by
  cases layer
  · simp only [Bool.false_eq_true, if_false, Nat.add_zero]
    have hCount : live inp ls (gs + (n + 1)) rev .gates = true :: unary (gs + n) := rfl
    apply oneStep
    change some (stepAux (program (.next false)) none _) = _
    rw [program, show counter false = .gates from rfl, stepAux_onPop, hCount]
    change some (stepAux (jump (onCount false)) (some true) _) = _
    rw [stepAux_jump]
    congr 2
    funext k
    cases k <;> simp [live, store]
  · simp only [if_true, Nat.add_zero]
    have hCount : live inp (ls + (n + 1)) gs rev .layers = true :: unary (ls + n) := rfl
    apply oneStep
    change some (stepAux (program (.next true)) none _) = _
    rw [program, show counter true = .layers from rfl, stepAux_onPop, hCount]
    change some (stepAux (jump (onCount true)) (some true) _) = _
    rw [stepAux_jump]
    congr 2
    funext k
    cases k <;> simp [live, store]

private def stopCounter (layer : Bool) (inp : Str) (ls gs : ℕ) (rev : Str)
    (hZero : live inp ls gs rev (counter layer) = []) :
    Run (cfg (.next layer) (live inp ls gs rev))
      (cfg (onExhausted layer) (live inp ls gs rev)) 1 := by
  apply oneStep
  change some (stepAux (program (.next layer)) none _) = _
  rw [program, stepAux_onPop, hZero]
  rfl

private def tagRun (tag : Fin 5) (inp : Str) (ls gs : ℕ) (rev : Str) :
    Run (cfg (.tag 0) (live (encNat tag.val ++ inp) ls gs rev))
      (cfg (.wire (decide (tag = 4))) (live inp ls gs ((encNat tag.val).reverse ++ rev))) (tag.val + 1) := by
  let S := live (encNat tag.val ++ inp) ls gs rev
  have h := countUnaryExecution program Stack.input Label.tag (fun t => t + 1)
    tagDone tagDone (fun _ => rfl) 0 S tag.val inp (by simp [S, live, store, encNat])
  have hTag : ((fun t : Fin 5 => t + 1)^[tag.val]) 0 = tag := by
    fin_cases tag <;> decide
  rw [hTag, tagDone, input_update, stepAux_write, stepAux_jump, write_reversed] at h
  exact h

private def wireRun (second : Bool) (n : ℕ) (inp : Str) (ls gs : ℕ) (rev : Str) :
    Run (cfg (.wire second) (live (encNat n ++ inp) ls gs rev))
      (cfg (wireNext second) (live inp ls gs ((encNat n).reverse ++ rev))) (n + 1) := by
  let S := live (encNat n ++ inp) ls gs rev
  have h := scanUnaryExecution program Stack.input [(Stack.reversed, true)] (.wire second)
    (write [(.reversed, false)] (jump (wireNext second))) rfl (by simp) S n inp
      (by simp [S, live, store, encNat])
  rw [input_update, stepAux_write, stepAux_jump] at h
  have hStates : deposit (List.replicate n [(Stack.reversed, true)]).flatten (live inp ls gs rev) =
      live inp ls gs (unary n ++ rev) := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [live, store, unary]
  rw [hStates] at h
  change Run _ (cfg _ (deposit ([false].map fun b => (Stack.reversed, b))
    (live inp ls gs (unary n ++ rev)))) _ at h
  rw [write_reversed [false]] at h
  simpa [S, encNat, unary, List.reverse_append, List.cons_append] using h

private theorem unary_field_length (n : ℕ) : (encNat n).length = n + 1 := by simp [encNat]

private def oneWireGate (tag : Fin 5) (h : tag ≠ 4) (w : ℕ) (inp : Str) (ls gs : ℕ)
    (rev : Str) :
    Run (cfg (.tag 0) (live ((encNat tag.val ++ encNat w) ++ inp) ls gs rev))
      (cfg (.next false) (live inp ls gs ((encNat tag.val ++ encNat w).reverse ++ rev)))
      ((encNat tag.val ++ encNat w).length) := by
  have hTag := tagRun tag (encNat w ++ inp) ls gs rev
  rw [show decide (tag = 4) = false from decide_eq_false h] at hTag
  have hWire := wireRun false w inp ls gs ((encNat tag.val).reverse ++ rev)
  have hRun := thenRun hTag hWire
  simpa only [List.append_assoc, List.reverse_append, List.length_append, wireNext,
    Bool.false_eq_true, if_false, unary_field_length] using hRun

private def cnotGate (a b : ℕ) (inp : Str) (ls gs : ℕ) (rev : Str) :
    Run (cfg (.tag 0) (live ((encNat 4 ++ encNat a ++ encNat b) ++ inp) ls gs rev))
      (cfg (.next false) (live inp ls gs ((encNat 4 ++ encNat a ++ encNat b).reverse ++ rev)))
      ((encNat 4 ++ encNat a ++ encNat b).length) := by
  have hTag := tagRun 4 (encNat a ++ (encNat b ++ inp)) ls gs rev
  have hWire₁ := wireRun true a (encNat b ++ inp) ls gs ((encNat 4).reverse ++ rev)
  have hRun := thenRun (thenRun hTag hWire₁)
    (wireRun false b inp ls gs ((encNat a).reverse ++ ((encNat 4).reverse ++ rev)))
  have hTagValue : (4 : Fin 5).val = 4 := rfl
  simpa only [List.append_assoc, List.reverse_append, List.length_append, wireNext,
    Bool.false_eq_true, if_false, unary_field_length, Nat.add_assoc, hTagValue] using hRun

private def instructionRun {n : ℕ} (g : Instr n) (inp : Str) (ls gs : ℕ) (rev : Str) :
    Run (cfg (.tag 0) (live (encInstr g ++ inp) ls gs rev))
      (cfg (.next false) (live inp ls gs ((encInstr g).reverse ++ rev))) (encInstr g).length := by
  cases g with
  | h i => exact oneWireGate 0 (by decide) i.val inp ls gs rev
  | s i => exact oneWireGate 1 (by decide) i.val inp ls gs rev
  | t i => exact oneWireGate 2 (by decide) i.val inp ls gs rev
  | x i => exact oneWireGate 3 (by decide) i.val inp ls gs rev
  | cnot i j _ => exact cnotGate i.val j.val inp ls gs rev

private def gateListRun {n : ℕ} (gates : List (Instr n)) (inp : Str) (ls : ℕ) (rev : Str) :
    Run (cfg (.next false) (live (gates.flatMap encInstr ++ inp) ls gates.length rev))
      (cfg (.next true) (live inp ls 0 ((gates.flatMap encInstr).reverse ++ rev)))
      ((gates.flatMap encInstr).length + gates.length + 1) := by
  induction gates generalizing rev with
  | nil =>
    exact stopCounter false inp ls 0 rev rfl
  | cons g gs ih =>
    let tail := gs.flatMap encInstr ++ inp
    have hPop := popCounter false gs.length ls 0 (encInstr g ++ tail) rev
    have hPop' : Run (cfg (.next false) (live (encInstr g ++ tail) ls (gs.length + 1) rev))
        (cfg (.tag 0) (live (encInstr g ++ tail) ls gs.length rev)) 1 := by
      simpa [onCount] using hPop
    have hGate := instructionRun g tail ls gs.length rev
    have hTail := ih ((encInstr g).reverse ++ rev)
    have hRun := thenRun (thenRun hPop' hGate) hTail
    simp only [List.flatMap_cons, List.reverse_append, List.length_append, List.append_assoc,
      List.length_cons]
    exact weaken hRun (by omega)

private def layerRun {n : ℕ} (gates : List (Instr n)) (inp : Str) (ls : ℕ) (rev : Str) :
    Run (cfg (.readCount false) (live (encLayer gates ++ inp) ls 0 rev))
      (cfg (.next true) (live inp ls 0 ((gates.flatMap encInstr).reverse ++ rev)))
      ((encLayer gates).length + gates.length + 1) := by
  let tail := gates.flatMap encInstr ++ inp
  have hRead := countRun false gates.length tail ls 0 rev
  have hRead' : Run (cfg (.readCount false) (live (encNat gates.length ++ tail) ls 0 rev))
      (cfg (.next false) (live tail ls gates.length rev)) (gates.length + 1) := by
    simpa using hRead
  have h := thenRun hRead' (gateListRun gates inp ls rev)
  rw [encLayer_eq, List.append_assoc, List.length_append, unary_field_length]
  exact weaken h (by omega)

private def layerListRun {n : ℕ} (layers : Layered n) (inp rev : Str) :
    Run (cfg (.next true) (live (layers.flatMap encLayer ++ inp) layers.length 0 rev))
      (cfg .finish (live inp 0 0 ((flattenCode layers).reverse ++ rev)))
      ((layers.flatMap encLayer).length + layers.flatten.length + 2 * layers.length + 1) := by
  induction layers generalizing rev with
  | nil =>
    simp only [flattenCode, List.flatMap_nil, List.nil_append, List.reverse_nil, List.length_nil,
      List.flatten_nil, Nat.mul_zero, Nat.zero_add]
    exact stopCounter true inp 0 0 rev rfl
  | cons l ls ih =>
    let tail := ls.flatMap encLayer ++ inp
    have hPop := popCounter true ls.length 0 0 (encLayer l ++ tail) rev
    have hPop' : Run (cfg (.next true) (live (encLayer l ++ tail) (ls.length + 1) 0 rev))
        (cfg (.readCount false) (live (encLayer l ++ tail) ls.length 0 rev)) 1 := by
      simpa [onCount] using hPop
    have hLayer := layerRun l tail ls.length rev
    have hTail := ih ((l.flatMap encInstr).reverse ++ rev)
    have hRun := thenRun (thenRun hPop' hLayer) hTail
    simp only [List.flatMap_cons, List.reverse_append, List.length_append, List.append_assoc,
      List.length_cons, List.flatten_cons, flattenCode, List.flatMap_append]
    exact weaken hRun (by omega)

private def initial (input : Str) : Config := cfg (.readCount true) (live input 0 0 [])

private def final (out : Str) : Config := ⟨none, none, store [] [] [] [] out⟩

private def finishRun (rev : Str) :
    Run (cfg .finish (live [] 0 0 rev)) (final rev.reverse) (rev.length + 1) := by
  let S := live [] 0 0 rev
  have h := transferExecution program Stack.reversed Stack.output .finish .halt rfl (by decide) S
  have hEnd : Function.update (Function.update S .reversed []) .output ((S .reversed).reverse ++ S .output) =
      store [] [] [] [] rev.reverse := by
    funext k
    cases k <;> simp [S, live, store, unary]
  rwa [hEnd] at h

private theorem instr_count_le {n : ℕ} (gates : List (Instr n)) :
    gates.length ≤ (gates.flatMap encInstr).length := by
  induction gates with
  | nil => simp
  | cons g gs ih =>
    have hPos : 1 ≤ (encInstr g).length := by cases g <;> simp [encInstr, encNat]
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

private theorem flat_code_le {n : ℕ} (layers : Layered n) :
    (flattenCode layers).length ≤ (layers.flatMap encLayer).length := by
  induction layers with
  | nil => simp [flattenCode]
  | cons l ls ih =>
    have hLayer : (l.flatMap encInstr).length ≤ (encLayer l).length := by simp [encLayer_eq]
    simp only [flattenCode, List.flatten_cons, List.flatMap_cons, List.flatMap_append,
      List.length_append] at ih ⊢
    omega

private def compileRun {n : ℕ} (layers : Layered n) :
    Run (initial (encCirc layers)) (final (flattenCode layers)) (6 * ((encCirc layers).length + 1)) := by
  let payload := layers.flatMap encLayer
  let rev := (flattenCode layers).reverse
  have hRead := countRun true layers.length payload 0 0 []
  have hStart : Run (initial (encCirc layers)) (cfg (.next true) (live payload layers.length 0 []))
      (layers.length + 1) := by
    simpa [initial, encCirc_eq, payload] using hRead
  have hLayer := layerListRun layers [] []
  simp only [List.append_nil] at hLayer
  have h := thenRun (thenRun hStart hLayer) (finishRun rev)
  have hOut : rev.reverse = flattenCode layers := List.reverse_reverse _
  rw [hOut] at h
  have hLength : (encCirc layers).length = layers.length + 1 + payload.length := by
    rw [encCirc_eq, List.length_append, unary_field_length]
  have hFlat : (flattenCode layers).length ≤ payload.length := flat_code_le layers
  have hGates : layers.flatten.length ≤ (flattenCode layers).length := instr_count_le _
  apply weaken h
  simp only [rev, List.length_reverse, hLength]
  dsimp [payload] at hFlat ⊢
  omega

private theorem clockRun {a b : Config} {T : ℕ} (h : Run a b T)
    (hStart : a.l.isSome = true) (hStop : b.l = none) :
    ∃ t ≤ T, (flip bind (TM2.step program))^[t + 1] (some a) = some b := by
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

/-- Parsing a published layered circuit encoding and emitting its bare gate records
is computable in polynomial time, uniformly across register widths. -/
theorem flattenCode_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (n : ℕ) (layers : Layered n), f (encCirc layers) = flattenCode layers := by
  let I := (n : ℕ) × Layered n
  let inp (p : I) := encCirc p.2
  let out (p : I) := flattenCode p.2
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 6) ^ 2, ∃ cf : Config,
        (flip bind (TM2.step program))^[t + 1] (some (initial (inp p))) = some cf ∧
          cf.l = none ∧ cf.stk .output = out p := by
    let L := (inp p).length
    have hCap : 6 * (L + 1) ≤ (L + 6) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨t, ht, hr⟩ := clockRun (weaken (compileRun p.2) hCap) rfl rfl
    exact ⟨t, ht, final (out p), hr, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output program (.readCount true) 6 2 none
    (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input (inp p) =
          live (inp p) 0 0 [] := by funext k; cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, initial, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun n layers => hs ⟨n, layers⟩⟩

/-- Extract and flatten the gate records of a published target-circuit description. -/
theorem flattenTarget_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ C : TargetCircuit, f C.encode = flattenCode C.circ := by
  obtain ⟨readCircuit, hRead, hReadSpec⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨flatten, hFlatten, hFlattenSpec⟩ := flattenCode_polytime
  refine ⟨flatten ∘ readCircuit, hFlatten.comp hRead, fun C => ?_⟩
  have hEncode : C.encode =
      tup [unary C.n] ++ selfDelim (encCirc C.circ) ++ tup [wireList C.outW] := by
    simp [TargetCircuit.encode, tup, List.append_assoc]
  change flatten (readCircuit C.encode) = _
  rw [hEncode, hReadSpec [unary C.n] rfl, hFlattenSpec C.n]

/-- Extract and flatten gate records directly from the verifier's common input. -/
theorem flattenCommonInput_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (lam : ℕ) (C : TargetCircuit), f (commonInput lam C) = flattenCode C.circ := by
  obtain ⟨readTarget, hRead, hReadSpec⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨flatten, hFlatten, hFlattenSpec⟩ := flattenTarget_polytime
  refine ⟨flatten ∘ readTarget, hFlatten.comp hRead, fun lam C => ?_⟩
  have hEncode : commonInput lam C = tup [unary lam] ++ selfDelim C.encode ++ [] := by
    simp [commonInput, tup]
  change flatten (readTarget (commonInput lam C)) = _
  rw [hEncode, hReadSpec [unary lam] rfl, hFlattenSpec C]

end QSampVerif.CircuitCodeParser
