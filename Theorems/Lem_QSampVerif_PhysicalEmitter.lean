import Theorems.Lem_QSampVerif_ComparatorEmitter
import Theorems.Lem_QSampVerif_RealComparator
import Theorems.Thm_QAlgorithms_DeWolf_clocked_tm2_polytime

set_option autoImplicit false

namespace QSampVerif.PhysicalEmitter

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution discardExecution)

/-- One tag bit, then one or three self-delimiting unary wire indices. -/
def encodeGate {n : ℕ} : RealInstr n → Str
  | .h i => false :: encNat i.val
  | .ccz i j k => true :: (encNat i.val ++ encNat j.val ++ encNat k.val)

/-- Encode a physical H/CCZ word in execution order. -/
def encodeWord {n : ℕ} (word : List (RealInstr n)) : Str := word.flatMap encodeGate

/-- Expose the wire indices and arity of a physical instruction for the common parser. -/
def wireFields {n : ℕ} : RealInstr n → ReversibleBitGate
  | .h i => .flip i.val
  | .ccz i j k => .toffoli i.val j.val k.val

theorem decodeGate_encodeGate_append {n : ℕ} (g : RealInstr n) (rest : Str) :
    ComparatorEmitter.decodeGate (encodeGate g ++ rest) = some (wireFields g, rest) := by
  have h : encodeGate g = ComparatorEmitter.encodeGate (wireFields g) := by cases g <;> rfl
  rw [h, ComparatorEmitter.decodeGate_encodeGate_append]

private inductive Field where
  | tag (bit : Bool)
  | wire (arg : Fin 5)

private def symbolic : Bool → List (RealInstr 5)
  | false => RealInstr.xWord 2 3 4
  | true => RealInstr.ccxWord 0 1 2

private def fields (mode : Bool) : List Field :=
  (symbolic mode).flatMap fun
    | .h i => [.tag false, .wire i]
    | .ccz i j k => [.tag true, .wire i, .wire j, .wire k]

private def Field.render (args : Fin 5 → ℕ) : Field → Str
  | .tag bit => [bit]
  | .wire i => encNat (args i)

private theorem fields_length (mode : Bool) : (fields mode).length ≤ 120 := by
  cases mode <;> decide

private def mode : ReversibleBitGate → Bool
  | .flip _ => false
  | .toffoli .. => true

private def operands (z a : ℕ) : ReversibleBitGate → Fin 5 → ℕ
  | .flip t => ![0, 0, t, z, a]
  | .toffoli i j t => ![i, j, t, z, a]

/-- Expand one reversible instruction into its canonical physical gate encoding. -/
def emitGate (z a : ℕ) (g : ReversibleBitGate) : Str :=
  (fields (mode g)).flatMap (Field.render (operands z a g))

/-- Replace each reversible instruction with its fixed H/CCZ template. -/
def emitWord (z a : ℕ) (word : List ReversibleBitGate) : Str :=
  word.flatMap (emitGate z a)

private theorem fields_substitute {n : ℕ} (w : Fin 5 → Fin n) (mode : Bool) :
    (fields mode).flatMap (Field.render fun i => (w i).val) =
      encodeWord ((symbolic mode).map fun
        | .h i => .h (w i)
        | .ccz i j k => .ccz (w i) (w j) (w k)) := by
  unfold fields encodeWord
  induction symbolic mode with
  | nil => rfl
  | cons g gs ih =>
    cases g <;>
      simp [Field.render, encodeGate, ih, List.append_assoc]

/-- The flip template is the existing exact clean-X gadget. -/
theorem emitGate_flip_eq {n : ℕ} (i z a : Fin n) :
    emitGate z.val a.val (.flip i.val) = encodeWord (RealInstr.xWord i z a) := by
  let w : Fin 5 → Fin n := ![i, i, i, z, a]
  calc
    _ = (fields false).flatMap (Field.render fun j => (w j).val) := rfl
    _ = encodeWord ((symbolic false).map fun
        | .h j => .h (w j)
        | .ccz j k l => .ccz (w j) (w k) (w l)) := fields_substitute w false
    _ = _ := rfl

/-- The Toffoli template is the existing Hadamard-CCZ-Hadamard gadget. -/
theorem emitGate_toffoli_eq {n : ℕ} (i j t z a : Fin n) :
    emitGate z.val a.val (.toffoli i.val j.val t.val) = encodeWord (RealInstr.ccxWord i j t) := by
  let w : Fin 5 → Fin n := ![i, j, t, z, a]
  calc
    _ = (fields true).flatMap (Field.render fun k => (w k).val) := rfl
    _ = encodeWord ((symbolic true).map fun
        | .h k => .h (w k)
        | .ccz k l m => .ccz (w k) (w l) (w m)) := fields_substitute w true
    _ = _ := rfl

/-- Encode the clean and borrowed wire indices followed by the reversible word. -/
def input (z a : ℕ) (word : List ReversibleBitGate) : Str :=
  encNat z ++ encNat a ++ ComparatorEmitter.encodeWord word

private abbrev Stack := Fin 5 ⊕ Fin 4
private def arg (i : Fin 5) : Stack := .inl i
private def source : Stack := .inr 0
private def scratch : Stack := .inr 1
private def reversed : Stack := .inr 2
private def output : Stack := .inr 3

private inductive Phase where
  | zero | spare | first | second | target | flip
  deriving DecidableEq

private instance : Fintype Phase where
  elems := {.zero, .spare, .first, .second, .target, .flip}
  complete x := by cases x <;> decide

private inductive Label where
  | scan | read (phase : Phase)
  | emit (mode : Bool) (j : Fin 121)
  | copy (mode : Bool) (j : Fin 121) (i : Fin 5)
  | restore (mode : Bool) (j : Fin 121) (i : Fin 5)
  | clear (i : Fin 5) | finish
  deriving DecidableEq, Fintype

private def phaseArg : Phase → Fin 5
  | .zero => 3
  | .spare => 4
  | .first => 0
  | .second => 1
  | .target | .flip => 2

private def readNext : Phase → Label
  | .zero => .read .spare
  | .spare => .scan
  | .first => .read .second
  | .second => .read .target
  | .target => .emit true 0
  | .flip => .emit false 0

private def clearNext (i : Fin 5) : Label :=
  if i.val < 2 then .clear (i + 1)
  else if i.val = 2 then .scan
  else if i.val = 3 then .clear 4 else .finish

private def copyWrites : List (Stack × Bool) := [(scratch, true), (reversed, true)]

private def program : Label → Stmt Stack Label
  | .scan => onPop source
      (fun b => jump (.read (if b then .first else .flip))) (jump (.clear 3))
  | .read r => scanUnary source [(arg (phaseArg r), true)] (.read r) (jump (readNext r))
  | .emit b j =>
    match (fields b)[j.val]? with
    | none => jump (.clear 0)
    | some (.tag t) => write [(reversed, t)] (jump (.emit b (j + 1)))
    | some (.wire i) => jump (.copy b j i)
  | .copy b j i => sweep (arg i) (fun _ => copyWrites) (.copy b j i)
      (write [(reversed, false)] (jump (.restore b j i)))
  | .restore b j i => sweep scratch (fun bit => [(arg i, bit)]) (.restore b j i)
      (jump (.emit b (j + 1)))
  | .clear i => sweep (arg i) (fun _ => []) (.clear i) (jump (clearNext i))
  | .finish => sweep reversed (fun bit => [(output, bit)]) .finish .halt

private abbrev Config := Cfg Stack Label
private abbrev Run (a b : Config) (t : ℕ) := EvalsToInTime (TM2.step program) a (some b) t

private def store (args : Fin 5 → Str) (inp tmp rev out : Str) : Stacks Stack
  | .inl i => args i
  | .inr i => ![inp, tmp, rev, out] i

private def live (args : Fin 5 → ℕ) (inp rev : Str) : Stacks Stack :=
  store (fun i => List.replicate (args i) true) inp [] rev []

private def wireScratch (args : Fin 5 → ℕ) (inp rev : Str) (i : Fin 5) : Stacks Stack :=
  store (Function.update (fun j => List.replicate (args j) true) i [])
    inp (List.replicate (args i) true) rev []

private theorem store_update_arg (args : Fin 5 → Str) (inp tmp rev out : Str)
    (i : Fin 5) (value : Str) :
    Function.update (store args inp tmp rev out) (arg i) value =
      store (Function.update args i value) inp tmp rev out := by
  funext k
  cases k with
  | inr j => rfl
  | inl j => simp [arg, store, Function.update_apply]

private theorem store_update_input (args : Fin 5 → Str) (inp tmp rev out value : Str) :
    Function.update (store args inp tmp rev out) source value = store args value tmp rev out := by
  funext k
  cases k with
  | inl j => rfl
  | inr j => fin_cases j <;> rfl

private theorem store_update_rev (args : Fin 5 → Str) (inp tmp rev out value : Str) :
    Function.update (store args inp tmp rev out) reversed value = store args inp tmp value out := by
  funext k
  cases k with
  | inl j => rfl
  | inr j => fin_cases j <;> rfl

private theorem store_update_scratch (args : Fin 5 → Str) (inp tmp rev out value : Str) :
    Function.update (store args inp tmp rev out) scratch value = store args inp value rev out := by
  funext k
  cases k with
  | inl j => rfl
  | inr j => fin_cases j <;> rfl

private theorem store_update_output (args : Fin 5 → Str) (inp tmp rev out value : Str) :
    Function.update (store args inp tmp rev out) output value = store args inp tmp rev value := by
  funext k
  cases k with
  | inl j => rfl
  | inr j => fin_cases j <;> rfl

private def runCopy (args : Fin 5 → ℕ) (inp rev : Str) (b : Bool) (j : Fin 121) (i : Fin 5) :
    Run (cfg (.copy b j i) (live args inp rev))
      (cfg (.restore b j i) (wireScratch args inp ((encNat (args i)).reverse ++ rev) i))
      (args i + 1) := by
  let S := live args inp rev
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
      wireScratch args inp (List.replicate q true ++ rev) i := by
    funext k
    rw [deposit_replicate_apply]
    dsimp only [S, live]
    rw [store_update_arg]
    cases k with
    | inl k => simp [wireScratch, copyWrites, store, scratch, reversed]
    | inr k =>
      fin_cases k <;> simp [wireScratch, copyWrites, store, scratch, reversed, q]
  rw [hSt] at hRun
  have hOut : deposit [(reversed, false)] (wireScratch args inp (List.replicate q true ++ rev) i) =
      wireScratch args inp ((encNat (args i)).reverse ++ rev) i := by
    change Function.update (wireScratch args inp (List.replicate q true ++ rev) i) reversed
      (false :: (List.replicate q true ++ rev)) = _
    unfold wireScratch
    rw [store_update_rev]
    simp [encNat, q, List.reverse_append, List.cons_append]
  rwa [hOut] at hRun

private def runRestore (args : Fin 5 → ℕ) (inp rev : Str) (b : Bool) (j : Fin 121) (i : Fin 5) :
    Run (cfg (.restore b j i) (wireScratch args inp rev i))
      (cfg (.emit b (j + 1)) (live args inp rev)) (args i + 1) := by
  let S := wireScratch args inp rev i
  have hRun := transferExecution program scratch (arg i) (.restore b j i) (jump (.emit b (j + 1)))
    rfl (by simp [arg, scratch]) S
  have hScratch : S scratch = List.replicate (args i) true := rfl
  have hArg : S (arg i) = [] := by
    change Function.update (fun j : Fin 5 => List.replicate (args j) true) i [] i = _
    rw [Function.update_self]
  have hSt : Function.update (Function.update S scratch []) (arg i)
      ((S scratch).reverse ++ S (arg i)) = live args inp rev := by
    rw [hScratch, hArg, List.reverse_replicate, List.append_nil]
    dsimp only [S, wireScratch, live]
    rw [store_update_scratch, store_update_arg, Function.update_idem, Function.update_eq_self]
  rw [hSt, stepAux_jump] at hRun
  simpa only [hScratch, List.length_replicate] using hRun

private def fieldTime (cap : ℕ) : ℕ := 2 * cap + 3

private def runField (args : Fin 5 → ℕ) (inp rev : Str) (b : Bool) (j : Fin 121)
    (f : Field) (hf : (fields b)[j.val]? = some f) (cap : ℕ) (hCap : ∀ i, args i ≤ cap) :
    Run (cfg (.emit b j) (live args inp rev))
      (cfg (.emit b (j + 1)) (live args inp ((f.render args).reverse ++ rev))) (fieldTime cap) := by
  cases f with
  | tag t =>
    have h : Run (cfg (.emit b j) (live args inp rev))
        (cfg (.emit b (j + 1)) (live args inp (t :: rev))) 1 := by
      apply oneStep
      change some (stepAux (program (.emit b j)) none _) = _
      rw [program, hf, stepAux_write, stepAux_jump]
      change some (cfg (Label.emit b (j + 1)) (Function.update (live args inp rev) reversed (t :: rev))) = _
      simp only [live, store_update_rev]
    exact weaken h (by unfold fieldTime; omega)
  | wire i =>
    have hEnter : Run (cfg (.emit b j) (live args inp rev))
        (cfg (.copy b j i) (live args inp rev)) 1 := by
      apply oneStep
      change some (stepAux (program (.emit b j)) none _) = _
      rw [program, hf, stepAux_jump]
    have h := thenRun hEnter (thenRun (runCopy args inp rev b j i)
      (runRestore args inp ((encNat (args i)).reverse ++ rev) b j i))
    exact weaken h (by have := hCap i; unfold fieldTime; omega)

private theorem nextStage_val (j : Fin 121) (h : j.val < 120) : (j + 1).val = j.val + 1 := by
  change (j.val + 1) % 121 = j.val + 1
  exact Nat.mod_eq_of_lt (by omega)

private def runFields (args : Fin 5 → ℕ) (inp rev : Str) (b : Bool) (j : Fin 121)
    (todo : List Field) (hTodo : (fields b).drop j.val = todo)
    (cap : ℕ) (hCap : ∀ i, args i ≤ cap) :
    Run (cfg (.emit b j) (live args inp rev))
      (cfg (.clear 0) (live args inp ((todo.flatMap (Field.render args)).reverse ++ rev)))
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
    have hLt : j.val < 120 :=
      (List.getElem?_eq_some_iff.mp hField).choose.trans_le (fields_length b)
    have hRest : (fields b).drop (j + 1).val = rest := by
      rw [nextStage_val j hLt, ← List.drop_drop, hTodo]
      rfl
    have hHead := runField args inp rev b j f hField cap hCap
    have hTail := ih ((f.render args).reverse ++ rev) (j + 1) hRest
    have hRun := thenRun hHead hTail
    simp only [List.flatMap_cons, List.reverse_append, List.append_assoc, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    exact weaken hRun (by omega)

private def parseWire (phase : Phase) (args : Fin 5 → ℕ) (n : ℕ) (inp rev : Str)
    (hZero : args (phaseArg phase) = 0) :
    Run (cfg (.read phase) (live args (encNat n ++ inp) rev))
      (cfg (readNext phase) (live (Function.update args (phaseArg phase) n) inp rev)) (n + 1) := by
  let i := phaseArg phase
  let S := live args (encNat n ++ inp) rev
  have hRun := scanUnaryExecution program source [(arg i, true)] (.read phase)
    (jump (readNext phase)) rfl (by simp [arg, source]) S n inp (by
      change encNat n ++ inp = _
      simp [encNat, List.append_assoc])
  rw [stepAux_jump] at hRun
  have hStore : deposit (List.replicate n [(arg i, true)]).flatten (Function.update S source inp) =
      live (Function.update args i n) inp rev := by
    funext k
    rw [deposit_replicate_apply]
    dsimp only [S, live]
    rw [store_update_input]
    cases k with
    | inr j => simp [arg, store]
    | inl j =>
      by_cases h : j = i
      · subst j
        simp [arg, store, show args i = 0 from hZero]
      · simp [arg, store, h, Ne.symm h]
  rwa [hStore] at hRun

private def clearWire (i : Fin 5) (args : Fin 5 → ℕ) (inp rev : Str) :
    Run (cfg (.clear i) (live args inp rev))
      (cfg (clearNext i) (live (Function.update args i 0) inp rev)) (args i + 1) := by
  let S := live args inp rev
  have hRun := discardExecution program (arg i) (.clear i) (jump (clearNext i)) rfl S
  rw [stepAux_jump] at hRun
  have hStore : Function.update S (arg i) [] = live (Function.update args i 0) inp rev := by
    dsimp only [S, live]
    rw [store_update_arg]
    congr 1
    funext j
    by_cases h : j = i <;> simp [h]
  rw [hStore] at hRun
  have hLen : (S (arg i)).length = args i := by simp [S, live, store, arg]
  rwa [hLen] at hRun

private def argsBase (z a : ℕ) : Fin 5 → ℕ := ![0, 0, 0, z, a]

private def popTag (args : Fin 5 → ℕ) (tag : Bool) (inp rev : Str) :
    Run (cfg .scan (live args (tag :: inp) rev))
      (cfg (.read (if tag then .first else .flip)) (live args inp rev)) 1 := by
  apply oneStep
  change some (stepAux (program .scan) none _) = _
  rw [program, stepAux_onPop]
  change some (stepAux (jump (Label.read (if tag then Phase.first else Phase.flip))) (some tag)
    (Function.update (live args (tag :: inp) rev) source inp)) = _
  simp only [stepAux_jump, live, store_update_input]

private def parseGate (z a : ℕ) (g : ReversibleBitGate) (inp rev : Str) :
    Run (cfg .scan (live (argsBase z a) (ComparatorEmitter.encodeGate g ++ inp) rev))
      (cfg (.emit (mode g) 0) (live (operands z a g) inp rev)) (ComparatorEmitter.encodeGate g).length := by
  let A := argsBase z a
  cases g with
  | flip t =>
    have hStart := popTag A false (encNat t ++ inp) rev
    have hRead := parseWire .flip A t inp rev rfl
    have hArgs : Function.update A 2 t = operands z a (.flip t) := by
      funext j
      fin_cases j <;> rfl
    change Run _ (cfg (.emit false 0) (live (Function.update A 2 t) inp rev)) _ at hRead
    rw [hArgs] at hRead
    have hRun := thenRun hStart hRead
    simp only [ComparatorEmitter.encodeGate, List.cons_append, List.length_cons,
      encNat, List.length_append, List.length_replicate, mode]
    exact weaken hRun (by omega)
  | toffoli i j t =>
    let A₁ := Function.update A 0 i
    let A₂ := Function.update A₁ 1 j
    let A₃ := Function.update A₂ 2 t
    have hStart := popTag A true (encNat i ++ (encNat j ++ (encNat t ++ inp))) rev
    have hRead₁ := parseWire .first A i (encNat j ++ (encNat t ++ inp)) rev rfl
    have hRead₂ := parseWire .second A₁ j (encNat t ++ inp) rev rfl
    have hRead₃ := parseWire .target A₂ t inp rev rfl
    have hArgs : A₃ = operands z a (.toffoli i j t) := by
      funext k
      fin_cases k <;> rfl
    change Run _ (cfg (.emit true 0) (live A₃ inp rev)) _ at hRead₃
    rw [hArgs] at hRead₃
    have hRun := thenRun (thenRun (thenRun hStart hRead₁) hRead₂) hRead₃
    simp only [ComparatorEmitter.encodeGate, List.cons_append, List.append_assoc, mode]
    exact weaken hRun (by simp [encNat]; omega)

private theorem clearShape (args : Fin 5 → ℕ) :
    Function.update (Function.update (Function.update args 0 0) 1 0) 2 0 =
      argsBase (args 3) (args 4) := by
  funext i
  fin_cases i <;> rfl

private def clearOperands (args : Fin 5 → ℕ) (inp rev : Str) :
    Run (cfg (.clear 0) (live args inp rev)) (cfg .scan (live (argsBase (args 3) (args 4)) inp rev))
      ((args 0 + 1) + (args 1 + 1) + (args 2 + 1)) := by
  let A₁ := Function.update args 0 0
  let A₂ := Function.update A₁ 1 0
  let A₃ := Function.update A₂ 2 0
  have hFirst := clearWire 0 args inp rev
  have hSecond := clearWire 1 A₁ inp rev
  have hThird := clearWire 2 A₂ inp rev
  change Run (cfg (.clear 2) (live A₂ inp rev)) (cfg .scan (live A₃ inp rev)) (args 2 + 1) at hThird
  rw [show A₃ = argsBase (args 3) (args 4) from clearShape args] at hThird
  exact thenRun (thenRun hFirst hSecond) hThird

private theorem operands_ancillae (z a : ℕ) (g : ReversibleBitGate) :
    argsBase (operands z a g 3) (operands z a g 4) = argsBase z a := by cases g <;> rfl

private theorem parse_size_bound (z a : ℕ) (g : ReversibleBitGate) (cap : ℕ)
    (hCap : ∀ i, operands z a g i ≤ cap) :
    (ComparatorEmitter.encodeGate g).length ≤ 3 * cap + 4 := by
  have h₀ := hCap 0
  have h₁ := hCap 1
  have h₂ := hCap 2
  cases g with
  | flip t =>
    change t ≤ cap at h₂
    simp [ComparatorEmitter.encodeGate, encNat]
    omega
  | toffoli i j t =>
    change i ≤ cap at h₀
    change j ≤ cap at h₁
    change t ≤ cap at h₂
    simp [ComparatorEmitter.encodeGate, encNat]
    omega

private def gateTime (cap : ℕ) : ℕ := 400 * (cap + 1)

private def runGate (z a : ℕ) (g : ReversibleBitGate) (inp rev : Str) (cap : ℕ)
    (hCap : ∀ i, operands z a g i ≤ cap) :
    Run (cfg .scan (live (argsBase z a) (ComparatorEmitter.encodeGate g ++ inp) rev))
      (cfg .scan (live (argsBase z a) inp ((emitGate z a g).reverse ++ rev))) (gateTime cap) := by
  let A := operands z a g
  let out := (emitGate z a g).reverse ++ rev
  have hRead := parseGate z a g inp rev
  have hEmit := runFields A inp rev (mode g) 0 (fields (mode g)) rfl cap hCap
  change Run _ (cfg (.clear 0) (live A inp out)) _ at hEmit
  have hClear := clearOperands A inp out
  rw [show argsBase (A 3) (A 4) = argsBase z a from operands_ancillae z a g] at hClear
  have hSize := parse_size_bound z a g cap hCap
  have hFields := Nat.mul_le_mul_right (fieldTime cap) (fields_length (mode g))
  have h₀ := hCap 0
  have h₁ := hCap 1
  have h₂ := hCap 2
  apply weaken (thenRun (thenRun hRead hEmit) hClear)
  dsimp [A, gateTime, fieldTime] at *
  omega

private def runWord (z a : ℕ) (word : List ReversibleBitGate) (rev : Str) (cap : ℕ)
    (hCap : ∀ g ∈ word, ∀ i, operands z a g i ≤ cap) :
    Run (cfg .scan (live (argsBase z a) (ComparatorEmitter.encodeWord word) rev))
      (cfg .scan (live (argsBase z a) [] ((emitWord z a word).reverse ++ rev)))
      (word.length * gateTime cap) := by
  induction word generalizing rev with
  | nil =>
    simp only [ComparatorEmitter.encodeWord, emitWord, List.flatMap_nil, List.reverse_nil,
      List.nil_append, List.length_nil, Nat.zero_mul]
    exact EvalsToInTime.refl _ _
  | cons g gs ih =>
    have hHead := runGate z a g (ComparatorEmitter.encodeWord gs) rev cap (hCap g (by simp))
    have hTail := ih ((emitGate z a g).reverse ++ rev)
      (fun g hg => hCap g (List.mem_cons_of_mem _ hg))
    have hRun := thenRun hHead hTail
    simp only [ComparatorEmitter.encodeWord, emitWord, List.flatMap_cons, List.reverse_append,
      List.append_assoc, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact weaken hRun (by omega)

private def initial (inp : Str) : Config := cfg (.read .zero) (live (fun _ => 0) inp [])

private def final (out : Str) : Config := ⟨none, none, store (fun _ => []) [] [] [] out⟩

private def readHeader (z a : ℕ) (tail : Str) :
    Run (initial (encNat z ++ encNat a ++ tail))
      (cfg .scan (live (argsBase z a) tail [])) ((z + 1) + (a + 1)) := by
  let A : Fin 5 → ℕ := fun _ => 0
  let B := Function.update A 3 z
  let C := Function.update B 4 a
  have hFirst := parseWire .zero A z (encNat a ++ tail) [] rfl
  have hSecond := parseWire .spare B a tail [] rfl
  have hState : C = argsBase z a := by funext j; fin_cases j <;> rfl
  change Run _ (cfg .scan (live C tail [])) _ at hSecond
  rw [hState] at hSecond
  simpa [initial, A, List.append_assoc] using thenRun hFirst hSecond

private def finishWord (z a : ℕ) (rev : Str) :
    Run (cfg .scan (live (argsBase z a) [] rev)) (final rev.reverse)
      (1 + (z + 1) + (a + 1) + (rev.length + 1)) := by
  let A := argsBase z a
  let B := Function.update A 3 0
  let C := Function.update B 4 0
  have hScan : Run (cfg .scan (live A [] rev)) (cfg (.clear 3) (live A [] rev)) 1 := by
    apply oneStep
    change some (stepAux (program .scan) none _) = _
    rw [program, stepAux_onPop]
    rfl
  have hFirst := clearWire 3 A [] rev
  have hSecond := clearWire 4 B [] rev
  let S := live C [] rev
  have hTransfer := transferExecution program reversed output .finish .halt rfl
    (by decide) S
  have hArgs : (fun j => List.replicate (C j) true) = (fun _ : Fin 5 => ([] : Str)) := by
    funext j
    fin_cases j <;> rfl
  have hRev : S reversed = rev := rfl
  have hOut : S output = [] := rfl
  have hStore : Function.update (Function.update S reversed []) output
      ((S reversed).reverse ++ S output) = store (fun _ => []) [] [] [] rev.reverse := by
    rw [hRev, hOut, List.append_nil]
    dsimp only [S, live]
    rw [store_update_rev, store_update_output, hArgs]
  rw [hStore, hRev] at hTransfer
  exact thenRun (thenRun (thenRun hScan hFirst) hSecond) hTransfer

private theorem word_size (word : List ReversibleBitGate) :
    word.length ≤ (ComparatorEmitter.encodeWord word).length := by
  induction word with
  | nil => simp [ComparatorEmitter.encodeWord]
  | cons g gs ih =>
    have hPos : 1 ≤ (ComparatorEmitter.encodeGate g).length := by
      cases g <;> simp [ComparatorEmitter.encodeGate]
    change gs.length + 1 ≤ (ComparatorEmitter.encodeGate g ++ ComparatorEmitter.encodeWord gs).length
    rw [List.length_append]
    omega

private theorem gate_size_le_word {word : List ReversibleBitGate} {g : ReversibleBitGate}
    (hg : g ∈ word) : (ComparatorEmitter.encodeGate g).length ≤
      (ComparatorEmitter.encodeWord word).length := by
  induction word with
  | nil => simp at hg
  | cons h hs ih =>
    change _ ≤ (ComparatorEmitter.encodeGate h ++ ComparatorEmitter.encodeWord hs).length
    rw [List.length_append]
    rcases List.mem_cons.mp hg with rfl | hg
    · omega
    · have := ih hg
      omega

private theorem operand_bounds (z a : ℕ) (word : List ReversibleBitGate)
    (g : ReversibleBitGate) (hg : g ∈ word) (i : Fin 5) :
    operands z a g i ≤ (input z a word).length := by
  have hCode := gate_size_le_word hg
  simp only [input, encNat, List.length_append, List.length_replicate, List.length_singleton]
  cases g <;> fin_cases i <;> simp [operands] <;>
    simp [ComparatorEmitter.encodeGate, encNat] at hCode <;> omega

private theorem rendered_size (fs : List Field) (args : Fin 5 → ℕ) (cap : ℕ)
    (hCap : ∀ i, args i ≤ cap) :
    (fs.flatMap (Field.render args)).length ≤ fs.length * (cap + 1) := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    have hField : (f.render args).length ≤ cap + 1 := by
      cases f with
      | tag t => simp [Field.render]
      | wire i => simpa [Field.render, encNat] using hCap i
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem emitted_size (z a : ℕ) (word : List ReversibleBitGate) (cap : ℕ)
    (hCap : ∀ g ∈ word, ∀ i, operands z a g i ≤ cap) :
    (emitWord z a word).length ≤ word.length * (120 * (cap + 1)) := by
  induction word with
  | nil => simp [emitWord]
  | cons g gs ih =>
    have hGate := (rendered_size (fields (mode g)) (operands z a g) cap (hCap g (by simp))).trans
      (Nat.mul_le_mul_right (cap + 1) (fields_length (mode g)))
    have hTail := ih (fun k hk => hCap k (List.mem_cons_of_mem _ hk))
    change (emitGate z a g ++ emitWord z a gs).length ≤ (gs.length + 1) * (120 * (cap + 1))
    rw [List.length_append, Nat.add_mul, Nat.one_mul]
    change (emitGate z a g).length ≤ _ at hGate
    omega

private def machineRun (z a : ℕ) (word : List ReversibleBitGate) :
    Run (initial (input z a word)) (final (emitWord z a word))
      (600 * ((input z a word).length + 1) ^ 2) := by
  let cap := (input z a word).length
  let rev := (emitWord z a word).reverse
  have hCap := operand_bounds z a word
  have hHeader := readHeader z a (ComparatorEmitter.encodeWord word)
  have hWord := runWord z a word [] cap hCap
  have hFinish := finishWord z a rev
  rw [List.append_nil] at hWord
  have hRun := thenRun (thenRun hHeader hWord) hFinish
  have hOut : rev.reverse = emitWord z a word := List.reverse_reverse _
  rw [hOut] at hRun
  have hLen : z + a + 2 + (ComparatorEmitter.encodeWord word).length = cap := by
    simp [cap, input, encNat]
    omega
  have hCount : word.length ≤ cap := (word_size word).trans (by omega)
  have hSize := (emitted_size z a word cap hCap).trans
    (Nat.mul_le_mul_right (120 * (cap + 1)) hCount)
  have hSteps := Nat.mul_le_mul_right (gateTime cap) hCount
  apply weaken hRun
  change (z + 1 + (a + 1)) + word.length * gateTime cap +
    (1 + (z + 1) + (a + 1) + (rev.length + 1)) ≤ 600 * (cap + 1) ^ 2
  simp only [rev, List.length_reverse]
  unfold gateTime at *
  nlinarith

/-- The physical template emitter on its specified string format. -/
def physicalMachine : FinTM2 where
  K := Stack
  Γ _ := Bool
  k₀ := source
  k₁ := output
  Λ := Label
  main := .read .zero
  σ := Option Bool
  initialState := none
  m := program

private theorem init_physicalMachine (inp : Str) : initList physicalMachine inp = initial inp := by
  change (⟨some (Label.read .zero), none, (initList physicalMachine inp).stk⟩ : Config) =
    ⟨some (Label.read .zero), none, live (fun _ => 0) inp []⟩
  congr 1
  funext k
  cases k with
  | inl k => rfl
  | inr k => fin_cases k <;> rfl

private theorem halt_physicalMachine (out : Str) : haltList physicalMachine out = final out := by
  change (⟨none, none, (haltList physicalMachine out).stk⟩ : Config) =
    ⟨none, none, store (fun _ => []) [] [] [] out⟩
  congr 1
  funext k
  cases k with
  | inl k => rfl
  | inr k => fin_cases k <;> rfl

/-- On the specified input encoding, template replacement has a quadratic execution
with the output in execution order and all scratch stacks cleared. -/
noncomputable def physicalComputation :
    TM2ComputableInPolyTime
      (fun p : ℕ × ℕ × List ReversibleBitGate => input p.1 p.2.1 p.2.2)
      (id : Str → Str) (fun p => emitWord p.1 p.2.1 p.2.2) where
  tm := physicalMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 600 * (Polynomial.X + 1) ^ 2
  outputsFun p := by
    change Run (initList physicalMachine ((input p.1 p.2.1 p.2.2).map id))
      (haltList physicalMachine ((emitWord p.1 p.2.1 p.2.2).map id))
      ((600 * (Polynomial.X + 1) ^ 2 : Polynomial ℕ).eval (input p.1 p.2.1 p.2.2).length)
    simpa [id, init_physicalMachine, halt_physicalMachine] using
      machineRun p.1 p.2.1 p.2.2

private theorem runClockWitness {first last : Config} {cap : ℕ} (run : Run first last cap)
    (hFirst : first.l.isSome = true) (hLast : last.l = none) :
    ∃ t ≤ cap, (flip bind (TM2.step program))^[t + 1] (some first) = some last := by
  have hNonzero : run.steps ≠ 0 := by
    intro hZero
    have hSame : first = last := by
      have he := run.evals_in_steps
      rw [hZero] at he
      exact Option.some.inj he
    simp [hSame, hLast] at hFirst
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hNonzero
  have he := run.evals_in_steps
  rw [ht] at he
  exact ⟨t, by have := run.steps_le_m; omega, he⟩

/-- A total polynomial-time transducer agrees with the fixed physical templates on
lists of serialized reversible instructions, with unary clean and borrowed wires. -/
theorem emitWord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (z a : ℕ) (word : List ReversibleBitGate), f (input z a word) = emitWord z a word := by
  let I := ℕ × ℕ × List ReversibleBitGate
  let inp : I → Str := fun p => input p.1 p.2.1 p.2.2
  let out : I → Str := fun p => emitWord p.1 p.2.1 p.2.2
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 600) ^ 3, ∃ cf : Config,
        (flip bind (TM2.step program))^[t + 1] (some (initial (inp p))) = some cf ∧
          cf.l = none ∧ cf.stk output = out p := by
    let L := (inp p).length
    have hBound : 600 * (L + 1) ^ 2 ≤ (L + 600) ^ 3 := by
      rw [pow_succ' (L + 600) 2]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have hRun := weaken (machineRun p.1 p.2.1 p.2.2) hBound
    obtain ⟨t, ht, hEval⟩ := runClockWitness hRun rfl rfl
    exact ⟨t, ht, final (out p), hEval, rfl, rfl⟩
  obtain ⟨f, hF, hSpec⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) source output program (.read .zero) 600 3 none
    (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) source (inp p) =
          live (fun _ => 0) (inp p) [] := by
        funext k
        cases k with
        | inl k => rfl
        | inr k => fin_cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, initial, cfg, hInit] using hClock p)
  exact ⟨f, hF, fun z a w => hSpec (z, a, w)⟩

private theorem emitGate_place_eq {m n : ℕ} (hmn : m ≤ n) (z a : Fin n)
    (g : ReversibleBitGate) (h : ∀ i ∈ g.wires, i < m) :
    emitGate z.val a.val g = encodeWord (ReversibleBitGate.toRealWord (Fin.castLEEmb hmn) z a g) := by
  cases g with
  | flip t =>
    have ht := h t (by simp [ReversibleBitGate.wires])
    change _ = encodeWord (RealInstr.xWord
      (if h : t < m then Fin.castLEEmb hmn ⟨t, h⟩ else z) z a)
    rw [dif_pos ht]
    exact emitGate_flip_eq (Fin.castLEEmb hmn ⟨t, ht⟩) z a
  | toffoli i j t =>
    have hi := h i (by simp [ReversibleBitGate.wires])
    have hj := h j (by simp [ReversibleBitGate.wires])
    have ht := h t (by simp [ReversibleBitGate.wires])
    change _ = encodeWord (RealInstr.ccxWord
      (if h : i < m then Fin.castLEEmb hmn ⟨i, h⟩ else z)
      (if h : j < m then Fin.castLEEmb hmn ⟨j, h⟩ else z)
      (if h : t < m then Fin.castLEEmb hmn ⟨t, h⟩ else z))
    rw [dif_pos hi, dif_pos hj, dif_pos ht]
    exact emitGate_toffoli_eq (Fin.castLEEmb hmn ⟨i, hi⟩) (Fin.castLEEmb hmn ⟨j, hj⟩)
      (Fin.castLEEmb hmn ⟨t, ht⟩) z a

/-- The transducer emits the exact existing H/CCZ compilation on a prefix of the
physical register, as used by the comparator layout. -/
theorem emitWord_compileReal_eq {m n : ℕ} (hmn : m ≤ n) (z a : Fin n)
    (word : List ReversibleBitGate) (h : ∀ g ∈ word, ∀ i ∈ g.wires, i < m) :
    emitWord z.val a.val word =
      encodeWord (ReversibleBitGate.compileReal (Fin.castLEEmb hmn) z a word) := by
  induction word with
  | nil => rfl
  | cons g gs ih =>
    have hg := emitGate_place_eq hmn z a g (h g List.mem_cons_self)
    have hTail := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    simpa only [emitWord, encodeWord, ReversibleBitGate.compileReal, List.flatMap_cons,
      List.flatMap_append] using congrArg₂ (fun x y : Str => x ++ y) hg hTail

/-- The output of the interval emitter can be passed to physical template replacement
with just the two ancillary indices prepended. -/
theorem emitInterval_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (lower upper : Str) (hWidth : lower.length = upper.length)
        {n : ℕ} (hPlacement : 3 * lower.length + 3 ≤ n) (z a : Fin n),
        f (encNat z.val ++ encNat a.val ++
          ComparatorEmitter.encodeInterleavedInterval (ComparatorEmitter.intervalInput lower upper)) =
          encodeWord (ReversibleBitGate.compileReal (Fin.castLEEmb hPlacement) z a
            (intervalFlagGates lower.length lower upper)) := by
  obtain ⟨f, hf, hRun⟩ := emitWord_polytime
  refine ⟨f, hf, fun lower upper hWidth n hPlacement z a => ?_⟩
  rw [ComparatorEmitter.encodeInterleavedInterval_spec lower upper hWidth]
  change f (input z.val a.val (intervalFlagGates lower.length lower upper)) = _
  rw [hRun, emitWord_compileReal_eq hPlacement]
  intro g hg i hi
  have hBound := intervalFlagGates_wires lower.length lower upper le_rfl hWidth.ge g hg i hi
  omega

end QSampVerif.PhysicalEmitter
