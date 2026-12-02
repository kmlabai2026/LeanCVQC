import Theorems.Lem_QSampVerif_CircuitCodeParser
import Theorems.Lem_QSampVerif_NativeCircuitEmitter
import Theorems.Lem_QSampVerif_StringTransducers

set_option autoImplicit false

namespace QSampVerif.FixedLayoutRealSerializer

open QAlgorithms.Complexity RealCompilerLayout
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution)

private inductive Stack where
  | input | reversed | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .reversed, .output}
  complete k := by cases k <;> decide

private inductive Label (n : ℕ) where
  | tag (j : Fin 5)
  | first (tag : Fin 5) (i : Fin (n + 1))
  | second (i j : Fin (n + 1))
  | finish
  deriving DecidableEq, Fintype

private def advance {m : ℕ} [NeZero m] (i : Fin m) : Fin m := Fin.ofNat m (i.val + 1)

private theorem advance_iterate {m : ℕ} [NeZero m] (k : ℕ) (hk : k < m) :
    (advance^[k] (0 : Fin m)).val = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ((advance^[k] (0 : Fin m)).val + 1) % m = k + 1
    rw [ih (by omega), Nat.mod_eq_of_lt hk]

private def oneGate {n : ℕ} (tag : Fin 5) (i : Fin n) : Instr n :=
  match tag.val with
  | 0 => .h i
  | 1 => .s i
  | 2 => .t i
  | _ => .x i

private def oneWireCode {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (tag : Fin 5) (i : Fin (n + 1)) : Str :=
  if h : i.val < n then
    PhysicalEmitter.encodeWord (compileRealInstr bits tWord (oneGate tag ⟨i.val, h⟩))
  else []

private def twoWireCode {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (i j : Fin (n + 1)) : Str :=
  if hi : i.val < n then if hj : j.val < n then
    if h : i.val ≠ j.val then
      PhysicalEmitter.encodeWord (compileRealInstr bits tWord
        (.cnot (⟨i.val, hi⟩ : Fin n) ⟨j.val, hj⟩ (fun e => h (congrArg (fun x : Fin n => x.val) e))))
    else []
  else []
  else []

private def writeCode {n : ℕ} (s : Str) : Stmt Stack (Label n) :=
  write (s.map fun b => (.reversed, b)) (jump (.tag 0))

private def finishFirst {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (tag : Fin 5) (i : Fin (n + 1)) : Stmt Stack (Label n) :=
  if tag = 4 then jump (.second i 0) else writeCode (oneWireCode bits tWord tag i)

private def finishSecond {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (i j : Fin (n + 1)) : Stmt Stack (Label n) := writeCode (twoWireCode bits tWord i j)

private def program (n bits : ℕ) (tWord : List (RealInstr (width bits))) : Label n → Stmt Stack (Label n)
  | .tag tag => countUnary .input Label.tag advance (fun tag => jump (.first tag 0))
      (fun _ => jump .finish) tag
  | .first tag i => countUnary .input (Label.first tag) advance (finishFirst bits tWord tag)
      (fun _ => jump .finish) i
  | .second i j => countUnary .input (Label.second i) advance (finishSecond bits tWord i)
      (fun _ => jump .finish) j
  | .finish => sweep .reversed (fun b => [(.output, b)]) .finish .halt

private abbrev Config (n : ℕ) := Cfg Stack (Label n)
private abbrev Run (n bits : ℕ) (tWord : List (RealInstr (width bits))) (a b : Config n) (t : ℕ) :=
  EvalsToInTime (TM2.step (program n bits tWord)) a (some b) t

private def store (input rev out : Str) : Stacks Stack
  | .input => input
  | .reversed => rev
  | .output => out

private theorem input_update (input rev out rest : Str) :
    Function.update (store input rev out) .input rest = store rest rev out := by
  funext k
  cases k <;> rfl

private theorem code_write (s input rev : Str) :
    deposit (s.map fun b => (Stack.reversed, b)) (store input rev []) =
      store input (s.reverse ++ rev) [] := by
  funext k
  rw [deposit_apply]
  cases k <;> simp [store, List.filterMap_map]

private def readUnary {n m : ℕ} [NeZero m] (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (label : Fin m → Label n) (done : Fin m → Stmt Stack (Label n))
    (hProgram : ∀ i, program n bits tWord (label i) =
      countUnary .input label advance done (fun _ => jump .finish) i)
    (k : ℕ) (hk : k < m) (inp rev : Str) :
    Run n bits tWord (cfg (label 0) (store (encNat k ++ inp) rev []))
      (stepAux (done ⟨k, hk⟩) (some false) (store inp rev [])) (k + 1) := by
  let S := store (encNat k ++ inp) rev []
  have h := countUnaryExecution (program n bits tWord) Stack.input label advance done
    (fun _ => jump .finish) hProgram 0 S k inp (by simp [S, store, encNat])
  have hIdx : (advance^[k] (0 : Fin m)) = ⟨k, hk⟩ := Fin.ext (advance_iterate k hk)
  rwa [hIdx, input_update] at h

private def readTag (n bits : ℕ) (tWord : List (RealInstr (width bits)))
    (tag : Fin 5) (inp rev : Str) :
    Run n bits tWord (cfg (.tag 0) (store (encNat tag.val ++ inp) rev []))
      (cfg (.first tag 0) (store inp rev [])) (tag.val + 1) := by
  have h := readUnary bits tWord (Label.tag (n := n)) (fun t => jump (.first t 0))
    (fun _ => rfl) tag.val tag.isLt inp rev
  rwa [stepAux_jump] at h

private def oneWireRun {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (tag : Fin 5) (hTag : tag ≠ 4) (i : Fin n) (inp rev : Str) :
    Run n bits tWord (cfg (.tag 0) (store ((encNat tag.val ++ encNat i.val) ++ inp) rev []))
      (cfg (.tag 0) (store inp
        ((PhysicalEmitter.encodeWord (compileRealInstr bits tWord (oneGate tag i))).reverse ++ rev) []))
      (encNat tag.val ++ encNat i.val).length := by
  have hI : i.val < n + 1 := by have := i.isLt; omega
  have hTagRun := readTag n bits tWord tag (encNat i.val ++ inp) rev
  have hArg := readUnary bits tWord (Label.first (n := n) tag) (finishFirst bits tWord tag)
    (fun _ => rfl) i.val hI inp rev
  simp only [finishFirst, if_neg hTag, oneWireCode, dif_pos i.isLt] at hArg
  rw [writeCode, stepAux_write, stepAux_jump, code_write] at hArg
  have hRun := thenRun hTagRun hArg
  simpa [encNat, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hRun

private def twoWireRun {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (i j : Fin n) (h : i ≠ j) (inp rev : Str) :
    Run n bits tWord (cfg (.tag 0) (store ((encNat 4 ++ encNat i.val ++ encNat j.val) ++ inp) rev []))
      (cfg (.tag 0) (store inp
        ((PhysicalEmitter.encodeWord (compileRealInstr bits tWord (.cnot i j h))).reverse ++ rev) []))
      (encNat 4 ++ encNat i.val ++ encNat j.val).length := by
  have hI : i.val < n + 1 := by have := i.isLt; omega
  have hJ : j.val < n + 1 := by have := j.isLt; omega
  let ii : Fin (n + 1) := ⟨i.val, hI⟩
  have hTag := readTag n bits tWord 4 (encNat i.val ++ (encNat j.val ++ inp)) rev
  have hA := readUnary bits tWord (Label.first (n := n) 4) (finishFirst bits tWord 4)
    (fun _ => rfl) i.val hI (encNat j.val ++ inp) rev
  simp only [finishFirst, if_true, stepAux_jump] at hA
  have hB := readUnary bits tWord (Label.second ii) (finishSecond bits tWord ii)
    (fun _ => rfl) j.val hJ inp rev
  have hV : i.val ≠ j.val := fun eq => h (Fin.ext eq)
  simp only [finishSecond, ii, twoWireCode, dif_pos i.isLt, dif_pos j.isLt, dif_pos hV] at hB
  rw [writeCode, stepAux_write, stepAux_jump, code_write] at hB
  have hRun := thenRun (thenRun hTag hA) hB
  simpa [encNat, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hRun

private def recordRun {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (g : Instr n) (inp rev : Str) :
    Run n bits tWord (cfg (.tag 0) (store (encInstr g ++ inp) rev []))
      (cfg (.tag 0) (store inp
        ((PhysicalEmitter.encodeWord (compileRealInstr bits tWord g)).reverse ++ rev) []))
      (encInstr g).length := by
  cases g with
  | h i => exact oneWireRun bits tWord 0 (by decide) i inp rev
  | s i => exact oneWireRun bits tWord 1 (by decide) i inp rev
  | t i => exact oneWireRun bits tWord 2 (by decide) i inp rev
  | x i => exact oneWireRun bits tWord 3 (by decide) i inp rev
  | cnot i j h => exact twoWireRun bits tWord i j h inp rev

private theorem emit_cons {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (g : Instr n) (word : List (Instr n)) :
    PhysicalEmitter.encodeWord (compileRealCircuit bits tWord (g :: word)) =
      PhysicalEmitter.encodeWord (compileRealInstr bits tWord g) ++
        PhysicalEmitter.encodeWord (compileRealCircuit bits tWord word) := by
  simp only [compileRealCircuit, PhysicalEmitter.encodeWord, List.flatMap_cons, List.flatMap_append]

private def recordsRun {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (word : List (Instr n)) (rev : Str) :
    Run n bits tWord (cfg (.tag 0) (store (word.flatMap encInstr) rev []))
      (cfg (.tag 0) (store [] ((PhysicalEmitter.encodeWord (compileRealCircuit bits tWord word)).reverse ++ rev)
        [])) (word.flatMap encInstr).length := by
  induction word generalizing rev with
  | nil =>
    simp only [List.flatMap_nil, compileRealCircuit, PhysicalEmitter.encodeWord, List.reverse_nil,
      List.nil_append, List.length_nil]
    exact EvalsToInTime.refl _ _
  | cons g gs ih =>
    have hGate := recordRun bits tWord g (gs.flatMap encInstr) rev
    have hTail := ih ((PhysicalEmitter.encodeWord (compileRealInstr bits tWord g)).reverse ++ rev)
    have h := thenRun hGate hTail
    simpa only [List.flatMap_cons, emit_cons, List.reverse_append, List.append_assoc,
      List.length_append] using h

private def final (n : ℕ) (out : Str) : Config n := ⟨none, none, store [] [] out⟩

private def finishRun (n bits : ℕ) (tWord : List (RealInstr (width bits))) (rev : Str) :
    Run n bits tWord (cfg (.tag 0) (store [] rev [])) (final n rev.reverse)
      (1 + (rev.length + 1)) := by
  let P := program n bits tWord
  let S := store [] rev []
  have hEnd : Run n bits tWord (cfg (.tag 0) S) (cfg .finish S) 1 := by
    apply oneStep
    change some (stepAux (P (.tag 0)) none _) = _
    simp only [P, program, countUnary, stepAux_onPop, S, store, stepAux_jump]
  have hCopy := transferExecution P Stack.reversed Stack.output .finish .halt rfl (by decide) S
  have hS : Function.update (Function.update S .reversed []) .output
      ((S .reversed).reverse ++ S .output) = store [] [] rev.reverse := by
    funext k
    cases k <;> simp [S, store]
  rw [hS] at hCopy
  exact thenRun hEnd hCopy

private theorem length_real_word {n : ℕ} (word : List (RealInstr n)) :
    (PhysicalEmitter.encodeWord word).length ≤ word.length * (3 * n + 4) := by
  induction word with
  | nil => simp [PhysicalEmitter.encodeWord]
  | cons g gs ih =>
    have h : (PhysicalEmitter.encodeGate g).length ≤ 3 * n + 4 := by
      cases g with
      | h i =>
        have hi := i.isLt
        simp [PhysicalEmitter.encodeGate, encNat]
        omega
      | ccz i j k =>
        have hi := i.isLt
        have hj := j.isLt
        have hk := k.isLt
        simp [PhysicalEmitter.encodeGate, encNat]
        omega
    simp only [PhysicalEmitter.encodeWord, List.flatMap_cons, List.length_append,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    change (gs.flatMap PhysicalEmitter.encodeGate).length ≤ _ at ih
    omega

private theorem length_records {n : ℕ} (word : List (Instr n)) :
    word.length ≤ (word.flatMap encInstr).length := by
  induction word with
  | nil => simp
  | cons g gs ih =>
    have h : 1 ≤ (encInstr g).length := by cases g <;> simp [encInstr, encNat]
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

private def sizeBound (n bits : ℕ) (tWord : List (RealInstr (width bits))) : ℕ :=
  max 30 tWord.length * (3 * ambientWidth n bits + 4)

private theorem length_compiled {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (word : List (Instr n)) :
    (PhysicalEmitter.encodeWord (compileRealCircuit bits tWord word)).length ≤
      (word.flatMap encInstr).length * sizeBound n bits tWord := by
  let realWord := compileRealCircuit bits tWord word
  have hLen := compileRealCircuit_length bits tWord word
  have hFirst := (length_real_word realWord).trans
    (Nat.mul_le_mul_right (3 * ambientWidth n bits + 4) hLen)
  exact hFirst.trans (by
    rw [sizeBound, mul_assoc]
    exact Nat.mul_le_mul_right _ (length_records word))

private def initial (n : ℕ) (input : Str) : Config n := cfg (.tag 0) (store input [] [])

private def totalRun {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits))) (word : List (Instr n)) :
    Run n bits tWord (initial n (word.flatMap encInstr))
      (final n (PhysicalEmitter.encodeWord (compileRealCircuit bits tWord word)))
      ((sizeBound n bits tWord + 3) * ((word.flatMap encInstr).length + 1)) := by
  let out := PhysicalEmitter.encodeWord (compileRealCircuit bits tWord word)
  let L := (word.flatMap encInstr).length
  let k := sizeBound n bits tWord
  have hRead := recordsRun bits tWord word []
  simp only [List.append_nil] at hRead
  have h := thenRun hRead (finishRun n bits tWord out.reverse)
  rw [List.reverse_reverse] at h
  have hLen : out.length ≤ L * k := length_compiled bits tWord word
  apply weaken h
  change L + (1 + (out.reverse.length + 1)) ≤ (k + 3) * (L + 1)
  rw [List.length_reverse, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_comm k L]
  omega

private theorem clockRun {n bits : ℕ} {tWord : List (RealInstr (width bits))}
    {a b : Config n} {cap : ℕ} (h : Run n bits tWord a b cap)
    (hStart : a.l.isSome = true) (hStop : b.l = none) :
    ∃ t ≤ cap, (flip bind (TM2.step (program n bits tWord)))^[t + 1] (some a) = some b := by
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

/-- With the register width, precision, and local T word fixed, a finite-stack machine
serializes the exact real compiler's output for arbitrary source gate lists. -/
theorem realRecords_polytime (n bits : ℕ) (tWord : List (RealInstr (width bits))) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ word : List (Instr n), f (word.flatMap encInstr) =
        PhysicalEmitter.encodeWord (compileRealCircuit bits tWord word) := by
  let inp (p : List (Instr n)) := p.flatMap encInstr
  let out (p : List (Instr n)) := PhysicalEmitter.encodeWord (compileRealCircuit bits tWord p)
  let k := sizeBound n bits tWord + 3
  have hClock (p : List (Instr n)) :
      ∃ t ≤ ((inp p).length + k) ^ 2, ∃ cf : Config n,
        (flip bind (TM2.step (program n bits tWord)))^[t + 1] (some (initial n (inp p))) = some cf ∧
          cf.l = none ∧ cf.stk .output = out p := by
    let L := (inp p).length
    have hk : 1 ≤ k := by dsimp [k]; omega
    have hBound : k * (L + 1) ≤ (L + k) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨t, ht, hr⟩ := clockRun (weaken (totalRun bits tWord p) hBound) rfl rfl
    exact ⟨t, ht, final n (out p), hr, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output (program n bits tWord) (.tag 0)
    k 2 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input (inp p) =
          store (inp p) [] [] := by funext i; cases i <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, initial, cfg, hInit] using hClock p)
  exact ⟨f, hf, hs⟩

/-- At a fixed layout with a supplied local T word, the three verified machine stages
serialize the published native gate field directly from the verifier input. -/
theorem nativeGates_polytime (n bits : ℕ) (tWord : List (RealInstr (width bits)))
    (hT : ∀ g ∈ tWord, g.DistinctWires) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (lam : ℕ) (C : TargetCircuit), C.n = n →
        f (commonInput lam C) =
          encCirc (nativeLayeredWord (compileRealCircuit bits tWord C.circ.flatten)) := by
  obtain ⟨flat, hFlat, hFlatSpec⟩ := CircuitCodeParser.flattenCommonInput_polytime
  obtain ⟨real, hReal, hRealSpec⟩ := realRecords_polytime n bits tWord
  obtain ⟨native, hNative, hNativeSpec⟩ := NativeCircuitEmitter.nativeLayeredWord_polytime
  refine ⟨native ∘ (real ∘ flat), hNative.comp (hReal.comp hFlat), fun lam C hn => ?_⟩
  subst n
  change native (real (flat (commonInput lam C))) = _
  rw [hFlatSpec lam C]
  change native (real (C.circ.flatten.flatMap encInstr)) = _
  rw [hRealSpec C.circ.flatten]
  exact hNativeSpec _ _ (compileRealCircuit_distinct bits tWord hT C.circ.flatten)

/-- At a fixed layout and readout, a single polynomial-time machine emits the entire
compiled target tuple, with its width, gate field, and output wires. -/
theorem targetCode_polytime (n bits : ℕ) (tWord : List (RealInstr (width bits)))
    (hT : ∀ g ∈ tWord, g.DistinctWires) (readout : List (Fin n)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (lam : ℕ) (C : TargetCircuit), C.n = n →
        C.outW.map Fin.val = readout.map Fin.val →
        f (commonInput lam C) =
          tup [unary (ambientWidth C.n bits),
            encCirc (nativeLayeredWord (compileRealCircuit bits tWord C.circ.flatten)),
            wireList (C.outW.map (ambientData C.n bits))] := by
  obtain ⟨g, hg, hs⟩ := nativeGates_polytime n bits tWord hT
  let head := selfDelim (unary (ambientWidth n bits))
  let tail := false :: selfDelim (wireList readout)
  let wrap := StringTransducers.rewriteBits head tail (fun b => [true, b])
  have hw : PolyTimeComputable wrap := StringTransducers.rewriteBits_polytime _ _ _
  refine ⟨wrap ∘ g, hw.comp hg, fun lam C hN hReadout => ?_⟩
  have hWires : wireList (C.outW.map (ambientData C.n bits)) = wireList readout := by
    have hm := congrArg (List.map unary) hReadout
    simpa [wireList, List.map_map, Function.comp_def] using congrArg tup hm
  have hWidth : unary (ambientWidth C.n bits) = unary (ambientWidth n bits) :=
    congrArg (fun k => unary (ambientWidth k bits)) hN
  change wrap (g (commonInput lam C)) = _
  rw [hs lam C hN, hWires, hWidth]
  simp [wrap, head, tail, StringTransducers.rewriteBits, tup, selfDelim, List.append_assoc]

end QSampVerif.FixedLayoutRealSerializer
