import Definitions.Def_QSampVerif_tup
import Definitions.QSampVerif_BinaryTM2
import Theorems.Thm_QAlgorithms_DeWolf_clocked_tm2_polytime

set_option autoImplicit false

namespace QSampVerif.TupleFieldEmitter

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (discardExecution transferExecution)

private inductive Stack where
  | input | reversed | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .reversed, .output}
  complete k := by cases k <;> decide

private inductive Label (index : ℕ) where
  | readIndex (soFar : Fin (index + 1))
  | scan (remaining : Fin (index + 1))
  | clear | finish
  deriving DecidableEq, Fintype

private def decrease {index : ℕ} (remaining : Fin (index + 1)) : Fin (index + 1) :=
  ⟨remaining.val - 1, by have := remaining.isLt; omega⟩

private def fieldWrites {index : ℕ} (remaining : Fin (index + 1)) (b : Bool) :
    List (Stack × Bool) :=
  if remaining.val = 0 then [(.reversed, b)] else []

private def atDelimiter {index : ℕ} (remaining : Fin (index + 1)) : Label index :=
  if remaining.val = 0 then .clear else .scan (decrease remaining)

private def advance {index : ℕ} (r : Fin (index + 1)) : Fin (index + 1) := Fin.ofNat _ (r.val + 1)

private def program {index : ℕ} : Label index → Stmt Stack (Label index)
  | .readIndex r => countUnary .input Label.readIndex advance (fun i => jump (.scan i))
      (fun _ => jump .finish) r
  | .scan r => onPop .input (fun lead => if lead then
      onPop .input (fun b => write (fieldWrites r b) (jump (.scan r))) (jump .finish)
      else jump (atDelimiter r)) (jump .finish)
  | .clear => sweep .input (fun _ => []) .clear (jump .finish)
  | .finish => sweep .reversed (fun b => [(.output, b)]) .finish .halt

private abbrev Config (index : ℕ) := Cfg Stack (Label index)
private abbrev Run {index : ℕ} (a b : Config index) (t : ℕ) :=
  EvalsToInTime (TM2.step program) a (some b) t

private def store (input rev out : Str) : Stacks Stack
  | .input => input
  | .reversed => rev
  | .output => out

private theorem input_update (input rev out tail : Str) :
    Function.update (store input rev out) .input tail = store tail rev out := by
  funext k
  cases k <;> rfl

private def readBit {index : ℕ} (r : Fin (index + 1)) (b : Bool) (tail rev : Str) :
    Run (cfg (.scan r) (store (true :: b :: tail) rev []))
      (cfg (.scan r) (store tail (if r.val = 0 then b :: rev else rev) [])) 1 := by
  apply oneStep
  change some (stepAux (program (.scan r)) none _) = _
  rw [program, stepAux_onPop]
  change some (stepAux (onPop Stack.input (fun b =>
    write (fieldWrites r b) (jump (Label.scan r))) (jump (Label.finish : Label index))) (some true)
    (Function.update (store (true :: b :: tail) rev []) .input (b :: tail))) = _
  rw [input_update, stepAux_onPop]
  change some (stepAux (write (fieldWrites r b) (jump (Label.scan r))) (some b)
    (Function.update (store (b :: tail) rev []) .input tail)) = _
  rw [input_update, stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> by_cases h : r.val = 0 <;> simp [fieldWrites, h, deposit, store]

private def readDelimiter {index : ℕ} (r : Fin (index + 1)) (tail rev : Str) :
    Run (cfg (.scan r) (store (false :: tail) rev []))
      (cfg (atDelimiter r) (store tail rev [])) 1 := by
  apply oneStep
  change some (stepAux (program (.scan r)) none _) = _
  rw [program, stepAux_onPop]
  change some (stepAux (jump (atDelimiter r)) (some false)
    (Function.update (store (false :: tail) rev []) .input tail)) = _
  rw [input_update, stepAux_jump]

private def readField {index : ℕ} (r : Fin (index + 1)) (field tail rev : Str) :
    Run (cfg (.scan r) (store (selfDelim field ++ tail) rev []))
      (cfg (atDelimiter r) (store tail (if r.val = 0 then field.reverse ++ rev else rev) []))
      (field.length + 1) := by
  induction field generalizing rev with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, List.reverse_nil, List.nil_append, ite_self]
    exact readDelimiter r tail rev
  | cons b field ih =>
    change Run (cfg (.scan r) (store (true :: b :: selfDelim field ++ tail) rev [])) _ _
    have h := thenRun (readBit r b (selfDelim field ++ tail) rev) (ih _)
    by_cases hr : r.val = 0
    · simpa [hr, List.reverse_cons, List.append_assoc, Nat.add_comm 1] using h
    · simpa [hr, Nat.add_comm 1] using h

private theorem selfDelim_length (field : Str) : (selfDelim field).length = 2 * field.length + 1 := by
  induction field with
  | nil => rfl
  | cons b field ih =>
    change (true :: b :: selfDelim field).length = _
    simp only [List.length_cons, ih]
    omega

private def skipFields {index : ℕ} (before : List Str) (hIndex : before.length ≤ index) (tail : Str) :
    Run (index := index)
      (cfg (.scan ⟨before.length, Nat.lt_succ_of_le hIndex⟩) (store (tup before ++ tail) [] []))
      (cfg (.scan 0) (store tail [] [])) (tup before).length := by
  induction before with
  | nil => exact EvalsToInTime.refl _ _
  | cons field before ih =>
    let r : Fin (index + 1) := ⟨(field :: before).length, Nat.lt_succ_of_le hIndex⟩
    have hr : r.val ≠ 0 := by simp [r]
    have hPred : decrease r = ⟨before.length, by simp at hIndex; omega⟩ := by
      apply Fin.ext
      simp [r, decrease]
    have hFirst := readField r field (tup before ++ tail) []
    simp only [hr, if_false, atDelimiter, hPred] at hFirst
    have hTail := ih (by simp at hIndex; omega)
    have h := thenRun hFirst hTail
    simp only [tup, List.flatMap_cons, List.append_assoc, List.length_append, selfDelim_length]
    change Run (cfg (.scan r) (store (selfDelim field ++ ((before.flatMap selfDelim) ++ tail)) [] []))
      (cfg (.scan 0) (store tail [] [])) _
    exact weaken h (by unfold tup; omega)

private def final (index : ℕ) (out : Str) : Config index := ⟨none, none, store [] [] out⟩

private def finishRun (index : ℕ) (data rev : Str) :
    Run (cfg (Label.clear : Label index) (store data rev [])) (final index rev.reverse)
      ((data.length + 1) + (rev.length + 1)) := by
  let S := store data rev []
  let T := store [] rev []
  have hClear := discardExecution program Stack.input (Label.clear : Label index) (jump .finish) rfl S
  rw [show Function.update S .input [] = T from input_update _ _ _ _, stepAux_jump] at hClear
  have hOut := transferExecution program Stack.reversed Stack.output (Label.finish : Label index)
    .halt rfl (by decide) T
  have hStore : Function.update (Function.update T .reversed []) .output
      ((T .reversed).reverse ++ T .output) = store [] [] rev.reverse := by
    funext k
    cases k <;> simp [T, store]
  rw [hStore] at hOut
  exact thenRun hClear hOut

private def initial (index : ℕ) (input : Str) : Config index :=
  cfg (.scan ⟨index, Nat.lt_succ_self _⟩) (store input [] [])

private def extractAtRun (index : ℕ) (before : List Str) (hIndex : before.length ≤ index)
    (field tail : Str) :
    let input := tup before ++ selfDelim field ++ tail
    Run (cfg (.scan ⟨before.length, Nat.lt_succ_of_le hIndex⟩) (store input [] []))
      (final index field) (3 * (input.length + 1)) := by
  let input := tup before ++ selfDelim field ++ tail
  have hBefore := skipFields (index := index) before hIndex (selfDelim field ++ tail)
  have hStart : Run (cfg (.scan ⟨before.length, Nat.lt_succ_of_le hIndex⟩) (store input [] []))
      (cfg (.scan 0) (store (selfDelim field ++ tail) [] [])) (tup before).length := by
    simpa only [input, List.append_assoc] using hBefore
  have hField := readField (0 : Fin (index + 1)) field tail []
  have hField' : Run (index := index) (cfg (.scan 0) (store (selfDelim field ++ tail) [] []))
      (cfg .clear (store tail field.reverse [])) (field.length + 1) := by
    simpa [atDelimiter] using hField
  have h := thenRun (thenRun hStart hField') (finishRun index tail field.reverse)
  rw [List.reverse_reverse] at h
  apply weaken h
  simp only [List.length_reverse, List.length_append, selfDelim_length]
  omega

private def extractRun (index : ℕ) (before : List Str) (hIndex : before.length = index)
    (field tail : Str) :
    let input := tup before ++ selfDelim field ++ tail
    Run (initial index input) (final index field) (3 * (input.length + 1)) := by
  simpa [initial, hIndex] using extractAtRun index before hIndex.le field tail

private theorem iterate_advance {index : ℕ} (n : ℕ) (h : n ≤ index) :
    (advance^[n] (0 : Fin (index + 1))) = ⟨n, Nat.lt_succ_of_le h⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    apply Fin.ext
    change (n + 1) % (index + 1) = n + 1
    exact Nat.mod_eq_of_lt (by omega)

private def readIndexRun (index n : ℕ) (hN : n ≤ index) (input : Str) :
    Run (cfg (.readIndex (0 : Fin (index + 1))) (store (encNat n ++ input) [] []))
      (cfg (.scan ⟨n, Nat.lt_succ_of_le hN⟩) (store input [] [])) (n + 1) := by
  let S := store (encNat n ++ input) [] []
  have h := countUnaryExecution program Stack.input (Label.readIndex (index := index)) advance
    (fun i => jump (.scan i)) (fun _ => jump .finish) (fun _ => rfl) 0 S n input (by simp [S, store, encNat])
  rwa [iterate_advance n hN, stepAux_jump, input_update] at h

private def indexedRun (index : ℕ) (before : List Str) (hIndex : before.length ≤ index) (field tail : Str) :
    let fields := tup before ++ selfDelim field ++ tail
    let input := encNat before.length ++ fields
    Run (cfg (.readIndex (0 : Fin (index + 1))) (store input [] []))
      (final index field) (4 * (input.length + 1)) := by
  let fields := tup before ++ selfDelim field ++ tail
  have h := thenRun (readIndexRun index before.length hIndex fields) (extractAtRun index before hIndex field tail)
  apply weaken h
  have hHeader : (encNat before.length).length = before.length + 1 := by simp [encNat]
  simp only [List.length_append, hHeader]
  omega

private theorem clockRun {index : ℕ} {a b : Config index} {cap : ℕ} (h : Run a b cap)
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

/-- A fixed tuple position can be extracted in polynomial time without decoding its payload. -/
theorem extractField_polytime (index : ℕ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (before : List Str), before.length = index → ∀ (field tail : Str),
        f (tup before ++ selfDelim field ++ tail) = field := by
  let I := {before : List Str // before.length = index} × Str × Str
  let inp (p : I) := tup p.1.val ++ selfDelim p.2.1 ++ p.2.2
  let out (p : I) := p.2.1
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 3) ^ 2, ∃ cf : Config index,
        (flip bind (TM2.step program))^[t + 1] (some (initial index (inp p))) = some cf ∧
          cf.l = none ∧ cf.stk .output = out p := by
    let L := (inp p).length
    have hBound : 3 * (L + 1) ≤ (L + 3) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h := extractRun index p.1.val p.1.property p.2.1 p.2.2
    obtain ⟨t, ht, hr⟩ := clockRun (weaken h hBound) rfl rfl
    exact ⟨t, ht, final index (out p), hr, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output program (.scan ⟨index, Nat.lt_succ_self _⟩)
    3 2 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input (inp p) =
          store (inp p) [] [] := by funext k; cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, initial, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun before h field tail => hs (⟨before, h⟩, field, tail)⟩

/-- Read a unary index bounded by a fixed maximum and select that tuple field. -/
theorem extractFieldWithIndex_polytime (bound : ℕ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (before : List Str), before.length ≤ bound → ∀ (field tail : Str),
        f (encNat before.length ++ (tup before ++ selfDelim field ++ tail)) = field := by
  let I := {before : List Str // before.length ≤ bound} × Str × Str
  let inp (p : I) := encNat p.1.val.length ++ (tup p.1.val ++ selfDelim p.2.1 ++ p.2.2)
  let out (p : I) := p.2.1
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 4) ^ 2, ∃ cf : Config bound,
        (flip bind (TM2.step program))^[t + 1]
          (some (cfg (.readIndex 0) (store (inp p) [] []))) = some cf ∧
          cf.l = none ∧ cf.stk .output = out p := by
    let L := (inp p).length
    have hBound : 4 * (L + 1) ≤ (L + 4) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h := indexedRun bound p.1.val p.1.property p.2.1 p.2.2
    obtain ⟨t, ht, hr⟩ := clockRun (weaken h hBound) rfl rfl
    exact ⟨t, ht, final bound (out p), hr, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output program (.readIndex (0 : Fin (bound + 1)))
    4 2 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input (inp p) =
          store (inp p) [] [] := by funext k; cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun before h field tail => hs (⟨before, h⟩, field, tail)⟩

end QSampVerif.TupleFieldEmitter
