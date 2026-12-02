import Definitions.Def_QSampVerif_tup
import Definitions.QSampVerif_BinaryTM2
import Theorems.Thm_QAlgorithms_DeWolf_clocked_tm2_polytime

set_option autoImplicit false

namespace QSampVerif.TranscriptFieldSelector

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2 QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (discardExecution transferExecution)

private inductive Stack where
  | input | index | reversed | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .index, .reversed, .output}
  complete k := by cases k <;> decide

private inductive Label where
  | read | choose | field (capture : Bool) | clear | finish | countPair (second : Bool)
  deriving DecidableEq, Fintype

private def program : Label → Stmt Stack Label
  | .read => onPop .input (fun b => if b then write [(.index, true)] (jump .read) else jump .choose)
      (jump .finish)
  | .choose => onPop .index (fun _ => jump (.field false)) (jump (.field true))
  | .field capture => onPop .input (fun lead => if lead then
      onPop .input (fun b => write (if capture then [(.reversed, b)] else []) (jump (.field capture)))
        (jump .finish)
      else jump (if capture then .clear else .choose)) (jump .finish)
  | .clear => sweep .input (fun _ => []) .clear (jump .finish)
  | .finish => sweep .reversed (fun b => [(.output, b)]) .finish .halt
  | .countPair second => onPop .input (fun lead => if lead then
      onPop .input (fun _ => jump (.countPair second)) .halt
      else write (if second then [(.output, true)] else []) (jump (.countPair (!second)))) .halt

private abbrev Config := Cfg Stack Label
private abbrev Run (a b : Config) (t : ℕ) := EvalsToInTime (TM2.step program) a (some b) t

private def store (input index rev out : Str) : Stacks Stack
  | .input => input
  | .index => index
  | .reversed => rev
  | .output => out

private theorem input_update (input index rev out tail : Str) :
    Function.update (store input index rev out) .input tail = store tail index rev out := by
  funext k
  cases k <;> rfl

private theorem index_update (input index rev out tail : Str) :
    Function.update (store input index rev out) .index tail = store input tail rev out := by
  funext k
  cases k <;> rfl

private def readOne (index tail : Str) :
    Run (cfg .read (store (true :: tail) index [] [])) (cfg .read (store tail (true :: index) [] [])) 1 := by
  apply oneStep
  change some (stepAux (program .read) none _) = _
  rw [program, stepAux_onPop]
  change some (stepAux (write [(.index, true)] (jump Label.read)) (some true)
    (Function.update (store (true :: tail) index [] []) .input tail)) = _
  rw [input_update]
  change some (stepAux (write [(.index, true)] (jump Label.read)) (some true) (store tail index [] [])) = _
  rw [stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> simp [store, deposit]

private def readLast (index tail : Str) :
    Run (cfg .read (store (false :: tail) index [] [])) (cfg .choose (store tail index [] [])) 1 := by
  apply oneStep
  change some (stepAux (program .read) none _) = _
  rw [program, stepAux_onPop]
  change some (stepAux (jump Label.choose) (some false)
    (Function.update (store (false :: tail) index [] []) .input tail)) = _
  rw [input_update]
  change some (stepAux (jump Label.choose) (some false) (store tail index [] [])) = _
  rw [stepAux_jump]

private def readIndex (n : ℕ) (index tail : Str) :
    Run (cfg .read (store (encNat n ++ tail) index [] []))
      (cfg .choose (store tail (List.replicate n true ++ index) [] [])) (n + 1) := by
  induction n generalizing index with
  | zero => exact readLast index tail
  | succ n ih =>
    have h := thenRun (readOne index (encNat n ++ tail)) (ih (true :: index))
    have he : List.replicate n true ++ true :: index = List.replicate (n + 1) true ++ index := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    simpa only [he, Nat.add_comm 1, encNat, List.replicate_succ, List.cons_append] using h

private def selectOne (index tail : Str) :
    Run (cfg .choose (store tail (true :: index) [] [])) (cfg (.field false) (store tail index [] [])) 1 := by
  apply oneStep
  change some (stepAux (program .choose) none _) = _
  rw [program, stepAux_onPop]
  change some (stepAux (jump (Label.field false)) (some true)
    (Function.update (store tail (true :: index) [] []) .index index)) = _
  rw [index_update, stepAux_jump]

private def selectLast (tail : Str) :
    Run (cfg .choose (store tail [] [] [])) (cfg (.field true) (store tail [] [] [])) 1 := by
  apply oneStep
  change some (stepAux (program .choose) none _) = _
  rw [program, stepAux_onPop]
  change some (stepAux (jump (Label.field true)) none (store tail [] [] [])) = _
  rw [stepAux_jump]

private def fieldBit (capture b : Bool) (index tail rev : Str) :
    Run (cfg (.field capture) (store (true :: b :: tail) index rev []))
      (cfg (.field capture) (store tail index (if capture then b :: rev else rev) [])) 1 := by
  apply oneStep
  change some (stepAux (program (.field capture)) none _) = _
  rw [program, stepAux_onPop]
  change some (stepAux (onPop Stack.input (fun bit =>
    write (if capture then [(.reversed, bit)] else []) (jump (Label.field capture))) (jump .finish))
      (some true) (Function.update (store (true :: b :: tail) index rev []) .input (b :: tail))) = _
  rw [input_update, stepAux_onPop]
  change some (stepAux (write (if capture then [(.reversed, b)] else []) (jump (Label.field capture)))
    (some b) (Function.update (store (b :: tail) index rev []) .input tail)) = _
  rw [input_update, stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> cases capture <;> simp [deposit, store]

private def fieldLast (capture : Bool) (index tail rev : Str) :
    Run (cfg (.field capture) (store (false :: tail) index rev []))
      (cfg (if capture then .clear else .choose) (store tail index rev [])) 1 := by
  apply oneStep
  change some (stepAux (program (.field capture)) none _) = _
  rw [program, stepAux_onPop]
  change some (stepAux (jump (if capture then Label.clear else Label.choose)) (some false)
    (Function.update (store (false :: tail) index rev []) .input tail)) = _
  rw [input_update]
  change some (stepAux (jump (if capture then Label.clear else Label.choose)) (some false) (store tail index rev [])) = _
  rw [stepAux_jump]

private def scanField (capture : Bool) (index field suffix rev : Str) :
    Run (cfg (.field capture) (store (selfDelim field ++ suffix) index rev []))
      (cfg (if capture then .clear else .choose) (store suffix index
        (if capture then field.reverse ++ rev else rev) [])) (field.length + 1) := by
  induction field generalizing rev with
  | nil => simpa [selfDelim] using fieldLast capture index suffix rev
  | cons b field ih =>
    have h := thenRun (fieldBit capture b index (selfDelim field ++ suffix) rev) (ih _)
    change Run (cfg (.field capture) (store (true :: b :: selfDelim field ++ suffix) index rev [])) _ _
    cases capture <;> simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1] using h

private theorem fieldLength (field : Str) : (selfDelim field).length = 2 * field.length + 1 := by
  induction field with
  | nil => rfl
  | cons b field ih =>
    change (true :: b :: selfDelim field).length = _
    simp only [List.length_cons, ih]
    omega

private def skipFields (before : List Str) (suffix : Str) :
    Run (cfg .choose (store (tup before ++ suffix) (List.replicate before.length true) [] []))
      (cfg .choose (store suffix [] [] [])) ((tup before).length + before.length) := by
  induction before with
  | nil => exact EvalsToInTime.refl _ _
  | cons first before ih =>
    let tail := tup before ++ suffix
    let rest := List.replicate before.length true
    have hOne := selectOne rest (selfDelim first ++ tail)
    have hField := scanField false rest first tail []
    have h := thenRun (thenRun hOne hField) ih
    have hLen : first.length + 1 ≤ (selfDelim first).length := by
      rw [fieldLength]
      omega
    apply weaken
    · simpa only [List.length_cons, List.replicate_succ, tup, List.flatMap_cons,
        List.append_assoc, tail, rest] using h
    · simp only [List.length_cons, tup, List.flatMap_cons, List.length_append]
      omega

private def final (out : Str) : Config := ⟨none, none, store [] [] [] out⟩

private def finishRun (data rev : Str) :
    Run (cfg .clear (store data [] rev [])) (final rev.reverse) ((data.length + 1) + (rev.length + 1)) := by
  let S := store data [] rev []
  let T := store [] [] rev []
  have hClear := discardExecution program Stack.input Label.clear (jump .finish) rfl S
  rw [show Function.update S .input [] = T from input_update _ _ _ _ _, stepAux_jump] at hClear
  have hOut := transferExecution program Stack.reversed Stack.output Label.finish .halt rfl (by decide) T
  have hStore : Function.update (Function.update T .reversed []) .output
      ((T .reversed).reverse ++ T .output) = store [] [] [] rev.reverse := by
    funext k
    cases k <;> simp [T, store]
  rw [hStore] at hOut
  exact thenRun hClear hOut

private def indexedRun (before : List Str) (field tail : Str) :
    let input := encNat before.length ++ (tup before ++ selfDelim field ++ tail)
    Run (cfg .read (store input [] [] [])) (final field) (4 * (input.length + 1)) := by
  let fields := tup before ++ (selfDelim field ++ tail)
  have hIdx := readIndex before.length [] fields
  simp only [List.append_nil] at hIdx
  have hSkip := skipFields before (selfDelim field ++ tail)
  have hChoose := selectLast (selfDelim field ++ tail)
  have hField := scanField true [] field tail []
  simp only [if_true, List.append_nil] at hField
  have h := thenRun (thenRun (thenRun (thenRun hIdx hSkip) hChoose) hField) (finishRun tail field.reverse)
  rw [List.reverse_reverse] at h
  apply weaken
  · simpa only [fields, List.append_assoc] using h
  · simp only [List.length_append, List.length_reverse, fieldLength]
    have hHeader : (encNat before.length).length = before.length + 1 := by simp [encNat]
    rw [hHeader]
    omega

private theorem polytime_of_runs {I : Type} (start : Label) (inp out : I → Str)
    (runs : ∀ p, Run (cfg start (store (inp p) [] [] [])) (final (out p)) (4 * ((inp p).length + 1))) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ p, f (inp p) = out p := by
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 4) ^ 2, ∃ cf : Config,
        (flip bind (TM2.step program))^[t + 1] (some (cfg start (store (inp p) [] [] []))) = some cf ∧
          cf.l = none ∧ cf.stk .output = out p := by
    let L := (inp p).length
    have hBound : 4 * (L + 1) ≤ (L + 4) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    let h := weaken (runs p) hBound
    have hPos : h.steps ≠ 0 := by
      intro hz
      have hEval := h.evals_in_steps
      rw [hz] at hEval
      have hConfig := Option.some.inj hEval
      cases congrArg Cfg.l hConfig
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have hEval := h.evals_in_steps
    rw [ht] at hEval
    exact ⟨t, by change t ≤ (L + 4) ^ 2; have := h.steps_le_m; omega,
      final (out p), hEval, rfl, rfl⟩
  exact QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output program start
    4 2 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input (inp p) =
          store (inp p) [] [] [] := by funext k; cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cfg, hInit] using hClock p)

/-- Select any position in the unbounded verifier transcript. The prefix encodes
the position in unary, and the machine uses one stack entry per preceding field. -/
theorem extractFieldWithIndex_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (before : List Str) (field tail : Str),
        f (encNat before.length ++ (tup before ++ selfDelim field ++ tail)) = field := by
  let I := List Str × Str × Str
  let inp (p : I) := encNat p.1.length ++ (tup p.1 ++ selfDelim p.2.1 ++ p.2.2)
  let out (p : I) := p.2.1
  obtain ⟨f, hf, h⟩ := polytime_of_runs .read inp out (fun p => indexedRun p.1 p.2.1 p.2.2)
  exact ⟨f, hf, fun before field tail => h (before, field, tail)⟩

private def countBit (second b : Bool) (tail out : Str) :
    Run (cfg (.countPair second) (store (true :: b :: tail) [] [] out))
      (cfg (.countPair second) (store tail [] [] out)) 1 := by
  apply oneStep
  change some (stepAux (program (.countPair second)) none _) = _
  rw [program, stepAux_onPop]
  change some (stepAux (onPop Stack.input (fun _ => jump (Label.countPair second)) .halt) (some true)
    (Function.update (store (true :: b :: tail) [] [] out) .input (b :: tail))) = _
  rw [input_update, stepAux_onPop]
  change some (stepAux (jump (Label.countPair second)) (some b)
    (Function.update (store (b :: tail) [] [] out) .input tail)) = _
  rw [input_update, stepAux_jump]

private def countDelimiter (second : Bool) (tail out : Str) :
    Run (cfg (.countPair second) (store (false :: tail) [] [] out))
      (cfg (.countPair (!second)) (store tail [] [] (if second then true :: out else out))) 1 := by
  apply oneStep
  change some (stepAux (program (.countPair second)) none _) = _
  rw [program, stepAux_onPop]
  change some (stepAux (write (if second then [(.output, true)] else []) (jump (Label.countPair (!second))))
    (some false) (Function.update (store (false :: tail) [] [] out) .input tail)) = _
  rw [input_update, stepAux_write, stepAux_jump]
  congr 2
  funext k
  cases k <;> cases second <;> simp [store, deposit]

private def countField (second : Bool) (field tail out : Str) :
    Run (cfg (.countPair second) (store (selfDelim field ++ tail) [] [] out))
      (cfg (.countPair (!second)) (store tail [] [] (if second then true :: out else out))) (field.length + 1) := by
  induction field with
  | nil => exact countDelimiter second tail out
  | cons b field ih =>
    change Run (cfg (.countPair second) (store (true :: b :: selfDelim field ++ tail) [] [] out)) _ _
    simpa only [List.length_cons, List.cons_append, Nat.add_comm 1] using
      thenRun (countBit second b (selfDelim field ++ tail) out) ih

private def countPairs (pairs : List (Str × Str)) (out : Str) :
    let fields := tup (pairs.flatMap fun p => [p.1, p.2])
    Run (cfg (.countPair false) (store fields [] [] out)) (final (unary pairs.length ++ out)) (fields.length + 1) := by
  induction pairs generalizing out with
  | nil =>
    apply oneStep
    change some (stepAux (program (.countPair false)) none (store [] [] [] out)) = some (final out)
    rw [program, stepAux_onPop]
    rfl
  | cons p pairs ih =>
    let rest := tup (pairs.flatMap fun p => [p.1, p.2])
    have hFirst := countField false p.1 (selfDelim p.2 ++ rest) out
    have hSecond := countField true p.2 rest out
    have h := thenRun (thenRun hFirst hSecond) (ih (true :: out))
    apply weaken
    · have hOut : unary pairs.length ++ true :: out = unary (pairs.length + 1) ++ out := by
        rw [unary, unary, List.replicate_succ', List.append_assoc]
        rfl
      simpa only [rest, tup, List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
        List.append_assoc, List.length_cons, ← hOut] using h
    · simp only [tup, List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
        List.length_append, fieldLength]
      omega

/-- Count all complete message/reply pairs in the self-delimited encoding. -/
theorem countTuplePairs_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ pairs : List (Str × Str),
      f (tup (pairs.flatMap fun p => [p.1, p.2])) = unary pairs.length := by
  apply polytime_of_runs (.countPair false)
    (fun pairs : List (Str × Str) => tup (pairs.flatMap fun p => [p.1, p.2])) (fun pairs => unary pairs.length)
  intro pairs
  have h := countPairs pairs []
  simp only [List.append_nil] at h
  exact weaken h (by omega)

end QSampVerif.TranscriptFieldSelector
