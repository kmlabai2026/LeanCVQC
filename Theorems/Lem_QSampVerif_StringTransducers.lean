import Definitions.Def_QSampVerif_tup
import Definitions.QSampVerif_BinaryTM2
import Theorems.Lem_QSampVerif_StackMachineComposition

set_option autoImplicit false

namespace QSampVerif.StringTransducers

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution)

/-- Add fixed framing and replace each input bit by a fixed word. -/
def rewriteBits (header trailer : Str) (writeBit : Bool → Str) (input : Str) : Str :=
  header ++ input.flatMap writeBit ++ trailer

/-- Concatenate the fully read bits from a stream of self-delimiting fields. -/
def unpackTuple : Str → Str
  | [] => []
  | false :: rest => unpackTuple rest
  | true :: b :: rest => b :: unpackTuple rest
  | [true] => []

private theorem unpackTuple_append (field tail : Str) :
    unpackTuple (selfDelim field ++ tail) = field ++ unpackTuple tail := by
  induction field with
  | nil => rfl
  | cons bit field ih =>
    change bit :: unpackTuple (selfDelim field ++ tail) = _
    rw [ih]
    rfl

theorem unpackTuple_tup (fields : List Str) :
    unpackTuple (tup fields) = fields.flatten := by
  induction fields with
  | nil => rfl
  | cons field fields ih =>
    change unpackTuple (selfDelim field ++ tup fields) = field ++ fields.flatten
    rw [unpackTuple_append, ih]

private theorem unpackTuple_length (inWord : Str) : (unpackTuple inWord).length ≤ inWord.length := by
  induction inWord using List.twoStepInduction with
  | nil => simp [unpackTuple]
  | singleton x => cases x <;> simp [unpackTuple]
  | cons_cons x y xs ih ih₂ =>
    cases x <;> simp only [unpackTuple, List.length_cons]
    · have h := ih₂ y
      simp only [List.length_cons] at h
      omega
    · omega

private inductive Stack where
  | input | rev | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .rev, .output}
  complete k := by cases k <;> decide

private inductive Label where
  | start | scan | unpack | finish
  deriving DecidableEq

private instance : Fintype Label where
  elems := {.start, .scan, .unpack, .finish}
  complete l := by cases l <;> decide

private def writes (word : Str) : List (Stack × Bool) := word.map fun b => (.rev, b)

private def program (header trailer : Str) (writeBit : Bool → Str) : Label → Stmt Stack Label
  | .start => write (writes header) (jump .scan)
  | .scan => sweep .input (fun b => writes (writeBit b)) .scan (write (writes trailer) (jump .finish))
  | .unpack => onPop .input (fun lead =>
      if lead then onPop .input (fun b => write [(.rev, b)] (jump .unpack)) (jump .finish)
      else jump .unpack) (jump .finish)
  | .finish => sweep .rev (fun b => [(.output, b)]) .finish .halt

private abbrev Config := Cfg Stack Label
private abbrev Run (prog : Label → Stmt Stack Label) (a b : Config) (t : ℕ) :=
  EvalsToInTime (TM2.step prog) a (some b) t

private def store (input rev out : Str) : Stacks Stack
  | .input => input
  | .rev => rev
  | .output => out

private def final (out : Str) : Config := ⟨none, none, store [] [] out⟩

private theorem update_input (input rev out new : Str) :
    Function.update (store input rev out) .input new = store new rev out := by
  funext k
  cases k <;> rfl

private theorem deposit_writes (word input rev out : Str) :
    deposit (writes word) (store input rev out) = store input (word.reverse ++ rev) out := by
  funext k
  rw [deposit_apply]
  cases k <;> simp [writes, store, List.filterMap_map]

private def finishRun (header trailer : Str) (writeBit : Bool → Str) (rev : Str) :
    Run (program header trailer writeBit) (cfg .finish (store [] rev [])) (final rev.reverse)
      (rev.length + 1) := by
  let S := store [] rev []
  have h := transferExecution (program header trailer writeBit) Stack.rev Stack.output .finish
    .halt rfl (by decide) S
  have hSt : Function.update (Function.update S .rev []) .output
      ((S .rev).reverse ++ S .output) = store [] [] rev.reverse := by
    funext k
    cases k <;> simp [S, store]
  rwa [hSt] at h

private theorem rewriteCopies (input header : Str) (writeBit : Bool → Str) :
    deposit (input.flatMap fun bit => writes (writeBit bit))
        (Function.update (store input header.reverse []) .input []) =
      store [] ((input.flatMap writeBit).reverse ++ header.reverse) [] := by
  have hWrites : (input.flatMap fun bit => writes (writeBit bit)) = writes (input.flatMap writeBit) := by
    unfold writes
    rw [List.map_flatMap]
  rw [hWrites]
  have hSt : Function.update (store input header.reverse []) .input [] = store [] header.reverse [] :=
    funext fun k => by cases k <;> rfl
  rw [hSt, deposit_writes]

private theorem rewrittenLength (writeBit : Bool → Str) (l : Str) :
    (l.flatMap writeBit).length ≤ l.length * max (writeBit false).length (writeBit true).length := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    have h : (writeBit b).length ≤ max (writeBit false).length (writeBit true).length := by
      cases b
      · exact le_max_left _ _
      · exact le_max_right _ _
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private def rewriteRun (header trailer : Str) (writeBit : Bool → Str) (input : Str) :
    Run (program header trailer writeBit) (cfg .start (store input [] []))
      (final (rewriteBits header trailer writeBit input))
      ((header.length + trailer.length + 3 + max (writeBit false).length (writeBit true).length) *
        (input.length + 1)) := by
  let prog := program header trailer writeBit
  let S := store input header.reverse []
  let word := rewriteBits header trailer writeBit input
  have hStart : Run prog (cfg .start (store input [] [])) (cfg .scan S) 1 := by
    apply oneStep
    change some (stepAux (write (writes header) (jump Label.scan)) none _) = _
    rw [stepAux_write, stepAux_jump, deposit_writes]
    simp [S]
  have hRead := sweepExecution prog Stack.input (fun bit => writes (writeBit bit)) .scan
    (write (writes trailer) (jump .finish)) rfl (by
      intro bit letter hLetter
      obtain ⟨value, _, rfl⟩ := List.mem_map.mp hLetter
      change Stack.rev ≠ Stack.input
      decide) S
  change Run prog (cfg .scan S) (stepAux (write (writes trailer) (jump .finish)) none
    (deposit (input.flatMap fun bit => writes (writeBit bit)) (Function.update S .input [])))
    (input.length + 1) at hRead
  rw [show S = store input header.reverse [] from rfl,
    rewriteCopies input header writeBit, stepAux_write, stepAux_jump, deposit_writes] at hRead
  have hStore : store [] (trailer.reverse ++ ((input.flatMap writeBit).reverse ++ header.reverse)) [] =
      store [] word.reverse [] := by
    simp [word, rewriteBits, List.reverse_append, List.append_assoc]
  rw [hStore] at hRead
  have hRun := thenRun (thenRun hStart hRead) (finishRun header trailer writeBit word.reverse)
  rw [List.reverse_reverse] at hRun
  apply weaken hRun
  have hBound := rewrittenLength writeBit input
  let n := input.length
  let m := max (writeBit false).length (writeBit true).length
  let c := header.length + trailer.length + 3
  have hCoeff : 1 + m ≤ c + m := by dsimp [c]; omega
  simp only [word, rewriteBits, List.length_reverse, List.length_append]
  change _ ≤ (c + m) * (n + 1)
  calc
    _ ≤ n + c + n * m := by dsimp [n, m, c]; omega
    _ = (1 + m) * n + c := by ring
    _ ≤ (c + m) * (n + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add (Nat.mul_le_mul_right n hCoeff) (Nat.le_add_right _ _)

private theorem step_unpack (input rev : Str) :
    TM2.step (program [] [] (fun _ => [])) (cfg .unpack (store input rev [])) =
      some (match input with
        | [] | [true] => cfg .finish (store [] rev [])
        | false :: rest => cfg .unpack (store rest rev [])
        | true :: bit :: rest => cfg .unpack (store rest (bit :: rev) [])) := by
  change some (stepAux (program [] [] (fun _ => []) .unpack) none _) = _
  rw [program, stepAux_onPop]
  cases input with
  | nil => rfl
  | cons bit rest =>
    cases bit with
    | false =>
      change some (stepAux (jump Label.unpack) (some false)
        (Function.update (store (false :: rest) rev []) .input rest)) = _
      rw [update_input, stepAux_jump]
    | true =>
      change some (stepAux (onPop Stack.input
        (fun b => write [(.rev, b)] (jump Label.unpack)) (jump Label.finish)) (some true)
        (Function.update (store (true :: rest) rev []) .input rest)) = _
      rw [update_input, stepAux_onPop]
      cases rest with
      | nil => rfl
      | cons val tail =>
        change some (stepAux (write (writes [val]) (jump Label.unpack)) (some val)
          (Function.update (store (val :: tail) rev []) .input tail)) = _
        rw [update_input, stepAux_write, stepAux_jump, deposit_writes]
        rfl

private def unpackRun (input rev : Str) :
    Run (program [] [] (fun _ => [])) (cfg .unpack (store input rev []))
      (cfg .finish (store [] ((unpackTuple input).reverse ++ rev) [])) (input.length + 1) := by
  induction input using List.twoStepInduction generalizing rev with
  | nil =>
    apply oneStep
    rw [step_unpack]
    rfl
  | singleton bit =>
    have h : Run (program [] [] (fun _ => [])) (cfg .unpack (store [bit] rev []))
        (cfg .finish (store [] rev [])) 2 := by
      cases bit
      · have h₁ : Run (program [] [] (fun _ => [])) (cfg .unpack (store [false] rev []))
            (cfg .unpack (store [] rev [])) 1 := oneStep (step_unpack [false] rev)
        exact thenRun h₁ (oneStep (step_unpack [] rev))
      · exact weaken (oneStep (step_unpack [true] rev)) (by decide)
    cases bit <;> exact h
  | cons_cons lead bit rest ih ih₁ =>
    cases lead
    · have hStep : Run (program [] [] (fun _ => [])) (cfg .unpack (store (false :: bit :: rest) rev []))
          (cfg .unpack (store (bit :: rest) rev [])) 1 :=
        oneStep (step_unpack (false :: bit :: rest) rev)
      have h := thenRun hStep (ih₁ bit rev)
      simp only [unpackTuple, List.length_cons]
      exact weaken h (by simp only [List.length_cons]; omega)
    · have hStep : Run (program [] [] (fun _ => [])) (cfg .unpack (store (true :: bit :: rest) rev []))
          (cfg .unpack (store rest (bit :: rev) [])) 1 := oneStep (step_unpack (true :: bit :: rest) rev)
      have h := thenRun hStep (ih (bit :: rev))
      simp only [unpackTuple, List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      exact weaken h (by omega)

private def machine (label : Label) (header trailer : Str) (writeBit : Bool → Str) : FinTM2 where
  K := Stack
  Γ _ := Bool
  k₀ := .input
  k₁ := .output
  Λ := Label
  main := label
  σ := Option Bool
  initialState := none
  m := program header trailer writeBit

private theorem init_machine (label : Label) (header trailer : Str) (writeBit : Bool → Str) (input : Str) :
    initList (machine label header trailer writeBit) input = cfg label (store input [] []) := by
  change (⟨some label, none, (initList (machine label header trailer writeBit) input).stk⟩ : Config) =
    ⟨some label, none, store input [] []⟩
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_machine (label : Label) (header trailer : Str) (writeBit : Bool → Str) (out : Str) :
    haltList (machine label header trailer writeBit) out = final out := by
  change (⟨none, none, (haltList (machine label header trailer writeBit) out).stk⟩ : Config) =
    ⟨none, none, store [] [] out⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Fixed framing and per-bit rewriting are linear-time string operations. -/
theorem rewriteBits_polytime (header trailer : Str) (writeBit : Bool → Str) :
    PolyTimeComputable (rewriteBits header trailer writeBit) := by
  let C := header.length + trailer.length + 3 + max (writeBit false).length (writeBit true).length
  refine ⟨{ tm := machine .start header trailer writeBit
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.C C * (Polynomial.X + 1)
            outputsFun := ?_ }⟩
  intro input
  change Run (program header trailer writeBit) (initList (machine .start header trailer writeBit) (input.map id))
    (haltList (machine .start header trailer writeBit) ((rewriteBits header trailer writeBit input).map id))
    ((Polynomial.C C * (Polynomial.X + 1)).eval input.length)
  simpa [id, init_machine, halt_machine, C] using rewriteRun header trailer writeBit input

theorem prepend_polytime (header : Str) : PolyTimeComputable (fun w => header ++ w) := by
  have h : rewriteBits header [] (fun b => [b]) = fun w => header ++ w := by
    funext w
    simp [rewriteBits]
  rw [← h]
  exact rewriteBits_polytime _ _ _

theorem selfDelim_polytime : PolyTimeComputable selfDelim := by
  have h : rewriteBits [] [false] (fun b => [true, b]) = selfDelim := rfl
  rw [← h]
  exact rewriteBits_polytime _ _ _

/-- A linear-time string map concatenates the fields of any encoded tuple. -/
theorem unpackTuple_polytime : PolyTimeComputable unpackTuple := by
  refine ⟨{ tm := machine .unpack [] [] (fun _ => [])
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * (Polynomial.X + 1)
            outputsFun := ?_ }⟩
  intro input
  change Run (program [] [] (fun _ => [])) (initList (machine .unpack [] [] (fun _ => [])) (input.map id))
    (haltList (machine .unpack [] [] (fun _ => [])) ((unpackTuple input).map id))
    ((2 * (Polynomial.X + 1) : Polynomial ℕ).eval input.length)
  have hRead := unpackRun input []
  simp only [List.append_nil] at hRead
  have hRun := thenRun hRead (finishRun [] [] (fun _ => []) (unpackTuple input).reverse)
  rw [List.reverse_reverse] at hRun
  have hLen := unpackTuple_length input
  have h := weaken hRun (show _ ≤ 2 * (input.length + 1) from by
    simp only [List.length_reverse]
    omega)
  simpa [id, init_machine, halt_machine] using h

end QSampVerif.StringTransducers

namespace QAlgorithms.Complexity

/-- Concatenate the outputs of two polynomial-time functions on the same input. -/
theorem PolyTimeComputable.append {f g : Str → Str} (hF : PolyTimeComputable f)
    (hG : PolyTimeComputable g) : PolyTimeComputable (fun w => f w ++ g w) := by
  open QSampVerif QSampVerif.StringTransducers in
  have h : unpackTuple ∘ (fun w => tup [f w, g w]) = fun w => f w ++ g w := by
    funext w
    simp [unpackTuple_tup]
  rw [← h]
  exact QSampVerif.StringTransducers.unpackTuple_polytime.comp (hF.tup2 hG)

end QAlgorithms.Complexity
