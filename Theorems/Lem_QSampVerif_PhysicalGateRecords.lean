import Theorems.Lem_QSampVerif_PhysicalGateTags
import Theorems.Lem_QSampVerif_QFHEEncodingBounds

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.PhysicalEmitter

open QAlgorithms.Complexity StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution)

private inductive Stack where
  | input | reversed | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input,.reversed,.output}
  complete k := by cases k <;> decide

private inductive Label where
  | tag | field (remaining : Fin 3) | finish
  deriving DecidableEq, Fintype

private def frameBody (s : Str) : Str := s.flatMap fun b => [true,b]

private def writes (s : Str) : List (Stack × Bool) := s.map fun b => (.reversed,b)

private def afterField (remaining : Fin 3) : Label :=
  if h : 0 < remaining.val then .field ⟨remaining.val-1,by omega⟩ else .tag

private def terminator (remaining : Fin 3) : Str :=
  [true,false] ++ if remaining.val = 0 then [false] else []

private def program : Label → Stmt Stack Label
  | .tag => onPop .input (fun b => write (writes [true,b]) (jump (.field (if b then 2 else 0)))) (jump .finish)
  | .field remaining => scanUnary .input (writes [true,true]) (.field remaining)
      (write (writes (terminator remaining)) (jump (afterField remaining)))
  | .finish => sweep .reversed (fun b => [(.output,b)]) .finish .halt

private abbrev Config := Cfg Stack Label
private abbrev Run (a b : Config) (n : ℕ) := EvalsToInTime (TM2.step program) a (some b) n

private def store (input rev out : Str) : Stacks Stack
  | .input => input
  | .reversed => rev
  | .output => out

private def live (l : Label) (input rev : Str) : Config := cfg l (store input rev [])
private def final (out : Str) : Config := ⟨none,none,store [] [] out⟩

private theorem deposit_writes (s input out : Str) :
    deposit (writes s) (store input out []) = store input (s.reverse ++ out) [] := by
  induction s generalizing out with
  | nil => rfl
  | cons b s ih =>
    have h : Function.update (store input out []) Stack.reversed (b::out) = store input (b::out) [] := by
      funext k
      cases k <;> rfl
    change deposit (writes s) (Function.update (store input out []) Stack.reversed (b::out)) = _
    rw [h,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

private theorem repeatedWrites (n : ℕ) :
    (List.replicate n (writes [true,true])).flatten = writes (frameBody (unary n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [List.replicate_succ,List.flatten_cons,unary,frameBody,List.flatMap_cons,
      writes,List.map_append,List.map_cons,List.map_nil] using
      congrArg (fun ws => writes [true,true] ++ ws) ih

private def tagRun (tag : Bool) (input out : Str) :
    Run (live .tag (tag::input) out) (live (.field (if tag then 2 else 0)) input (tag::true::out)) 1 := by
  apply oneStep
  change some (stepAux (program .tag) none (store (tag::input) out [])) = _
  rw [program,stepAux_onPop]
  change some (stepAux (write (writes [true,tag]) (jump (Label.field (if tag then 2 else 0)))) (some tag)
    (Function.update (store (tag::input) out []) .input input)) = _
  have h : Function.update (store (tag::input) out []) .input input = store input out [] := by
    funext k
    cases k <;> rfl
  rw [h,stepAux_write,stepAux_jump,deposit_writes]
  rfl

private def fieldRun (remaining : Fin 3) (index : ℕ) (input out : Str) :
    Run (live (.field remaining) (encNat index++input) out)
      (live (afterField remaining) input
        (((frameBody (encNat index)) ++ (if remaining.val = 0 then [false] else [])).reverse ++ out)) (index+1) := by
  let S := store (encNat index++input) out []
  have h := scanUnaryExecution program Stack.input (writes [true,true]) (.field remaining)
    (write (writes (terminator remaining)) (jump (afterField remaining))) rfl (by simp [writes]) S index input
    (by simp [S,store,encNat])
  have hInput : Function.update S .input input = store input out [] := by
    funext k
    cases k <;> rfl
  rw [hInput,repeatedWrites,deposit_writes,stepAux_write,stepAux_jump,deposit_writes] at h
  simpa [live,S,encNat,unary,terminator,frameBody,List.flatMap_append,List.reverse_append,List.append_assoc] using h

private def gateRun {n : ℕ} (g : RealInstr n) (input out : Str) :
    Run (live .tag (encodeGate g++input) out) (live .tag input ((selfDelim (encodeGate g)).reverse++out))
      (encodeGate g).length := by
  have h0 : afterField (0 : Fin 3) = .tag := by decide
  have h1 : afterField (1 : Fin 3) = .field 0 := by decide
  have h2 : afterField (2 : Fin 3) = .field 1 := by decide
  cases g with
  | h i =>
    have hA := fieldRun 0 i.val input (false::true::out)
    rw [h0] at hA
    have h := thenRun (tagRun false (encNat i.val++input) out) hA
    simpa [encodeGate,encNat,selfDelim,frameBody,List.flatMap_cons,List.reverse_append,List.append_assoc,Nat.add_comm] using h
  | ccz i j k =>
    have hTag := tagRun true (encNat i.val++(encNat j.val++(encNat k.val++input))) out
    have hA := fieldRun 2 i.val (encNat j.val++(encNat k.val++input)) (true::true::out)
    rw [h2] at hA
    have hB := fieldRun 1 j.val (encNat k.val++input) ((frameBody (encNat i.val)).reverse++true::true::out)
    rw [h1] at hB
    have hC := fieldRun 0 k.val input
      ((frameBody (encNat j.val)).reverse++((frameBody (encNat i.val)).reverse++true::true::out))
    rw [h0] at hC
    have h2Zero : (2 : Fin 3).val ≠ 0 := by decide
    have h1Zero : (1 : Fin 3).val ≠ 0 := by decide
    simp only [if_neg h2Zero,if_neg h1Zero,List.append_nil] at hA hB
    have h := thenRun (thenRun (thenRun hTag hA) hB) hC
    have hLen : 1+(i.val+1)+(j.val+1)+(k.val+1) = (encodeGate (.ccz i j k)).length := by
      simp [encodeGate,encNat]
      omega
    rw [hLen] at h
    simpa [encodeGate,frameBody,selfDelim,List.flatMap_cons,List.flatMap_append,List.reverse_append,List.append_assoc] using h

private def wordRun {n : ℕ} (word : List (RealInstr n)) (out : Str) :
    Run (live .tag (encodeWord word) out) (live .tag [] ((tup (word.map encodeGate)).reverse++out))
      (encodeWord word).length := by
  induction word generalizing out with
  | nil => exact EvalsToInTime.refl _ _
  | cons g rest ih =>
    have h := thenRun (gateRun g (encodeWord rest) out) (ih ((selfDelim (encodeGate g)).reverse++out))
    simpa only [encodeWord,tup,List.flatMap_cons,List.map_cons,List.reverse_append,List.append_assoc,
      List.length_append] using h

private def finishRun (out : Str) : Run (live .finish [] out.reverse) (final out) (out.length+1) := by
  let S := store [] out.reverse []
  have h := transferExecution program Stack.reversed Stack.output .finish .halt rfl (by decide) S
  have hStore : Function.update (Function.update S .reversed []) .output
      ((S .reversed).reverse++S .output) = store [] [] out := by
    funext k
    cases k <;> simp [S,store]
  rw [hStore] at h
  rw [show stepAux (.halt : Stmt Stack Label) none (store [] [] out) = final out from rfl] at h
  simpa only [S,store,List.length_reverse,live] using h

private theorem framedLength {n : ℕ} (word : List (RealInstr n)) :
    (tup (word.map encodeGate)).length ≤ 3*(encodeWord word).length := by
  induction word with
  | nil => rfl
  | cons g rest ih =>
    have hG : 0 < (encodeGate g).length := by cases g <;> simp [encodeGate]
    simp only [tup,List.map_cons,List.flatMap_cons,List.length_append,selfDelim_length,encodeWord] at ih ⊢
    omega

/-- Turn the literal compiled H/CCZ word into records with one self-delimiting
field per full instruction, preserving its type and original operands. -/
theorem gateRecords_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n : ℕ) (word : List (RealInstr n)), f (encodeWord word) = tup (word.map encodeGate) := by
  let D := Σ n : ℕ, List (RealInstr n)
  let input : D → Str := fun d => encodeWord d.2
  let output : D → Str := fun d => tup (d.2.map encodeGate)
  have hClock (d : D) :
      ∃ t ≤ ((input d).length+2)^2, ∃ c : Config,
        (flip bind (TM2.step program))^[t+1] (some (live .tag (input d) [])) = some c ∧
          c.l = none ∧ c.stk .output = output d := by
    have hEnd : Run (live .tag [] (output d).reverse) (live .finish [] (output d).reverse) 1 := by
      apply oneStep
      change some (stepAux (program .tag) none _) = _
      rw [program,stepAux_onPop]
      rfl
    have hAll : Run (live .tag (input d) []) (live .tag [] (output d).reverse) (input d).length := by
      simpa only [List.append_nil] using wordRun d.2 []
    have h := thenRun (thenRun hAll hEnd) (finishRun (output d))
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hb := h.steps_le_m
    rw [ht] at hb
    have hLen : (output d).length ≤ 3*(input d).length := framedLength d.2
    have hLimit : t ≤ 4*(input d).length+2 := by omega
    have hTime : 4*(input d).length+2 ≤ ((input d).length+2)^2 := by nlinarith
    exact ⟨t,hLimit.trans hTime,final (output d),he,rfl,rfl⟩
  obtain ⟨parse,hParse,hp⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output program .tag 2 2 none
    (Equiv.refl Bool) (Equiv.refl Bool) input output (by
      intro d
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input (input d) = store (input d) [] [] := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm,hId,List.map_id,hInit,live,cfg] using hClock d)
  exact ⟨parse,hParse,fun n word => hp ⟨n,word⟩⟩

end QSampVerif.PhysicalEmitter
