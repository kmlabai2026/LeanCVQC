import Theorems.Lem_QSampVerif_GateWordReverse
import Theorems.Lem_QSampVerif_StringTransducers

set_option autoImplicit false

namespace QSampVerif.PhysicalEmitter

open QAlgorithms.Complexity StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2

/-- An H gate consumes a different preparation supply than a CCZ gate. Its
public type tag is independent of the wire operands. -/
def gateTag {n : ℕ} : RealInstr n → Bool
  | .h _ => false
  | .ccz .. => true

private inductive Stack where
  | input | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input,.output}
  complete j := by cases j <;> decide

private inductive Label where
  | tag | field (remaining : Fin 3)
  deriving DecidableEq, Fintype

private def afterField (k : Fin 3) : Label :=
  if h : 0 < k.val then .field ⟨k.val - 1, by have := k.isLt; omega⟩ else .tag

private def program : Label → Stmt Stack Label
  | .tag => onPop .input (fun b => write [(.output,b)] (jump (.field (if b then 2 else 0)))) .halt
  | .field k => scanUnary .input [] (.field k) (jump (afterField k))

private abbrev Config := Cfg Stack Label
private abbrev Run (a b : Config) (t : ℕ) := EvalsToInTime (TM2.step program) a (some b) t

private def store (input output : Str) : Stacks Stack
  | .input => input
  | .output => output

private def live (l : Label) (input output : Str) : Config := cfg l (store input output)
private def done (output : Str) : Config := ⟨none,none,store [] output⟩

private def tagRun (b : Bool) (input out : Str) :
    Run (live .tag (b::input) out) (live (.field (if b then 2 else 0)) input (b::out)) 1 := by
  apply oneStep
  change some (stepAux (program .tag) none (store (b::input) out)) = _
  rw [program,stepAux_onPop]
  change some (stepAux (write [(Stack.output,b)] (jump (Label.field (if b then 2 else 0)))) (some b)
    (Function.update (store (b::input) out) .input input)) = _
  rw [stepAux_write,stepAux_jump]
  congr 2
  funext j
  cases j <;> rfl

private def fieldRun (k : Fin 3) (i : ℕ) (input out : Str) :
    Run (live (.field k) (encNat i ++ input) out) (live (afterField k) input out) (i+1) := by
  let s := store (encNat i ++ input) out
  have h := scanUnaryExecution program Stack.input [] (.field k) (jump (afterField k)) rfl (by simp)
    s i input (by simp [s,store,encNat])
  rw [stepAux_jump] at h
  have hStore : deposit (List.replicate i ([] : List (Stack × Bool))).flatten
      (Function.update s .input input) = store input out := by
    funext j
    rw [deposit_replicate_apply]
    cases j <;> simp [s,store]
  rw [hStore] at h
  exact h

private def gateRun {n : ℕ} (g : RealInstr n) (input out : Str) :
    Run (live .tag (encodeGate g ++ input) out) (live .tag input (gateTag g :: out)) (encodeGate g).length := by
  have h0 : afterField 0 = .tag := by decide
  have h1 : afterField 1 = .field 0 := by decide
  have h2 : afterField 2 = .field 1 := by decide
  cases g with
  | h i =>
    have hField := fieldRun 0 i.val input (false::out)
    rw [h0] at hField
    have h := thenRun (tagRun false (encNat i.val ++ input) out) hField
    simpa [encodeGate,gateTag,encNat,Nat.add_comm] using h
  | ccz i j k =>
    have hA := fieldRun 2 i.val (encNat j.val ++ (encNat k.val ++ input)) (true::out)
    have hB := fieldRun 1 j.val (encNat k.val ++ input) (true::out)
    have hC := fieldRun 0 k.val input (true::out)
    rw [h2] at hA
    rw [h1] at hB
    rw [h0] at hC
    have h := thenRun (thenRun (thenRun (tagRun true _ out) hA) hB) hC
    have hLen : 1+(i.val+1)+(j.val+1)+(k.val+1) = (encodeGate (.ccz i j k)).length := by
      simp [encodeGate,encNat]
      omega
    rw [hLen] at h
    simpa [encodeGate,gateTag,List.append_assoc] using h

private def wordRun {n : ℕ} (gs : List (RealInstr n)) (out : Str) :
    Run (live .tag (encodeWord gs) out) (live .tag [] ((gs.map gateTag).reverse ++ out))
      (encodeWord gs).length := by
  induction gs generalizing out with
  | nil => exact EvalsToInTime.refl _ _
  | cons g gs ih =>
    have h := thenRun (gateRun g (encodeWord gs) out) (ih (gateTag g::out))
    simpa only [encodeWord,List.flatMap_cons,List.length_append,List.map_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append] using h

private def tagsReverseRun {n : ℕ} (gs : List (RealInstr n)) :
    Run (live .tag (encodeWord gs) []) (done (gs.map gateTag).reverse) ((encodeWord gs).length+1) := by
  have hStop : Run (live .tag [] (gs.map gateTag).reverse) (done (gs.map gateTag).reverse) 1 := by
    apply oneStep
    change some (stepAux (program .tag) none _) = _
    rw [program,stepAux_onPop]
    rfl
  have h := wordRun gs []
  rw [List.append_nil] at h
  exact thenRun h hStop

/-- Read precisely one type tag per complete gate, in the same order as
the public H/CCZ word. -/
theorem gateTags_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (n : ℕ) (gs : List (RealInstr n)),
      f (encodeWord gs) = gs.map gateTag := by
  let D := Σ n : ℕ, List (RealInstr n)
  let input : D → Str := fun p => encodeWord p.2
  let output : D → Str := fun p => (p.2.map gateTag).reverse
  have hClock (p : D) :
      ∃ t ≤ ((input p).length+1)^2, ∃ cf : Config,
        (flip bind (TM2.step program))^[t+1] (some (live .tag (input p) [])) = some cf ∧
          cf.l = none ∧ cf.stk .output = output p := by
    let h := tagsReverseRun p.2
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
    exact ⟨t, (show t ≤ (input p).length+1 by exact Nat.le_of_succ_le hb).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _), done (output p), he, rfl, rfl⟩
  obtain ⟨parse,hParse,hp⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output program .tag
    1 2 none (Equiv.refl Bool) (Equiv.refl Bool) input output (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input (input p) = store (input p) [] := by
        funext j
        cases j <;> rfl
      simpa only [Equiv.refl_symm,hId,List.map_id,live,cfg,hInit] using hClock p)
  obtain ⟨reverse,hReverse,hr⟩ := GateWordReverse.reverseReal_polytime
  have hParser : PolyTimeComputable parse := hParse
  refine ⟨parse ∘ reverse,hParser.comp hReverse,?_⟩
  intro n gs
  change parse (reverse (encodeWord gs)) = _
  rw [hr,show parse (encodeWord gs.reverse) = (gs.reverse.map gateTag).reverse from hp ⟨n,gs.reverse⟩,
    List.map_reverse,List.reverse_reverse]

end QSampVerif.PhysicalEmitter
