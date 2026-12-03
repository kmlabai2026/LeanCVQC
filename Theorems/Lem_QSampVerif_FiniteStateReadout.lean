import Theorems.Lem_QSampVerif_StringTransducers
import Definitions.QSampVerif_UnaryTM2

set_option autoImplicit false

namespace QSampVerif.FiniteStateReadout

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open Steane.UnaryTM2

private inductive Stack | input | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .output}
  complete k := by cases k <;> decide

variable {S : Type} [Fintype S] [DecidableEq S]

private def store (input output : Str) : Stacks Stack
  | .input => input
  | .output => output

private def live (state : S) (input : Str) : Cfg Stack S := cfg state (store input [])
private def done (output : Str) : Cfg Stack S := ⟨none, none, store [] output⟩

private def program (advance : S → Bool → S) (answer : S → Str) (state : S) : Stmt Stack S :=
  onPop .input (fun bit => jump (advance state bit))
    (write ((answer state).reverse.map fun bit => (Stack.output, bit)) (.load (fun _ => none) .halt))

private def stepMore (advance : S → Bool → S) (answer : S → Str) (state : S) (bit : Bool) (rest : Str) :
    EvalsToInTime (TM2.step (program advance answer)) (live state (bit :: rest))
      (some (live (advance state bit) rest)) 1 := by
  apply oneStep
  change some (stepAux (program advance answer state) none _) = _
  rw [program, stepAux_onPop]
  simp [live, store, stepAux_jump, cfg]
  funext k
  cases k <;> rfl

private def stepEnd (advance : S → Bool → S) (answer : S → Str) (state : S) :
    EvalsToInTime (TM2.step (program advance answer)) (live state []) (some (done (answer state))) 1 := by
  apply oneStep
  change some (stepAux (program advance answer state) none _) = _
  rw [program, stepAux_onPop]
  simp only [store]
  rw [stepAux_write]
  unfold done
  change some (⟨none, none, _⟩ : Cfg Stack S) = some ⟨none, none, store [] (answer state)⟩
  apply congrArg (fun data : Stacks Stack => some (⟨none, none, data⟩ : Cfg Stack S))
  funext k
  rw [deposit_apply]
  cases k <;> simp [done, store, List.filterMap_map, Function.comp_def]

private def execute (advance : S → Bool → S) (answer : S → Str) (state : S) (input : Str) :
    EvalsToInTime (TM2.step (program advance answer)) (live state input)
      (some (done (answer (input.foldl advance state)))) (input.length + 1) := by
  induction input generalizing state with
  | nil => exact stepEnd advance answer state
  | cons bit rest ih =>
    simpa only [List.foldl_cons, List.length_cons, Nat.add_comm 1 (rest.length + 1)] using
      thenRun (stepMore advance answer state bit rest) (ih (advance state bit))

/-- A fixed finite-state scan with a finite terminal readout is a
polynomial-time string function. -/
theorem polytime (advance : S → Bool → S) (answer : S → Str) (start : S) :
    PolyTimeComputable (fun input : Str => answer (input.foldl advance start)) := by
  let out (input : Str) := answer (input.foldl advance start)
  have hClock (input : Str) :
      ∃ t ≤ (input.length + 1)^1, ∃ cf : Cfg Stack S,
        (flip bind (TM2.step (program advance answer)))^[t+1] (some (live start input)) = some cf ∧
          cf.l = none ∧ cf.stk .output = out input := by
    have hRun := execute advance answer start input
    have hp : hRun.steps ≠ 0 := by
      intro hz
      have he := hRun.evals_in_steps
      rw [hz] at he
      cases congrArg (fun cf : Cfg Stack S => cf.l) (Option.some.inj he)
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hp
    have he := hRun.evals_in_steps
    rw [ht] at he
    refine ⟨t, ?_, done (out input), he, rfl, rfl⟩
    simp only [pow_one]
    exact (Nat.le_succ _).trans (ht ▸ hRun.steps_le_m)
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output (program advance answer) start 1 1 none
    (Equiv.refl Bool) (Equiv.refl Bool) id out (by
      intro input
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input input = store input [] := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, live, cfg, hInit, id_eq] using hClock input)
  have he : f = out := funext hs
  rw [he] at hf
  exact hf

end QSampVerif.FiniteStateReadout
