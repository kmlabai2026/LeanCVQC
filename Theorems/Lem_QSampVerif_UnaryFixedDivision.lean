import Theorems.Lem_QSampVerif_UnaryTupleArithmetic

set_option autoImplicit false

namespace QSampVerif.UnaryFixedDivision

open QAlgorithms.Complexity StateTransition Turing Turing.TM2
open Steane.UnaryTM2

private inductive Stack | input | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .output}
  complete k := by cases k <;> decide

private def program (quota : ℕ) : Unit → Stmt Stack Unit :=
  fun _ => divide .input quota [(.output, true)] () .halt

private def store (inp out : Str) : Stacks Stack
  | .input => inp
  | .output => out

private def final (n : ℕ) : Cfg Stack Unit := ⟨none, none, store [] (unary n)⟩

/-- Divide a unary number by a positive fixed constant. The quotient is
emitted in unary, one symbol per complete group. -/
theorem quotient_polytime (quota : ℕ) (hq : 0 < quota) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n, f (unary n) = unary (n / quota) := by
  have hClock (n : ℕ) :
      ∃ t ≤ ((unary n).length + 1) ^ 1, ∃ cf : Cfg Stack Unit,
        (flip bind (TM2.step (program quota)))^[t + 1] (some (cfg () (store (unary n) []))) = some cf ∧
          cf.l = none ∧ cf.stk .output = unary (n / quota) := by
    let S := store (unary n) []
    have hDone : deposit (List.replicate (n / quota) [(Stack.output, true)]).flatten
        (Function.update S Stack.input []) = store [] (unary (n / quota)) := by
      funext k
      rw [deposit_replicate_apply]
      cases k <;> simp [store, S, unary]
    have hRun : EvalsToInTime (TM2.step (program quota)) (cfg () S) (some (final (n / quota)))
        (n / quota + 1) := by
      have h := divideExecution (program quota) Stack.input quota [(Stack.output, true)] () .halt
        rfl hq (by
          intro x hx
          have he := List.mem_singleton.mp hx
          subst x
          decide) S
      have hLen : (S Stack.input).length = n := by simp [store, S, unary]
      rw [hLen, hDone] at h
      exact h
    have hp : hRun.steps ≠ 0 := by
      intro hz
      have he := hRun.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hp
    have hx := hRun.evals_in_steps
    rw [ht] at hx
    have hb := hRun.steps_le_m
    have hb' := Nat.div_le_self n quota
    refine ⟨t, by simp [unary]; omega, final (n / quota), hx, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output (program quota) () 1 1 none
    (Equiv.refl Bool) (Equiv.refl Bool) unary (fun n => unary (n / quota)) (by
      intro n
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input (unary n) = store (unary n) [] := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cfg, hInit] using hClock n)
  exact ⟨f, hf, hs⟩

theorem div {k : ℕ} {f : (Fin k → ℕ) → ℕ} (hf : UnaryTupleArithmetic.HasProgram f) (q : ℕ) :
    UnaryTupleArithmetic.HasProgram (fun a => f a / q) := by
  by_cases hq : q = 0
  · simpa [hq] using (UnaryTupleArithmetic.constant (k := k) 0)
  · obtain ⟨p, hp, hs⟩ := quotient_polytime q (Nat.pos_of_ne_zero hq)
    obtain ⟨g, hg, hgs⟩ := hf
    exact ⟨p ∘ g, hp.comp hg, fun a => by simp [hgs, hs]⟩

theorem mod {k : ℕ} {f : (Fin k → ℕ) → ℕ} (hf : UnaryTupleArithmetic.HasProgram f) (q : ℕ) :
    UnaryTupleArithmetic.HasProgram (fun a => f a % q) := by
  have he : (fun a => f a - q * (f a / q)) = fun a => f a % q := by
    funext a
    exact Nat.sub_eq_of_eq_add (Nat.mod_add_div (f a) q).symm
  rw [← he]
  exact UnaryTupleArithmetic.sub hf (UnaryTupleArithmetic.mul (UnaryTupleArithmetic.constant q) (div hf q))

end QSampVerif.UnaryFixedDivision
