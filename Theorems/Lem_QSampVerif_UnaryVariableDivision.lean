import Theorems.Lem_QSampVerif_UnaryFixedDivision

set_option autoImplicit false

namespace QSampVerif.UnaryVariableDivision

open QAlgorithms.Complexity TicketWordAssembly
open StateTransition Turing Turing.TM2
open Steane.UnaryTM2

private inductive Stack | input | numerator | used | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .numerator, .used, .output}
  complete k := by cases k <;> decide

private inductive Label | load | guard | take | restore
  deriving DecidableEq

private instance : Fintype Label where
  elems := {.load, .guard, .take, .restore}
  complete k := by cases k <;> decide

private def program : Label → Stmt Stack Label
  | .load => scanUnary .input [(.numerator, true)] .load (jump .guard)
  | .guard => onPop .input (fun _ => write [(.input, true)] (jump .take)) .halt
  | .take => onPop .input
      (fun _ => onPop .numerator (fun _ => write [(.used, true)] (jump .take)) .halt)
      (write [(.output, true)] (jump .restore))
  | .restore => sweep .used (fun _ => [(.input, true)]) .restore (jump .take)

private abbrev Config := Cfg Stack Label
private abbrev Run (a b : Config) (t : ℕ) := EvalsToInTime (TM2.step program) a (some b) t

private def store (input numerator used output : Str) : Stacks Stack
  | .input => input
  | .numerator => numerator
  | .used => used
  | .output => output

private def start (a b : ℕ) : Config := cfg .load (store (encNat a ++ unary b) [] [] [])
private def live (label : Label) (quota numerator used output : ℕ) : Config :=
  cfg label (store (unary quota) (unary numerator) (unary used) (unary output))
private def done (quota numerator used output : ℕ) : Config :=
  ⟨none, none, store (unary quota) (unary numerator) (unary used) (unary output)⟩

private def loadRun (a b : ℕ) : Run (start a b) (live .guard b a 0 0) (a + 1) := by
  let s := store (encNat a ++ unary b) [] [] []
  have he := scanUnaryExecution program Stack.input [(Stack.numerator, true)] .load (jump .guard)
    rfl (by decide) s a (unary b) (by simp [s, store, encNat])
  rw [stepAux_jump] at he
  have hStore : deposit (List.replicate a [(Stack.numerator, true)]).flatten
      (Function.update s Stack.input (unary b)) = store (unary b) (unary a) [] [] := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [s, store, unary]
  rw [hStore] at he
  exact he

private def guardRun (q a : ℕ) : Run (live .guard (q + 1) a 0 0) (live .take (q + 1) a 0 0) 1 := by
  apply oneStep
  change some (stepAux (program .guard) none _) = _
  rw [program, stepAux_onPop]
  simp [live, store, unary, List.replicate_succ, stepAux_write, stepAux_jump, cfg]
  funext k
  cases k <;> rfl

private def guardZeroRun (a : ℕ) : Run (live .guard 0 a 0 0) (done 0 a 0 0) 1 := by
  apply oneStep
  change some (stepAux (program .guard) none _) = _
  rw [program, stepAux_onPop]
  rfl

private def takePair (q a u o : ℕ) :
    Run (live .take (q + 1) (a + 1) u o) (live .take q a (u + 1) o) 1 := by
  apply oneStep
  change some (stepAux (program .take) none _) = _
  rw [program, stepAux_onPop]
  simp [live, store, unary, List.replicate_succ, stepAux_onPop, stepAux_write, stepAux_jump, cfg]
  funext k
  cases k <;> rfl

private def takePairs (q a u o count : ℕ) :
    Run (live .take (q + count) (a + count) u o) (live .take q a (u + count) o) count := by
  induction count generalizing u with
  | zero => simp only [Nat.add_zero]; exact EvalsToInTime.refl _ _
  | succ t ih =>
    have h := thenRun (takePair (q + t) (a + t) u o) (ih (u + 1))
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1] using h

private def takeEnded (q u o : ℕ) :
    Run (live .take (q + 1) 0 u o) (done q 0 u o) 1 := by
  apply oneStep
  change some (stepAux (program .take) none _) = _
  rw [program, stepAux_onPop]
  simp [done, store, unary, List.replicate_succ, stepAux_onPop]
  funext k
  cases k <;> rfl

private def groupOutput (a u o : ℕ) :
    Run (live .take 0 a u o) (live .restore 0 a u (o + 1)) 1 := by
  apply oneStep
  change some (stepAux (program .take) none _) = _
  rw [program, stepAux_onPop]
  simp [live, store, unary, List.replicate_succ, stepAux_write, stepAux_jump, cfg]
  funext k
  cases k <;> rfl

private def restoreRun (a u o : ℕ) :
    Run (live .restore 0 a u o) (live .take u a 0 o) (u + 1) := by
  let s := store [] (unary a) (unary u) (unary o)
  have h := sweepExecution program Stack.used (fun _ => [(Stack.input, true)]) .restore (jump .take)
    rfl (by intro b w hw; simp at hw; rcases hw with rfl; decide) s
  rw [stepAux_jump] at h
  have hStore : deposit ((s Stack.used).flatMap (fun _ => [(Stack.input, true)]))
      (Function.update s Stack.used []) = store (unary u) (unary a) [] (unary o) := by
    funext k
    rw [deposit_flatMap_apply]
    cases k <;> simp [s, store, unary, List.flatMap_replicate]
  have hLen : (s Stack.used).length + 1 = u + 1 := by simp [s, store, unary]
  rw [hLen, hStore] at h
  exact h

private def oneGroupRun (b a o : ℕ) :
    Run (live .take b (a + b) 0 o) (live .take b a 0 (o + 1)) (2 * b + 2) := by
  have hPair : Run (live .take b (a + b) 0 o) (live .take 0 a b o) b := by
    simpa only [Nat.zero_add] using takePairs 0 a 0 o b
  have h := thenRun (thenRun hPair (groupOutput a b o)) (restoreRun a b (o + 1))
  convert h using 1 <;> omega

private theorem divideRun (b : ℕ) (hb : 0 < b) (a o : ℕ) :
    ∃ cf : Config, Nonempty (Run (live .take b a 0 o) cf (4 * a + 1)) ∧
      cf.l = none ∧ cf.stk .output = unary (o + a / b) := by
  induction a using Nat.strong_induction_on generalizing o with
  | h a ih =>
    by_cases hab : a < b
    · have hRest : 0 < b - a := by omega
      obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hRest.ne'
      have hPair : Run (live .take b a 0 o) (live .take (q + 1) 0 a o) a := by
        have hB : q + 1 + a = b := by omega
        simpa only [Nat.zero_add, hB] using takePairs (q + 1) 0 0 o a
      have hRun := thenRun hPair (takeEnded q a o)
      refine ⟨done q 0 a o, ⟨weaken hRun (by omega)⟩, rfl, ?_⟩
      simp [done, store, Nat.div_eq_of_lt hab]
    · have hba : b ≤ a := by omega
      have hSmaller : a - b < a := by omega
      obtain ⟨cf, ⟨hRun⟩, hHalt, hOut⟩ := ih (a - b) hSmaller (o + 1)
      have hStep : Run (live .take b a 0 o) (live .take b (a - b) 0 (o + 1)) (2 * b + 2) := by
        simpa only [Nat.sub_add_cancel hba] using oneGroupRun b (a - b) o
      refine ⟨cf, ⟨weaken (thenRun hStep hRun) (by omega)⟩, hHalt, ?_⟩
      rw [hOut, Nat.div_eq_sub_div hb hba]
      congr 1
      omega

private theorem fullRun (a b : ℕ) :
    ∃ cf : Config, Nonempty (Run (start a b) cf (5 * a + 3)) ∧
      cf.l = none ∧ cf.stk .output = unary (a / b) := by
  cases b with
  | zero =>
    refine ⟨done 0 a 0 0, ⟨weaken (thenRun (loadRun a 0) (guardZeroRun a)) (by omega)⟩, rfl, ?_⟩
    simp [done, store]
  | succ b =>
    obtain ⟨cf, ⟨he⟩, hHalt, hOut⟩ := divideRun (b + 1) (by omega) a 0
    have h := thenRun (thenRun (loadRun a (b + 1)) (guardRun b a)) he
    exact ⟨cf, ⟨weaken h (by omega)⟩, hHalt, by simpa only [zero_add] using hOut⟩

/-- Divide by a publicly supplied unary divisor. Each pair step consumes
one numerator symbol, and each restored symbol was consumed in that group. -/
theorem quotient_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ a b : ℕ, f (encNat a ++ unary b) = unary (a / b) := by
  let D := ℕ × ℕ
  let input (p : D) := encNat p.1 ++ unary p.2
  let output (p : D) := unary (p.1 / p.2)
  have hClock (p : D) :
      ∃ t ≤ ((input p).length + 5) ^ 2, ∃ cf : Config,
        (flip bind (TM2.step program))^[t + 1] (some (start p.1 p.2)) = some cf ∧
          cf.l = none ∧ cf.stk .output = output p := by
    obtain ⟨cf, ⟨h⟩, hHalt, hOut⟩ := fullRun p.1 p.2
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      have hEq : start p.1 p.2 = cf := Option.some.inj he
      rw [← hEq] at hHalt
      cases hHalt
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hLen : (input p).length = p.1 + 1 + p.2 := by simp [input, encNat, unary]; omega
    have hSteps := h.steps_le_m
    rw [ht] at hSteps
    refine ⟨t, ?_, cf, he, hHalt, hOut⟩
    rw [pow_two]
    exact (show t ≤ 5 * ((input p).length + 5) by omega).trans
      (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output program .load
    5 2 none (Equiv.refl Bool) (Equiv.refl Bool) input output (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input (input p) =
          store (encNat p.1 ++ unary p.2) [] [] [] := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, start, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun a b => hs (a, b)⟩

theorem div {k : ℕ} {f g : (Fin k → ℕ) → ℕ} (hf : UnaryTupleArithmetic.HasProgram f)
    (hg : UnaryTupleArithmetic.HasProgram g) : UnaryTupleArithmetic.HasProgram (fun a => f a / g a) := by
  obtain ⟨p, hp, hpSpec⟩ := hf
  obtain ⟨q, hq, hqSpec⟩ := hg
  obtain ⟨fdiv, hDiv, hDivSpec⟩ := quotient_polytime
  let frame := affineField 1 0
  have hFrame (a : ℕ) : frame (unary a) = encNat a := by
    unfold frame
    rw [affineField_spec, Nat.one_mul, Nat.add_zero]
  refine ⟨fun w => fdiv (frame (p w) ++ q w), hDiv.comp (((affineField_polytime _ _).comp hp).append hq), ?_⟩
  intro a
  change fdiv (frame (p (UnaryTupleArithmetic.input a)) ++ q (UnaryTupleArithmetic.input a)) = _
  rw [hpSpec, hqSpec, hFrame]
  exact hDivSpec _ _

end QSampVerif.UnaryVariableDivision
