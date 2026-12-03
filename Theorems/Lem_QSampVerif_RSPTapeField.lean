import Theorems.Lem_QSampVerif_RSPVerifierPrefix
import Theorems.Lem_QSampVerif_UnaryVariableDivision

set_option autoImplicit false

namespace QSampVerif.RSPTapeField

open QAlgorithms QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open Steane.UnaryTM2

private inductive Stack | input | skip | quota | reversed | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .skip, .quota, .reversed, .output}
  complete k := by cases k <;> decide

private inductive Label | readOffset | readWidth | drop | collect | copy
  deriving DecidableEq

private instance : Fintype Label where
  elems := {.readOffset, .readWidth, .drop, .collect, .copy}
  complete k := by cases k <;> decide

private def program : Label → Stmt Stack Label
  | .readOffset => scanUnary .input [(.skip, true)] .readOffset (jump .readWidth)
  | .readWidth => scanUnary .input [(.quota, true)] .readWidth (jump .drop)
  | .drop => onPop .skip (fun _ => onPop .input (fun _ => jump .drop) (jump .drop)) (jump .collect)
  | .collect => onPop .quota
      (fun _ => onPop .input (fun b => write [(.reversed, b)] (jump .collect))
        (write [(.reversed, false)] (jump .collect))) (jump .copy)
  | .copy => sweep .reversed (fun b => [(.output, b)]) .copy (.load (fun _ => none) .halt)

private abbrev Config := Cfg Stack Label
private abbrev Run (a b : Config) (t : ℕ) := EvalsToInTime (TM2.step program) a (some b) t

private def store (input skip quota rev out : Str) : Stacks Stack
  | .input => input
  | .skip => skip
  | .quota => quota
  | .reversed => rev
  | .output => out

private def live (label : Label) (input : Str) (skip quota : ℕ) (rev : Str) : Config :=
  cfg label (store input (unary skip) (unary quota) rev [])

private def done (input out : Str) : Config := ⟨none, none, store input [] [] [] out⟩

private def loadOffset (a b : ℕ) (raw : Str) :
    Run (live .readOffset (encNat a ++ (encNat b ++ raw)) 0 0 [])
      (live .readWidth (encNat b ++ raw) a 0 []) (a+1) := by
  let s := store (encNat a ++ (encNat b ++ raw)) [] [] [] []
  have h := scanUnaryExecution program Stack.input [(Stack.skip, true)] .readOffset (jump .readWidth)
    rfl (by decide) s a (encNat b ++ raw) (by simp [s, store, encNat])
  rw [stepAux_jump] at h
  have hr : deposit (List.replicate a [(Stack.skip, true)]).flatten
      (Function.update s Stack.input (encNat b ++ raw)) = store (encNat b ++ raw) (unary a) [] [] [] := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [s, store, unary]
  rw [hr] at h
  exact h

private def loadWidth (a b : ℕ) (raw : Str) :
    Run (live .readWidth (encNat b ++ raw) a 0 []) (live .drop raw a b []) (b+1) := by
  let s := store (encNat b ++ raw) (unary a) [] [] []
  have h := scanUnaryExecution program Stack.input [(Stack.quota, true)] .readWidth (jump .drop)
    rfl (by decide) s b raw (by simp [s, store, encNat])
  rw [stepAux_jump] at h
  have hr : deposit (List.replicate b [(Stack.quota, true)]).flatten
      (Function.update s Stack.input raw) = store raw (unary a) (unary b) [] [] := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [s, store, unary]
  rw [hr] at h
  exact h

private def dropOne (a b : ℕ) (raw : Str) :
    Run (live .drop raw (a+1) b []) (live .drop raw.tail a b []) 1 := by
  apply oneStep
  change some (stepAux (program .drop) none _) = _
  rw [program, stepAux_onPop]
  cases raw <;> simp [live, store, unary, List.replicate_succ, stepAux_onPop, stepAux_jump, cfg]
  all_goals funext k; cases k <;> rfl

private def dropRun (a b : ℕ) (raw : Str) :
    Run (live .drop raw a b []) (live .collect (raw.drop a) 0 b []) (a+1) := by
  induction a generalizing raw with
  | zero =>
    apply oneStep
    change some (stepAux (program .drop) none _) = _
    rw [program, stepAux_onPop]
    rfl
  | succ a ih =>
    have hRaw : raw.tail.drop a = raw.drop (a+1) := by cases raw <;> simp [List.drop_succ_cons]
    simpa only [hRaw, Nat.add_comm 1 (a+1)] using thenRun (dropOne a b raw) (ih raw.tail)

private def collectOne (b : ℕ) (raw rev : Str) :
    Run (live .collect raw 0 (b+1) rev) (live .collect raw.tail 0 b (raw.getD 0 false :: rev)) 1 := by
  apply oneStep
  change some (stepAux (program .collect) none _) = _
  rw [program, stepAux_onPop]
  cases raw <;> simp [live, store, unary, List.replicate_succ, stepAux_onPop, stepAux_write, stepAux_jump, cfg]
  all_goals funext k; cases k <;> rfl

private def collectRun (b : ℕ) (raw rev : Str) :
    Run (live .collect raw 0 b rev)
      (live .copy (raw.drop b) 0 0 ((List.ofFn (fun i : Fin b => raw.getD i.val false)).reverse ++ rev)) (b+1) := by
  induction b generalizing raw rev with
  | zero =>
    apply oneStep
    change some (stepAux (program .collect) none _) = _
    rw [program, stepAux_onPop]
    rfl
  | succ b ih =>
    have hRaw : raw.tail.drop b = raw.drop (b+1) := by cases raw <;> simp [List.drop_succ_cons]
    have hBit (i : Fin b) : raw.tail.getD i.val false = raw.getD i.succ.val false := by cases raw <;> rfl
    have hBits : (fun i : Fin b => raw.tail.getD i.val false) = (fun i => raw.getD i.succ.val false) :=
      funext hBit
    have run := thenRun (collectOne b raw rev) (ih raw.tail (raw.getD 0 false :: rev))
    simpa only [hRaw, hBits, List.ofFn_succ, Fin.val_zero, List.reverse_cons, List.append_assoc,
      List.singleton_append, Nat.add_comm 1 (b+1)] using run

private def copyRun (raw rev : Str) : Run (live .copy raw 0 0 rev) (done raw rev.reverse) (rev.length+1) := by
  let s := store raw [] [] rev []
  have hr := sweepExecution program Stack.reversed (fun b => [(Stack.output, b)]) .copy
    (.load (fun _ => none) .halt) rfl (by
      intro b w hw
      simp at hw
      subst w
      change Stack.output ≠ Stack.reversed
      decide) s
  have hStore : deposit ((s Stack.reversed).flatMap fun b => [(Stack.output, b)])
      (Function.update s Stack.reversed []) = store raw [] [] [] rev.reverse := by
    funext k
    rw [deposit_flatMap_apply]
    cases k <;> simp [s, store]
  change Run (live .copy raw 0 0 rev) ⟨none, none, _⟩ (rev.length+1) at hr
  rw [hStore] at hr
  exact hr

/-- Read a contiguous field from a fair-coin tape with the actual verifier's
false padding on short input. The offset and width are supplied in unary. -/
theorem read_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (offset width : ℕ) (raw : Str),
      f (encNat offset ++ (encNat width ++ raw)) =
        List.ofFn (fun i : Fin width => raw.getD (offset+i.val) false) := by
  let D := ℕ × ℕ × Str
  let input (p : D) := encNat p.1 ++ (encNat p.2.1 ++ p.2.2)
  let output (p : D) := List.ofFn (fun i : Fin p.2.1 => p.2.2.getD (p.1+i.val) false)
  have hClock (p : D) :
      ∃ t ≤ ((input p).length+3)^2, ∃ cf : Config,
        (flip bind (TM2.step program))^[t+1] (some (live .readOffset (input p) 0 0 [])) = some cf ∧
          cf.l = none ∧ cf.stk .output = output p := by
    obtain ⟨a, b, raw⟩ := p
    let field := List.ofFn (fun i : Fin b => (raw.drop a).getD i.val false)
    have hRead := collectRun b (raw.drop a) []
    rw [List.append_nil] at hRead
    have hRun := thenRun (thenRun (thenRun (thenRun (loadOffset a b raw) (loadWidth a b raw))
      (dropRun a b raw)) hRead) (copyRun ((raw.drop a).drop b) field.reverse)
    have hp : hRun.steps ≠ 0 := by
      intro hz
      have he := hRun.evals_in_steps
      rw [hz] at he
      cases congrArg (fun cf : Config => cf.l) (Option.some.inj he)
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hp
    have he := hRun.evals_in_steps
    rw [ht] at he
    let cf := done ((raw.drop a).drop b) field.reverse.reverse
    refine ⟨t, ?_, cf, he, rfl, ?_⟩
    · have hLength : (input (a,b,raw)).length = a+b+raw.length+2 := by simp [input, encNat]; omega
      have hFieldLen : field.reverse.length = b := by simp [field]
      have hTime := hRun.steps_le_m
      rw [ht, hFieldLen] at hTime
      rw [hLength, pow_two]
      nlinarith
    · change field.reverse.reverse = output (a,b,raw)
      rw [List.reverse_reverse]
      change List.ofFn (fun i : Fin b => (raw.drop a).getD i.val false) =
        List.ofFn (fun i : Fin b => raw.getD (a+i.val) false)
      apply congrArg List.ofFn
      funext i
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output program .readOffset 3 2 none
    (Equiv.refl Bool) (Equiv.refl Bool) input output (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input (input p) = store (input p) [] [] [] [] := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, live, cfg, hInit, unary, List.replicate_zero] using hClock p)
  exact ⟨f, hf, fun a b raw => hs (a,b,raw)⟩

end QSampVerif.RSPTapeField
