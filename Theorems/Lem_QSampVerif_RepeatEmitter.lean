import Definitions.Def_QAlgorithms_ClassicalStringComputability
import Definitions.Def_QAlgorithms_ClassicalUnaryInput
import Definitions.QSampVerif_BinaryTM2
import Theorems.Thm_QAlgorithms_DeWolf_clocked_tm2_polytime

set_option autoImplicit false

namespace QSampVerif.RepeatEmitter

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution discardExecution)

/-- The string obtained by writing a payload the specified number of times. -/
def repeatPayload (count : ℕ) (payload : Str) : Str := (List.replicate count payload).flatten

theorem repeatPayload_length (count : ℕ) (payload : Str) :
    (repeatPayload count payload).length = count * payload.length := by
  induction count with
  | zero => simp [repeatPayload]
  | succ count ih =>
    rw [repeatPayload, List.replicate_succ, List.flatten_cons, List.length_append, ← repeatPayload,
      ih, Nat.succ_mul, Nat.add_comm]

private inductive Stack where
  | input | count | scratch | reversed | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .count, .scratch, .reversed, .output}
  complete k := by cases k <;> decide

private inductive Label where
  | read | next | copy | restore | clear | finish
  deriving DecidableEq

private instance : Fintype Label where
  elems := {.read, .next, .copy, .restore, .clear, .finish}
  complete l := by cases l <;> decide

private def copyWrites (bit : Bool) : List (Stack × Bool) := [(.scratch, bit), (.reversed, bit)]

private def program : Label → Stmt Stack Label
  | .read => scanUnary .input [(.count, true)] .read (jump .next)
  | .next => onPop .count (fun _ => jump .copy) (jump .clear)
  | .copy => sweep .input copyWrites .copy (jump .restore)
  | .restore => sweep .scratch (fun b => [(.input, b)]) .restore (jump .next)
  | .clear => sweep .input (fun _ => []) .clear (jump .finish)
  | .finish => sweep .reversed (fun b => [(.output, b)]) .finish .halt

private abbrev Config := Cfg Stack Label
private abbrev Run (a b : Config) (t : ℕ) := EvalsToInTime (TM2.step program) a (some b) t

private def store (input count tmp rev out : Str) : Stacks Stack
  | .input => input
  | .count => count
  | .scratch => tmp
  | .reversed => rev
  | .output => out

private def live (input : Str) (count : ℕ) (rev : Str) : Stacks Stack :=
  store input (unary count) [] rev []

private def initial (input : Str) : Config := cfg .read (live input 0 [])

private def final (out : Str) : Config := ⟨none, none, store [] [] [] [] out⟩

private def readRun (count : ℕ) (payload : Str) :
    Run (initial (encNat count ++ payload)) (cfg .next (live payload count [])) (count + 1) := by
  let S := live (encNat count ++ payload) 0 []
  have h := scanUnaryExecution program Stack.input [(Stack.count, true)] .read (jump .next)
    rfl (by simp) S count payload (by simp [S, live, store, encNat])
  rw [stepAux_jump] at h
  have hStore : deposit (List.replicate count [(Stack.count, true)]).flatten
      (Function.update S .input payload) = live payload count [] := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [S, live, unary, store]
  rwa [hStore] at h

private def consumeCount (n : ℕ) (payload rev : Str) :
    Run (cfg .next (live payload (n + 1) rev)) (cfg .copy (live payload n rev)) 1 := by
  apply oneStep
  change some (stepAux (program .next) none _) = _
  rw [program, stepAux_onPop]
  change some (stepAux (jump Label.copy) (some true)
    (Function.update (live payload (n + 1) rev) .count (unary n))) = _
  rw [stepAux_jump]
  congr 2
  funext k
  cases k <;> simp [live, store]

private def copyPayload (n : ℕ) (payload rev : Str) :
    Run (cfg .copy (live payload n rev)) (cfg .next (live payload n (payload.reverse ++ rev)))
      (2 * (payload.length + 1)) := by
  let S := live payload n rev
  let T := store [] (unary n) payload.reverse (payload.reverse ++ rev) []
  have h := sweepExecution program Stack.input copyWrites .copy (jump .restore) rfl (by
    intro bit k hk
    have he : k = (.scratch, bit) ∨ k = (.reversed, bit) := by simpa [copyWrites] using hk
    rcases he with rfl | rfl
    · change Stack.scratch ≠ Stack.input
      decide
    · change Stack.reversed ≠ Stack.input
      decide) S
  have hStore : deposit ((S .input).flatMap copyWrites) (Function.update S .input []) = T := by
    funext k
    rw [deposit_flatMap_apply]
    cases k <;> simp [S, T, live, store, copyWrites, List.flatMap_eq_nil_iff]
  rw [hStore, stepAux_jump] at h
  have hRest := transferExecution program Stack.scratch Stack.input .restore (jump .next)
    rfl (by decide) T
  have hDone : Function.update (Function.update T .scratch []) .input
      ((T .scratch).reverse ++ T .input) = live payload n (payload.reverse ++ rev) := by
    funext k
    cases k <;> simp [T, live, store]
  rw [hDone, stepAux_jump] at hRest
  simpa [S, T, live, store, two_mul] using thenRun h hRest

private def repeatRun (count : ℕ) (payload rev : Str) :
    Run (cfg .next (live payload count rev))
      (cfg .clear (live payload 0 ((repeatPayload count payload).reverse ++ rev)))
      (count * (1 + 2 * (payload.length + 1)) + 1) := by
  induction count generalizing rev with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add]
    apply oneStep
    change some (stepAux (program .next) none _) = _
    rw [program, stepAux_onPop]
    rfl
  | succ n ih =>
    have h := thenRun (thenRun (consumeCount n payload rev) (copyPayload n payload rev))
      (ih (payload.reverse ++ rev))
    simp only [repeatPayload, List.replicate_succ, List.flatten_cons, List.reverse_append,
      List.append_assoc]
    rw [Nat.succ_mul n (1 + 2 * (payload.length + 1))]
    exact weaken h (by omega)

private def finishRun (payload rev : Str) :
    Run (cfg .clear (live payload 0 rev)) (final rev.reverse)
      ((payload.length + 1) + (rev.length + 1)) := by
  let S := live payload 0 rev
  let T := store [] [] [] rev []
  have hClear := discardExecution program Stack.input .clear (jump .finish) rfl S
  have hT : Function.update S .input [] = T := by funext k; cases k <;> rfl
  rw [hT, stepAux_jump] at hClear
  have hTransfer := transferExecution program Stack.reversed Stack.output .finish .halt rfl
    (by decide) T
  have hZ : Function.update (Function.update T .reversed []) .output
      ((T .reversed).reverse ++ T .output) = store [] [] [] [] rev.reverse := by
    funext k
    cases k <;> simp [T, store]
  rw [hZ] at hTransfer
  exact thenRun hClear hTransfer

private def totalRun (count : ℕ) (payload : Str) :
    Run (initial (encNat count ++ payload)) (final (repeatPayload count payload))
      (10 * ((encNat count ++ payload).length + 1) ^ 2) := by
  let rev := (repeatPayload count payload).reverse
  have hFirst := readRun count payload
  have hLoop := repeatRun count payload []
  rw [List.append_nil] at hLoop
  have h := thenRun (thenRun hFirst hLoop) (finishRun payload rev)
  rw [show rev.reverse = repeatPayload count payload from List.reverse_reverse _] at h
  apply weaken h
  simp only [rev, List.length_reverse, repeatPayload_length, encNat, List.length_append,
    List.length_replicate, List.length_singleton]
  nlinarith [Nat.zero_le (count * payload.length)]

private theorem clockRun {a b : Config} {T : ℕ} (h : Run a b T)
    (hStart : a.l.isSome = true) (hStop : b.l = none) :
    ∃ t ≤ T, (flip bind (TM2.step program))^[t + 1] (some a) = some b := by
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

/-- A polynomial-time string machine repeats its payload after a terminated unary count. -/
theorem repeatPayload_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n payload, f (encNat n ++ payload) = repeatPayload n payload := by
  let inp (p : ℕ × Str) := encNat p.1 ++ p.2
  let out (p : ℕ × Str) := repeatPayload p.1 p.2
  have hClock (p : ℕ × Str) :
      ∃ t ≤ ((inp p).length + 10) ^ 3, ∃ cf : Config,
        (flip bind (TM2.step program))^[t + 1] (some (initial (inp p))) = some cf ∧
          cf.l = none ∧ cf.stk .output = out p := by
    let L := (inp p).length
    have hCap : 10 * (L + 1) ^ 2 ≤ (L + 10) ^ 3 := by
      rw [pow_succ' (L + 10) 2]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    obtain ⟨t, ht, hr⟩ := clockRun (weaken (totalRun p.1 p.2) hCap) rfl rfl
    exact ⟨t, ht, final (out p), hr, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output program .read 10 3 none
    (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input (inp p) =
          live (inp p) 0 [] := by funext k; cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, initial, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun n payload => hs (n, payload)⟩

end QSampVerif.RepeatEmitter
