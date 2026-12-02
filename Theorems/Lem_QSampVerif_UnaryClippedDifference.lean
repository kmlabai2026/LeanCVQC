import Definitions.QSampVerif_UnaryTM2
import Theorems.Lem_QSampVerif_TicketWordAssembly
import Theorems.Lem_QSampVerif_TupleFieldEmitter
import Theorems.Thm_QAlgorithms_DeWolf_clocked_tm2_polytime

set_option autoImplicit false

namespace QSampVerif.UnaryClippedDifference

open QAlgorithms QAlgorithms.Complexity TicketWordAssembly
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2

private inductive Stack | input | counter | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .counter, .output}
  complete k := by cases k <;> decide

private inductive Label | count | discard | emit
  deriving DecidableEq

private instance : Fintype Label where
  elems := {.count, .discard, .emit}
  complete k := by cases k <;> decide

private def program (b : Bool) : Label → Stmt Stack Label
  | .count => scanUnary .input [(.counter, true)] .count (jump .discard)
  | .discard => onPop .input
      (fun _ => onPop .counter (fun _ => jump .discard) (jump .discard))
      (jump .emit)
  | .emit => sweep .counter (fun _ => [(.output, b)]) .emit .halt

private abbrev Config := Cfg Stack Label
private abbrev Run (b : Bool) (a c : Config) (t : ℕ) :=
  EvalsToInTime (TM2.step (program b)) a (some c) t

private def store (input counter output : Str) : Stacks Stack
  | .input => input
  | .counter => counter
  | .output => output

private def start (n m : ℕ) : Config := cfg .count (store (encNat n ++ unary m) [] [])
private def done (b : Bool) (n : ℕ) : Config := ⟨none, none, store [] [] (List.replicate n b)⟩

private def countRun (b : Bool) (n m : ℕ) :
    Run b (start n m) (cfg .discard (store (unary m) (unary n) [])) (n + 1) := by
  let S := store (encNat n ++ unary m) [] []
  have h := scanUnaryExecution (program b) Stack.input [(Stack.counter, true)] .count (jump .discard)
    rfl (by decide) S n (unary m) (by simp [S, store, encNat])
  rw [stepAux_jump] at h
  have hStore : deposit (List.replicate n [(Stack.counter, true)]).flatten
      (Function.update S Stack.input (unary m)) = store (unary m) (unary n) [] := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [S, store, unary]
  exact hStore ▸ h

private def discardOne (b : Bool) (n m : ℕ) :
    Run b (cfg .discard (store (unary (m + 1)) (unary n) []))
      (cfg .discard (store (unary m) (unary (n - 1)) [])) 1 := by
  apply oneStep
  change some (stepAux (program b .discard) none _) = _
  rw [program, stepAux_onPop]
  cases n with
  | zero =>
    simp [store, unary, List.replicate_succ, stepAux_onPop, stepAux_jump, cfg]
    funext k
    cases k <;> rfl
  | succ n =>
    simp [store, unary, List.replicate_succ, stepAux_onPop, stepAux_jump, cfg]
    funext k
    cases k <;> rfl

private def discardRun (b : Bool) (n m : ℕ) :
    Run b (cfg .discard (store (unary m) (unary n) []))
      (cfg .emit (store [] (unary (n - m)) [])) (m + 1) := by
  induction m generalizing n with
  | zero =>
    simp only [Nat.sub_zero]
    apply oneStep
    change some (stepAux (program b .discard) none (store [] (unary n) [])) = _
    rw [program, stepAux_onPop]
    rfl
  | succ m ih =>
    have h := thenRun (discardOne b n m) (ih (n - 1))
    simpa only [Nat.sub_sub, Nat.add_comm m 1, Nat.succ_eq_add_one, Nat.add_assoc] using h

private def emitRun (b : Bool) (n : ℕ) :
    Run b (cfg .emit (store [] (unary n) [])) (done b n) (n + 1) := by
  let S := store [] (unary n) []
  have h := sweepExecution (program b) Stack.counter (fun _ => [(Stack.output, b)]) .emit .halt
    rfl (by intro bit lt ht; simp at ht; subst lt; change Stack.output ≠ Stack.counter; decide) S
  have hStore : deposit ((S Stack.counter).flatMap (fun _ => [(Stack.output, b)]))
      (Function.update S Stack.counter []) = store [] [] (List.replicate n b) := by
    funext k
    rw [deposit_flatMap_apply]
    cases k <;> simp [S, store, unary, List.flatMap_replicate]
  have hLen : (S Stack.counter).length + 1 = n + 1 := by simp [S, store, unary]
  rw [hLen, hStore] at h
  exact h

/-- Subtract two unary lengths with truncation at zero, then repeat the chosen
symbol that many times. -/
theorem subtract_polytime (b : Bool) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ n m : ℕ, f (encNat n ++ unary m) = List.replicate (n - m) b := by
  let D := ℕ × ℕ
  let input (d : D) := encNat d.1 ++ unary d.2
  let output (d : D) := List.replicate (d.1 - d.2) b
  have hClock (d : D) :
      ∃ t ≤ ((input d).length + 3) ^ 2, ∃ cf : Config,
        (flip bind (TM2.step (program b)))^[t + 1] (some (start d.1 d.2)) = some cf ∧
          cf.l = none ∧ cf.stk .output = output d := by
    let h := thenRun (thenRun (countRun b d.1 d.2) (discardRun b d.1 d.2)) (emitRun b (d.1 - d.2))
    have hPos : h.steps ≠ 0 := by
      intro hz
      have he := h.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hBound : h.steps ≤ (d.1 + 1) + (d.2 + 1) + (d.1 - d.2 + 1) := h.steps_le_m
    have hLen : (input d).length = d.1 + 1 + d.2 := by simp [input, encNat, unary]; omega
    have hSmall : t ≤ 2 * ((input d).length + 3) := by omega
    refine ⟨t, ?_, done b (d.1 - d.2), he, rfl, rfl⟩
    rw [pow_two]
    exact hSmall.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output (program b) .count
    3 2 none (Equiv.refl Bool) (Equiv.refl Bool) input output (by
      intro d
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input (input d) =
          store (encNat d.1 ++ unary d.2) [] [] := by
        funext k
        cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, start, cfg, hInit] using hClock d)
  exact ⟨f, hf, fun n m => hs (n, m)⟩

/-- Polynomial-time conversion of two framed unary lengths to a one-hot word.
Used for the explicitly padded opcode and wire address encodings. -/
theorem oneHot_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ n i : ℕ, f (tup [unary n, unary i]) =
      List.replicate i false ++ [true] ++ List.replicate (n - i - 1) false := by
  obtain ⟨diff, hDiff, hDiffSpec⟩ := subtract_polytime false
  obtain ⟨width, hWidth, hWidthSpec⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨index, hIndex, hIndexSpec⟩ := TupleFieldEmitter.extractField_polytime 1
  let close := affineField 1 0
  let pre := diff ∘ (fun w => close (index w))
  let post := diff ∘ (fun w => close (width w) ++ (true :: index w))
  let tail := fun w => true :: post w
  have hClose : PolyTimeComputable close := affineField_polytime _ _
  have hPre : PolyTimeComputable pre := hDiff.comp (hClose.comp hIndex)
  have hSucc : PolyTimeComputable (fun w => true :: index w) :=
    (StringTransducers.prepend_polytime [true]).comp hIndex
  have hPost : PolyTimeComputable post := hDiff.comp ((hClose.comp hWidth).append hSucc)
  have hTail : PolyTimeComputable tail := (StringTransducers.prepend_polytime [true]).comp hPost
  refine ⟨fun w => pre w ++ tail w, hPre.append hTail, fun n i => ?_⟩
  let w := tup [unary n, unary i]
  have hn : width w = unary n := hWidthSpec [] rfl _ (tup [unary i])
  have hi : index w = unary i := by simpa [w, tup] using hIndexSpec [unary n] rfl (unary i) []
  have hc (k : ℕ) : close (unary k) = encNat k := by
    unfold close
    rw [affineField_spec, Nat.one_mul, Nat.add_zero]
  have hPrefix : pre w = List.replicate i false := by
    change diff (close (index w)) = _
    rw [hi, hc, show encNat i = encNat i ++ unary 0 by simp [unary], hDiffSpec, Nat.sub_zero]
  have hSuffix : post w = List.replicate (n - i - 1) false := by
    change diff (close (width w) ++ true :: index w) = _
    rw [hn, hc, hi, ← show unary (i + 1) = true :: unary i from rfl, hDiffSpec, Nat.sub_sub]
  change pre w ++ true :: post w = _
  rw [hPrefix, hSuffix]
  simp

end QSampVerif.UnaryClippedDifference
