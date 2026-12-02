import Theorems.Lem_QSampVerif_RealCompilerNativeEncoding
import Theorems.Lem_QSampVerif_PhysicalEmitter

set_option autoImplicit false

namespace QSampVerif.DynamicTargetMetadata

open QAlgorithms.Complexity RealCompilerLayout
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution)

/-- The native gate and readout fields travel with the unary source width and precision. -/
def request (n bits : ℕ) (gates wires : Str) : Str :=
  encNat n ++ (encNat bits ++ tup [gates, wires])

private inductive Stack where
  | input | reversed | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .reversed, .output}
  complete k := by cases k <;> decide

private inductive Label where
  | width | precision | copy | finish
  deriving DecidableEq

private instance : Fintype Label where
  elems := {.width, .precision, .copy, .finish}
  complete k := by cases k <;> decide

private def widthWrites (k : ℕ) : List (Stack × Bool) := List.replicate k (.reversed, true)

private def closeWidth : List (Stack × Bool) := widthWrites 18 ++ [(.reversed, false)]

private def program : Label → Stmt Stack Label
  | .width => scanUnary .input (widthWrites 2) .width (jump .precision)
  | .precision => scanUnary .input (widthWrites 6) .precision (write closeWidth (jump .copy))
  | .copy => sweep .input (fun b => [(.reversed, b)]) .copy (jump .finish)
  | .finish => sweep .reversed (fun b => [(.output, b)]) .finish .halt

private abbrev Config := Cfg Stack Label
private abbrev Run (a b : Config) (t : ℕ) := EvalsToInTime (TM2.step program) a (some b) t

private def store (inp rev out : Str) : Stacks Stack
  | .input => inp
  | .reversed => rev
  | .output => out

private def live (label : Label) (inp rev : Str) : Config := cfg label (store inp rev [])

private def initial (inp : Str) : Config := live .width inp []

private def final (out : Str) : Config := ⟨none, none, store [] [] out⟩

private theorem flattenUnary (k n : ℕ) : (List.replicate n (unary k)).flatten = unary (k * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.mul_succ, Nat.add_comm]
    exact (List.replicate_add k (k * n) true).symm

private theorem depositWidth (k n : ℕ) (inp rev : Str) :
    deposit (List.replicate n (widthWrites k)).flatten (store inp rev []) =
      store inp (unary (k * n) ++ rev) [] := by
  funext s
  rw [deposit_replicate_apply]
  cases s <;> simp [widthWrites, store, unary, Nat.mul_comm]

private def widthRun (n : ℕ) (inp : Str) :
    Run (initial (encNat n ++ inp)) (live .precision inp (unary (2 * n))) (n + 1) := by
  let S := store (encNat n ++ inp) [] []
  have h := scanUnaryExecution program Stack.input (widthWrites 2) .width (jump .precision)
    rfl (by decide) S n inp (by simp [S, store, encNat])
  have hStore : Function.update S .input inp = store inp [] [] := by
    funext s
    cases s <;> rfl
  rw [hStore, depositWidth, List.append_nil, stepAux_jump] at h
  exact h

private theorem encodedWidth_reverse (n : ℕ) :
    (selfDelim (unary n)).reverse = false :: unary (2 * n) := by
  have hRep : (unary n).flatMap (fun b => [true, b]) = unary (2 * n) := by
    simpa [unary, List.flatMap_replicate] using flattenUnary 2 n
  rw [selfDelim, hRep, List.reverse_append]
  simp [unary]

private def precisionRun (n bits : ℕ) (inp : Str) :
    Run (live .precision (encNat bits ++ inp) (unary (2 * n)))
      (live .copy inp (selfDelim (unary (ambientWidth n bits))).reverse) (bits + 1) := by
  let S := store (encNat bits ++ inp) (unary (2 * n)) []
  have h := scanUnaryExecution program Stack.input (widthWrites 6) .precision
    (write closeWidth (jump .copy)) rfl (by decide) S bits inp (by simp [S, store, encNat])
  have hStore : Function.update S .input inp = store inp (unary (2 * n)) [] := by
    funext s
    cases s <;> rfl
  rw [hStore, depositWidth, stepAux_write, stepAux_jump] at h
  have hClose : deposit closeWidth (store inp (unary (6 * bits) ++ unary (2 * n)) []) =
      store inp (selfDelim (unary (ambientWidth n bits))).reverse [] := by
    funext s
    rw [deposit_apply]
    cases s <;> simp [closeWidth, widthWrites, store, encodedWidth_reverse]
    change List.replicate 18 true ++ (List.replicate (6 * bits) true ++
      List.replicate (2 * n) true) = List.replicate (2 * ambientWidth n bits) true
    rw [← List.replicate_add (6 * bits), ← List.replicate_add 18]
    congr 1
    unfold ambientWidth
    omega
  rwa [hClose] at h

private def finishRun (inp pref : Str) :
    Run (live .copy inp pref.reverse) (final (pref ++ inp))
      (inp.length + 1 + ((pref ++ inp).length + 1)) := by
  let S := store inp pref.reverse []
  let T := store [] (inp.reverse ++ pref.reverse) []
  have hCopy := transferExecution program Stack.input .reversed .copy (jump .finish) rfl (by decide) S
  have hS : Function.update (Function.update S .input []) Stack.reversed
      ((S .input).reverse ++ S .reversed) = T := by
    funext s
    cases s <;> rfl
  rw [hS, stepAux_jump] at hCopy
  have hFinal := transferExecution program Stack.reversed .output .finish .halt rfl (by decide) T
  have hT : Function.update (Function.update T .reversed []) Stack.output
      ((T .reversed).reverse ++ T .output) = store [] [] (pref ++ inp) := by
    funext s
    cases s <;> simp [T, store, List.reverse_append]
  rw [hT] at hFinal
  simpa [S, T, store, live, final, List.length_append, Nat.add_comm inp.length pref.length] using
    thenRun hCopy hFinal

private def compilerRun (n bits : ℕ) (gates wires : Str) :
    Run (initial (request n bits gates wires))
      (final (tup [unary (ambientWidth n bits), gates, wires]))
      (24 * ((request n bits gates wires).length + 1)) := by
  let inp := tup [gates, wires]
  let pref := selfDelim (unary (ambientWidth n bits))
  have h := thenRun (thenRun (widthRun n (encNat bits ++ inp)) (precisionRun n bits inp)) (finishRun inp pref)
  change Run (initial (request n bits gates wires)) (final (pref ++ inp)) _
  apply weaken h
  have hPref : pref.length = 2 * ambientWidth n bits + 1 := by
    have h := congrArg List.length (encodedWidth_reverse (ambientWidth n bits))
    simpa [pref, unary] using h
  have hInp : (request n bits gates wires).length = n + 1 + (bits + 1) + inp.length := by
    simp [request, inp, encNat, List.length_append]
    omega
  change n + 1 + (bits + 1) + (inp.length + 1 + ((pref ++ inp).length + 1)) ≤ _
  rw [hInp, List.length_append, hPref]
  unfold ambientWidth
  omega

/-- A single machine assembles the published native target tuple at arbitrary input width,
ticket precision, and readout. The gate code is supplied by the preceding compiler stage. -/
theorem wrapTarget_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (n bits : ℕ) (gates wires : Str),
        f (request n bits gates wires) = tup [unary (ambientWidth n bits), gates, wires] := by
  let I := ℕ × ℕ × Str × Str
  let inp (p : I) := request p.1 p.2.1 p.2.2.1 p.2.2.2
  let out (p : I) := tup [unary (ambientWidth p.1 p.2.1), p.2.2.1, p.2.2.2]
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 24) ^ 2, ∃ cf : Config,
        (flip bind (TM2.step program))^[t + 1] (some (initial (inp p))) = some cf ∧
          cf.l = none ∧ cf.stk .output = out p := by
    let L := (inp p).length
    have hBound : 24 * (L + 1) ≤ (L + 24) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    let h := weaken (compilerRun p.1 p.2.1 p.2.2.1 p.2.2.2) hBound
    have hPos : h.steps ≠ 0 := by
      intro ht
      have he := h.evals_in_steps
      rw [ht] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hTime : h.steps ≤ ((inp p).length + 24) ^ 2 := h.steps_le_m
    exact ⟨t, by omega, final (out p), he, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output program .width
    24 2 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : Stack => ([] : Str)) .input (inp p) =
          store (inp p) [] [] := by
        funext s
        cases s <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, initial, live, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun n bits gates wires => hs ⟨n, bits, gates, wires⟩⟩

/-- The realification keeps every output-wire index, including its order. -/
theorem wireList_ambientData {n : ℕ} (bits : ℕ) (readout : List (Fin n)) :
    wireList (readout.map (ambientData n bits)) = wireList readout := by
  simp [wireList, List.map_map, Function.comp_def]

/-- A polynomial-time finalizer for the exact encoded real compiler used by the verifier. -/
theorem wrapCompiledTarget_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (lam : ℕ) (C : TargetCircuit),
        f (request C.n (targetTicketBits lam C) (encCirc (compiledTargetCircuit lam C).circ)
          (wireList C.outW)) = (compiledTargetCircuit lam C).encode := by
  obtain ⟨f, hf, hs⟩ := wrapTarget_polytime
  refine ⟨f, hf, fun lam C => ?_⟩
  rw [hs]
  simp [TargetCircuit.encode, compiledTargetCircuit, wireList_ambientData]

end QSampVerif.DynamicTargetMetadata
