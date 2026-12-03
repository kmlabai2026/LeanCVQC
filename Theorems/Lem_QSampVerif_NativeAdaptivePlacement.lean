import Theorems.Lem_QSampVerif_NativeFixedTranscript
import Theorems.Lem_QSampVerif_NativeRoundSerializer
import Theorems.Lem_QSampVerif_RealGateCompilation

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer
open scoped Classical

noncomputable section

/-- Place a whole native continuation on ordered wires of a persistent
larger prover core. The untouched coordinates stay available as spectators. -/
abbrev remapProver {m : ℕ} (P : Prover) (e : Fin P.n ↪ Fin m) : Prover :=
  ⟨m, P.steps.map (remapStep e)⟩

private theorem project_word {n : ℕ} (w : List (Fin n)) (a : Qubits w.length) (ψ : QState n) (x : Qubits n) :
    project w a ψ x = if w.map x = List.ofFn a then ψ x else 0 := by
  have hWord : List.ofFn (x ∘ w.get) = w.map x := by
    rw [← List.map_ofFn, show List.ofFn w.get = w from List.ofFn_getElem]
  rw [← hWord]
  unfold project
  apply if_congr _ rfl rfl
  exact ⟨fun h => congrArg List.ofFn (funext h), fun h i => congrFun (List.ofFn_injective h) i⟩

private theorem split_replace {n m : ℕ} (e : Fin n ↪ Fin m)
    (x : Qubits m) (u : Qubits n) :
    wireSubsetBasisEquiv e (Steane.replaceBits e x u) = (u, (wireSubsetBasisEquiv e x).2) := by
  apply Prod.ext
  · funext i
    exact Steane.replaceBits_inside _ _ _ _
  · funext i
    exact Steane.replaceBits_outside _ _ _ _ i.property

private def outcomeRemap {n m : ℕ} (e : Fin n ↪ Fin m) (step : RoundStep n) :
    Qubits step.outW.length ≃ Qubits (remapStep e step).outW.length :=
  Equiv.arrowCongr (finCongr (List.length_map (f := e)).symm) (Equiv.refl Bool)

private theorem outcomeRemap_word {n m : ℕ} (e : Fin n ↪ Fin m) (step : RoundStep n)
    (a : Qubits step.outW.length) :
    List.ofFn (outcomeRemap e step a) = List.ofFn a := by
  have h : step.outW.length = (remapStep e step).outW.length := (List.length_map (f := e)).symm
  exact (List.ofFn_congr h a).symm

private theorem remap_reply_fiber {n m : ℕ} (e : Fin n ↪ Fin m) (step : RoundStep n)
    (message : Str) (a : Qubits step.outW.length) (ψ : QState m)
    (s : {i : Fin m // i ∉ Set.range e} → Bool) :
    let split := wireSubsetBasisEquiv e
    let moved := remapStep e step
    (fun u => project moved.outW (outcomeRemap e step a)
      (runLayered moved.circ (loadX moved.inW (padEnc message) ψ)) (split.symm (u, s))) =
      project step.outW a
        (runLayered step.circ (loadX step.inW (padEnc message) (fun u => ψ (split.symm (u, s))))) := by
  let split := wireSubsetBasisEquiv e
  let moved := remapStep e step
  funext u
  let x := split.symm (u, s)
  have hData : x ∘ e = u := congrArg Prod.fst (split.apply_symm_apply (u, s))
  have hRead : moved.outW.map x = step.outW.map u := by
    change (step.outW.map e).map x = _
    rw [List.map_map, hData]
  have hReplace (v : Qubits n) : Steane.replaceBits e x v = split.symm (v, s) := by
    apply split.injective
    rw [split.apply_symm_apply]
    exact (split_replace e x v).trans (congrArg (fun p => (v, p.2)) (split.apply_symm_apply (u, s)))
  have hRun : runLayered moved.circ (loadX moved.inW (padEnc message) ψ) x =
      runLayered step.circ (loadX step.inW (padEnc message) (fun u => ψ (split.symm (u, s)))) u := by
    dsimp only [moved, remapStep]
    rw [singletonLayers_run, Steane.runEmbedded_apply, hData, loadX_embedded]
    simp only [hReplace]
  change project moved.outW (outcomeRemap e step a) (runLayered moved.circ
      (loadX moved.inW (padEnc message) ψ)) x = _
  rw [project_word, project_word, hRead, outcomeRemap_word, hRun]

private theorem fixed_runFrom_succ (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (i k : ℕ) (tr : Transcript) (ψ : QState P.n) :
    runFrom (party next accept) P (some [true]) i (k + 1) tr ψ =
      match P.steps[i]? with
      | none => runFrom (party next accept) P (some [true]) (i + 1) k (tr ++ [(next tr, [])]) ψ
      | some s => ∑ a : Qubits s.outW.length,
          runFrom (party next accept) P (some [true]) (i + 1) k (tr ++ [(next tr, List.ofFn a)])
            (project s.outW a (runLayered s.circ (loadX s.inW (padEnc (next tr)) ψ))) := by
  let R :=
    match P.steps[i]? with
      | none => runFrom (party next accept) P (some [true]) (i + 1) k (tr ++ [(next tr, [])]) ψ
      | some s => ∑ a : Qubits s.outW.length,
          runFrom (party next accept) P (some [true]) (i + 1) k (tr ++ [(next tr, List.ofFn a)])
            (project s.outW a (runLayered s.circ (loadX s.inW (padEnc (next tr)) ψ)))
  change ((2 : ℝ) ^ (0 : ℕ))⁻¹ * (∑ _ : Qubits 0, R) = R
  simp

/-- The actual adaptive continuation on remapped wires is the sum of
its runs on the original data fibers. Every literal message and report
is preserved through the embedding. -/
theorem runFrom_remapProver (P : Prover) {m : ℕ} (e : Fin P.n ↪ Fin m)
    (next : Transcript → Str) (accept : Transcript → Bool) (i k : ℕ) (tr : Transcript) (ψ : QState m) :
    let split := wireSubsetBasisEquiv e
    runFrom (party next accept) (remapProver P e) (some [true]) i k tr ψ =
      ∑ s : {j : Fin m // j ∉ Set.range e} → Bool,
        runFrom (party next accept) P (some [true]) i k tr (fun u => ψ (split.symm (u, s))) := by
  let split := wireSubsetBasisEquiv e
  dsimp only
  induction k generalizing i tr ψ with
  | zero =>
    simp only [runFrom]
    rw [← Finset.sum_mul]
    congr 1
    rw [← split.symm.sum_comp (fun x => ‖ψ x‖ ^ 2), Fintype.sum_prod_type, Finset.sum_comm]
  | succ k ih =>
    rw [fixed_runFrom_succ]
    simp_rw [fixed_runFrom_succ P next accept i k]
    have hs : (remapProver P e).steps[i]? = P.steps[i]?.map (remapStep e) := List.getElem?_map
    rw [hs]
    cases hstep : P.steps[i]? with
    | none => exact ih _ _ _
    | some step =>
      let moved := remapStep e step
      let lift := outcomeRemap e step
      let message := next tr
      let A := party next accept
      let Q := remapProver P e
      let big := runLayered moved.circ (loadX moved.inW (padEnc message) ψ)
      change (∑ a : Qubits moved.outW.length,
        runFrom A Q (some [true]) (i + 1) k (tr ++ [(message, List.ofFn a)]) (project moved.outW a big)) = _
      rw [← lift.sum_comp (fun a => runFrom A Q (some [true]) (i + 1) k (tr ++ [(message, List.ofFn a)])
        (project moved.outW a big))]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      have hWord : List.ofFn (lift a) = List.ofFn a := outcomeRemap_word e step a
      rw [hWord, ih]
      apply Finset.sum_congr rfl
      intro s _
      have hFiber :
          (fun u => project moved.outW (lift a) big (split.symm (u, s))) =
            project step.outW a (runLayered step.circ
              (loadX step.inW (padEnc message) (fun u => ψ (split.symm (u, s))))) :=
        remap_reply_fiber e step message a ψ s
      rw [hFiber]

/-- The continuation starts just after the given protocol prefix, keeping
the original transcript and incoming projected state. -/
theorem runFrom_after_prefix (P : Prover) (front : List (RoundStep P.n))
    (next : Transcript → Str) (accept : Transcript → Bool) (i k : ℕ) (tr : Transcript) (ψ : QState P.n) :
    runFrom (party next accept) ⟨P.n, front ++ P.steps⟩ (some [true]) (front.length + i) k tr ψ =
      runFrom (party next accept) P (some [true]) i k tr ψ := by
  induction k generalizing i tr ψ with
  | zero => rfl
  | succ k ih =>
    rw [fixed_runFrom_succ, fixed_runFrom_succ]
    have hStep : (⟨P.n, front ++ P.steps⟩ : Prover).steps[front.length + i]? = P.steps[i]? := by
      change (front ++ P.steps)[front.length + i]? = _
      rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
    rw [hStep]
    cases P.steps[i]? with
    | none =>
      rw [show front.length + i + 1 = front.length + (i + 1) by omega]
      exact ih _ _ _
    | some step =>
      apply Finset.sum_congr rfl
      intro a _
      rw [show front.length + i + 1 = front.length + (i + 1) by omega]
      exact ih _ _ _

end

end QSampVerif.NativeFixedTranscript
