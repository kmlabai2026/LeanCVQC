import Theorems.Lem_QSampVerif_NativeRuntimeResponse

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open NativePacket (coreWire packetWire withPacket)

private def tapeStep {n tape : ℕ} (s : RoundStep n) (b : MessageBank s.inW.length tape) :
    RoundStep (n + tape) where
  inW := []
  circ := runtimeResponse s b
  outW := s.outW.map (coreWire n tape)

/-- Reuse the original prover steps with messages read from an immutable
runtime buffer. The buffer may have been prepared coherently before execution. -/
abbrev runtimeProver (P : Prover) (tape : ℕ)
    (bank : (i : Fin P.steps.length) → MessageBank (P.steps[i.val]).inW.length tape) : Prover where
  n := P.n + tape
  steps := List.ofFn fun i => tapeStep (P.steps[i.val]) (bank i)

/-- Every loaded slot in the runtime buffer is the original padded message
bit, and every reused loading workspace is clean. -/
def RuntimeReady (P : Prover) {tape : ℕ}
    (bank : (i : Fin P.steps.length) → MessageBank (P.steps[i.val]).inW.length tape)
    (a : Qubits tape) (message : ℕ → Str) (cutoff : ℕ) : Prop :=
  ∀ i, i.val < cutoff → (∀ j, a ((bank i).input j) = (padEnc (message i.val)).getD j.val false) ∧
       (∀ j, a ((bank i).scratch j) = false)

private def reportEquiv {n tape : ℕ} (out : List (Fin n)) :
    Qubits (out.map (coreWire n tape)).length ≃ Qubits out.length :=
  Equiv.arrowCongr (finCongr (List.length_map (f := coreWire n tape))) (Equiv.refl Bool)

private theorem reportEquiv_raw {n tape : ℕ} (out : List (Fin n)) (a : Qubits (out.map (coreWire n tape)).length) :
    List.ofFn (reportEquiv out a) = List.ofFn a := by
  symm
  exact List.ofFn_congr (List.length_map (f := coreWire n tape)) a

private theorem project_map_withPacket {n tape : ℕ} (out : List (Fin n))
    (a : Qubits (out.map (coreWire n tape)).length) (ψ : QState n) (t : Qubits tape) :
    project (out.map (coreWire n tape)) a (withPacket ψ t) =
      withPacket (project out (reportEquiv out a) ψ) t := by
  funext x
  let e := finCongr (List.length_map (as := out) (f := coreWire n tape))
  have hReport :
      (∀ j : Fin (out.map (coreWire n tape)).length, x ((out.map (coreWire n tape)).get j) = a j) ↔
        (∀ j : Fin out.length, (x ∘ coreWire n tape) (out.get j) = reportEquiv out a j) := by
    constructor
    · intro h j
      have he := h (e.symm j)
      change x ((out.map (coreWire n tape))[(e.symm j).val]) = a (e.symm j) at he
      rw [List.getElem_map] at he
      exact he
    · intro h j
      have he := h (e j)
      have hAE : reportEquiv out a (e j) = a j := congrArg a (e.symm_apply_apply j)
      rw [hAE] at he
      change x ((out.map (coreWire n tape))[j.val]) = a j
      rw [List.getElem_map]
      exact he
  by_cases hm : ∀ j : Fin (out.map (coreWire n tape)).length, x ((out.map (coreWire n tape)).get j) = a j
  · simp only [project, NativePacket.withPacket, if_pos hm, if_pos (hReport.mp hm)]
  · simp only [project, NativePacket.withPacket, if_neg hm,
      if_neg (fun h => hm (hReport.mpr h)), ite_self]

private theorem tapeStep_project {n tape : ℕ} (s : RoundStep n)
    (bank : MessageBank s.inW.length tape) (msg : Str) (a : Qubits tape) (ψ : QState n)
    (hInput : ∀ i, a (bank.input i) = (padEnc msg).getD i.val false)
    (hScratch : ∀ j, a (bank.scratch j) = false)
    (b : Qubits (s.outW.map (coreWire n tape)).length) :
    response (some (tapeStep s bank)) [] (withPacket ψ a) b =
      withPacket (response (some s) msg ψ (reportEquiv s.outW b)) a := by
  have hNil : loadX ([] : List (Fin (n + tape))) (padEnc []) (withPacket ψ a) = withPacket ψ a := by
    funext x
    simp [loadX, xmask]
  change project (s.outW.map (coreWire n tape)) b
      (runLayered (runtimeResponse s bank) (loadX [] (padEnc []) (withPacket ψ a))) = _
  rw [hNil, runtimeResponse_run s bank msg a ψ hInput hScratch, project_map_withPacket]
  rfl

private theorem runFrom_empty_round (P : Prover) (accept : Transcript → Bool)
    (i k : ℕ) (tr : Transcript) (ψ : QState P.n) :
    let B := party (fun _ => []) accept
    runFrom B P (some [true]) i (k + 1) tr ψ =
      match P.steps[i]? with
      | none => runFrom B P (some [true]) (i + 1) k (tr ++ [([], [])]) ψ
      | some s => ∑ b : Qubits s.outW.length,
          runFrom B P (some [true]) (i + 1) k (tr ++ [([], List.ofFn b)]) (response (some s) [] ψ b) := by
  dsimp only
  let B := party (fun _ => []) accept
  change ((2 : ℝ) ^ (0 : ℕ))⁻¹ * (∑ _ : Qubits 0, match P.steps[i]? with
    | none => runFrom B P (some [true]) (i + 1) k (tr ++ [([], [])]) ψ
    | some s => ∑ b : Qubits s.outW.length,
        runFrom B P (some [true]) (i + 1) k (tr ++ [([], List.ofFn b)]) (response (some s) [] ψ b)) = _
  simp
  cases P.steps[i]? <;> rfl

/-- Runtime computation changes outgoing message storage but leaves the
original raw reply distribution and every terminal decision unchanged on a
fixed tape assignment. This proof covers an arbitrary finite prefix. -/
theorem runFrom_runtimeProver_eq (P : Prover) {tape : ℕ}
    (bank : (i : Fin P.steps.length) → MessageBank (P.steps[i.val]).inW.length tape)
    (a : Qubits tape) (message : ℕ → Str) (cutoff : ℕ) (ready : RuntimeReady P bank a message cutoff)
    (accept : List Str → Bool) (i k : ℕ) (tr runTr : Transcript) (hLen : tr.length = i) (hCut : i + k ≤ cutoff)
    (hSame : tr.map Prod.snd = runTr.map Prod.snd) (ψ : QState P.n) :
    runFrom (party (fun tr => message tr.length) (fun tr => accept (tr.map Prod.snd)))
      P (some [true]) i k tr ψ =
    runFrom (party (fun _ => []) (fun tr => accept (tr.map Prod.snd)))
      (runtimeProver P tape bank) (some [true]) i k runTr (withPacket ψ a) := by
  induction k generalizing i tr runTr ψ with
  | zero =>
    change bornWeight ψ * (if some [accept (tr.map Prod.snd)] = some [true] then 1 else 0) =
      bornWeight (withPacket ψ a) * (if some [accept (runTr.map Prod.snd)] = some [true] then 1 else 0)
    have hw : bornWeight (withPacket ψ a) = bornWeight ψ := by
      simpa [bornWeight] using NativePacket.withPacket_event ψ a (fun _ => true)
    rw [hSame, hw]
  | succ k ih =>
    have hStep :
        (runtimeProver P tape bank).steps[i]? =
          if h : i < P.steps.length then some (tapeStep P.steps[i] (bank ⟨i, h⟩)) else none :=
      List.getElem?_ofFn
    let A := party (fun tr => message tr.length) (fun tr => accept (tr.map Prod.snd))
    let B := party (fun _ => []) (fun tr => accept (tr.map Prod.snd))
    let next (b : Str) (φ : QState P.n) := runFrom A P (some [true]) (i + 1) k (tr ++ [(message i, b)]) φ
    let nextTape (b : Str) (φ : QState (P.n + tape)) :=
      runFrom B (runtimeProver P tape bank) (some [true]) (i + 1) k (runTr ++ [([], b)]) φ
    have hAdvance (b : Str) (φ : QState P.n) : next b φ = nextTape b (withPacket φ a) :=
      ih (i + 1) (tr ++ [(message i, b)]) (runTr ++ [([], b)])
        (by simp [hLen]) (by omega) (by simp [hSame]) φ
    have firstRun :
        runFrom A P (some [true]) i (k + 1) tr ψ =
        match P.steps[i]? with
        | none => next [] ψ
        | some s => ∑ b : Qubits s.outW.length, next (List.ofFn b) (response (some s) (message i) ψ b) := by
      change ((2 : ℝ) ^ (0 : ℕ))⁻¹ * (∑ _ : Qubits 0, match P.steps[i]? with
        | none => runFrom A P (some [true]) (i + 1) k (tr ++ [(message tr.length, [])]) ψ
        | some s => ∑ b : Qubits s.outW.length,
          runFrom A P (some [true]) (i + 1) k (tr ++ [(message tr.length, List.ofFn b)])
            (response (some s) (message tr.length) ψ b)) = _
      simp only [hLen, pow_zero, inv_one, one_mul]
      simp [next]
    have secondRun :
        runFrom B (runtimeProver P tape bank) (some [true]) i (k + 1) runTr (withPacket ψ a) =
        match (runtimeProver P tape bank).steps[i]? with
        | none => nextTape [] (withPacket ψ a)
        | some s => ∑ b : Qubits s.outW.length, nextTape (List.ofFn b) (response (some s) [] (withPacket ψ a) b) := by
      have he := runFrom_empty_round (runtimeProver P tape bank) (fun tr => accept (tr.map Prod.snd))
        i k runTr (withPacket ψ a)
      dsimp only at he
      exact he.trans (by cases (runtimeProver P tape bank).steps[i]? <;> rfl)
    change runFrom A P (some [true]) i (k + 1) tr ψ =
      runFrom B (runtimeProver P tape bank) (some [true]) i (k + 1) runTr (withPacket ψ a)
    rw [firstRun, secondRun, hStep]
    by_cases hi : i < P.steps.length
    · have hOld := List.getElem?_eq_getElem (l := P.steps) hi
      rw [hOld, dif_pos hi]
      let s := P.steps[i]
      let sb := bank ⟨i, hi⟩
      let e := reportEquiv (tape := tape) s.outW
      have hReady := ready ⟨i, hi⟩ (show i < cutoff by omega)
      change (∑ b : Qubits s.outW.length, next (List.ofFn b) (response (some s) (message i) ψ b)) =
        ∑ b : Qubits (s.outW.map (coreWire P.n tape)).length, nextTape (List.ofFn b) (response (some (tapeStep s sb)) [] (withPacket ψ a) b)
      symm
      refine Fintype.sum_equiv e _ _ (fun b => ?_)
      rw [tapeStep_project s sb (message i) a ψ hReady.1 hReady.2, ← reportEquiv_raw s.outW b]
      exact (hAdvance _ _).symm
    · have hOld : P.steps[i]? = none := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hi)
      rw [hOld, dif_neg hi]
      exact hAdvance _ _

/-- One circuit reads all runtime-generated messages and records each physical
response. The predicate of its raw reports has exactly the original value. -/
theorem runtimeCircuit_event (P : Prover) {tape : ℕ}
    (bank : (i : Fin P.steps.length) → MessageBank (P.steps[i.val]).inW.length tape)
    (a : Qubits tape) (message : ℕ → Str) (rounds : ℕ)
    (ready : RuntimeReady P bank a message rounds) (accept : List Str → Bool) (ψ : QState P.n) :
    let R := runtimeProver P tape bank
    let go : ℕ → Str := fun _ => []
    let out := runLayered (coherentCircuit R go 0 rounds)
      (Steane.onRegister (coherentDataWire R 0 rounds) (withPacket ψ a))
    runFrom (party (fun tr => message tr.length) (fun tr => accept (tr.map Prod.snd)))
      P (some [true]) 0 rounds [] ψ =
        ∑ x : Qubits (coherentWidth R 0 rounds),
          if accept ((pathTranscript R go 0 rounds (coherentPath R 0 rounds x)).map Prod.snd)
          then ‖out x‖ ^ 2 else 0 := by
  let R := runtimeProver P tape bank
  let detect : Transcript → Bool := fun tr => accept (tr.map Prod.snd)
  dsimp only
  rw [runFrom_runtimeProver_eq P bank a message rounds ready accept 0 rounds [] [] rfl (by omega) rfl]
  have he := runFrom_eq_paths R (fun _ => []) detect (fun _ => []) rounds (fun _ _ => rfl)
    0 rounds [] rfl (by omega) (withPacket ψ a)
  have hs := coherentCircuit_event R (fun _ => []) 0 rounds (withPacket ψ a) detect
  exact he.trans hs.symm


private theorem runtimeRound_withPacket (P : Prover) {tape : ℕ}
    (bank : (i : Fin P.steps.length) → MessageBank (P.steps[i.val]).inW.length tape)
    (a : Qubits tape) (message : ℕ → Str) (cutoff : ℕ) (ready : RuntimeReady P bank a message cutoff)
    (i : ℕ) (hi : i < cutoff) (ψ : QState P.n) :
    ∀ result : Outcome (runtimeProver P tape bank).steps[i]?,
      ∃ φ : QState P.n, response (runtimeProver P tape bank).steps[i]? [] (withPacket ψ a) result =
        withPacket φ a := by
  have hStep : (runtimeProver P tape bank).steps[i]? =
      if h : i < P.steps.length then some (tapeStep P.steps[i] (bank ⟨i, h⟩)) else none :=
    List.getElem?_ofFn
  rw [hStep]
  by_cases hP : i < P.steps.length
  · rw [dif_pos hP]
    intro result
    let s := P.steps[i]
    let b := bank ⟨i, hP⟩
    have h := ready ⟨i, hP⟩ hi
    exact ⟨_, tapeStep_project s b (message i) a ψ h.1 h.2 result⟩
  · rw [dif_neg hP]
    intro result
    exact ⟨ψ, rfl⟩

theorem runtimePath_withPacket (P : Prover) {tape : ℕ}
    (bank : (i : Fin P.steps.length) → MessageBank (P.steps[i.val]).inW.length tape)
    (a : Qubits tape) (message : ℕ → Str) (cutoff : ℕ) (ready : RuntimeReady P bank a message cutoff)
    (i k : ℕ) (hCutoff : i + k ≤ cutoff) (ψ : QState P.n) (path : Path (runtimeProver P tape bank) i k) :
    ∃ φ : QState P.n, pathState (runtimeProver P tape bank) (fun _ => []) i k path (withPacket ψ a) = withPacket φ a := by
  induction k generalizing i ψ with
  | zero => exact ⟨ψ, rfl⟩
  | succ k ih =>
    let R := runtimeProver P tape bank
    change Outcome R.steps[i]? × Path R (i + 1) k at path
    obtain ⟨o, rest⟩ := path
    obtain ⟨χ, hχ⟩ := runtimeRound_withPacket P bank a message cutoff ready i (by omega) ψ o
    change ∃ φ : QState P.n, pathState R (fun _ => []) (i + 1) k rest (response R.steps[i]? [] (withPacket ψ a) o) =
      withPacket φ a
    rw [hχ]
    exact ih (i + 1) (by omega) χ rest

/-- All nonzero fibers of the runtime recorder retain the original prepared
tape assignment. This holds for arbitrary prover states and transcripts. -/
theorem runtimeCircuit_tape_support (P : Prover) {tape : ℕ}
    (bank : (i : Fin P.steps.length) → MessageBank (P.steps[i.val]).inW.length tape)
    (a : Qubits tape) (message : ℕ → Str) (rounds : ℕ)
    (ready : RuntimeReady P bank a message rounds) (ψ : QState P.n) :
    let R := runtimeProver P tape bank
    let data := coherentDataWire R 0 rounds
    let out := runLayered (coherentCircuit R (fun _ => []) 0 rounds) (Steane.onRegister data (withPacket ψ a))
    ∀ x : Qubits (coherentWidth R 0 rounds), out x ≠ 0 → x ∘ (packetWire P.n tape).trans data = a := by
  let R := runtimeProver P tape bank
  let data := coherentDataWire R 0 rounds
  dsimp only
  intro x hx
  have hFiber := coherentCircuit_fiber R (fun _ => []) 0 rounds (withPacket ψ a) x
  obtain ⟨φ, hφ⟩ := runtimePath_withPacket P bank a message rounds ready 0 rounds
    (by omega) ψ (coherentPath R 0 rounds x)
  rw [hφ] at hFiber
  change runLayered (coherentCircuit R (fun _ => []) 0 rounds) (Steane.onRegister data (withPacket ψ a)) x ≠ 0 at hx
  rw [hFiber] at hx
  by_contra h
  exact hx (if_neg h)

end QSampVerif.NativeFixedTranscript
