import Theorems.Lem_QSampVerif_NativeSharedPipelineLiteral

set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution NativeFixedTranscript
open NativeProgramEncoding Steane
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- The verifier program and sampled raw report of one scheduled Eval round. -/
structure SharedEvalRecord (core gates reports : ℕ) where
  circuit : EvalCircuit
  dataFits : circuit.N ≤ core
  gatesFit : circuit.circ.flatten.length ≤ gates
  reply : Qubits reports

def xorBits {n : ℕ} (mask x : Qubits n) : Qubits n := fun j => xor (x j) (mask j)

private theorem xorBits_replace {n m : ℕ} (e : Fin n ↪ Fin m) (mask x : Qubits m)
    (v : Qubits n) (hMask : ∀ j, mask (e j) = false) :
    xorBits mask (replaceBits e x v) = replaceBits e (xorBits mask x) v := by
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    simp only [xorBits,replaceBits_inside,hMask,Bool.xor_false]
  · simp only [xorBits,replaceBits_outside _ _ _ _ hj]

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

private theorem evalCircuitBranch_xor (R : SharedPipelinePlacement M.toTM2ComputableAux)
    (E : EvalCircuit) (hFit : E.N ≤ R.bounds.data) (ψ : QState R.ambient)
    (reply : Qubits R.bounds.reports) (mask : Qubits R.ambient)
    (hMask : ∀ j, mask (R.core M.toTM2ComputableAux j) = false) :
    R.evalCircuitBranch M E hFit (ψ ∘ xorBits mask) reply =
      R.evalCircuitBranch M E hFit ψ reply ∘ xorBits mask := by
  let e := (Fin.castLEEmb hFit).trans (R.core M.toTM2ComputableAux)
  have hE (j : Fin E.N) : mask (e j) = false := hMask ((Fin.castLEEmb hFit) j)
  funext x
  have hCore : xorBits mask x ∘ e = x ∘ e := by
    funext j
    change xor (x (e j)) (mask (e j)) = x (e j)
    rw [hE,Bool.xor_false]
  change (if desiredReport E.outW (x ∘ e) = reply then runLayered (embedCircuit e E.circ) (ψ ∘ xorBits mask) x else 0) =
    (if desiredReport E.outW (xorBits mask x ∘ e) = reply then runLayered (embedCircuit e E.circ) ψ (xorBits mask x) else 0)
  rw [runEmbedded_apply,runEmbedded_apply,hCore]
  have hFiber : (fun v => (ψ ∘ xorBits mask) (replaceBits e x v)) =
      fun v => ψ (replaceBits e (xorBits mask x) v) := by
    funext v
    exact congrArg ψ (xorBits_replace e mask x v hE)
  rw [hFiber]

variable (P : Prover) (gates reports rounds : ℕ)

private abbrev replayBounds := sharedEvalBounds M P.n gates reports

abbrev sharedEvalPlacement (i : Fin rounds) :=
  sharedPipelineAt M.toTM2ComputableAux P (replayBounds M P gates reports) rfl rounds i

abbrev sharedEvalWidth := (appendSharedPipeline M.toTM2ComputableAux P
  (replayBounds M P gates reports) rfl rounds).n

/-- The actual appended prover operator at the round named by a recorded pair. -/
def sharedEvalReplayStep (ψ : QState (sharedEvalWidth M P gates reports rounds))
    (r : Fin rounds × SharedEvalRecord P.n gates reports) : QState (sharedEvalWidth M P gates reports rounds) :=
  let R := sharedEvalPlacement M P gates reports rounds r.1
  let v := r.2
  rawResponse (some (R.step M.toTM2ComputableAux))
    (evalProgram P.n gates reports v.circuit v.dataFits) (List.ofFn v.reply) ψ

/-- The same report applied directly to the original quantum circuit. -/
def sharedEvalDirectStep (ψ : QState (sharedEvalWidth M P gates reports rounds))
    (r : Fin rounds × SharedEvalRecord P.n gates reports) : QState (sharedEvalWidth M P gates reports rounds) :=
  (sharedEvalPlacement M P gates reports rounds r.1).evalCircuitBranch M r.2.circuit r.2.dataFits ψ r.2.reply

theorem sharedEvalReplayStep_literal (ψ : QState (sharedEvalWidth M P gates reports rounds))
    (r : Fin rounds × SharedEvalRecord P.n gates reports) :
    let Q := appendSharedPipeline M.toTM2ComputableAux P (replayBounds M P gates reports) rfl rounds
    sharedEvalReplayStep M P gates reports rounds ψ r =
      rawResponse Q.steps[P.steps.length+r.1.val]? (evalProgram P.n gates reports r.2.circuit r.2.dataFits)
        (List.ofFn r.2.reply) ψ := by
  intro Q
  erw [appendSharedPipeline_step_at M.toTM2ComputableAux P (replayBounds M P gates reports) rfl rounds r.1]
  rfl

/-- A change of basis on the interpreter workspace commutes with every
chronological direct Eval step on the original core. -/
theorem sharedEvalDirect_fold_xor (records : List (Fin rounds × SharedEvalRecord P.n gates reports))
    (ψ : QState (sharedEvalWidth M P gates reports rounds)) (mask : Qubits (sharedEvalWidth M P gates reports rounds))
    (hMask : ∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → mask j = false) :
    records.foldl (sharedEvalDirectStep M P gates reports rounds) (ψ ∘ xorBits mask) =
      records.foldl (sharedEvalDirectStep M P gates reports rounds) ψ ∘ xorBits mask := by
  induction records generalizing ψ with
  | nil => rfl
  | cons r rest ih =>
    have h := evalCircuitBranch_xor M (sharedEvalPlacement M P gates reports rounds r.1) r.2.circuit r.2.dataFits
      ψ r.2.reply mask (fun j => hMask _ j.isLt)
    change sharedEvalDirectStep M P gates reports rounds (ψ ∘ xorBits mask) r =
      sharedEvalDirectStep M P gates reports rounds ψ r ∘ xorBits mask at h
    rw [List.foldl_cons,List.foldl_cons,h,ih]

/-- Every chronological list of the literal shared Eval reports has the
same conditional state as the direct circuit list after fixed XORs on
private workspace. The XORs fix the entire original prover core. -/
theorem sharedEvalReplay_exact (records : List (Fin rounds × SharedEvalRecord P.n gates reports))
    (hOrder : records.Pairwise (fun a b => a.1 < b.1)) (ψ : QState (sharedEvalWidth M P gates reports rounds))
    (hClean : ∀ r ∈ records, (sharedEvalPlacement M P gates reports rounds r.1).WorkspaceZero M.toTM2ComputableAux ψ)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    ∃ mask : Qubits (sharedEvalWidth M P gates reports rounds),
      (∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → mask j = false) ∧
      ∀ x, records.foldl (sharedEvalReplayStep M P gates reports rounds) ψ (xorBits mask x) =
        records.foldl (sharedEvalDirectStep M P gates reports rounds) ψ x := by
  induction records generalizing ψ with
  | nil =>
    refine ⟨fun _ => false,fun _ _ => rfl,fun x => ?_⟩
    exact congrArg ψ (funext fun _ => Bool.xor_false _)
  | cons r rest ih =>
    let A := M.toTM2ComputableAux
    let d := replayBounds M P gates reports
    let R := sharedEvalPlacement M P gates reports rounds r.1
    let real := sharedEvalReplayStep M P gates reports rounds ψ r
    let ideal := sharedEvalDirectStep M P gates reports rounds ψ r
    have hReady : R.WorkspaceZero A ψ := hClean r (List.mem_cons_self)
    obtain ⟨localMask,hMask,hStep⟩ := R.rawResponse_literal_eval_xor M r.2.circuit r.2.dataFits r.2.gatesFit
      hDecoder rfl r.2.reply
    let mask : Qubits (sharedEvalWidth M P gates reports rounds) := localMask
    have hStep' : ∀ x, real (xorBits mask x) = ideal x := hStep ψ hReady
    have hCore (j : Fin (sharedEvalWidth M P gates reports rounds)) (hj : j.val < P.n) : mask j = false :=
      hMask j (Or.inl (by
        change j.val < P.n+r.1.val*(d.width A-d.data)
        omega))
    have hReindex : real = ideal ∘ xorBits mask := by
      funext x
      have h := hStep' (xorBits mask x)
      change real (xorBits mask (xorBits mask x)) = _ at h
      rw [show xorBits mask (xorBits mask x) = x from xorMask_involutive mask x] at h
      exact h
    have hLater (s : Fin rounds × SharedEvalRecord P.n gates reports) (hs : s ∈ rest) :
        (sharedEvalPlacement M P gates reports rounds s.1).WorkspaceZero A real :=
      sharedPipelineAt_preserves_later_workspace A P d rfl rounds r.1 s.1
        ((List.pairwise_cons.mp hOrder).1 s hs) _ _ ψ (hClean s (List.mem_cons_of_mem _ hs))
    obtain ⟨later,hLaterCore,hReplay⟩ := ih (List.pairwise_cons.mp hOrder).2 real hLater
    refine ⟨fun j => xor (mask j) (later j),?_,?_⟩
    · intro j hj
      change xor (mask j) (later j) = false
      rw [hCore j hj,hLaterCore j hj]
      rfl
    intro x
    have hCompose : xorBits (fun j => xor (mask j) (later j)) x = xorBits later (xorBits mask x) := by
      funext j
      change xor (x j) (xor (mask j) (later j)) = xor (xor (x j) (mask j)) (later j)
      exact (Bool.xor_assoc _ _ _).symm
    change rest.foldl (sharedEvalReplayStep M P gates reports rounds) real
      (xorBits (fun j => xor (mask j) (later j)) x) =
        rest.foldl (sharedEvalDirectStep M P gates reports rounds) ideal x
    rw [hCompose,hReplay,hReindex,sharedEvalDirect_fold_xor M P gates reports rounds rest ideal mask hCore]
    change rest.foldl (sharedEvalDirectStep M P gates reports rounds) ideal (xorBits mask (xorBits mask x)) = _
    rw [show xorBits mask (xorBits mask x) = x from xorMask_involutive mask x]

/-- The literal and direct conditional trajectories have equal Born weight
for every fixed chronological report path. -/
theorem sharedEvalReplay_weight (records : List (Fin rounds × SharedEvalRecord P.n gates reports))
    (hOrder : records.Pairwise (fun a b => a.1 < b.1)) (ψ : QState (sharedEvalWidth M P gates reports rounds))
    (hClean : ∀ r ∈ records, (sharedEvalPlacement M P gates reports rounds r.1).WorkspaceZero M.toTM2ComputableAux ψ)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    bornWeight (records.foldl (sharedEvalReplayStep M P gates reports rounds) ψ) =
      bornWeight (records.foldl (sharedEvalDirectStep M P gates reports rounds) ψ) := by
  obtain ⟨mask,_,hLaw⟩ := sharedEvalReplay_exact M P gates reports rounds records hOrder ψ hClean hDecoder
  unfold bornWeight
  exact (Fintype.sum_equiv (xorMask_involutive mask).toPerm _ _ fun x =>
    congrArg (fun z : ℂ => ‖z‖ ^ 2) (hLaw x).symm).symm

end

end QSampVerif.NativeEvalProgram
