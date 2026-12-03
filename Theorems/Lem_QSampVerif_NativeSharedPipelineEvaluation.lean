import Theorems.Lem_QSampVerif_NativeSharedPipelineBranch

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer NativeFixedTranscript BoundedStackExecution Turing NativeProgramEncoding E261Clock
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- The current interval consists of fresh zero wires. The shared data and
all preceding workspace wires may carry an arbitrary joint quantum state. -/
def SharedPipelinePlacement.WorkspaceZero (R : SharedPipelinePlacement A) (ψ : QState R.ambient) : Prop :=
  ∀ x, ψ x ≠ 0 → ∀ j : Fin R.ambient,
    R.fresh ≤ j.val → j.val < R.fresh+(R.bounds.width A-R.bounds.data) → x j = false

/-- The basis assignment obtained by restoring the current private workspace
while retaining the shared core and all other physical coordinates. -/
def SharedPipelinePlacement.restoreWorkspace (R : SharedPipelinePlacement A) (x : Qubits R.ambient) : Qubits R.ambient :=
  let e := dataWire (R.bounds.layout A)
  Steane.replaceBits (R.wires A) x (Steane.replaceBits e (fun _ => false) (x ∘ R.core A))

private theorem restoreWorkspace_core (R : SharedPipelinePlacement A) (x : Qubits R.ambient) :
    R.restoreWorkspace A x ∘ R.core A = x ∘ R.core A := by
  funext i
  let e := dataWire (R.bounds.layout A)
  have hi : R.core A i = R.wires A (e i) := (congrFun (congrArg DFunLike.coe (R.dataWire_eq_core A)) i).symm
  change R.restoreWorkspace A x (R.core A i) = x (R.core A i)
  conv_lhs => rw [hi]
  unfold SharedPipelinePlacement.restoreWorkspace
  rw [Steane.replaceBits_inside,Steane.replaceBits_inside]
  rfl

private theorem replace_restoreWorkspace (R : SharedPipelinePlacement A) (x : Qubits R.ambient) (u : Qubits R.bounds.data) :
    Steane.replaceBits (R.core A) (R.restoreWorkspace A x) u =
      Steane.replaceBits (R.wires A) x (Steane.replaceBits (dataWire (R.bounds.layout A)) (fun _ => false) u) := by
  let e := dataWire (R.bounds.layout A)
  let f := R.wires A
  have hE : e.trans f = R.core A := R.dataWire_eq_core A
  funext j
  by_cases hOn : ∃ i, f i = j
  · obtain ⟨i,rfl⟩ := hOn
    rw [Steane.replaceBits_inside]
    by_cases hCore : ∃ k, e k = i
    · obtain ⟨k,rfl⟩ := hCore
      rw [← hE]
      exact (Steane.replaceBits_inside (e.trans f) _ _ k).trans (Steane.replaceBits_inside e _ _ k).symm
    · have hOutside : ¬∃ k, R.core A k = f i := by
        rw [← hE]
        rintro ⟨k,hk⟩
        exact hCore ⟨k,f.injective hk⟩
      rw [Steane.replaceBits_outside _ _ _ _ hOutside,Steane.replaceBits_outside _ _ _ _ hCore]
      unfold SharedPipelinePlacement.restoreWorkspace
      rw [Steane.replaceBits_inside,Steane.replaceBits_outside _ _ _ _ hCore]
  · have hOutside : ¬∃ k, R.core A k = j := by
      rw [← hE]
      rintro ⟨k,hk⟩
      exact hOn ⟨e k,hk⟩
    rw [Steane.replaceBits_outside _ _ _ _ hOutside,Steane.replaceBits_outside _ _ _ _ hOn]
    exact Steane.replaceBits_outside _ _ _ _ hOn

private theorem sharedWorkspace_fiber (R : SharedPipelinePlacement A) (ψ : QState R.ambient)
    (hReady : R.WorkspaceZero A ψ) (x : Qubits R.ambient) :
    let e := dataWire (R.bounds.layout A)
    let f := R.wires A
    let input (u : Qubits R.bounds.data) := ψ (Steane.replaceBits f x (Steane.replaceBits e (fun _ => false) u))
    (fun y => ψ (Steane.replaceBits f x y)) = dataWithWorkspace e input (fun _ => false) := by
  intro e f input
  funext y
  change ψ (Steane.replaceBits f x y) = (if ∀ j ∉ Set.range e, y j = false then input (y ∘ e) else 0)
  split
  · rename_i h
    have hY : Steane.replaceBits e (fun _ => false) (y ∘ e) = y := by
      funext j
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i,rfl⟩ := hj
        exact Steane.replaceBits_inside _ _ _ _
      · rw [Steane.replaceBits_outside _ _ _ _ hj,h j hj]
    unfold input
    rw [hY]
  · rename_i h
    by_contra hn
    apply h
    intro j hj
    have hBounds := R.workspace_bounds A j hj
    exact (Steane.replaceBits_inside f x y j).symm.trans (hReady _ hn (f j) hBounds.1 hBounds.2)

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- The actual embedded Eval branch applies the exact decoded Eval circuit to
its original shared wires. It preserves joint amplitudes with every
spectator outside the current workspace interval. The only extra factor is
fixed by the literal verifier program and the observed physical report. -/
theorem SharedPipelinePlacement.rawResponse_eval (R : SharedPipelinePlacement M.toTM2ComputableAux)
    (c : Layered R.bounds.data) (reports : List (Fin R.bounds.data)) (hGates : c.flatten.length ≤ R.bounds.gates)
    (hDecoder : f (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl) =
      rawEvalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl)
    (hTime : M.time.eval (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl).length ≤ R.bounds.time)
    (hBound : (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl).length +
      R.bounds.time*pushMax M.tm.m ≤ R.bounds.cap)
    (ψ : QState R.ambient) (hReady : R.WorkspaceZero M.toTM2ComputableAux ψ) (reply : Qubits R.bounds.reports) :
    let A := M.toTM2ComputableAux
    let d := R.bounds
    let msg := evalProgram d.data d.gates d.reports (fullEval c reports) le_rfl
    rawResponse (some (R.step A)) msg (List.ofFn reply) ψ = fun x =>
      (if desiredReport reports (x ∘ R.core A) = reply then
        runLayered (Steane.embedCircuit (R.core A) c) ψ (R.restoreWorkspace A x) else 0) *
      d.branchWorkspace M msg reply (x ∘ R.wires A) := by
  intro A d msg
  let e := dataWire (d.layout A)
  let embed := R.wires A
  have he := R.dataWire_eq_core A
  change e.trans embed = R.core A at he
  funext x
  let input (u : Qubits d.data) := ψ (Steane.replaceBits embed x (Steane.replaceBits e (fun _ => false) u))
  have hFiber : (fun y => ψ (Steane.replaceBits embed x y)) = dataWithWorkspace e input (fun _ => false) :=
    sharedWorkspace_fiber A R ψ hReady x
  have hDirect : runLayered (Steane.embedCircuit (R.core A) c) ψ (R.restoreWorkspace A x) =
      runLayered c input (x ∘ R.core A) := by
    rw [Steane.runEmbedded_apply,restoreWorkspace_core]
    congr 1
    funext u
    rw [replace_restoreWorkspace]
  have h := rawResponse_remapStep_apply embed (d.roundStep A) msg (List.ofFn reply) ψ x
  change rawResponse (some (R.step A)) msg (List.ofFn reply) ψ x = _ at h
  rw [h,hFiber,hDirect]
  have hLocal := d.rawResponse_eval M c reports hGates hDecoder hTime hBound input reply
  have ha := congrFun hLocal (x ∘ embed)
  change _ = (if desiredReport reports (x ∘ e.trans embed) = reply then runLayered c input (x ∘ e.trans embed) else 0) *
    d.branchWorkspace M msg reply (x ∘ embed) at ha
  rw [he] at ha
  exact ha

private theorem rawResponse_remapStep_zero_outside {n m : ℕ} (e : Fin n ↪ Fin m) (s : RoundStep n)
    (msg raw : Str) (ψ : QState m) (j : Fin m) (hj : j ∉ Set.range e)
    (h : ∀ x, ψ x ≠ 0 → x j = false) (x : Qubits m) :
    rawResponse (some (remapStep e s)) msg raw ψ x ≠ 0 → x j = false := by
  intro hn
  by_contra hBad
  apply hn
  have hZero : (fun y => ψ (Steane.replaceBits e x y)) = 0 := by
    funext y
    by_contra hy
    exact hBad ((Steane.replaceBits_outside _ _ _ _ hj).symm.trans (h _ hy))
  rw [rawResponse_remapStep_apply,hZero]
  unfold rawResponse loadX
  change (if _ then runLayered s.circ (fun _ : Qubits n => 0) (x ∘ e) else 0) = 0
  rw [Steane.runLayered_zero]
  exact ite_self _

private theorem rawResponse_widenPipelinePrefixStep {n m : ℕ} (h : n ≤ m) (s : RoundStep n)
    (msg raw : Str) (ψ : QState m) :
    rawResponse (some (widenPipelinePrefixStep h s)) msg raw ψ =
      rawResponse (some (remapStep (Fin.castLEEmb h) s)) msg raw ψ := by
  funext x
  let e := Fin.castLEEmb h
  change (if (s.outW.map e).map x = raw then runLayered (Steane.embedCircuit e s.circ)
    (loadX (s.inW.map e) (padEnc msg) ψ) x else 0) = _
  change _ = (if (s.outW.map e).map x = raw then runLayered (singletonLayers (Steane.embedCircuit e s.circ))
    (loadX (s.inW.map e) (padEnc msg) ψ) x else 0)
  rw [singletonLayers_run]

/-- A measured shared Eval round leaves every later private interval clean,
including when its incoming core is entangled with earlier report banks. -/
theorem sharedPipelineAt_preserves_later_workspace (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    (rounds : ℕ) (i j : Fin rounds) (hij : i < j) (msg raw : Str)
    (ψ : QState (P.n+rounds*(d.width A-d.data))) :
    let first := sharedPipelineAt A P d hData rounds i
    let later := sharedPipelineAt A P d hData rounds j
    later.WorkspaceZero A ψ → later.WorkspaceZero A (rawResponse (some (first.step A)) msg raw ψ) := by
  intro first later hClean x hx l hlo hhi
  apply rawResponse_remapStep_zero_outside (first.wires A) (d.roundStep A) msg raw ψ l _
    (fun y hy => hClean y hy l hlo hhi) x hx
  rintro ⟨s,hs⟩
  by_cases h : s ∈ Set.range (dataWire (d.layout A))
  · obtain ⟨z,rfl⟩ := h
    have hv := congrArg Fin.val hs
    have hValue : z.val = l.val := (first.dataWire_val A z).symm.trans hv
    have hz := z.isLt
    change P.n+j.val*(d.width A-d.data) ≤ l.val at hlo
    omega
  · have hb := (first.workspace_bounds A s h).2
    rw [hs] at hb
    change l.val < P.n+i.val*(d.width A-d.data)+(d.width A-d.data) at hb
    change P.n+j.val*(d.width A-d.data) ≤ l.val at hlo
    have hj := Nat.mul_le_mul_right (d.width A-d.data) (Nat.succ_le_of_lt hij)
    rw [Nat.succ_mul] at hj
    omega

/-- Every earlier appended or original round preserves the workspace of
the scheduled Eval round, for every message and every raw reply. -/
theorem appendSharedPipeline_workspace_before (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    (rounds : ℕ) (j : Fin rounds) (k : ℕ) (hk : k < P.steps.length+j.val) (msg raw : Str)
    (ψ : QState (P.n+rounds*(d.width A-d.data))) :
    let R := sharedPipelineAt A P d hData rounds j
    let Q := appendSharedPipeline A P d hData rounds
    R.WorkspaceZero A ψ → R.WorkspaceZero A (rawResponse Q.steps[k]? msg raw ψ) := by
  intro R Q hClean
  by_cases hOld : k < P.steps.length
  · let before := P.steps.map (widenPipelinePrefixStep (Nat.le_add_right P.n (rounds*(d.width A-d.data))))
    let after : List (RoundStep (P.n+rounds*(d.width A-d.data))) :=
      List.ofFn (fun i : Fin rounds => (sharedPipelineAt A P d hData rounds i).step A)
    let s := P.steps[k]'hOld
    have hAt : Q.steps[k]? = some (widenPipelinePrefixStep (Nat.le_add_right ..) s) := by
      have hBefore : k < before.length := by simpa only [before,List.length_map] using hOld
      change (before ++ after)[k]? = _
      rw [List.getElem?_append_left hBefore]
      unfold before
      rw [List.getElem?_map,List.getElem?_eq_getElem hOld]
      rfl
    erw [hAt,rawResponse_widenPipelinePrefixStep]
    intro x hx l hl hr
    apply rawResponse_remapStep_zero_outside _ s msg raw ψ l _ (fun y hy => hClean y hy l hl hr) x hx
    rintro ⟨i,hi⟩
    have hVal := congrArg Fin.val hi
    change i.val = l.val at hVal
    change P.n+j.val*(d.width A-d.data) ≤ l.val at hl
    have hh := i.isLt
    omega
  · let i : Fin rounds := ⟨k-P.steps.length,by have h := j.isLt; omega⟩
    have hIndex : k = P.steps.length+i.val := by dsimp only [i]; omega
    have hij : i < j := by change k-P.steps.length < j.val; omega
    have hAt : Q.steps[k]? = some ((sharedPipelineAt A P d hData rounds i).step A) :=
      hIndex.symm ▸ appendSharedPipeline_step_at A P d hData rounds i
    erw [hAt]
    exact sharedPipelineAt_preserves_later_workspace A P d hData rounds i j hij msg raw ψ hClean

/-- Every prefix ending by a scheduled Eval round leaves that round's
private interval zero when started from the actual initialized prover. -/
theorem appendSharedPipeline_workspace_after_prefix (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    (rounds : ℕ) (j : Fin rounds) (next : Transcript → Str) (k : ℕ) (hBefore : k ≤ P.steps.length+j.val)
    (a : Path (appendSharedPipeline A P d hData rounds) 0 k) :
    let Q := appendSharedPipeline A P d hData rounds
    let R := sharedPipelineAt A P d hData rounds j
    R.WorkspaceZero A (adaptivePath Q next 0 k a [] (zeroState Q.n)).2 := by
  intro Q R
  have hRun (i k : ℕ) (hCut : i+k ≤ P.steps.length+j.val) (a : Path Q i k) (tr : Transcript) (ψ : QState Q.n)
      (hReady : R.WorkspaceZero A ψ) : R.WorkspaceZero A (adaptivePath Q next i k a tr ψ).2 := by
    induction k generalizing i tr ψ with
    | zero => exact hReady
    | succ k ih =>
      obtain ⟨q,rest⟩ := a
      let step := Q.steps[i]?
      let msg := next tr
      let raw := reply step q
      have hSupported := appendSharedPipeline_workspace_before A P d hData rounds j i (by omega) msg raw ψ hReady
      change R.WorkspaceZero A (rawResponse step msg raw ψ) at hSupported
      erw [rawResponse_reply step msg q ψ] at hSupported
      exact ih (i+1) (by omega) rest (tr++[(msg,raw)]) (response step msg ψ q) hSupported
  apply hRun 0 k (by omega) a [] (zeroState Q.n)
  intro y hy l hlo hhi
  by_contra hn
  apply hy
  exact if_neg (fun hz => hn (congrFun hz l))

/-- The scheduled workspace is still zero when its Eval round begins. -/
theorem appendSharedPipeline_workspace_on_path (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    (rounds : ℕ) (j : Fin rounds) (next : Transcript → Str)
    (a : Path (appendSharedPipeline A P d hData rounds) 0 (P.steps.length+j.val)) :
    let Q := appendSharedPipeline A P d hData rounds
    let R := sharedPipelineAt A P d hData rounds j
    R.WorkspaceZero A (adaptivePath Q next 0 (P.steps.length+j.val) a [] (zeroState Q.n)).2 :=
  appendSharedPipeline_workspace_after_prefix A P d hData rounds j next _ le_rfl a

end

end QSampVerif.NativeEvalProgram
