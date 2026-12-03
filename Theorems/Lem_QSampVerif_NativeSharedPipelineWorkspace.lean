import Theorems.Lem_QSampVerif_NativeSharedPipelineEvaluation

set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeProgramEncoding BoundedStackExecution E261Clock
open NativeFixedTranscript NativeRoundSerializer Steane
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private def agreeOff {n m : ℕ} (e : Fin n ↪ Fin m) (x y : Qubits m) : Prop :=
  ∀ i ∉ Set.range e, x i = y i

private theorem dataWithWorkspace_one {n m : ℕ} (e : Fin n ↪ Fin m) (x y : Qubits m) :
    dataWithWorkspace e (fun _ => 1) y x = if agreeOff e x y then 1 else 0 := by
  unfold dataWithWorkspace agreeOff
  by_cases h : ∀ i ∉ Set.range e, x i = y i
  · simp only [if_pos h]
  · simp only [if_neg h]

private theorem agreeOff_iff_replace {n m : ℕ} (e : Fin n ↪ Fin m) (x y : Qubits m) :
    agreeOff e x y ↔ x = replaceBits e y (x ∘ e) := by
  constructor
  · intro h
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      exact (replaceBits_inside e y (x ∘ e) j).symm
    · rw [replaceBits_outside _ _ _ _ hi,h i hi]
  · intro h i hi
    exact (congrFun h i).trans (replaceBits_outside _ _ _ _ hi)

private theorem agreeOff_commuting {n m : ℕ} (e : Fin n ↪ Fin m) (f : Qubits m ≃ Qubits m)
    (hComm : ∀ x u, f (replaceBits e x u) = replaceBits e (f x) u) (x y : Qubits m) :
    agreeOff e (f x) (f y) ↔ agreeOff e x y := by
  rw [agreeOff_iff_replace,agreeOff_iff_replace]
  constructor
  · intro h
    apply f.injective
    rw [hComm]
    have hData : f x ∘ e = x ∘ e := by
      have hSelf := (agreeOff_iff_replace e x x).mp (fun _ _ => rfl)
      conv_lhs => rw [hSelf,hComm]
      exact funext (replaceBits_inside _ _ _)
    rw [← hData]
    exact h
  · intro h
    have he := congrArg f h
    rw [hComm] at he
    have hData : f x ∘ e = x ∘ e := by
      funext i
      exact (congrFun he (e i)).trans (replaceBits_inside e (f y) (x ∘ e) i)
    rw [hData]
    exact he

private theorem agreeOff_before {m n gates reports : ℕ} {L : Layout m n gates reports}
    (loader : Loader m n gates reports) (hL : loader.eval = L) (x y : Qubits m) :
    agreeOff (dataWire L) (loader.before x) y ↔ agreeOff (dataWire L) x (loader.loaded y) := by
  subst L
  let f : Qubits m ≃ Qubits m :=
    ⟨loader.before,loader.loaded,loader.loaded_before,fun x => by
      unfold Loader.before Loader.loaded
      rw [NativeWireGather.gatherBasis_involution,NativeWireGather.gatherBasis_involution]⟩
  have h := agreeOff_commuting (dataWire loader.eval) f (fun x u =>
    HonestSourceEval.Loader.before_data loader (le_refl n) x u) x (loader.loaded y)
  change agreeOff (dataWire loader.eval) (loader.before x) (loader.before (loader.loaded y)) ↔ _ at h
  rw [show loader.before (loader.loaded y) = y from f.right_inv y] at h
  exact h

private theorem agreeOff_reportXor {m n gates reports : ℕ} (L : Layout m n gates reports)
    (a : Qubits reports) (x y : Qubits m) :
    agreeOff (dataWire L) (reportXorBasis L a x) y ↔
      agreeOff (dataWire L) x (reportXorBasis L a y) := by
  unfold agreeOff
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _
  by_cases hi : i ∈ Set.range (reportWire L)
  · obtain ⟨j,rfl⟩ := hi
    simp only [reportXorBasis,replaceBits_inside]
    cases x (reportWire L j) <;> cases y (reportWire L j) <;> cases a j <;> decide
  · simp only [reportXorBasis,replaceBits_outside _ _ _ _ hi]

private theorem agreeOff_compiler {m n gates reports cap width : ℕ} {L : Layout m n gates reports}
    (W : CompilerWires L width cap) (mask x : Qubits m) (b : Qubits width) :
    ((x ∘ W.localBank = b) ∧ agreeOff (dataWire L)
      (replaceBits W.localBank x (mask ∘ W.localBank)) mask) ↔
      agreeOff (dataWire L) x (replaceBits W.localBank mask b) := by
  constructor
  · rintro ⟨hB,hRest⟩ i hi
    by_cases hc : i ∈ Set.range W.localBank
    · obtain ⟨j,rfl⟩ := hc
      rw [replaceBits_inside]
      exact congrFun hB j
    · rw [replaceBits_outside _ _ _ _ hc]
      exact (replaceBits_outside _ _ _ _ hc).symm.trans (hRest i hi)
  · intro h
    constructor
    · funext j
      have hj : W.localBank j ∉ Set.range (dataWire L) := by
        rintro ⟨i,hi⟩
        exact W.offGate j _ hi.symm
      exact (h _ hj).trans (replaceBits_inside _ _ _ _)
    · intro i hi
      by_cases hc : i ∈ Set.range W.localBank
      · obtain ⟨j,rfl⟩ := hc
        exact replaceBits_inside _ _ _ _
      · rw [replaceBits_outside _ _ _ _ hc]
        exact (h _ hi).trans (replaceBits_outside _ _ _ _ hc)

private theorem CompilerWires.preparation_workspace {m n gates reports cap width : ℕ}
    {L : Layout m n gates reports} (W : CompilerWires L width cap)
    (hCap : gates * NativeProgramCode.recordWidth n+reports*n ≤ cap)
    (p : Layered width) (mask : Qubits m) (b : Qubits width)
    (hp : runLayered p (basisAmplitudes (mask ∘ W.localBank)) = basisAmplitudes b) :
    runLayered (W.preparation hCap p) (dataWithWorkspace (dataWire L) (fun _ => 1) mask) =
      dataWithWorkspace (dataWire L) (fun _ => 1)
        ((W.loader hCap).loaded (replaceBits W.localBank mask b)) := by
  let e := dataWire L
  let state := dataWithWorkspace e (fun _ => 1) mask
  have hSeed (x : Qubits m) (hx : x ∘ W.localBank ≠ mask ∘ W.localBank) : state x = 0 := by
    apply if_neg
    intro h
    apply hx
    funext i
    apply h
    rintro ⟨j,hj⟩
    exact W.offGate i _ hj.symm
  funext x
  let z := (W.loader hCap).before x
  rw [W.preparation_run hCap p (mask ∘ W.localBank) b hp _ hSeed]
  unfold state
  rw [dataWithWorkspace_one,dataWithWorkspace_one]
  change (if z ∘ W.localBank = b then
    (if agreeOff e (replaceBits W.localBank z (mask ∘ W.localBank)) mask then (1 : ℂ) else 0) else 0) =
    (if agreeOff e x ((W.loader hCap).loaded (replaceBits W.localBank mask b)) then 1 else 0)
  erw [← agreeOff_before (W.loader hCap) rfl,← agreeOff_compiler W mask z b]
  by_cases hb : z ∘ W.localBank = b
  · rw [if_pos hb]
    by_cases hr : agreeOff e (replaceBits W.localBank z (mask ∘ W.localBank)) mask
    · rw [if_pos hr,if_pos (And.intro hb hr)]
    · rw [if_neg hr,if_neg (fun h => hr h.2)]
  · rw [if_neg hb,if_neg (fun h => hb h.1)]

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- The compiler and report scratch have a single classical basis assignment
for each literal message and report branch, independent of the shared state. -/
theorem PipelineBounds.branchWorkspace_basis (d : PipelineBounds) (msg : Str)
    (hTime : M.time.eval msg.length ≤ d.time)
    (hBound : msg.length+d.time*pushMax M.tm.m ≤ d.cap) (reply : Qubits d.reports) :
    let A := M.toTM2ComputableAux
    ∃ w : Qubits (d.width A), d.branchWorkspace M msg reply =
      dataWithWorkspace (dataWire (d.layout A)) (fun _ => 1) w := by
  intro A
  let L := d.layout A
  let W := d.compilerWires A
  let mask := xmask (List.ofFn (d.inputWire A)) (padEnc msg)
  let a := Padded.initialBasis A d.cap d.time msg
  have hMask : mask ∘ W.localBank = a := by
    funext i
    unfold mask
    rw [Padded.xmask_ofFn]
    change replaceBits ((Padded.inputWire A d.cap d.time).trans W.localBank)
      (fun _ => false) (paddedBank d.cap msg) (W.localBank i) =
      replaceBits (Padded.inputWire A d.cap d.time) (fun _ => false) (paddedBank d.cap msg) i
    by_cases hi : i ∈ Set.range (Padded.inputWire A d.cap d.time)
    · obtain ⟨j,rfl⟩ := hi
      rw [show W.localBank (Padded.inputWire A d.cap d.time j) =
        ((Padded.inputWire A d.cap d.time).trans W.localBank) j from rfl,
        replaceBits_inside,replaceBits_inside]
    · rw [replaceBits_outside _ _ _ _ (fun ⟨j,hj⟩ => hi ⟨j,W.localBank.injective hj⟩),
        replaceBits_outside _ _ _ _ hi]
  obtain ⟨b,hp,_⟩ := Padded.circuit_padded_correct M msg d.time d.cap hTime hBound
  have hp' : runLayered (Padded.circuit A d.cap d.time) (basisAmplitudes (mask ∘ W.localBank)) =
      basisAmplitudes b := by rw [hMask,hp]
  let w := (W.loader d.fits).loaded (replaceBits W.localBank mask b)
  refine ⟨reportXorBasis L reply w,?_⟩
  funext x
  change runLayered (W.preparation d.fits (Padded.circuit A d.cap d.time))
    (dataWithWorkspace (dataWire L) (fun _ => 1) mask) (reportXorBasis L reply x) = _
  rw [W.preparation_workspace d.fits (Padded.circuit A d.cap d.time) mask b hp',
    dataWithWorkspace_one,dataWithWorkspace_one]
  change (if agreeOff (dataWire L) (reportXorBasis L reply x) w then (1 : ℂ) else 0) =
    (if agreeOff (dataWire L) x (reportXorBasis L reply w) then 1 else 0)
  rw [agreeOff_reportXor]

/-- The exact direct projection records the padded ordered word and retains
the ambient post-measurement state as an unnormalized vector. -/
def SharedPipelinePlacement.evalBranch (R : SharedPipelinePlacement M.toTM2ComputableAux)
    (c : Layered R.bounds.data) (reports : List (Fin R.bounds.data)) (ψ : QState R.ambient)
    (reply : Qubits R.bounds.reports) : QState R.ambient :=
  fun x => if desiredReport reports (x ∘ R.core M.toTM2ComputableAux) = reply then
    runLayered (embedCircuit (R.core M.toTM2ComputableAux) c) ψ x else 0

/-- Conditioning on the literal shared Eval report differs from direct native
evaluation by a fixed XOR mask supported in the current fresh interval. -/
theorem SharedPipelinePlacement.rawResponse_eval_xor (R : SharedPipelinePlacement M.toTM2ComputableAux)
    (c : Layered R.bounds.data) (reports : List (Fin R.bounds.data)) (hGates : c.flatten.length ≤ R.bounds.gates)
    (hDecoder : f (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl) =
      rawEvalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl)
    (hTime : M.time.eval (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl).length ≤ R.bounds.time)
    (hBound : (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl).length +
      R.bounds.time*pushMax M.tm.m ≤ R.bounds.cap) (reply : Qubits R.bounds.reports) :
    let A := M.toTM2ComputableAux
    let msg := evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl
    ∃ mask : Qubits R.ambient,
      (∀ j, j.val < R.fresh ∨ R.fresh+(R.bounds.width A-R.bounds.data) ≤ j.val → mask j = false) ∧
      ∀ ψ, R.WorkspaceZero A ψ → ∀ x,
        rawResponse (some (R.step A)) msg (List.ofFn reply) ψ (fun j => xor (x j) (mask j)) =
          R.evalBranch M c reports ψ reply x := by
  intro A msg
  let e := dataWire (R.bounds.layout A)
  let g := R.wires A
  have hCore : e.trans g = R.core A := R.dataWire_eq_core A
  obtain ⟨w,hw⟩ := R.bounds.branchWorkspace_basis M msg hTime hBound reply
  let mask (j : Fin R.ambient) : Bool :=
    if h : ∃ i ∉ Set.range e, g i = j then w h.choose else false
  let toggle (x : Qubits R.ambient) : Qubits R.ambient := fun j => xor (x j) (mask j)
  have hMask (i : Fin (R.bounds.width A)) (hi : i ∉ Set.range e) : mask (g i) = w i := by
    let h : ∃ j ∉ Set.range e, g j = g i := ⟨i,hi,rfl⟩
    unfold mask
    rw [dif_pos h,g.injective h.choose_spec.2]
  have hOff (j : Fin R.ambient) (hj : ¬ ∃ i ∉ Set.range e, g i = j) : mask j = false := dif_neg hj
  have hCoreToggle (x : Qubits R.ambient) : toggle x ∘ R.core A = x ∘ R.core A := by
    rw [← hCore]
    funext j
    change xor (x (g (e j))) (mask (g (e j))) = x (g (e j))
    rw [hOff _ (fun ⟨i,hi,hj⟩ => hi ⟨j,(g.injective hj).symm⟩),Bool.xor_false]
  refine ⟨mask,?_ ,?_⟩
  · intro j hj
    apply hOff
    rintro ⟨i,hi,rfl⟩
    obtain ⟨hlo,hhi⟩ := R.workspace_bounds A i hi
    exact hj.elim (Nat.not_lt_of_ge hlo) (Nat.not_le_of_gt hhi)
  · intro ψ hReady x
    have hLaw := congrFun (R.rawResponse_eval M c reports hGates hDecoder hTime hBound ψ hReady reply) (toggle x)
    change rawResponse (some (R.step A)) msg (List.ofFn reply) ψ (toggle x) = _ at hLaw
    change rawResponse (some (R.step A)) msg (List.ofFn reply) ψ (toggle x) = _
    rw [hLaw,hCoreToggle,hw,dataWithWorkspace_one]
    have hWorkspace : agreeOff e (toggle x ∘ g) w ↔ agreeOff e (x ∘ g) (fun _ => false) := by
      unfold agreeOff
      apply forall_congr'
      intro i
      apply imp_congr_right
      intro hi
      change xor (x (g i)) (mask (g i)) = w i ↔ x (g i) = false
      rw [hMask i hi]
      cases x (g i) <;> cases w i <;> decide
    change ((if desiredReport reports (x ∘ R.core A) = reply then
      runLayered (embedCircuit (R.core A) c) ψ (R.restoreWorkspace A (toggle x)) else 0) *
      (if agreeOff e (toggle x ∘ g) w then (1 : ℂ) else 0)) = R.evalBranch M c reports ψ reply x
    change _ = if desiredReport reports (x ∘ R.core A) = reply then
      runLayered (embedCircuit (R.core A) c) ψ x else 0
    rw [hWorkspace]
    by_cases hClean : agreeOff e (x ∘ g) (fun _ => false)
    · have hRestore : R.restoreWorkspace A (toggle x) = x := by
        unfold SharedPipelinePlacement.restoreWorkspace
        change replaceBits g (toggle x) (replaceBits e (fun _ => false) (toggle x ∘ R.core A)) = x
        rw [hCoreToggle]
        funext j
        by_cases hj : j ∈ Set.range g
        · obtain ⟨i,rfl⟩ := hj
          rw [replaceBits_inside]
          by_cases hi : i ∈ Set.range e
          · obtain ⟨k,rfl⟩ := hi
            rw [replaceBits_inside,← hCore]
            rfl
          · rw [replaceBits_outside _ _ _ _ hi]
            exact (hClean i hi).symm
        · rw [replaceBits_outside _ _ _ _ hj]
          change xor (x j) (mask j) = x j
          rw [hOff _ (fun ⟨i,_,hi⟩ => hj ⟨i,hi⟩),Bool.xor_false]
      simp only [hClean,if_true,hRestore,mul_one]
    · have hRun : runLayered (embedCircuit (R.core A) c) ψ x = 0 := by
        rw [runEmbedded_apply]
        have hZero : (fun v => ψ (replaceBits (R.core A) x v)) = 0 := by
          funext v
          by_contra hn
          apply hClean
          intro i hi
          have hOffCore : g i ∉ Set.range (R.core A) := by
            rw [← hCore]
            rintro ⟨k,hk⟩
            exact hi ⟨k,g.injective hk⟩
          obtain ⟨hl,hr⟩ := R.workspace_bounds A i hi
          exact (replaceBits_outside _ _ _ _ hOffCore).symm.trans (hReady _ hn (g i) hl hr)
        rw [hZero]
        exact congrFun (runLayered_zero c) _
      simp only [hClean,if_false,mul_zero,hRun,ite_self]

/-- Pointwise XOR by a fixed classical mask gives a reversible basis permutation. -/
theorem xorMask_involutive {n : ℕ} (mask : Qubits n) :
    Function.Involutive (fun x : Qubits n => fun j => xor (x j) (mask j)) := by
  intro x
  funext j
  change xor (xor (x j) (mask j)) (mask j) = x j
  cases x j <;> cases mask j <;> rfl

/-- The corresponding basis permutation is independent of the incoming state
and fixes every wire outside the current private interval. -/
theorem SharedPipelinePlacement.rawResponse_eval_equiv (R : SharedPipelinePlacement M.toTM2ComputableAux)
    (c : Layered R.bounds.data) (reports : List (Fin R.bounds.data)) (hGates : c.flatten.length ≤ R.bounds.gates)
    (hDecoder : f (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl) =
      rawEvalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl)
    (hTime : M.time.eval (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl).length ≤ R.bounds.time)
    (hBound : (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl).length +
      R.bounds.time*pushMax M.tm.m ≤ R.bounds.cap) (reply : Qubits R.bounds.reports) :
    let A := M.toTM2ComputableAux
    let msg := evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl
    ∃ flip : Equiv.Perm (Qubits R.ambient),
      (∀ x j, j.val < R.fresh ∨ R.fresh+(R.bounds.width A-R.bounds.data) ≤ j.val → flip x j = x j) ∧
      ∀ ψ, R.WorkspaceZero A ψ → ∀ x,
        rawResponse (some (R.step A)) msg (List.ofFn reply) ψ (flip x) =
          R.evalBranch M c reports ψ reply x := by
  intro A msg
  obtain ⟨mask,hMask,hLaw⟩ := R.rawResponse_eval_xor M c reports hGates hDecoder hTime hBound reply
  refine ⟨(xorMask_involutive mask).toPerm,?_ ,hLaw⟩
  intro x j hj
  change xor (x j) (mask j) = x j
  rw [hMask j hj,Bool.xor_false]

/-- The padded physical round has the exact Born weight of the corresponding
direct native projection, on every previous measured history. -/
theorem SharedPipelinePlacement.rawResponse_eval_weight (R : SharedPipelinePlacement M.toTM2ComputableAux)
    (c : Layered R.bounds.data) (reports : List (Fin R.bounds.data)) (hGates : c.flatten.length ≤ R.bounds.gates)
    (hDecoder : f (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl) =
      rawEvalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl)
    (hTime : M.time.eval (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl).length ≤ R.bounds.time)
    (hBound : (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl).length +
      R.bounds.time*pushMax M.tm.m ≤ R.bounds.cap)
    (ψ : QState R.ambient) (hReady : R.WorkspaceZero M.toTM2ComputableAux ψ) (reply : Qubits R.bounds.reports) :
    let A := M.toTM2ComputableAux
    let msg := evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl
    bornWeight (rawResponse (some (R.step A)) msg (List.ofFn reply) ψ) =
      bornWeight (R.evalBranch M c reports ψ reply) := by
  intro A msg
  obtain ⟨flip,_,hFlip⟩ := R.rawResponse_eval_equiv M c reports hGates hDecoder hTime hBound reply
  unfold bornWeight
  exact (Fintype.sum_equiv flip _ _ fun x => by rw [hFlip ψ hReady x]).symm

end

end QSampVerif.NativeEvalProgram
