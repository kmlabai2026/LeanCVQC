import Theorems.Lem_QSampVerif_HonestSourceEPRInput
import Theorems.Lem_QSampVerif_HonestSourceEvalReadout

set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution E261Clock
open NativeEvalProgram NativeProgramEncoding
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private theorem replaceComm {m a b : ℕ} (l : Fin a ↪ Fin m) (r : Fin b ↪ Fin m)
    (h : ∀ i j, l i ≠ r j) (x : Qubits m) (u : Qubits a) (v : Qubits b) :
    Steane.replaceBits l (Steane.replaceBits r x v) u = Steane.replaceBits r (Steane.replaceBits l x u) v := by
  funext i
  by_cases hl : ∃ j, l j = i
  · obtain ⟨j, rfl⟩ := hl
    rw [Steane.replaceBits_inside, Steane.replaceBits_outside _ _ _ _ (fun ⟨k, hk⟩ => h j k hk.symm),
      Steane.replaceBits_inside]
  · rw [Steane.replaceBits_outside _ _ _ _ hl]
    by_cases hr : ∃ j, r j = i
    · obtain ⟨j, rfl⟩ := hr
      rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
    · rw [Steane.replaceBits_outside _ _ _ _ hr, Steane.replaceBits_outside _ _ _ _ hr,
        Steane.replaceBits_outside _ _ _ _ hl]

private theorem replaceThrough {m a b : ℕ} (l : Fin a ↪ Fin m) (r : Fin b ↪ Fin a)
    (x : Qubits m) (u : Qubits a) (v : Qubits b) :
    Steane.replaceBits l x (Steane.replaceBits r u v) =
      Steane.replaceBits (r.trans l) (Steane.replaceBits l x u) v := by
  funext i
  by_cases hl : ∃ j, l j = i
  · obtain ⟨j, rfl⟩ := hl
    rw [Steane.replaceBits_inside]
    by_cases hr : ∃ k, r k = j
    · obtain ⟨k, rfl⟩ := hr
      exact (Steane.replaceBits_inside r u v k).trans (Steane.replaceBits_inside _ _ _ k).symm
    · rw [Steane.replaceBits_outside _ _ _ _ hr,
        Steane.replaceBits_outside _ _ _ _ (fun ⟨k, hk⟩ => hr ⟨k, l.injective hk⟩),
        Steane.replaceBits_inside]
  · have hr : ¬∃ k, (r.trans l) k = i := fun ⟨k, hk⟩ => hl ⟨r k, hk⟩
    rw [Steane.replaceBits_outside _ _ _ _ hl, Steane.replaceBits_outside _ _ _ _ hr,
      Steane.replaceBits_outside _ _ _ _ hl]

private theorem Loader.before_replace {m n gates reports j : ℕ} (L : Loader m n gates reports)
    (e : Fin j ↪ Fin m) (hSrc : ∀ i q, e i ≠ L.source q)
    (hGate : ∀ i q, e i ≠ gateProgramWires L.eval q) (hRead : ∀ i q, e i ≠ readoutProgramWires L.eval q)
    (x : Qubits m) (u : Qubits j) :
    L.before (Steane.replaceBits e x u) = Steane.replaceBits e (L.before x) u := by
  rw [NativeEvalProgram.Loader.before, NativeEvalProgram.Loader.before,
    NativeWireGather.gatherBasis_replace (addressLoad L) e hSrc hRead,
    NativeWireGather.gatherBasis_replace (gateLoad L) e hSrc hGate]

private theorem Loader.before_data {m n gates reports j : ℕ} (L : Loader m n gates reports) (hFit : j ≤ n)
    (x : Qubits m) (u : Qubits j) :
    let e := (Fin.castLEEmb hFit).trans (dataWire L.eval)
    L.before (Steane.replaceBits e x u) = Steane.replaceBits e (L.before x) u := by
  let e := (Fin.castLEEmb hFit).trans (dataWire L.eval)
  apply Loader.before_replace L e
  · intro i q h
    exact L.sourceOffGate q _ h.symm
  · intro i q h
    have hi := congrArg Fin.val (L.eval.program.injective h)
    change i.val = n + (finProdFinEquiv.symm q).1.val * NativeProgramCode.recordWidth n +
      (finProdFinEquiv.symm q).2.val at hi
    have hl := i.isLt
    omega
  · intro i q h
    have he := (L.eval.dataAgreement (Fin.castLEEmb hFit i)).symm.trans h
    have hi := congrArg Fin.val (L.eval.readout.injective he)
    change i.val = n + reports + (finProdFinEquiv.symm q).1.val * n +
      (finProdFinEquiv.symm q).2.val at hi
    have hl := i.isLt
    omega

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- A spectator assignment is the fixed public-prefix basis assignment away
from the active Eval data and the retained reference. -/
def RoundBounds.initialSpectators (d : RoundBounds) (packet : Str)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (x : Qubits (d.width A)) : Prop :=
  ∀ j, (¬∃ i, d.evalInput A E hFit i = j) → (¬∃ i, d.reference A i = j) →
    x j = d.loadedBasis A packet j

private theorem initialState_evalFiber_all (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hAux : d.source.k ≤ E.N)
    (x : Qubits (d.width A)) (y : Qubits E.N) :
    d.initialState A packet (Steane.replaceBits (d.evalInput A E hFit) x y) =
      if d.initialSpectators A packet E hFit x then
        initEval E d.source.k (sourceEPR d.source.k) (y, x ∘ d.reference A)
      else 0 := by
  classical
  by_cases h : d.initialSpectators A packet E hFit x
  · rw [if_pos h]
    exact d.initialState_evalFiber A packet hPacket E hFit hAux x h y
  · rw [if_neg h]
    let z := Steane.replaceBits (d.evalInput A E hFit) x y
    have hRun := d.run_beforeEval A packet hPacket z
    change d.initialState A packet z = _ at hRun
    change d.initialState A packet z = _
    rw [hRun]
    apply if_neg
    rintro ⟨_, hSpec⟩
    apply h
    intro j hj hr
    have hInput : ¬∃ i, d.quantumInput A i = j := by
      rintro ⟨i, hi⟩
      exact hj ⟨Fin.castLEEmb hAux i, (d.evalInput_aux A E hFit hAux i).trans hi⟩
    have hz := hSpec j hInput hr
    rw [show z j = x j from Steane.replaceBits_outside _ _ _ _ hj] at hz
    exact hz

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- The classical spectator bits exclude precisely the Eval data, the retained
reference and the writable report. -/
def RoundBounds.sameSpectators (d : RoundBounds) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (x y : Qubits (d.width A)) : Prop :=
  ∀ j, (¬∃ i, d.evalInput A E hFit i = j) → (¬∃ i, d.reference A i = j) →
    (¬∃ i, d.reportWires A i = j) → x j = y j

/-- The classical compiler affects only a Boolean spectator condition.
Within each such sector the full first-step amplitudes are those of the
original homomorphic circuit acting on the exact EPR and reference vector. -/
theorem firstStep_joint_eval_static (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (hTime : M.time.eval (d.headerCode ++ packet).length ≤ d.pipeline.time)
    (hCap : (d.headerCode ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hAux : d.source.k ≤ E.N)
    (hG : E.circ.flatten.length ≤ d.pipeline.gates)
    (hRaw : f (d.headerCode ++ packet) = rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports E hFit) :
    let A := M.toTM2ComputableAux
    let P := d.firstStep A
    let e := d.evalInput A E hFit
    ∃ ready : Qubits (d.width A) → Prop,
      (∀ x y, d.sameSpectators A E hFit x y → (ready x ↔ ready y)) ∧ ∀ x,
      runLayered P.circ (loadX P.inW (padEnc packet) (zeroState (d.width A))) x =
        if ready x ∧ (x ∘ d.reportWires A = fun s => ((E.outW[s.val]?).map (x ∘ e)).getD false) then
          liftRun E.circ (initEval E d.source.k (sourceEPR d.source.k)) (x ∘ e, x ∘ d.reference A)
        else 0 := by
  classical
  let A := M.toTM2ComputableAux
  let L := d.pipeline.layout A
  let W := d.pipeline.compilerWires A
  let loader := W.loader d.pipeline.fits
  let p := Padded.circuit A d.pipeline.cap d.pipeline.time
  let a := Padded.initialBasis A d.pipeline.cap d.pipeline.time (d.headerCode ++ packet)
  let e := (Fin.castLEEmb hFit).trans (dataWire L)
  obtain ⟨b, _, _, hAmp⟩ := firstStep_eval_amplitude M d packet hPacket hTime hCap E hFit hG hRaw
  let sector (x : Qubits (d.width A)) := x ∘ d.evalBank A
  let cleared (x : Qubits (d.width A)) :=
    loader.before (Steane.replaceBits (reportWire L) (sector x) (fun _ => false))
  let base (x : Qubits (d.width A)) :=
    Steane.replaceBits (d.evalBank A) x (Steane.replaceBits W.localBank (cleared x) a)
  let live (x : Qubits (d.width A)) := installed L (evalWord E hFit) (evalRoute d.pipeline.reports E hFit) (sector x)
  let ready (x : Qubits (d.width A)) :=
    live x ∧ cleared x ∘ W.localBank = b ∧ d.initialSpectators A packet E hFit (base x)
  have hOff (i : Fin E.N) (j : Fin (d.pipeline.compilerWidth A)) : e i ≠ W.localBank j :=
    fun h => W.offGate j _ h.symm
  have hReportOffData (j : Fin d.pipeline.reports) (i : Fin E.N) : reportWire L j ≠ e i := by
    intro h
    have he := (L.dataAgreement (Fin.castLEEmb hFit i)).symm
    have hv := congrArg Fin.val (L.readout.injective (h.trans he.symm))
    change d.pipeline.data + j.val = i.val at hv
    have hi := i.isLt
    omega
  have hStatic (x y : Qubits (d.width A)) (h : d.sameSpectators A E hFit x y) : ready x ↔ ready y := by
    have hSector (j : Fin (d.pipeline.width A)) (hData : ¬∃ i, e i = j) (hReport : ¬∃ i, reportWire L i = j) :
        sector x j = sector y j := by
      apply h (d.evalBank A j)
      · rintro ⟨i, hi⟩
        exact hData ⟨i, (d.evalBank A).injective hi⟩
      · rintro ⟨i, hi⟩
        exact d.reference_off_eval A i j hi
      · rintro ⟨i, hi⟩
        exact hReport ⟨i, (d.evalBank A).injective hi⟩
    have hLive : live x ↔ live y := by
      apply installed_static L (evalWord E hFit) (evalRoute d.pipeline.reports E hFit) (sector y) (sector x)
      · intro i hi
        apply hSector
        · rintro ⟨j, hj⟩
          have he := congrArg Fin.val (L.program.injective hj)
          change j.val = i.val at he
          have hj := j.isLt
          omega
        · rintro ⟨j, hj⟩
          obtain ⟨k, hk, _⟩ := L.disjointBanks i _ hj.symm
          have he := congrArg Fin.val hk
          change i.val = k.val at he
          have hk := k.isLt
          omega
      · intro i hi
        apply hSector
        · rintro ⟨j, hj⟩
          have he := congrArg Fin.val (L.readout.injective ((L.dataAgreement (Fin.castLEEmb hFit j)).symm.trans hj))
          change j.val = i.val at he
          have hj := j.isLt
          omega
        · rintro ⟨j, hj⟩
          have he := congrArg Fin.val (L.readout.injective hj)
          change d.pipeline.data + j.val = i.val at he
          have hj := j.isLt
          omega
    have hClear :
        Steane.replaceBits (reportWire L) (sector y) (fun _ => false) =
          Steane.replaceBits e (Steane.replaceBits (reportWire L) (sector x) (fun _ => false)) (sector y ∘ e) := by
      funext j
      by_cases he : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := he
        rw [Steane.replaceBits_inside, Steane.replaceBits_outside _ _ _ _
          (fun ⟨r, hr⟩ => hReportOffData r i hr)]
        rfl
      · rw [Steane.replaceBits_outside _ _ _ _ he]
        by_cases hr : ∃ i, reportWire L i = j
        · obtain ⟨i, rfl⟩ := hr
          rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
        · rw [Steane.replaceBits_outside _ _ _ _ hr, Steane.replaceBits_outside _ _ _ _ hr, hSector j he hr]
    have hCleared : cleared y = Steane.replaceBits e (cleared x) (sector y ∘ e) := by
      dsimp only [cleared]
      rw [hClear]
      exact Loader.before_data loader hFit _ _
    have hCompiler : cleared x ∘ W.localBank = cleared y ∘ W.localBank := by
      rw [hCleared]
      funext j
      exact (Steane.replaceBits_outside _ _ _ _ (fun ⟨k, hk⟩ => hOff k j hk)).symm
    have hBase (j : Fin (d.width A)) (hj : ¬∃ i, d.evalInput A E hFit i = j)
        (hr : ¬∃ i, d.reference A i = j) : base x j = base y j := by
      dsimp only [base]
      by_cases hEval : ∃ i, d.evalBank A i = j
      · obtain ⟨i, rfl⟩ := hEval
        rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
        by_cases hLoc : ∃ k, W.localBank k = i
        · obtain ⟨k, rfl⟩ := hLoc
          rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
        · rw [Steane.replaceBits_outside _ _ _ _ hLoc, Steane.replaceBits_outside _ _ _ _ hLoc,
            hCleared, Steane.replaceBits_outside _ _ _ _ (fun ⟨k, hk⟩ => hj ⟨k, congrArg (d.evalBank A) hk⟩)]
      · rw [Steane.replaceBits_outside _ _ _ _ hEval, Steane.replaceBits_outside _ _ _ _ hEval]
        exact h j hj hr (fun ⟨i, hi⟩ => hEval ⟨reportWire L i, hi⟩)
    have hSpec : d.initialSpectators A packet E hFit (base x) ↔ d.initialSpectators A packet E hFit (base y) := by
      constructor
      · intro hx j hj hr
        rw [← hBase j hj hr, hx j hj hr]
      · intro hy j hj hr
        rw [hBase j hj hr, hy j hj hr]
    dsimp only [ready]
    rw [hLive, hCompiler, hSpec]
  refine ⟨ready, hStatic, fun x => ?_⟩
  by_cases hLive : live x
  · have hInstalled := hLive
    obtain ⟨hg, hr, hProg, hRead⟩ := hInstalled
    have hRun := hAmp x hg hr hProg hRead
    let obs : Qubits d.pipeline.reports := fun s => ((E.outW[s.val]?).map (sector x ∘ e)).getD false
    let raw (u : Qubits E.N) := Steane.replaceBits e
      (Steane.replaceBits (reportWire L) (sector x) (fun _ => false)) u
    let expression (u : Qubits E.N) :=
      if (loader.before (raw u)) ∘ W.localBank = b then
        d.initialState A packet (Steane.replaceBits (d.evalBank A) x
          (Steane.replaceBits W.localBank (loader.before (raw u)) a))
      else 0
    have hExpr (u : Qubits E.N) : expression u =
        if cleared x ∘ W.localBank = b ∧ d.initialSpectators A packet E hFit (base x) then
          initEval E d.source.k (sourceEPR d.source.k) (u, x ∘ d.reference A)
        else 0 := by
      have hB : loader.before (raw u) = Steane.replaceBits e (cleared x) u :=
        Loader.before_data loader hFit _ u
      have hF : (loader.before (raw u)) ∘ W.localBank = cleared x ∘ W.localBank := by
        rw [hB]
        funext j
        exact Steane.replaceBits_outside _ _ _ _ (fun ⟨i, hi⟩ => hOff i j hi)
      have hRest :
          Steane.replaceBits (d.evalBank A) x (Steane.replaceBits W.localBank (loader.before (raw u)) a) =
            Steane.replaceBits (d.evalInput A E hFit) (base x) u := by
        rw [hB, replaceComm W.localBank e (fun j i h => hOff i j h.symm), replaceThrough]
        rfl
      have hRef : base x ∘ d.reference A = x ∘ d.reference A := by
        funext j
        exact Steane.replaceBits_outside _ _ _ _ (fun ⟨i, hi⟩ => d.reference_off_eval A j i hi.symm)
      change (if (loader.before (raw u)) ∘ W.localBank = b then _ else (0 : ℂ)) = _
      rw [hF, hRest, initialState_evalFiber_all A d packet hPacket E hFit hAux (base x) u, hRef]
      by_cases h : cleared x ∘ W.localBank = b <;> simp [h]
    have hEq : runLayered (d.firstStep A).circ
        (loadX (d.firstStep A).inW (padEnc packet) (zeroState (d.width A))) x =
        if sector x ∘ reportWire L = obs then runLayered E.circ expression (sector x ∘ e) else 0 := hRun
    rw [hEq]
    by_cases hReport : sector x ∘ reportWire L = obs
    · rw [if_pos hReport]
      have hR : x ∘ d.reportWires A = fun s => ((E.outW[s.val]?).map (x ∘ d.evalInput A E hFit)).getD false :=
        hReport
      by_cases hRest : cleared x ∘ W.localBank = b ∧ d.initialSpectators A packet E hFit (base x)
      · have hx : ready x := ⟨hLive, hRest⟩
        rw [if_pos ⟨hx, hR⟩]
        have hF : expression = fun u => initEval E d.source.k (sourceEPR d.source.k) (u, x ∘ d.reference A) :=
          funext fun u => (hExpr u).trans (if_pos hRest)
        rw [hF]
        rfl
      · have hx : ¬ ready x := fun hx => hRest hx.2
        rw [if_neg (fun h => hx h.1)]
        have hF : expression = 0 := funext fun u => (hExpr u).trans (if_neg hRest)
        rw [hF]
        exact congrFun (Steane.runLayered_zero E.circ) (sector x ∘ e)
    · have hR : ¬ (x ∘ d.reportWires A = fun s => ((E.outW[s.val]?).map (x ∘ d.evalInput A E hFit)).getD false) :=
        hReport
      rw [if_neg hReport, if_neg (fun h => hR h.2)]
  · have hZero : runLayered (d.firstStep A).circ
      (loadX (d.firstStep A).inW (padEnc packet) (zeroState (d.width A))) x = 0 := by
      by_contra h
      exact hLive (firstStep_installed M d packet hPacket hTime hCap E hFit hG hRaw x h)
    rw [hZero, if_neg (fun h => hLive h.1.1)]

theorem firstStep_joint_eval (d : RoundBounds) (packet : Str) (hPacket : packet.length ≤ d.packetLength)
    (hTime : M.time.eval (d.headerCode ++ packet).length ≤ d.pipeline.time)
    (hCap : (d.headerCode ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hAux : d.source.k ≤ E.N)
    (hG : E.circ.flatten.length ≤ d.pipeline.gates)
    (hRaw : f (d.headerCode ++ packet) = rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports E hFit) :
    let A := M.toTM2ComputableAux
    let P := d.firstStep A
    let e := d.evalInput A E hFit
    ∃ ready : Qubits (d.width A) → Prop, ∀ x,
      runLayered P.circ (loadX P.inW (padEnc packet) (zeroState (d.width A))) x =
        if ready x ∧ (x ∘ d.reportWires A = fun s => ((E.outW[s.val]?).map (x ∘ e)).getD false) then
          liftRun E.circ (initEval E d.source.k (sourceEPR d.source.k)) (x ∘ e, x ∘ d.reference A)
        else 0 := by
  obtain ⟨ready, _, h⟩ := firstStep_joint_eval_static M d packet hPacket hTime hCap E hFit hAux hG hRaw
  exact ⟨ready, h⟩

end

end QSampVerif.HonestSourceEval
