import Theorems.Lem_QSampVerif_RSPTagEffect
import Theorems.Lem_QSampVerif_NativeEvalCompilerMeasure

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeEvalProgram NativeProgramEncoding IndependentEnsembleHybrid
open BoundedStackExecution Turing E261Clock
open scoped Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private theorem load_compiler_commutes_data {m n : ℕ} (e : Fin n ↪ Fin m) (program : Layered n)
    (ws : List (Fin m)) (packet : Str) (hDisjoint : ∀ i, xmask ws packet (e i) = false) (ψ : QState m) :
    runLayered (Steane.embedCircuit e program) (loadX ws packet ψ) =
      loadX ws packet (runLayered (Steane.embedCircuit e program) ψ) := by
  funext x
  let mask := xmask ws packet
  let toggle (x : Qubits m) : Qubits m := fun i => xor (x i) (mask i)
  have hData : toggle x ∘ e = x ∘ e := by
    funext i
    change xor (x (e i)) (mask (e i)) = x (e i)
    rw [show mask (e i) = false from hDisjoint i, Bool.xor_false]
  change runLayered (Steane.embedCircuit e program) (loadX ws packet ψ) x =
    runLayered (Steane.embedCircuit e program) ψ (toggle x)
  rw [Steane.runEmbedded_apply, Steane.runEmbedded_apply, hData]
  have hFiber (v : Qubits n) : loadX ws packet ψ (Steane.replaceBits e x v) =
      ψ (Steane.replaceBits e (toggle x) v) := congrArg ψ (replace_xor_mask e x mask hDisjoint v)
  simp only [hFiber]

private theorem load_compiler_report_mass {m n : ℕ} (e : Fin n ↪ Fin m) (program : Layered n)
    (ports : List (Fin n)) (ws : List (Fin m)) (packet : Str)
    (hDisjoint : ∀ i, xmask ws packet (e i) = false) (ψ : QState m) (accept : Str → Bool) :
    (∑ x : Qubits m, if accept (ports.map (x ∘ e)) then
        ‖runLayered (Steane.embedCircuit e program) (loadX ws packet ψ) x‖ ^ 2 else 0) =
      ∑ x : Qubits m, if accept (ports.map (x ∘ e)) then
        ‖runLayered (Steane.embedCircuit e program) ψ x‖ ^ 2 else 0 := by
  let mask := xmask ws packet
  let toggle (x : Qubits m) : Qubits m := fun i => xor (x i) (mask i)
  have hData (x : Qubits m) : toggle x ∘ e = x ∘ e := by
    funext i
    change xor (x (e i)) (mask (e i)) = x (e i)
    rw [show mask (e i) = false from hDisjoint i, Bool.xor_false]
  have hRun (x : Qubits m) : runLayered (Steane.embedCircuit e program) (loadX ws packet ψ) x =
      runLayered (Steane.embedCircuit e program) ψ (toggle x) :=
    congrFun (load_compiler_commutes_data e program ws packet hDisjoint ψ) x
  have hToggle : Function.Involutive toggle := by
    intro x
    funext i
    change xor (xor (x i) (mask i)) (mask i) = x i
    cases x i <;> cases mask i <;> rfl
  let score (x : Qubits m) := if accept (ports.map (x ∘ e)) then
      ‖runLayered (Steane.embedCircuit e program) ψ x‖ ^ 2 else 0
  calc
    _ = ∑ x, score (toggle x) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [score, hRun, hData]
    _ = _ := Equiv.sum_comp hToggle.toPerm score

/-- A native circuit reading only an embedded bank tests exactly the reduced
ensemble of that bank. The sum traces out all spectator basis coordinates. -/
theorem nativeRoundEffect_embedded {m n : ℕ} (e : Fin n ↪ Fin m) (c : Layered n)
    (report : List (Fin n)) (accept : Str → Bool) (ψ : QState m) :
    let split := wireSubsetBasisEquiv e
    let physical : RoundStep m := ⟨[], Steane.embedCircuit e c, report.map e⟩
    let symbolic : RoundStep n := ⟨[], c, report⟩
    (quad (nativeRoundEffect physical [] accept) ψ).re =
      ∑ s : {j : Fin m // j ∉ Set.range e} → Bool,
        (quad (nativeRoundEffect symbolic [] accept) (fun u => ψ (split.symm (u, s)))).re := by
  let split := wireSubsetBasisEquiv e
  let physical : RoundStep m := ⟨[], Steane.embedCircuit e c, report.map e⟩
  let symbolic : RoundStep n := ⟨[], c, report⟩
  let slice (s : {j : Fin m // j ∉ Set.range e} → Bool) : QState n := fun u => ψ (split.symm (u, s))
  have hLeft : (quad (nativeRoundEffect physical [] accept) ψ).re = ∑ x : Qubits m,
      if accept (report.map (x ∘ e)) then ‖runLayered (Steane.embedCircuit e c) ψ x‖ ^ 2 else 0 := by
    rw [nativeRoundEffect_evaluate, project_summed_reports]
    have hLoad : loadX physical.inW (padEnc []) ψ = ψ := empty_load ψ
    rw [hLoad]
    apply Finset.sum_congr rfl
    intro x _
    change (if accept ((report.map e).map x) then ‖runLayered (Steane.embedCircuit e c) ψ x‖ ^ 2 else 0) = _
    rw [List.map_map]
  have hRight (s : {j : Fin m // j ∉ Set.range e} → Bool) :
      (quad (nativeRoundEffect symbolic [] accept) (slice s)).re = ∑ u : Qubits n,
        if accept (report.map u) then ‖runLayered c (slice s) u‖ ^ 2 else 0 := by
    rw [nativeRoundEffect_evaluate, project_summed_reports]
    simp only [symbolic, empty_load]
  change (quad (nativeRoundEffect physical [] accept) ψ).re =
    ∑ s, (quad (nativeRoundEffect symbolic [] accept) (slice s)).re
  rw [hLeft]
  simp_rw [hRight]
  rw [← split.symm.sum_comp (fun x => if accept (report.map (x ∘ e)) then
    ‖runLayered (Steane.embedCircuit e c) ψ x‖ ^ 2 else 0), Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro u _
  let x := split.symm (u, s)
  have hProj : x ∘ e = u := congrArg Prod.fst (split.apply_symm_apply (u, s))
  have hReplace (v : Qubits n) : Steane.replaceBits e x v = split.symm (v, s) := by
    apply split.injective
    rw [split.apply_symm_apply]
    apply Prod.ext
    · funext i
      exact Steane.replaceBits_inside _ _ _ _
    · funext j
      exact (Steane.replaceBits_outside _ _ _ _ (fun ⟨k, hk⟩ => j.2 ⟨k, hk⟩)).trans
        (congrFun (congrArg Prod.snd (split.apply_symm_apply (u, s))) j)
  change (if accept (report.map (x ∘ e)) then ‖runLayered (Steane.embedCircuit e c) ψ x‖ ^ 2 else 0) = _
  rw [Steane.runEmbedded_apply, hProj]
  simp only [hReplace, slice]

variable {r : ℕ} [NeZero r] {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

omit [NeZero r] in
/-- An exact compiled tag program tests the same Born mass as its direct
native circuit. The statement also permits appending a routing circuit. -/
theorem TagRoundBounds.effect_eq_compiled (d : TagRoundBounds r) (packet : Str)
    (hPacket : packet.length ≤ d.packetLength)
    (hTime : M.time.eval (d.header ++ packet).length ≤ d.pipeline.time)
    (hCap : (d.header ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap)
    (c : Layered d.pipeline.data) (reports : List (Fin d.pipeline.data))
    (hG : c.flatten.length ≤ d.pipeline.gates) (hR : reports.length = d.pipeline.reports)
    (hRaw : f (d.header ++ packet) =
      rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports (fullEval c reports) (Nat.le_refl _))
    (ψ : QState (d.width M.toTM2ComputableAux))
    (hReady : TagInterpreterReady (d.pipeline.compilerWires M.toTM2ComputableAux) (fun _ => false) ψ)
    (pass : Str → Bool) :
    let A := M.toTM2ComputableAux
    let e := dataWire (d.pipeline.layout A)
    let direct : RoundStep (d.width A) := ⟨[], Steane.embedCircuit e c, reports.map e⟩
    (quad (nativeRoundEffect (d.step A) packet pass) ψ).re =
      (quad (nativeRoundEffect direct [] pass) ψ).re := by
  let A := M.toTM2ComputableAux
  let lay := d.pipeline.layout A
  let W := d.pipeline.compilerWires A
  let e := dataWire lay
  let w := d.header ++ packet
  let direct : RoundStep (d.width A) := ⟨[], Steane.embedCircuit e c, reports.map e⟩
  obtain ⟨b, hp, hOut⟩ := Padded.circuit_padded_correct M w d.pipeline.time d.pipeline.cap hTime hCap
  change b ∘ W.paddedOutput = paddedBank d.pipeline.cap (f w) at hOut
  rw [hRaw] at hOut
  have hRead (x : Qubits (d.width A)) : (d.step A).outW.map x = List.ofFn (x ∘ reportWire lay) := by
    change (List.ofFn (reportWire lay)).map x = _
    exact List.map_ofFn
  have hMask (i : Fin d.pipeline.data) : xmask (List.ofFn (d.pipeline.inputWire A)) (padEnc w) (e i) = false := by
    rw [Padded.xmask_ofFn]
    apply Steane.replaceBits_outside
    rintro ⟨j, hj⟩
    exact W.offGate (Padded.inputWire A d.pipeline.cap d.pipeline.time j) (Fin.castLEEmb (by
      unfold NativeProgramCode.width NativeProgramInterpreter.width; omega) i) hj
  change (quad (nativeRoundEffect (d.step A) packet pass) ψ).re = (quad (nativeRoundEffect direct [] pass) ψ).re
  rw [nativeRoundEffect_evaluate, nativeRoundEffect_evaluate, project_summed_reports, project_summed_reports,
    d.step_run A packet hPacket ψ]
  have hLoad : loadX direct.inW (padEnc []) ψ = ψ := empty_load ψ
  rw [hLoad]
  have hDirect (x : Qubits (d.width A)) : direct.outW.map x = reports.map (x ∘ e) := by
    change (reports.map e).map x = _
    rw [List.map_map]
  simp only [hRead, hDirect]
  let p := Padded.circuit A d.pipeline.cap d.pipeline.time
  let a := Padded.initialBasis A d.pipeline.cap d.pipeline.time w
  let φ := loadX (List.ofFn (d.pipeline.inputWire A)) (padEnc w) ψ
  have hCompiled := W.report_mass d.pipeline.fits p a b hp c reports hG hR hOut φ (d.loaded_ready A w ψ hReady) pass
  change (∑ x : Qubits (d.width A), if pass (List.ofFn (x ∘ reportWire lay)) then
      ‖runLayered (W.circuit d.pipeline.fits p) φ x‖ ^ 2 else 0) =
    ∑ x : Qubits (d.width A), if pass (reports.map (x ∘ e)) then ‖runLayered (Steane.embedCircuit e c) ψ x‖ ^ 2 else 0
  rw [hCompiled]
  exact load_compiler_report_mass e c reports _ _ hMask ψ pass

private theorem project_word {n : ℕ} (w : List (Fin n)) (a : Qubits w.length) (ψ : QState n) (x : Qubits n) :
    project w a ψ x = if w.map x = List.ofFn a then ψ x else 0 := by
  have hWord : List.ofFn (x ∘ w.get) = w.map x := by
    rw [← List.map_ofFn, show List.ofFn w.get = w from List.ofFn_getElem]
  rw [← hWord]
  unfold project
  apply if_congr _ rfl rfl
  exact ⟨fun h => congrArg List.ofFn (funext h),
    fun h i => congrFun (List.ofFn_injective h) i⟩

omit [NeZero r] in
/-- The projected physical tag round applies the direct native projection
to its quantum data. The packet input, compiler preparation and fixed
reply writing act only on the other coordinates. -/
theorem TagRoundBounds.compiled_reply_state (d : TagRoundBounds r) (packet : Str)
    (hPacket : packet.length ≤ d.packetLength)
    (hTime : M.time.eval (d.header ++ packet).length ≤ d.pipeline.time)
    (hCap : (d.header ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap)
    (c : Layered d.pipeline.data) (reports : List (Fin d.pipeline.data))
    (hG : c.flatten.length ≤ d.pipeline.gates) (hR : reports.length = d.pipeline.reports)
    (hRaw : f (d.header ++ packet) =
      rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports (fullEval c reports) (Nat.le_refl _))
    (ψ : QState (d.width M.toTM2ComputableAux))
    (hReady : TagInterpreterReady (d.pipeline.compilerWires M.toTM2ComputableAux) (fun _ => false) ψ) :
    let A := M.toTM2ComputableAux
    let lay := d.pipeline.layout A
    let W := d.pipeline.compilerWires A
    let p := Padded.circuit A d.pipeline.cap d.pipeline.time
    let w := d.header ++ packet
    let e := dataWire lay
    ∀ (report : Qubits (d.step A).outW.length),
      let reply : Qubits d.pipeline.reports := fun j => report (Fin.cast List.length_ofFn.symm j)
      let selected : QState (d.width A) := fun y =>
        if reports.map (y ∘ e) = List.ofFn reply then runLayered (Steane.embedCircuit e c) ψ y else 0
      project (d.step A).outW report (runLayered (d.step A).circ (loadX (d.step A).inW (padEnc packet) ψ)) =
        runLayered (W.preparation d.pipeline.fits p)
          (loadX (List.ofFn (d.pipeline.inputWire A)) (padEnc w) selected) ∘ reportXorBasis lay reply := by
  let A := M.toTM2ComputableAux
  let lay := d.pipeline.layout A
  let W := d.pipeline.compilerWires A
  let e := dataWire lay
  let w := d.header ++ packet
  let p := Padded.circuit A d.pipeline.cap d.pipeline.time
  let a := Padded.initialBasis A d.pipeline.cap d.pipeline.time w
  let ws := List.ofFn (d.pipeline.inputWire A)
  let φ := loadX ws (padEnc w) ψ
  obtain ⟨b, hp, hOut⟩ := Padded.circuit_padded_correct M w d.pipeline.time d.pipeline.cap hTime hCap
  change b ∘ W.paddedOutput = paddedBank d.pipeline.cap (f w) at hOut
  rw [hRaw] at hOut
  have hMask (i : Fin d.pipeline.data) : xmask ws (padEnc w) (e i) = false := by
    change xmask (List.ofFn (d.pipeline.inputWire A)) (padEnc w) (e i) = false
    rw [Padded.xmask_ofFn]
    apply Steane.replaceBits_outside
    rintro ⟨j, hj⟩
    exact W.offGate (Padded.inputWire A d.pipeline.cap d.pipeline.time j) (Fin.castLEEmb (by
      unfold NativeProgramCode.width NativeProgramInterpreter.width; omega) i) hj
  dsimp only
  intro report
  let reply : Qubits d.pipeline.reports := fun j => report (Fin.cast List.length_ofFn.symm j)
  let selected : QState (d.width A) := fun y =>
    if reports.map (y ∘ e) = List.ofFn reply then runLayered (Steane.embedCircuit e c) ψ y else 0
  have hLen : (d.step A).outW.length = d.pipeline.reports := List.length_ofFn
  have hReply : List.ofFn reply = List.ofFn report := (List.ofFn_congr hLen report).symm
  have hRead (x : Qubits (d.width A)) : (d.step A).outW.map x = List.ofFn (x ∘ reportWire lay) := by
    change (List.ofFn (reportWire lay)).map x = _
    exact List.map_ofFn
  have hLoad :
      (fun y => if reports.map (y ∘ e) = List.ofFn reply then runLayered (Steane.embedCircuit e c) φ y else 0) =
        loadX ws (padEnc w) selected := by
    funext y
    let toggle (i : Fin (d.width A)) := xor (y i) (xmask ws (padEnc w) i)
    have hData : toggle ∘ e = y ∘ e := by
      funext i
      change xor (y (e i)) (xmask ws (padEnc w) (e i)) = y (e i)
      rw [hMask, Bool.xor_false]
    change _ = if reports.map (toggle ∘ e) = List.ofFn reply then
      runLayered (Steane.embedCircuit e c) ψ toggle else 0
    rw [hData, show runLayered (Steane.embedCircuit e c) φ =
      loadX ws (padEnc w) (runLayered (Steane.embedCircuit e c) ψ) from
        load_compiler_commutes_data e c ws (padEnc w) hMask ψ]
    rfl
  funext x
  rw [project_word]
  have hObserved : (d.step A).outW.map x = List.ofFn report ↔ x ∘ reportWire lay = reply := by
    rw [hRead x, ← hReply]
    exact List.ofFn_injective.eq_iff
  have hValue (z : ℂ) : (if (d.step A).outW.map x = List.ofFn report then z else 0) =
      if x ∘ reportWire lay = reply then z else 0 := if_congr hObserved rfl rfl
  rw [hValue, d.step_run A packet hPacket ψ]
  change (if x ∘ reportWire lay = reply then runLayered (W.circuit d.pipeline.fits p) φ x else 0) =
    runLayered (W.preparation d.pipeline.fits p) (loadX ws (padEnc w) selected) (reportXorBasis lay reply x)
  rw [← hLoad]
  exact W.circuit_selected_state d.pipeline.fits p a b hp c reports hG hR hOut φ (d.loaded_ready A w ψ hReady) reply x

/-- The literal final round has the same acceptance effect as direct Bell
measurements on the retained banks, even when their states are arbitrary. -/
theorem TagRoundBounds.effect_eq_direct (d : TagRoundBounds r) (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin d.pipeline.data)
    (hPacket : (rspVerifierTagMessage r log).length ≤ d.packetLength)
    (hTime : M.time.eval (d.header ++ rspVerifierTagMessage r log).length ≤ d.pipeline.time)
    (hCap : (d.header ++ rspVerifierTagMessage r log).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap)
    (ψ : QState (d.width M.toTM2ComputableAux))
    (hReady : TagInterpreterReady (d.pipeline.compilerWires M.toTM2ComputableAux) (fun _ => false) ψ) :
    let A := M.toTM2ComputableAux
    let e := dataWire (d.pipeline.layout A)
    let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
    let E := rspTagEval r d.pipeline.data ports
    let direct : RoundStep (d.width A) := ⟨[], Steane.embedCircuit e E.circ, E.outW.map e⟩
    E.circ.flatten.length ≤ d.pipeline.gates →
    f (d.header ++ rspVerifierTagMessage r log) =
      rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports E (by exact le_rfl) →
    (quad (nativeRoundEffect (d.step A) (rspVerifierTagMessage r log) (rspTagReplyAccepted r log)) ψ).re =
      (quad (nativeRoundEffect direct [] (rspTagReplyAccepted r log)) ψ).re := by
  dsimp only
  intro hG hRaw
  let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
  let E := rspTagEval r d.pipeline.data ports
  have hR : E.outW.length = d.pipeline.reports :=
    (rspTagNativeStep_report_length r ports).trans d.reportLength.symm
  exact d.effect_eq_compiled M (rspVerifierTagMessage r log) hPacket hTime hCap E.circ E.outW
    hG hR hRaw ψ hReady (rspTagReplyAccepted r log)

end

end QSampVerif.HNTest.NativeMeasurement
