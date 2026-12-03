import Theorems.Lem_QSampVerif_RSPTagRuntime

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeEvalProgram NativeProgramEncoding
open BoundedStackExecution NativeRoundSerializer Turing E261Clock
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- Public parameters for the final physical Bell round. The payload is the
original verifier message giving the retained attempt indices. -/
structure TagRoundBounds (r : ℕ) where
  pipeline : PipelineBounds
  packetLength : ℕ
  stride : ℕ
  base : ℕ
  packetFits : (tagProgramHeader r stride base pipeline.data pipeline.gates pipeline.reports).length +
    packetLength ≤ pipeline.cap
  reportLength : pipeline.reports = 8 * r ^ 2

variable {r : ℕ}

abbrev TagRoundBounds.header (d : TagRoundBounds r) : Str :=
  tagProgramHeader r d.stride d.base d.pipeline.data d.pipeline.gates d.pipeline.reports

/-- All qubits of an attempt fit in its affine block of the common data register. -/
def TagRoundBounds.attemptBank (d : TagRoundBounds r) (N : ℕ)
    (hStride : d.base + 9 ≤ d.stride) (hData : N * d.stride ≤ d.pipeline.data) :
    (Fin N × Fin 9) ↪ Fin d.pipeline.data where
  toFun x := ⟨d.stride * x.1.val + d.base + x.2.val, by
    have hb := Nat.mul_le_mul_left d.stride (Nat.succ_le_of_lt x.1.isLt)
    rw [Nat.mul_succ, Nat.mul_comm d.stride N] at hb
    have hw := x.2.isLt
    omega⟩
  inj' := by
    intro x y hxy
    have h := congrArg Fin.val hxy
    change d.stride * x.1.val + d.base + x.2.val = d.stride * y.1.val + d.base + y.2.val at h
    have hx := x.2.isLt
    have hy := y.2.isLt
    have ha : x.1.val = y.1.val := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hl | hl
      · have hb := Nat.mul_le_mul_left d.stride (Nat.succ_le_of_lt hl)
        rw [Nat.mul_succ] at hb
        omega
      · have hb := Nat.mul_le_mul_left d.stride (Nat.succ_le_of_lt hl)
        rw [Nat.mul_succ] at hb
        omega
    have hb : x.2.val = y.2.val := by rw [ha] at h; omega
    exact Prod.ext (Fin.ext ha) (Fin.ext hb)

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

abbrev TagRoundBounds.width (d : TagRoundBounds r) := d.pipeline.width A

def TagRoundBounds.headerWire (d : TagRoundBounds r) : Fin (2 * d.header.length) ↪ Fin (d.width A) :=
  (Fin.castLEEmb (Nat.mul_le_mul_left 2 ((Nat.le_add_right d.header.length d.packetLength).trans d.packetFits))).trans
    (d.pipeline.inputWire A)

def TagRoundBounds.packetWire (d : TagRoundBounds r) : Fin (2 * d.packetLength) ↪ Fin (d.width A) :=
  (wireOffset (2 * d.header.length) (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left 2 d.packetFits)).trans
    (d.pipeline.inputWire A)

/-- The last round reads the unaltered padded tag packet, adds its fixed
public header, runs the Bell compiler and reports in the verifier's order. -/
def TagRoundBounds.step (d : TagRoundBounds r) : RoundStep (d.width A) where
  inW := List.ofFn (d.packetWire A)
  circ := singletonLayers (fixedReportCircuit (List.ofFn (d.headerWire A)) (padEnc d.header) ++ d.pipeline.circuit A)
  outW := List.ofFn (reportWire (d.pipeline.layout A))

theorem TagRoundBounds.step_valid (d : TagRoundBounds r) :
    (d.step A).inW.Nodup ∧ (d.step A).outW.Nodup ∧ ∀ l ∈ (d.step A).circ, LayerOk l :=
  ⟨List.nodup_ofFn_ofInjective (d.packetWire A).injective,
    List.nodup_ofFn_ofInjective (reportWire (d.pipeline.layout A)).injective,
    singletonLayers_layerOk _⟩

theorem TagRoundBounds.step_reportLength (d : TagRoundBounds r) : (d.step A).outW.length = 8 * r ^ 2 :=
  List.length_ofFn.trans d.reportLength

theorem TagRoundBounds.step_run (d : TagRoundBounds r) (packet : Str)
    (hPacket : packet.length ≤ d.packetLength) (ψ : QState (d.width A)) :
    runLayered (d.step A).circ (loadX (d.step A).inW (padEnc packet) ψ) =
      runLayered (d.pipeline.circuit A)
        (loadX (List.ofFn (d.pipeline.inputWire A)) (padEnc (d.header ++ packet)) ψ) := by
  unfold TagRoundBounds.step
  rw [singletonLayers_run, show ∀ (c p : Layered (d.width A)) (φ : QState (d.width A)),
    runLayered (c ++ p) φ = runLayered p (runLayered c φ) from fun _ _ _ => List.foldl_append ..,
    fixedReportCircuit_run]
  exact congrArg (runLayered (d.pipeline.circuit A))
    (HonestSourceEval.loadX_joined (d.pipeline.inputWire A) d.header packet hPacket d.packetFits ψ)

theorem replace_xor_mask {m n : ℕ} (data : Fin n ↪ Fin m) (x mask : Qubits m)
    (hMask : ∀ i, mask (data i) = false) (y : Qubits n) :
    (fun j => xor (Steane.replaceBits data x y j) (mask j)) =
      Steane.replaceBits data (fun j => xor (x j) (mask j)) y := by
  funext j
  by_cases h : ∃ i, data i = j
  · obtain ⟨i, rfl⟩ := h
    rw [Steane.replaceBits_inside, Steane.replaceBits_inside, hMask, Bool.xor_false]
  · rw [Steane.replaceBits_outside _ _ _ _ h, Steane.replaceBits_outside _ _ _ _ h]

theorem _root_.QSampVerif.NativeEvalProgram.PipelineBounds.loaded_ready (d : PipelineBounds) (w : Str) (ψ : QState (d.width A))
    (hReady : TagInterpreterReady (d.compilerWires A) (fun _ => false) ψ) :
    TagInterpreterReady (d.compilerWires A) (Padded.initialBasis A d.cap d.time w)
      (loadX (List.ofFn (d.inputWire A)) (padEnc w) ψ) := by
  let L := d.layout A
  let W := d.compilerWires A
  let mask := xmask (List.ofFn (d.inputWire A)) (padEnc w)
  intro x hx
  let z (i : Fin (d.width A)) := xor (x i) (mask i)
  change ψ z ≠ 0 at hx
  obtain ⟨hLocal, hG, hR, hO, hGP, hRP⟩ := hReady z hx
  have hGate (i : Fin (NativeProgramCode.width d.data d.gates)) :
      z (L.program i) = x (L.program i) := by
    unfold z
    have hOff : ¬∃ j, d.inputWire A j = L.program i :=
      fun ⟨j, hj⟩ => W.offGate (Padded.inputWire A d.cap d.time j) i hj
    change xor (x (L.program i)) (xmask _ _ (L.program i)) = _
    rw [Padded.xmask_ofFn, Steane.replaceBits_outside _ _ _ _ hOff, Bool.xor_false]
  have hRead (i : Fin (NativeProgrammableReadout.width d.data d.reports)) :
      z (L.readout i) = x (L.readout i) := by
    unfold z
    have hOff : ¬∃ j, d.inputWire A j = L.readout i :=
      fun ⟨j, hj⟩ => W.offReadout (Padded.inputWire A d.cap d.time j) i hj
    change xor (x (L.readout i)) (xmask _ _ (L.readout i)) = _
    rw [Padded.xmask_ofFn, Steane.replaceBits_outside _ _ _ _ hOff, Bool.xor_false]
  change ¬gateDirty L z at hG
  change ¬readoutDirty L z at hR
  change ¬reportDirty L z at hO
  change (∀ j, z (gateProgramWires L j) = false) at hGP
  change (∀ j, z (readoutProgramWires L j) = false) at hRP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i
    have hMask : mask (W.localBank i) = Padded.initialBasis A d.cap d.time w i := by
      let input := Padded.inputWire A d.cap d.time
      unfold mask
      rw [Padded.xmask_ofFn]
      change Steane.replaceBits (input.trans W.localBank) (fun _ => false) (paddedBank d.cap w)
        (W.localBank i) = Steane.replaceBits input (fun _ => false) (paddedBank d.cap w) i
      by_cases h : ∃ j, input j = i
      · obtain ⟨j, rfl⟩ := h
        exact (Steane.replaceBits_inside (input.trans W.localBank) _ _ j).trans
          (Steane.replaceBits_inside input _ _ j).symm
      · have hh : ¬∃ j, (input.trans W.localBank) j = W.localBank i :=
          fun ⟨j, hj⟩ => h ⟨j, W.localBank.injective hj⟩
        rw [Steane.replaceBits_outside _ _ _ _ hh, Steane.replaceBits_outside _ _ _ _ h]
    have hBit := congrFun hLocal i
    change xor (x (W.localBank i)) (mask (W.localBank i)) = false at hBit
    change x (W.localBank i) = _
    rw [← hMask]
    revert hBit
    cases x (W.localBank i) <;> cases mask (W.localBank i) <;> decide
  · simpa only [gateDirty, show z ∘ L.program = x ∘ L.program from funext hGate] using hG
  · simpa only [readoutDirty, show z ∘ L.readout = x ∘ L.readout from funext hRead] using hR
  · simpa only [reportDirty, show ∀ i, z (reportWire L i) = x (reportWire L i) from
      fun i => hRead (NativeProgrammableReadout.report d.data d.reports i)] using hO
  · intro j
    exact (hGate _).symm.trans (hGP j)
  · intro j
    exact (hRead _).symm.trans (hRP j)

theorem TagRoundBounds.loaded_ready (d : TagRoundBounds r) (w : Str) (ψ : QState (d.width A))
    (hReady : TagInterpreterReady (d.pipeline.compilerWires A) (fun _ => false) ψ) :
    TagInterpreterReady (d.pipeline.compilerWires A) (Padded.initialBasis A d.pipeline.cap d.pipeline.time w)
      (loadX (List.ofFn (d.pipeline.inputWire A)) (padEnc w) ψ) :=
  d.pipeline.loaded_ready A w ψ hReady

variable [NeZero r]

theorem rspTagEval_gateLength {n : ℕ} (ports : (RSPTagEdge r × Bool) ↪ Fin n) :
    (rspTagEval r n ports).circ.flatten.length = 8 * r ^ 2 := by
  let word := fun i : Fin (r * r * 4) => rspTagNativeWord r ports ((rspTagEdgeOrder r).symm i)
  have hLen (l : List (Fin (r * r * 4))) : (l.flatMap word).length = 2 * l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, ih, show (word i).length = 2 from rfl]
      omega
  let rows := [(List.finRange (r * r * 4)).flatMap word]
  change (singletonLayers rows).flatten.length = _
  have hFlat : (singletonLayers rows).flatten = rows.flatten := by
    simpa only [singletonLayers, List.flatMap] using List.flatMap_singleton' rows.flatten
  rw [hFlat]
  simp only [rows, List.flatten_cons, List.flatten_nil, List.append_nil, hLen, List.length_finRange]
  ring

private theorem TagRoundBounds.loaded_fiber (d : TagRoundBounds r) (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin d.pipeline.data) (w : Str) (ψ : QState (d.width A))
    (hFiber : ChronologicalTagFiber r log hKeep hb hn bank (dataWire (d.pipeline.layout A)) ψ) :
    ChronologicalTagFiber r log hKeep hb hn bank (dataWire (d.pipeline.layout A))
      (loadX (List.ofFn (d.pipeline.inputWire A)) (padEnc w) ψ) := by
  let data := dataWire (d.pipeline.layout A)
  let W := d.pipeline.compilerWires A
  let mask := xmask (List.ofFn (d.pipeline.inputWire A)) (padEnc w)
  have hMask (i : Fin d.pipeline.data) : mask (data i) = false := by
    unfold mask
    rw [Padded.xmask_ofFn]
    apply Steane.replaceBits_outside
    rintro ⟨j, hj⟩
    exact W.offGate (Padded.inputWire A d.pipeline.cap d.pipeline.time j) (Fin.castLEEmb (by
      unfold NativeProgramCode.width NativeProgramInterpreter.width
      omega) i) hj
  intro x
  obtain ⟨rest, hr, hInput⟩ := hFiber (fun j => xor (x j) (mask j))
  refine ⟨rest, hr, ?_⟩
  funext y
  change ψ (fun j => xor (Steane.replaceBits data x y j) (mask j)) = _
  rw [replace_xor_mask data x mask hMask]
  exact congrFun hInput y

section Interpreter

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- Exact acceptance of the physical readout on honest input banks. The
compiler's word bound is public and independent of the actual retained packet. -/
theorem TagRoundBounds.accepted (d : TagRoundBounds r) (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin d.pipeline.data)
    (hPacket : (rspVerifierTagMessage r log).length ≤ d.packetLength)
    (hTime : M.time.eval (d.header ++ rspVerifierTagMessage r log).length ≤ d.pipeline.time)
    (hCap : (d.header ++ rspVerifierTagMessage r log).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap)
    (ψ : QState (d.width M.toTM2ComputableAux))
    (hReady : TagInterpreterReady (d.pipeline.compilerWires M.toTM2ComputableAux) (fun _ => false) ψ)
    (hFiber : ChronologicalTagFiber r log hKeep hb hn bank (dataWire (d.pipeline.layout M.toTM2ComputableAux)) ψ) :
    let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
    let E := rspTagEval r d.pipeline.data ports
    E.circ.flatten.length ≤ d.pipeline.gates →
    f (d.header ++ rspVerifierTagMessage r log) =
      rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports E (by exact le_rfl) →
    ∀ x, runLayered (d.step M.toTM2ComputableAux).circ
      (loadX (d.step M.toTM2ComputableAux).inW (padEnc (rspVerifierTagMessage r log)) ψ) x ≠ 0 →
      rspTagReplyAccepted r log ((d.step M.toTM2ComputableAux).outW.map x) = true := by
  let A := M.toTM2ComputableAux
  let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
  let packet := rspVerifierTagMessage r log
  let w := d.header ++ packet
  let W := d.pipeline.compilerWires A
  dsimp only
  intro hG hRaw x hx
  obtain ⟨b, hp, hOut⟩ := Padded.circuit_padded_correct M w d.pipeline.time d.pipeline.cap hTime hCap
  change b ∘ W.paddedOutput = paddedBank d.pipeline.cap (f w) at hOut
  rw [hRaw] at hOut
  rw [d.step_run A packet hPacket ψ] at hx
  have hR : (rspTagEval r d.pipeline.data ports).outW.length = d.pipeline.reports :=
    (rspTagNativeStep_report_length r ports).trans d.reportLength.symm
  change rspTagReplyAccepted r log ((List.ofFn (reportWire (d.pipeline.layout A))).map x) = true
  rw [List.map_ofFn]
  exact rspTagCompiled_accepted r W d.pipeline.fits log hKeep hb hn bank _ _ b hp _
    (d.loaded_ready A w ψ hReady) (d.loaded_fiber A log hKeep hb hn bank w ψ hFiber) x hx hG hR hOut

/-- The physical tag stage consumes the verifier's original next message and
puts all amplitude on replies accepted by its complete predicate. -/
theorem TagRoundBounds.prefix_accepted {S : QFHEScheme} (d : TagRoundBounds r)
    (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (coins : Str) (raw : List Str) (hRound : raw.length = 2 * rspAttemptCount C₀ modes.length depth)
    (hCheck : rspAttemptChecks C₀ depth modes.length
      (rspVerifierPrefixLog S κ L bits C₀ depth modes decode coins raw) = true)
    (hKeep : r * r ≤ (rspVerifierPrefixLog S κ L bits C₀ depth modes decode coins raw).retained.length)
    (hGates : 8 * r ^ 2 ≤ d.pipeline.gates) (hStride : d.base + 9 ≤ d.stride)
    (hData : (rspVerifierPrefixLog S κ L bits C₀ depth modes decode coins raw).attempts * d.stride ≤ d.pipeline.data)
    (ψ : QState (d.width M.toTM2ComputableAux))
    (hReady : TagInterpreterReady (d.pipeline.compilerWires M.toTM2ComputableAux) (fun _ => false) ψ) :
    let log := rspVerifierPrefixLog S κ L bits C₀ depth modes decode coins raw
    let packet := rspVerifierTagMessage r log
    let bank := d.attemptBank log.attempts hStride hData
    let hHistory := rspVerifierPrefixLog_retained_banks S κ L bits C₀ depth modes decode coins raw
    let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hHistory.1 hHistory.2)
    let E := rspTagEval r d.pipeline.data ports
    packet.length ≤ d.packetLength → M.time.eval (d.header ++ packet).length ≤ d.pipeline.time →
    (d.header ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap →
    f (d.header ++ packet) = rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports E (by exact le_rfl) →
    ChronologicalTagFiber r log hKeep hHistory.1 hHistory.2 bank
      (dataWire (d.pipeline.layout M.toTM2ComputableAux)) ψ →
    ∀ x, runLayered (d.step M.toTM2ComputableAux).circ
      (loadX (d.step M.toTM2ComputableAux).inW
        (padEnc (rspVerifierNext S κ L bits C₀ depth r modes decode coins raw)) ψ) x ≠ 0 →
      rspVerifierAccepted S κ L bits C₀ depth r modes decode coins
        (raw ++ [(d.step M.toTM2ComputableAux).outW.map x]) = true := by
  let log := rspVerifierPrefixLog S κ L bits C₀ depth modes decode coins raw
  let bank := d.attemptBank log.attempts hStride hData
  have hHistory := rspVerifierPrefixLog_retained_banks S κ L bits C₀ depth modes decode coins raw
  let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hHistory.1 hHistory.2)
  dsimp only
  intro hPacket hTime hCap hRaw hFiber x hx
  rw [rspVerifierNext_tag S κ L bits C₀ depth r modes decode coins raw hRound,
    show rspAttemptChecks C₀ depth modes.length log = true from hCheck, if_pos rfl] at hx
  have hG : (rspTagEval r d.pipeline.data ports).circ.flatten.length ≤ d.pipeline.gates :=
    (rspTagEval_gateLength ports).le.trans hGates
  apply rspVerifierAccepted_of_tagCheck r κ L bits C₀ depth modes decode coins raw hRound hCheck
  exact d.accepted M log hKeep hHistory.1 hHistory.2 bank hPacket hTime hCap ψ hReady hFiber hG hRaw x hx

end Interpreter

end

end QSampVerif.HNTest.NativeMeasurement
