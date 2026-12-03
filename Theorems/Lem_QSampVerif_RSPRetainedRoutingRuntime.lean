import Theorems.Lem_QSampVerif_RSPRetainedRoutingCompiler
import Theorems.Lem_QSampVerif_RSPTagResources
import Theorems.Lem_QSampVerif_RSPTagRoundEffect

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeEvalProgram NativeProgramEncoding
open BoundedStackExecution UnaryTupleArithmetic Turing E261Clock
open IndependentEnsembleHybrid

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The bound counts the original Bell records followed by three CNOTs for
each retained computation wire. -/
def routedTagSlots (r : ℕ) : ℕ := 8 * r ^ 2 + 3 * (r * r)

/-- The routed compiler accepts the same six public fields and original
two-field verifier payload as the Bell-only interpreter. The output bank is
the final `r*r` coordinates of its data range. -/
def RoutedTagCompilerCorrect (f : Str → Str) : Prop :=
  ∀ (r : ℕ) [NeZero r] (stride base targetBase : ℕ) (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin (targetBase + r * r))
    (output : RSPTagVertex r ↪ Fin (targetBase + r * r)) (hOut : ∀ p v, bank p ≠ output v),
    (∀ i j, (bank (i, j)).val = stride * i.val + base + j.val) →
    (∀ v, (output v).val = targetBase + (rspTagVertexOrder r v).val) →
    let keep := rspTagChosenAttempts r log hKeep hb hn
    let width := targetBase + r * r
    f (tagProgramHeader r stride base width (routedTagSlots r) (8 * r ^ 2) ++ rspVerifierTagMessage r log) =
      rawEvalProgram width (routedTagSlots r) (8 * r ^ 2) (rspRoutedTagEval bank keep output hOut)
        (Nat.le_refl _)

theorem routedTagCompiler_exists : ∃ f : Str → Str, PolyTimeComputable f ∧ RoutedTagCompilerCorrect f := by
  obtain ⟨emit, hEmit, he⟩ := rspRoutedTagRawProgram_log_polytime
  choose field hField hf using (fun j : Fin 8 => tupField_polytime j)
  obtain ⟨cut, hCut, hc⟩ : HasProgram (fun a : Fin 2 → ℕ => a 1 - a 0 * a 0) :=
    sub (argument 1) (mul (argument 0) (argument 0))
  let target (w : Str) := cut (tup [field 0 w, field 3 w])
  have hTarget : PolyTimeComputable target := hCut.comp ((hField 0).tup2 (hField 3))
  let payload (w : Str) := tup [field 6 w, field 7 w]
  have hPayload : PolyTimeComputable payload := (hField 6).tup2 (hField 7)
  let pair (w : Str) := tup [field 0 w, field 1 w, field 2 w, field 3 w, target w, payload w]
  have hPair : PolyTimeComputable pair := by
    apply tuple_polytime [field 0, field 1, field 2, field 3, target, payload]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact hField 3
    · exact hTarget
    · exact hPayload
  refine ⟨emit ∘ pair, hEmit.comp hPair, ?_⟩
  intro r _ stride base targetBase log hKeep hb hn bank output hOut hBank hOutput
  let width := targetBase + r * r
  let ids := log.retained.reverse.map fun s => unary s.attempt
  let a : Fin 8 → Str := ![unary r, unary stride, unary base, unary width, unary (routedTagSlots r),
    unary (8 * r ^ 2), unary r, tup ids]
  let w := tagProgramHeader r stride base width (routedTagSlots r) (8 * r ^ 2) ++ rspVerifierTagMessage r log
  have hw : w = tup (List.ofFn a) := by
    simp only [w, a, ids, tagProgramHeader, rspVerifierTagMessage,
      List.ofFn_succ, List.ofFn_zero, tup, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc, Matrix.cons_val_zero, Matrix.cons_val_succ]
  have hRead (j : Fin 8) : field j w = a j := by rw [hw, hf]
  have hTargetEq : target w = unary targetBase := by
    unfold target
    rw [hRead, hRead]
    have h := hc ![r, width]
    change cut (tup [unary r, unary width]) = unary targetBase
    rw [show cut (tup [unary r, unary width]) = unary (width - r * r) from h, Nat.add_sub_cancel]
  have hPayloadEq : payload w = rspVerifierTagMessage r log := by
    unfold payload
    rw [hRead, hRead]
    rfl
  have hPairEq : pair w = rspRoutedTagCompilerInput r stride base width targetBase (rspVerifierTagMessage r log) := by
    unfold pair rspRoutedTagCompilerInput
    rw [hRead, hRead, hRead, hRead, hTargetEq, hPayloadEq]
    rfl
  dsimp only
  change emit (pair w) = _
  rw [hPairEq]
  exact he r stride base width targetBase log hKeep hb hn bank output hOut hBank hOutput

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)

private def routedHeader (r attempts stride base : ℕ) : Str :=
  tagProgramHeader r stride base (attempts * stride + r * r) (routedTagSlots r) (8 * r ^ 2)

private def routedInputBound (r attempts stride base : ℕ) : ℕ :=
  (routedHeader r attempts stride base).length + rspTagPacketBound r attempts

/-- The shared interpreter contains all original attempt banks and the
contiguous chronological output bank. Any continuation scratch is allocated
by extending the prover after this round. -/
def rspRoutedTagBounds (r attempts stride base : ℕ) : TagRoundBounds r :=
  let n := attempts * stride + r * r
  let gates := routedTagSlots r
  let reports := 8 * r ^ 2
  let size := routedInputBound r attempts stride base
  let time := M.time.eval size
  let cap := size + time * pushMax M.tm.m + (gates * NativeProgramCode.recordWidth n + reports * n)
  ⟨⟨cap, time, n, gates, reports, Nat.le_add_left ..⟩, rspTagPacketBound r attempts, stride, base,
    Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..), rfl⟩

theorem rspRoutedTagBounds_compiler_fits (r attempts stride base : ℕ) (packet : Str)
    (hPacket : packet.length ≤ rspTagPacketBound r attempts) :
    let d := rspRoutedTagBounds M r attempts stride base
    M.time.eval (d.header ++ packet).length ≤ d.pipeline.time ∧
      (d.header ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap := by
  let d := rspRoutedTagBounds M r attempts stride base
  have hLen : (d.header ++ packet).length ≤ routedInputBound r attempts stride base := by
    rw [List.length_append]
    exact Nat.add_le_add_left hPacket _
  refine ⟨evalNat_monotone _ hLen, ?_⟩
  exact (Nat.add_le_add_right hLen _).trans (Nat.le_add_right ..)

/-- Serialize the routed physical interpreter's public geometry, clocks,
and fixed header from four unary parameters. -/
theorem rspRoutedTagBounds_polytime : ∃ gen : Str → Str, PolyTimeComputable gen ∧
    ∀ r attempts stride base : ℕ, gen (input ![r, attempts, stride, base]) =
      (rspRoutedTagBounds M r attempts stride base).serializationInput := by
  let r (a : Fin 4 → ℕ) := a 0
  let N (a : Fin 4 → ℕ) := a 1
  let stride (a : Fin 4 → ℕ) := a 2
  let base (a : Fin 4 → ℕ) := a 3
  let data (a : Fin 4 → ℕ) := N a * stride a + r a * r a
  let gates (a : Fin 4 → ℕ) := routedTagSlots (r a)
  let reports (a : Fin 4 → ℕ) := 8 * r a ^ 2
  let packet (a : Fin 4 → ℕ) := rspTagPacketBound (r a) (N a)
  have hSide : HasProgram r := argument 0
  have hSquare : HasProgram (fun a => r a * r a) := mul hSide hSide
  have hData : HasProgram data := add (mul (argument 1) (argument 2)) hSquare
  have hReports : HasProgram reports := by
    simpa only [reports, pow_two] using mul (constant 8) hSquare
  have hGates : HasProgram gates := add hReports (mul (constant 3) hSquare)
  have hPacket : HasProgram packet := add
    (mul (constant 2) (add hSide (mul (argument 1) (add (mul (constant 2) (argument 1)) (constant 1)))))
    (constant 2)
  let fields (i : Fin 6) (a : Fin 4 → ℕ) :=
    (![r a, stride a, base a, data a, gates a, reports a] : Fin 6 → ℕ) i
  have hFields (i : Fin 6) : HasProgram (fields i) := by
    fin_cases i
    · exact hSide
    · exact argument 2
    · exact argument 3
    · exact hData
    · exact hGates
    · exact hReports
  obtain ⟨header, hHeader, hh⟩ := repack_polytime fields hFields
  let headerLen (a : Fin 4 → ℕ) := (routedHeader (r a) (N a) (stride a) (base a)).length
  have hHeaderEq (a : Fin 4 → ℕ) :
      header (input a) = routedHeader (r a) (N a) (stride a) (base a) := by
    rw [hh]
    rfl
  have hHeaderLen : HasProgram headerLen :=
    ⟨(fun w => unary w.length) ∘ header, unaryLength_polytime.comp hHeader, fun a => by
      change unary (header (input a)).length = _
      rw [hHeaderEq]⟩
  let len (a : Fin 4 → ℕ) := routedInputBound (r a) (N a) (stride a) (base a)
  let time (a : Fin 4 → ℕ) := M.time.eval (len a)
  let cap (a : Fin 4 → ℕ) := len a + time a * pushMax M.tm.m +
    (gates a * NativeProgramCode.recordWidth (data a) + reports a * data a)
  have hLen : HasProgram len := add hHeaderLen hPacket
  have hTime : HasProgram time := Padded.polynomial_hasProgram hLen M.time
  have hCap : HasProgram cap := add (add hLen (mul hTime (constant (pushMax M.tm.m))))
    (add (mul hGates (add (constant 5) (add hData hData))) (mul hReports hData))
  let out (i : Fin 7) (a : Fin 4 → ℕ) :=
    (![cap a, time a, data a, gates a, reports a, packet a, headerLen a] : Fin 7 → ℕ) i
  have hOut (i : Fin 7) : HasProgram (out i) := by
    fin_cases i
    · exact hCap
    · exact hTime
    · exact hData
    · exact hGates
    · exact hReports
    · exact hPacket
    · exact hHeaderLen
  obtain ⟨emit, hEmit, he⟩ := repack_polytime out hOut
  refine ⟨fun w => tup [emit w, header w], hEmit.tup2 hHeader, ?_⟩
  intro r₀ N₀ stride₀ base₀
  dsimp only
  rw [he, hHeaderEq]
  rfl

variable (r : ℕ) [NeZero r] (attempts stride : ℕ)

/-- The chronological observable vertex order is the final contiguous data
block in the routed interpreter. -/
def rspRoutedTagOutput : RSPTagVertex r ↪ Fin (attempts * stride + r * r) :=
  (rspTagVertexOrder r).toEmbedding.trans (Fin.natAddEmb (m := r * r) (attempts * stride))

theorem rspRoutedTagOutput_disjoint (base : ℕ) (hStride : base + 9 ≤ stride)
    (p : Fin attempts × Fin 9) (v : RSPTagVertex r) :
    (rspRoutedTagBounds M r attempts stride base).attemptBank attempts hStride
      (Nat.le_add_right ..) p ≠ rspRoutedTagOutput r attempts stride v := by
  intro h
  have hEq := congrArg Fin.val h
  change stride * p.1.val + base + p.2.val = attempts * stride + (rspTagVertexOrder r v).val at hEq
  have hFit := p.2.isLt
  have hBank := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt p.1.isLt)
  rw [Nat.mul_succ, Nat.mul_comm stride attempts] at hBank
  omega

theorem rspRoutedTagEval_gateLength {N n : ℕ} (bank : (Fin N × Fin 9) ↪ Fin n)
    (keep : RSPTagVertex r ↪ Fin N) (output : RSPTagVertex r ↪ Fin n)
    (hOutput : ∀ p v, bank p ≠ output v) :
    (rspRoutedTagEval bank keep output hOutput).circ.flatten.length = routedTagSlots r := by
  let ports := rspTagIncidenceWire r bank keep
  let source := rspRetainedComputationPorts bank keep
  let route := retainedRouteWord source output (fun i j => hOutput (keep i, 0) j) (rspChronologicalVertices r)
  have hRoute : (singletonLayers [route]).flatten.length = 3 * (r * r) := by
    have hflat : (singletonLayers [route]).flatten = route := by
      have h := List.flatMap_singleton' route
      simpa only [singletonLayers, List.flatten_cons, List.flatten_nil, List.append_nil, List.flatMap] using h
    rw [hflat]
    exact (retainedRouteWord_length source output (fun i j => hOutput (keep i, 0) j) _).trans (by
      simp only [rspChronologicalVertices, List.length_map, List.length_finRange])
  have hBell : (rspTagNativeStep r ports).circ.flatten.length = 8 * r ^ 2 :=
    rspTagEval_gateLength ports
  change ((rspTagNativeStep r ports).circ ++ singletonLayers [route]).flatten.length = routedTagSlots r
  rw [List.flatten_append, List.length_append, hBell, hRoute]
  rfl

theorem rspRoutedTagEval_reportLength {N n : ℕ} (bank : (Fin N × Fin 9) ↪ Fin n)
    (keep : RSPTagVertex r ↪ Fin N) (output : RSPTagVertex r ↪ Fin n)
    (hOutput : ∀ p v, bank p ≠ output v) :
    (rspRoutedTagEval bank keep output hOutput).outW.length = 8 * r ^ 2 :=
  rspTagNativeStep_report_length r (rspTagIncidenceWire r bank keep)

/-- Direct native program on the common interpreter data bank, with all
geometry determined by the literal verifier's chronological attempt log. -/
def rspRoutedTagEvalOnLog (base : ℕ) (log : RSPAttemptLog) (hStride : base + 9 ≤ stride)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) : EvalCircuit :=
  let d := rspRoutedTagBounds M r log.attempts stride base
  let bank := d.attemptBank log.attempts hStride (Nat.le_add_right ..)
  let output := rspRoutedTagOutput r log.attempts stride
  rspRoutedTagEval bank (rspTagChosenAttempts r log hKeep hb hn) output
    (rspRoutedTagOutput_disjoint M r log.attempts stride base hStride)

private theorem rspRoutedTagBounds_installation (hCompiler : RoutedTagCompilerCorrect f)
    (base : ℕ) (log : RSPAttemptLog) (hStride : base + 9 ≤ stride)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) :
    let d := rspRoutedTagBounds M r log.attempts stride base
    let E := rspRoutedTagEvalOnLog M r stride base log hStride hKeep hb hn
    let packet := rspVerifierTagMessage r log
    packet.length ≤ d.packetLength ∧
      M.time.eval (d.header ++ packet).length ≤ d.pipeline.time ∧
      (d.header ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap ∧
      E.circ.flatten.length ≤ d.pipeline.gates ∧ E.outW.length = d.pipeline.reports ∧
      f (d.header ++ packet) =
        rawEvalProgram d.pipeline.data d.pipeline.gates d.pipeline.reports E (Nat.le_refl _) := by
  let d := rspRoutedTagBounds M r log.attempts stride base
  let E := rspRoutedTagEvalOnLog M r stride base log hStride hKeep hb hn
  let bank := d.attemptBank log.attempts hStride (Nat.le_add_right ..)
  let output := rspRoutedTagOutput r log.attempts stride
  let keep := rspTagChosenAttempts r log hKeep hb hn
  let apart := rspRoutedTagOutput_disjoint M r log.attempts stride base hStride
  let packet := rspVerifierTagMessage r log
  have hPacket : packet.length ≤ d.packetLength := rspVerifierTagMessage_length_le r log hb hn
  obtain ⟨hTime, hCap⟩ := rspRoutedTagBounds_compiler_fits M r log.attempts stride base packet hPacket
  have hRaw := hCompiler r stride base (log.attempts * stride) log hKeep hb hn bank output apart
    (fun _ _ => rfl) (fun _ => rfl)
  have hG : E.circ.flatten.length ≤ d.pipeline.gates := (rspRoutedTagEval_gateLength r bank keep output apart).le
  have hR : E.outW.length = d.pipeline.reports := rspRoutedTagEval_reportLength r bank keep output apart
  exact ⟨hPacket, hTime, hCap, hG, hR, hRaw⟩

variable [∀ k, Fintype (M.tm.Γ k)]

/-- The complete padded routed tag round has the direct Bell report effect
for every physical quantum input with its interpreter workspace ready. -/
theorem rspRoutedTagBounds_effect (hCompiler : RoutedTagCompilerCorrect f)
    (base : ℕ) (log : RSPAttemptLog) (hStride : base + 9 ≤ stride)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (event : Str → Bool) :
    let A := M.toTM2ComputableAux
    let d := rspRoutedTagBounds M r log.attempts stride base
    let E := rspRoutedTagEvalOnLog M r stride base log hStride hKeep hb hn
    let e := dataWire (d.pipeline.layout A)
    let direct : RoundStep (d.width A) := ⟨[], Steane.embedCircuit e E.circ, E.outW.map e⟩
    ∀ (ψ : QState (d.width A)),
      TagInterpreterReady (d.pipeline.compilerWires A) (fun _ => false) ψ →
      (quad (nativeRoundEffect (d.step A) (rspVerifierTagMessage r log) event) ψ).re =
        (quad (nativeRoundEffect direct [] event) ψ).re := by
  let d := rspRoutedTagBounds M r log.attempts stride base
  let E := rspRoutedTagEvalOnLog M r stride base log hStride hKeep hb hn
  let packet := rspVerifierTagMessage r log
  obtain ⟨hPacket, hTime, hCap, hG, hR, hRaw⟩ :=
    rspRoutedTagBounds_installation M r stride hCompiler base log hStride hKeep hb hn
  dsimp only
  intro ψ hReady
  exact d.effect_eq_compiled M packet hPacket hTime hCap E.circ E.outW hG hR hRaw ψ hReady event

/-- Every physical report branch carries exactly the ordered, routed
native state up to the separate interpreter workspace operations. -/
theorem rspRoutedTagBounds_reply_state (hCompiler : RoutedTagCompilerCorrect f)
    (base : ℕ) (log : RSPAttemptLog) (hStride : base + 9 ≤ stride)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) :
    let A := M.toTM2ComputableAux
    let d := rspRoutedTagBounds M r log.attempts stride base
    let E := rspRoutedTagEvalOnLog M r stride base log hStride hKeep hb hn
    let packet := rspVerifierTagMessage r log
    let lay := d.pipeline.layout A
    let W := d.pipeline.compilerWires A
    let p := Padded.circuit A d.pipeline.cap d.pipeline.time
    let e := dataWire lay
    ∀ (ψ : QState (d.width A)),
      TagInterpreterReady W (fun _ => false) ψ →
      ∀ (report : Qubits (d.step A).outW.length),
        let reply : Qubits d.pipeline.reports := fun j => report (Fin.cast List.length_ofFn.symm j)
        let selected : QState (d.width A) := fun y =>
          if E.outW.map (y ∘ e) = List.ofFn reply then runLayered (Steane.embedCircuit e E.circ) ψ y else 0
        project (d.step A).outW report (runLayered (d.step A).circ (loadX (d.step A).inW (padEnc packet) ψ)) =
          runLayered (W.preparation d.pipeline.fits p)
            (loadX (List.ofFn (d.pipeline.inputWire A)) (padEnc (d.header ++ packet)) selected) ∘
                reportXorBasis lay reply := by
  let d := rspRoutedTagBounds M r log.attempts stride base
  let E := rspRoutedTagEvalOnLog M r stride base log hStride hKeep hb hn
  let packet := rspVerifierTagMessage r log
  obtain ⟨hPacket, hTime, hCap, hG, hR, hRaw⟩ :=
    rspRoutedTagBounds_installation M r stride hCompiler base log hStride hKeep hb hn
  dsimp only
  intro ψ hReady
  exact d.compiled_reply_state M packet hPacket hTime hCap E.circ E.outW hG hR hRaw ψ hReady

end QSampVerif.HNTest.NativeMeasurement
