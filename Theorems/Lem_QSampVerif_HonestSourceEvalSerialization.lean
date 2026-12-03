import Theorems.Lem_QSampVerif_HonestSourceEvalRound
import Theorems.Lem_QSampVerif_NativeEPRSerialization
import Theorems.Lem_QSampVerif_NativeActiveWires

set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open NativeEvalProgram NativeRoundSerializer UnaryTupleArithmetic

noncomputable section

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

private theorem normalize_flatten {n : ℕ} (c : Layered n) : (singletonLayers c).flatten = c.flatten := by
  simpa only [singletonLayers, List.flatMap] using List.flatMap_singleton' c.flatten

def roundArgs (d : RoundBounds) : Fin 8 → ℕ :=
  ![d.pipeline.cap, d.pipeline.time, d.pipeline.data, d.pipeline.gates, d.pipeline.reports,
    d.packetLength, d.source.k, d.headerCode.length]

/-- Public unary bounds and the literal header needed to generate the physical
first response. The encrypted packet itself is supplied only during the round. -/
def serializationInput (d : RoundBounds) : Str := tup [input (roundArgs d), d.headerCode]

private theorem coreWidth_hasProgram :
    HasProgram (fun a : Fin 8 → ℕ => Padded.width A (a 0) (a 1) + NativeEvalProgram.width (a 2) (a 3) (a 4) + a 6) :=
  add (add (compilerWidth_hasProgram A (argument 0) (argument 1))
    (width_hasProgram (argument 2) (argument 3) (argument 4))) (argument 6)

private theorem first_input_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : RoundBounds,
      f (input (roundArgs d)) = wireList (List.ofFn (d.packetWires A)) :=
  NativeDynamicWireList.wireList_polytime roundArgs (mul (constant 2) (argument 5))
    (fun d => d.packetWires A) (fun a => 2 * a 7 + a 8) (add (mul (constant 2) (argument 7)) (argument 8))
    (fun _ _ => rfl)

private theorem first_output_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : RoundBounds,
      f (input (roundArgs d)) = wireList (List.ofFn (d.reportWires A)) := by
  let offset (a : Fin 9 → ℕ) := Padded.width A (a 0) (a 1)
  let gap (a : Fin 9 → ℕ) := NativeProgramCode.width (a 2) (a 3) - a 2
  let address (a : Fin 9 → ℕ) := offset a + (a 2 + a 8 + gap a)
  have hOffset : HasProgram offset := compilerWidth_hasProgram A (argument 0) (argument 1)
  have hGap : HasProgram gap := sub (programWidth_hasProgram (argument 2) (argument 3)) (argument 2)
  have hAddr : HasProgram address := add hOffset (add (add (argument 2) (argument 8)) hGap)
  refine NativeDynamicWireList.wireList_polytime roundArgs (argument 4) (fun d => d.reportWires A) address hAddr ?_
  intro d i
  change d.pipeline.compilerWidth A + (d.pipeline.data + i.val + (NativeProgramCode.width d.pipeline.data d.pipeline.gates - d.pipeline.data)) =
    d.pipeline.compilerWidth A + (if d.pipeline.data + i.val < d.pipeline.data then d.pipeline.data + i.val
      else d.pipeline.data + i.val + (NativeProgramCode.width d.pipeline.data d.pipeline.gates - d.pipeline.data))
  rw [if_neg (by omega)]

private theorem first_epr_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : RoundBounds,
      f (input (roundArgs d)) = encCirc (singletonLayers (NativeEPR.circuit (d.eprWires A))) := by
  let p (a : Fin 9 → ℕ) := Padded.width A (a 0) (a 1)
  let interp (a : Fin 9 → ℕ) := NativeEvalProgram.width (a 2) (a 3) (a 4)
  have hp : HasProgram p := compilerWidth_hasProgram A (argument 0) (argument 1)
  have hi : HasProgram interp := width_hasProgram (argument 2) (argument 3) (argument 4)
  exact NativeEPR.circuit_polytime roundArgs (argument 6) (fun d => d.eprWires A)
    (fun a => p a + a 8) (fun a => p a + interp a + a 8)
    (add hp (argument 8)) (add (add hp hi) (argument 8)) (fun _ _ => rfl) (fun _ _ => rfl)

private theorem padded_size (bits : Str) : (padEnc bits).length = 2 * bits.length := by
  induction bits with
  | nil => rfl
  | cons b rest ih =>
    change ([true, b] ++ padEnc rest).length = 2 * (b :: rest).length
    simp only [List.length_append, List.length_cons, List.length_nil, ih]
    omega

private theorem header_mask_at (d : RoundBounds) (j : Fin (d.width A)) :
    xmask (List.ofFn (d.headerWires A)) (padEnc d.headerCode) j = (padEnc d.headerCode).getD j.val false := by
  rw [Padded.xmask_ofFn]
  by_cases h : j.val < 2 * d.headerCode.length
  · let i : Fin (2 * d.headerCode.length) := ⟨j.val, h⟩
    have hi : d.headerWires A i = j := Fin.ext rfl
    conv_lhs => rw [← hi]
    exact Steane.replaceBits_inside _ _ _ _
  · have hOut : ¬∃ i, d.headerWires A i = j := by
      rintro ⟨i, hi⟩
      have hv := congrArg Fin.val hi
      change i.val = j.val at hv
      have hI := i.isLt
      omega
    rw [Steane.replaceBits_outside _ _ _ _ hOut, List.getD_eq_default _ _ (by rw [padded_size]; omega)]

private theorem header_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : RoundBounds,
      f d.headerCode = encCirc (fixedReportCircuit (List.ofFn (d.headerWires A)) (padEnc d.headerCode)) := by
  obtain ⟨active, hActive, ha⟩ := NativeActiveWires.addresses_polytime
  obtain ⟨emitter, hEmit, he⟩ := NativeUnaryGateSerialization.circuit_polytime [[Instr.x 0]]
  let pad := StringTransducers.rewriteBits [] [] (fun b => [true, b])
  refine ⟨emitter ∘ active ∘ pad,
    hEmit.comp (hActive.comp (StringTransducers.rewriteBits_polytime ..)), fun d => ?_⟩
  let bits := padEnc d.headerCode
  let wires := (List.finRange (d.width A)).filter (xmask (List.ofFn (d.headerWires A)) bits)
  have hPad : pad d.headerCode = bits := by simp [pad, bits, StringTransducers.rewriteBits, padEnc]
  have hLen : bits.length ≤ d.width A := by
    change (padEnc d.headerCode).length ≤ d.width A
    rw [padded_size]
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (d.headerWires A).injective
  have hw : wireList wires = tup ((NativeActiveWires.addresses bits).map unary) := by
    have hMask : xmask (List.ofFn (d.headerWires A)) bits = fun j => bits.getD j.val false :=
      funext (header_mask_at A d)
    have hL : wires.map Fin.val = NativeActiveWires.addresses bits := by
      rw [show wires = (List.finRange (d.width A)).filter (fun j => bits.getD j.val false) from
        congrArg (fun p => (List.finRange (d.width A)).filter p) hMask]
      change List.map Fin.val (List.filter ((fun j : ℕ => bits.getD j false) ∘ Fin.val)
        (List.finRange (d.width A))) = _
      rw [← List.filter_map, TicketRows.finRange_values, NativeActiveWires.filter_ambient _ _ hLen]
    rw [wireList, ← hL, List.map_map]
    rfl
  change emitter (active (pad d.headerCode)) = _
  rw [hPad, ha, ← hw, he, NativeUnaryGateSerialization.x_family]
  congr 1
  change singletonLayers ((wires.map Instr.x).map (fun g => [g])) = singletonLayers [wires.map Instr.x]
  have hEq : (wires.map Instr.x).map (fun g => [g]) = singletonLayers [wires.map Instr.x] := by
    simp only [singletonLayers, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [hEq]
  exact congrArg (fun l => l.map (fun g => [g])) (normalize_flatten [wires.map Instr.x])

private theorem pipeline_embed_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : RoundBounds,
      f (input (roundArgs d)) =
        encCirc (singletonLayers (Steane.embedCircuit (d.evalBank A) (d.pipeline.circuit A))) := by
  let fields (i : Fin 5) (a : Fin 8 → ℕ) := a (Fin.castLE (by decide : 5 ≤ 8) i)
  obtain ⟨args, hArgs, ha⟩ := repack_polytime fields (fun i => argument (Fin.castLE (by decide) i))
  obtain ⟨pipe, hPipe, hp⟩ := pipelineCircuit_polytime A
  obtain ⟨offset, hOffset, ho⟩ := offsetCircuit_polytime
  have hZero : PolyTimeComputable (fun _ : Str => unary 0) := by
    convert StringTransducers.rewriteBits_polytime [] [] (fun _ => []) using 1
    funext w
    simp [StringTransducers.rewriteBits, unary]
  refine ⟨fun w => offset (tup [unary 0, pipe (args w)]),
    hOffset.comp (hZero.tup2 (hPipe.comp hArgs)), fun d => ?_⟩
  have hA : args (input (roundArgs d)) = input (pipelineArgs d.pipeline) := by
    rw [ha]
    congr 1
    funext i
    fin_cases i <;> rfl
  change offset (tup [unary 0, pipe (args (input (roundArgs d)))]) = _
  rw [hA, hp]
  have hFit : 0 + d.pipeline.width A ≤ d.width A := by
    change 0 + d.pipeline.width A ≤ d.pipeline.width A + d.source.k
    rw [Nat.zero_add]
    exact Nat.le_add_right _ _
  have hOff := ho _ _ 0 hFit (singletonLayers (d.pipeline.circuit A))
  have hWire : wireOffset 0 hFit = d.evalBank A := by
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    exact Nat.zero_add i.val
  rw [hOff, hWire]
  have hEmb (c : Layered (d.pipeline.width A)) :
      (Steane.embedCircuit (d.evalBank A) c).flatten = c.flatten.map (Steane.embedInstr (d.evalBank A)) := by
    rw [Steane.embedCircuit, List.map_flatten]
  apply congrArg encCirc
  change (Steane.embedCircuit (d.evalBank A) (singletonLayers (d.pipeline.circuit A))).flatten.map
    (fun g => [g]) = (Steane.embedCircuit (d.evalBank A) (d.pipeline.circuit A)).flatten.map (fun g => [g])
  rw [hEmb, hEmb, normalize_flatten]

private theorem serializationFields_polytime :
    ∃ args code : Str → Str, PolyTimeComputable args ∧ PolyTimeComputable code ∧
      ∀ d : RoundBounds, args (serializationInput d) = input (roundArgs d) ∧
        code (serializationInput d) = d.headerCode := by
  obtain ⟨args, hArgs, ha⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨code, hCode, hc⟩ := TupleFieldEmitter.extractField_polytime 1
  refine ⟨args, code, hArgs, hCode, fun d => ⟨?_, ?_⟩⟩
  · simpa [serializationInput, tup] using ha [] rfl (input (roundArgs d)) (selfDelim d.headerCode)
  · simpa [serializationInput, tup] using hc [input (roundArgs d)] rfl d.headerCode []

theorem coreWidth_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : RoundBounds,
      f (serializationInput d) = unary (d.width A) := by
  obtain ⟨args, _, hArgs, _, ha⟩ := serializationFields_polytime
  obtain ⟨size, hSize, hs⟩ := coreWidth_hasProgram A
  refine ⟨size ∘ args, hSize.comp hArgs, fun d => ?_⟩
  change size (args (serializationInput d)) = _
  rw [(ha d).1, hs]
  rfl

/-- The full first-round encoding is produced uniformly from the public
compiler bounds and literal source code, independently of the message. -/
theorem firstStep_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : RoundBounds,
      f (serializationInput d) = roundCode (d.firstStep A) := by
  obtain ⟨args, code, hArgs, hCode, ha⟩ := serializationFields_polytime
  obtain ⟨ins, hIn, hi⟩ := first_input_polytime A
  obtain ⟨outs, hOut, ho⟩ := first_output_polytime A
  obtain ⟨bell, hBell, hb⟩ := first_epr_polytime A
  obtain ⟨head, hHead, hh⟩ := header_polytime A
  obtain ⟨pipe, hPipe, hp⟩ := pipeline_embed_polytime A
  obtain ⟨join, hJoin, hj⟩ := joinCircuitCodes_polytime
  let parts := fun w => tup [head (code w), bell (args w), pipe (args w)]
  have hParts : PolyTimeComputable parts := by
    apply tuple_polytime [head ∘ code, bell ∘ args, pipe ∘ args]
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl
    · exact hHead.comp hCode
    · exact hBell.comp hArgs
    · exact hPipe.comp hArgs
  let build := fun w => tup [ins (args w), join (parts w), outs (args w)]
  have hBuild : PolyTimeComputable build := by
    apply tuple_polytime [ins ∘ args, join ∘ parts, outs ∘ args]
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl
    · exact hIn.comp hArgs
    · exact hJoin.comp hParts
    · exact hOut.comp hArgs
  refine ⟨build, hBuild, fun d => ?_⟩
  let a := fixedReportCircuit (List.ofFn (d.headerWires A)) (padEnc d.headerCode)
  let b := NativeEPR.circuit (d.eprWires A)
  let c := Steane.embedCircuit (d.evalBank A) (d.pipeline.circuit A)
  have hActual : parts (serializationInput d) = tup ([a, singletonLayers b, singletonLayers c].map encCirc) := by
    change tup [head (code (serializationInput d)), bell (args (serializationInput d)),
      pipe (args (serializationInput d))] = _
    rw [(ha d).1, (ha d).2, hh, hb, hp]
    rfl
  have hLayers : singletonLayers ([a, singletonLayers b, singletonLayers c].flatten) = (d.firstStep A).circ := by
    have hFlat : ([a, singletonLayers b, singletonLayers c].flatten).flatten = ((a ++ b) ++ c).flatten := by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_append, normalize_flatten,
        List.append_assoc]
    exact congrArg (fun l => l.map (fun g => [g])) hFlat
  change tup [ins (args (serializationInput d)), join (parts (serializationInput d)),
    outs (args (serializationInput d))] = _
  rw [(ha d).1, hi, ho, hActual, hj, hLayers]
  rfl

/-- A uniformly serialized continuation on the shared core extends the honest
source first response to an actual published QPT prover schedule. -/
theorem isQPTProver_cons (family : ℕ → TargetCircuit → RoundBounds)
    (tail : (lam : ℕ) → (C : TargetCircuit) → List (RoundStep ((family lam C).width A)))
    (hFamily : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = serializationInput (family lam C))
    (hTail : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = tup ((tail lam C).map roundCode))
    (hValid : ∀ lam C, ∀ s ∈ tail lam C, s.inW.Nodup ∧ s.outW.Nodup ∧ ∀ l ∈ s.circ, LayerOk l) :
    IsQPTProver (fun lam C => ⟨(family lam C).width A, (family lam C).firstStep A :: tail lam C⟩) := by
  constructor
  · intro lam C s hs
    rcases List.mem_cons.mp hs with rfl | h
    · exact (family lam C).firstStep_valid A
    · exact hValid lam C s h
  · obtain ⟨familyCode, hFamilyCode, hf⟩ := hFamily
    obtain ⟨tailCode, hTailCode, ht⟩ := hTail
    obtain ⟨wide, hWide, hw⟩ := coreWidth_polytime A
    obtain ⟨first, hFirst, hs⟩ := firstStep_polytime A
    let steps := fun w => selfDelim (first (familyCode w)) ++ tailCode w
    have hSteps : PolyTimeComputable steps :=
      (StringTransducers.selfDelim_polytime.comp (hFirst.comp hFamilyCode)).append hTailCode
    refine ⟨fun w => tup [wide (familyCode w), steps w], (hWide.comp hFamilyCode).tup2 hSteps, ?_⟩
    intro lam C
    change tup [wide (familyCode (commonInput lam C)),
      selfDelim (first (familyCode (commonInput lam C))) ++ tailCode (commonInput lam C)] = _
    rw [hf, hw, hs, ht]
    rfl

end

end QSampVerif.HonestSourceEval
