import Theorems.Lem_QSampVerif_RSPTagRound
import Theorems.Lem_QSampVerif_NativeActiveWires
import Theorems.Lem_QSampVerif_NativeUnaryGateSerialization

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeEvalProgram NativeRoundSerializer
open UnaryTupleArithmetic BoundedStackExecution Turing

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

private theorem normalize_flatten {n : ℕ} (c : Layered n) : (singletonLayers c).flatten = c.flatten := by
  simpa only [singletonLayers, List.flatMap] using List.flatMap_singleton' c.flatten

/-- The tag round is serialized from two fields, the unary interpreter bounds
and the hardwired header. The retained-attempt packet is only a runtime input. -/
def TagRoundBounds.args {r : ℕ} (d : TagRoundBounds r) : Fin 7 → ℕ :=
  ![d.pipeline.cap, d.pipeline.time, d.pipeline.data, d.pipeline.gates, d.pipeline.reports,
    d.packetLength, d.header.length]

def TagRoundBounds.serializationInput {r : ℕ} (d : TagRoundBounds r) : Str :=
  tup [input d.args, d.header]

private theorem tag_input_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ r (d : TagRoundBounds r),
      f (input d.args) = wireList (List.ofFn (d.packetWire A)) :=
  NativeDynamicWireList.wireList_polytime (fun d : Sigma TagRoundBounds => d.2.args)
    (mul (constant 2) (argument 5)) (fun d => d.2.packetWire A) (fun a => 2 * a 6 + a 7)
    (add (mul (constant 2) (argument 6)) (argument 7)) (fun _ _ => rfl) |>.imp fun _ h =>
      ⟨h.1, fun r d => h.2 ⟨r, d⟩⟩

private theorem tagHeader_mask {r : ℕ} (d : TagRoundBounds r) (i : Fin (d.width A)) :
    xmask (List.ofFn (d.headerWire A)) (padEnc d.header) i = (padEnc d.header).getD i.val false := by
  rw [Padded.xmask_ofFn]
  by_cases hi : i.val < 2 * d.header.length
  · let j : Fin (2 * d.header.length) := ⟨i.val, hi⟩
    have hj : d.headerWire A j = i := Fin.ext rfl
    conv_lhs => rw [← hj]
    exact Steane.replaceBits_inside _ _ _ j
  · have hOff : ¬∃ j, d.headerWire A j = i := by
      rintro ⟨j, h⟩
      have he := congrArg Fin.val h
      change j.val = i.val at he
      exact hi (he ▸ j.isLt)
    rw [Steane.replaceBits_outside _ _ _ _ hOff, List.getD_eq_default]
    simpa [padEnc, List.length_flatMap, List.map_const, List.sum_replicate, Nat.mul_comm] using Nat.le_of_not_gt hi

private theorem tag_header_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ r (d : TagRoundBounds r),
      f d.header = encCirc (fixedReportCircuit (List.ofFn (d.headerWire A)) (padEnc d.header)) := by
  obtain ⟨active, hActive, ha⟩ := NativeActiveWires.addresses_polytime
  obtain ⟨emit, hEmit, he⟩ := NativeUnaryGateSerialization.circuit_polytime [[Instr.x 0]]
  let pad := StringTransducers.rewriteBits [] [] (fun b => [true, b])
  refine ⟨emit ∘ active ∘ pad,
    hEmit.comp (hActive.comp (StringTransducers.rewriteBits_polytime ..)), fun r d => ?_⟩
  let bits := padEnc d.header
  let wires := (List.finRange (d.width A)).filter (xmask (List.ofFn (d.headerWire A)) bits)
  have hPad : pad d.header = bits := by simp [pad, bits, StringTransducers.rewriteBits, padEnc]
  have hLen : bits.length ≤ d.width A := by
    change (padEnc d.header).length ≤ d.width A
    have hFit := Fintype.card_le_of_injective _ (d.headerWire A).injective
    simpa [padEnc, List.length_flatMap, List.map_const, List.sum_replicate, Nat.mul_comm] using hFit
  have hw : wireList wires = tup ((NativeActiveWires.addresses bits).map unary) := by
    have hMask : xmask (List.ofFn (d.headerWire A)) bits = fun j => bits.getD j.val false :=
      funext (tagHeader_mask A d)
    have hL : wires.map Fin.val = NativeActiveWires.addresses bits := by
      rw [show wires = (List.finRange (d.width A)).filter (fun j => bits.getD j.val false) from
        congrArg (fun p => (List.finRange (d.width A)).filter p) hMask]
      change List.map Fin.val (List.filter ((fun j : ℕ => bits.getD j false) ∘ Fin.val)
        (List.finRange (d.width A))) = _
      rw [← List.filter_map, TicketRows.finRange_values, NativeActiveWires.filter_ambient _ _ hLen]
    rw [wireList, ← hL, List.map_map]
    rfl
  change emit (active (pad d.header)) = _
  rw [hPad, ha, ← hw, he, NativeUnaryGateSerialization.x_family]
  congr 1
  change singletonLayers ((wires.map Instr.x).map (fun g => [g])) = singletonLayers [wires.map Instr.x]
  have hFlat : ((wires.map Instr.x).map (fun g => [g])) = singletonLayers [wires.map Instr.x] := by
    simp only [singletonLayers, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [hFlat]
  exact congrArg (fun l => l.map (fun g => [g])) (normalize_flatten [wires.map Instr.x])

/-- Uniformly generate the exact public final-step code, including both physical
wire lists and every gate of the padded native interpreter. -/
theorem tagRoundCode_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ r (d : TagRoundBounds r),
    f d.serializationInput = roundCode (d.step A) := by
  obtain ⟨arg, hArg, harg⟩ := HonestSourceEval.tupField_polytime (0 : Fin 2)
  obtain ⟨hdr, hHdr, hhdr⟩ := HonestSourceEval.tupField_polytime (1 : Fin 2)
  let fields (i : Fin 5) (a : Fin 7 → ℕ) := a (Fin.castLE (by decide : 5 ≤ 7) i)
  obtain ⟨args, hArgs, hargs⟩ := repack_polytime fields (fun i => argument (Fin.castLE (by decide) i))
  obtain ⟨ins, hIn, hi⟩ := tag_input_polytime A
  obtain ⟨outs, hOut, ho⟩ := pipelineOutput_polytime A
  obtain ⟨head, hHead, hh⟩ := tag_header_polytime A
  obtain ⟨pipe, hPipe, hp⟩ := pipelineCircuit_polytime A
  obtain ⟨join, hJoin, hj⟩ := joinCircuitCodes_polytime
  let parts := fun w => tup [head (hdr w), pipe (args (arg w))]
  have hParts : PolyTimeComputable parts := (hHead.comp hHdr).tup2 (hPipe.comp (hArgs.comp hArg))
  let programs := fun w => tup [ins (arg w), join (parts w), outs (args (arg w))]
  have hPrograms : PolyTimeComputable programs := by
    apply tuple_polytime [ins ∘ arg, join ∘ parts, outs ∘ args ∘ arg]
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl
    · exact hIn.comp hArg
    · exact hJoin.comp hParts
    · exact hOut.comp (hArgs.comp hArg)
  refine ⟨programs, hPrograms, fun r d => ?_⟩
  let a : Fin 2 → Str := ![input d.args, d.header]
  have hInput : d.serializationInput = tup (List.ofFn a) := rfl
  have hArg' : arg d.serializationInput = input d.args := hInput.symm ▸ harg a
  have hHdr' : hdr d.serializationInput = d.header := hInput.symm ▸ hhdr a
  have hA : args (input d.args) = input (pipelineArgs d.pipeline) := by
    rw [hargs]
    congr 1
    funext i
    fin_cases i <;> rfl
  let pre := fixedReportCircuit (List.ofFn (d.headerWire A)) (padEnc d.header)
  let main := d.pipeline.circuit A
  have hActual : parts d.serializationInput = tup ([pre, singletonLayers main].map encCirc) := by
    change tup [head (hdr d.serializationInput), pipe (args (arg d.serializationInput))] = _
    rw [hArg', hHdr', hA, hh, hp]
    rfl
  have hLayers : singletonLayers ([pre, singletonLayers main].flatten) = (d.step A).circ := by
    have hFlat : ([pre, singletonLayers main].flatten).flatten = (pre ++ main).flatten := by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_append, normalize_flatten]
    exact congrArg (fun l => l.map (fun g => [g])) hFlat
  change tup [ins (arg d.serializationInput), join (parts d.serializationInput), outs (args (arg d.serializationInput))] = _
  rw [hArg', hA, hi, ho, hActual, hj, hLayers]
  rfl

end

end QSampVerif.HNTest.NativeMeasurement
