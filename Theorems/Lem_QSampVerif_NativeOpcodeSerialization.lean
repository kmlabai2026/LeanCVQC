import Theorems.Lem_QSampVerif_NativeInterpreterGeometry
import Theorems.Lem_QSampVerif_NativeOpcodeGeometry

set_option autoImplicit false

namespace QSampVerif.NativeProgramCode

open QAlgorithms.Complexity NativeProgramInterpreter NativeLiteralSerialization
open NativeRoundSerializer UnaryTupleArithmetic

noncomputable section

private abbrev GateSlot := Σ n : ℕ, Σ slots : ℕ, Fin slots × Instr n

private def args (d : GateSlot) : Fin 6 → ℕ :=
  ![d.1, d.2.1, d.2.2.1.val, (opcode d.2.2.2).val, (firstWire d.2.2.2).val,
    ((secondWire d.2.2.2).map Fin.val).getD 0]

private theorem literalSlot_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : GateSlot,
      f (input (args d)) = encCirc (NativeLiteralMatch.circuit (layout (row d.2.2.1 d.2.2.2))) := by
  let r (d : GateSlot) := row d.2.2.1 d.2.2.2
  let bit (hasOperand : Bool) (a : Fin 7 → ℕ) :=
    if recordBit (a 0) (a 3) (a 4) (a 5) hasOperand (a 6) then 1 else 0
  let sign (a : Fin 7 → ℕ) := if a 3 < 4 then bit false a else bit true a
  have hBit (hasOperand : Bool) : HasProgram (bit hasOperand) :=
    recordBit_hasProgram (argument 0) (argument 3) (argument 4) (argument 5) (argument 6) hasOperand
  have hSign : HasProgram sign := ifLt (argument 3) (constant 4) (hBit false) (hBit true)
  have hBits : HasProgram (fun a : Fin 6 → ℕ => recordWidth (a 0)) :=
    add (constant 5) (add (argument 0) (argument 0))
  have hSpec (d : GateSlot) (j : Fin (recordWidth (args d 0))) :
      sign (Fin.snoc (args d) j.val) = if (r d).code j then 1 else 0 := by
    change Fin (recordWidth d.1) at j
    change _ = if record (some d.2.2.2) j then 1 else 0
    rw [record_eq_bit]
    rcases d with ⟨n, slots, s, g⟩
    cases g <;> rfl
  exact literalCircuit_polytime args (fun a => a 0) (fun a => a 1) (fun a => recordWidth (a 0))
    (fun a => a 2) (argument 0) (argument 1) hBits (argument 2) r (fun _ => rfl) sign hSign hSpec

private def templateGate (i : Fin 5) : Instr 4 :=
  if i = 0 then .h 2 else if i = 1 then .s 2 else if i = 2 then .t 2 else if i = 3 then .x 2
  else .cnot 2 3 (by decide)

private def controlledTemplate (i : Fin 5) : Layered 4 :=
  [NativeControlledGates.controlledInstr 0 1 (templateGate i)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by decide)]

private def extraWire {n : ℕ} (slots : ℕ) (g : Instr n) : Fin (width n slots) :=
  ((secondWire g).map (dataWire n slots (recordWidth n))).getD (borrowWire n slots (recordWidth n))

private def controlledWires {n : ℕ} (slots : ℕ) (g : Instr n) : Fin 4 ↪ Fin (width n slots) :=
  let bits := recordWidth n
  let flag := selectionWire n slots bits
  let zero := zeroWire n slots bits
  let a := dataWire n slots bits (firstWire g)
  let b := extraWire slots g
  ⟨![flag, zero, a, b], by
    rw [← List.nodup_ofFn]
    change [flag, zero, a, b].Nodup
    let start := n + slots * bits
    have hFlag : flag.val = start := rfl
    have hZero : zero.val = start + bits + 3 := rfl
    have hA : a.val < n := (firstWire g).isLt
    have hB : (b.val < n ∧ b.val ≠ a.val) ∨ b.val = start + bits + 4 := by
      cases g with
      | h _ | s _ | t _ | x _ => exact .inr rfl
      | cnot i j h =>
        exact .inl ⟨j.isLt, fun he => h (Fin.ext he.symm)⟩
    have hn : n ≤ start := Nat.le_add_right _ _
    have hFZ : flag ≠ zero := by intro he; have := congrArg Fin.val he; omega
    have hFA : flag ≠ a := by intro he; have := congrArg Fin.val he; omega
    have hFB : flag ≠ b := by
      intro he
      have := congrArg Fin.val he
      rcases hB with ⟨hlt, _⟩ | heq <;> omega
    have hZA : zero ≠ a := by intro he; have := congrArg Fin.val he; omega
    have hZB : zero ≠ b := by
      intro he
      have := congrArg Fin.val he
      rcases hB with ⟨hlt, _⟩ | heq <;> omega
    have hAB : a ≠ b := by
      intro he
      have := congrArg Fin.val he
      rcases hB with ⟨_, hne⟩ | heq <;> omega
    simp [hFZ, hFA, hFB, hZA, hZB, hAB]⟩

private theorem controlled_eq_template {n slots : ℕ} (s : Fin slots) (g : Instr n) :
    singletonLayers [NativeLiteralMatch.controlledPart (instantiate (row s g))] =
      singletonLayers (Steane.embedCircuit (controlledWires slots g) (controlledTemplate (opcode g))) := by
  cases g <;> rfl

private theorem controlledSlot_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : GateSlot,
      f (input (args d)) =
        encCirc (singletonLayers [NativeLiteralMatch.controlledPart (instantiate (row d.2.2.1 d.2.2.2))]) := by
  let e (d : GateSlot) := controlledWires d.2.1 d.2.2.2
  let bits (a : Fin 6 → ℕ) := recordWidth (a 0)
  let start (a : Fin 6 → ℕ) := a 0 + a 1 * bits a
  let value (j : Fin 4) (a : Fin 6 → ℕ) :=
    ![start a, start a + bits a + 3, a 4, if a 3 < 4 then start a + bits a + 4 else a 5] j
  have hBits : HasProgram bits := add (constant 5) (add (argument 0) (argument 0))
  have hStart : HasProgram start := add (argument 0) (mul (argument 1) hBits)
  have hValue (j : Fin 4) : HasProgram (value j) := by
    fin_cases j
    · exact hStart
    · exact add (add hStart hBits) (constant 3)
    · exact argument 4
    · exact ifLt (argument 3) (constant 4) (add (add hStart hBits) (constant 4)) (argument 5)
  have he (d : GateSlot) (j : Fin 4) : value j (args d) = (e d j).val := by
    rcases d with ⟨n, slots, s, g⟩
    fin_cases j
    · rfl
    · rfl
    · rfl
    · cases g <;> rfl
  let choices : Fin 5 → List (Layered 4) := fun op => [controlledTemplate op]
  have hb (d : GateSlot) : args d 3 < 5 := (opcode d.2.2.2).isLt
  obtain ⟨f, hf, hs⟩ := NativeTemplateStream.jobs_polytime args e value hValue he choices (argument 3) hb
  obtain ⟨join, hJoin, hj⟩ := instantiateCircuitTemplates_polytime
  refine ⟨join ∘ f, hJoin.comp hf, fun d => ?_⟩
  change join (f (input (args d))) = _
  rw [hs, hj]
  have hChoice : (⟨args d 3, hb d⟩ : Fin 5) = opcode d.2.2.2 := rfl
  rw [hChoice]
  have heq := controlled_eq_template d.2.2.1 d.2.2.2
  change encCirc (singletonLayers (Steane.embedCircuit (e d) (controlledTemplate (opcode d.2.2.2)) ++ [])) = _
  rw [List.append_nil, ← heq]

private def rowParts {n slots : ℕ} (s : Fin slots) (g : Instr n) : List (Layered (width n slots)) :=
  let w := instantiate (row s g)
  [NativeLiteralMatch.circuit w.layout, singletonLayers [NativeLiteralMatch.controlledPart w],
    NativeLiteralMatch.circuit w.layout]

private theorem rowParts_flat {n slots : ℕ} (s : Fin slots) (g : Instr n) :
    (rowParts s g).flatten = NativeLiteralMatch.matchedCircuit (instantiate (row s g)) := by
  simp [rowParts, NativeLiteralMatch.matchedCircuit, List.append_assoc]

/-- Serialize the matched instruction capsule from its opcode, operand
addresses, and program slot, at arbitrary padded register sizes. -/
theorem opcodeRow_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n slots (s : Fin slots) (g : Instr n),
      f (input ![n, slots, s.val, (opcode g).val, (firstWire g).val, ((secondWire g).map Fin.val).getD 0]) =
        tup ((rowParts s g).map encCirc) := by
  obtain ⟨literal, hLiteral, hl⟩ := literalSlot_polytime
  obtain ⟨control, hControl, hc⟩ := controlledSlot_polytime
  have h := tuple_polytime [literal, control, literal] (by
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl
    · exact hLiteral
    · exact hControl
    · exact hLiteral)
  refine ⟨fun w => tup [literal w, control w, literal w], h, fun n slots s g => ?_⟩
  let d : GateSlot := ⟨n, slots, s, g⟩
  change tup [literal (input (args d)), control (input (args d)), literal (input (args d))] = _
  rw [hl, hc]
  rfl

private def unaryGate {n : ℕ} (op : Fin 4) (i : Fin n) : Instr n :=
  if op = 0 then .h i else if op = 1 then .s i else if op = 2 then .t i else .x i

private theorem unaryGateList {n : ℕ} (i : Fin n) :
    (List.finRange 4).map (fun op => unaryGate op i) = [.h i, .s i, .t i, .x i] := rfl

private theorem flatMap_polytime (fs : List (Str → Str)) (hp : ∀ f ∈ fs, PolyTimeComputable f) :
    PolyTimeComputable (fun w => fs.flatMap (fun f => f w)) := by
  induction fs with
  | nil =>
    have he : StringTransducers.rewriteBits [] [] (fun _ => []) = fun _ => [] := by
      funext w
      simp [StringTransducers.rewriteBits]
    change PolyTimeComputable (fun _ => [])
    exact he ▸ StringTransducers.rewriteBits_polytime ..
  | cons f fs ih =>
    exact (hp f (List.mem_cons_self ..)).append (ih (fun g hg => hp g (List.mem_cons_of_mem _ hg)))

private theorem unaryOpcode_polytime (op : Fin 4) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n slots (s : Fin slots) (i : Fin n),
      f (input ![n, slots, s.val, i.val]) = tup ((rowParts s (unaryGate op i)).map encCirc) := by
  let field (j : Fin 6) (a : Fin 4 → ℕ) := ![a 0, a 1, a 2, op.val, a 3, 0] j
  have hp (j : Fin 6) : HasProgram (field j) := by
    fin_cases j
    · exact argument 0
    · exact argument 1
    · exact argument 2
    · exact constant op.val
    · exact argument 3
    · exact constant 0
  obtain ⟨pack, hPack, hs⟩ := repack_polytime field hp
  obtain ⟨emit, hEmit, he⟩ := opcodeRow_polytime
  refine ⟨emit ∘ pack, hEmit.comp hPack, fun n slots s i => ?_⟩
  change emit (pack (input ![n, slots, s.val, i.val])) = _
  rw [hs]
  have hA : (fun j => field j ![n, slots, s.val, i.val]) =
      ![n, slots, s.val, (opcode (unaryGate op i)).val, (firstWire (unaryGate op i)).val,
        ((secondWire (unaryGate op i)).map Fin.val).getD 0] := by
    fin_cases op <;> rfl
  rw [hA, he]

private abbrev CnotSlot := Σ n : ℕ, Σ slots : ℕ, Fin slots × Fin n × Fin n

private def cnotArgs (d : CnotSlot) : Fin 5 → ℕ :=
  ![d.1, d.2.1, d.2.2.1.val, d.2.2.2.1.val, d.2.2.2.2.val]

private theorem cnotOpcode_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n slots (s : Fin slots) (i j : Fin n),
      f (input ![n, slots, s.val, i.val, j.val]) =
        match cnotCandidate i j with
        | none => []
        | some g => tup ((rowParts s g).map encCirc) := by
  let field (j : Fin 6) (a : Fin 5 → ℕ) := ![a 0, a 1, a 2, 4, a 3, a 4] j
  have hp (j : Fin 6) : HasProgram (field j) := by
    fin_cases j
    · exact argument 0
    · exact argument 1
    · exact argument 2
    · exact constant 4
    · exact argument 3
    · exact argument 4
  obtain ⟨pack, hPack, hs⟩ := repack_polytime field hp
  obtain ⟨emit, hEmit, he⟩ := opcodeRow_polytime
  have hEmpty : PolyTimeComputable (fun _ => []) := by
    have eq : StringTransducers.rewriteBits [] [] (fun _ => []) = fun _ => [] := by
      funext w
      simp [StringTransducers.rewriteBits]
    exact eq ▸ StringTransducers.rewriteBits_polytime ..
  let includeIt (d : CnotSlot) := decide (d.2.2.2.1 ≠ d.2.2.2.2)
  let index (a : Fin 5 → ℕ) := if a 3 = a 4 then 0 else 1
  have hIndex : HasProgram index := ifEq (argument 3) (argument 4) (constant 0) (constant 1)
  have hIndexSpec (d : CnotSlot) : index (cnotArgs d) = if includeIt d then 1 else 0 := by
    change (if d.2.2.2.1.val = d.2.2.2.2.val then 0 else 1) =
      if decide (d.2.2.2.1 ≠ d.2.2.2.2) then 1 else 0
    simp only [decide_eq_true_eq, ← Fin.ext_iff]
    split <;> simp_all
  obtain ⟨f, hf, hi⟩ := choice_polytime (args := cnotArgs) (b := includeIt)
    hIndex hIndexSpec hEmpty (hEmit.comp hPack)
  refine ⟨f, hf, fun n slots s i j => ?_⟩
  have h := hi ⟨n, slots, s, i, j⟩
  change f (input ![n, slots, s.val, i.val, j.val]) =
    (if decide (i ≠ j) then emit (pack (input ![n, slots, s.val, i.val, j.val])) else []) at h
  rw [h, cnotCandidate]
  by_cases hne : i ≠ j
  · rw [if_pos (decide_eq_true hne), dif_pos hne]
    rw [hs]
    exact he n slots s (.cnot i j hne)
  · simp [hne]

private theorem snoc_pair (n slots s : ℕ) : Fin.snoc (![n, slots] : Fin 2 → ℕ) s = ![n, slots, s] := by
  funext j
  fin_cases j <;> rfl

private theorem snoc_triple (n slots s i : ℕ) :
    Fin.snoc (![n, slots, s] : Fin 3 → ℕ) i = ![n, slots, s, i] := by
  funext j
  fin_cases j <;> rfl

private theorem snoc_quad (n slots s i j : ℕ) :
    Fin.snoc (![n, slots, s, i] : Fin 4 → ℕ) j = ![n, slots, s, i, j] := by
  funext q
  fin_cases q <;> rfl

private theorem localOpcodes_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n slots (s : Fin slots) (i : Fin n),
      f (input ![n, slots, s.val, i.val]) =
        tup (((localCandidates i).flatMap (rowParts s)).map encCirc) := by
  choose unary hUnary hu using unaryOpcode_polytime
  let emitUnary := fun w => ((List.finRange 4).map unary).flatMap (fun g => g w)
  have hEmitUnary : PolyTimeComputable emitUnary := by
    apply flatMap_polytime
    intro f hf
    obtain ⟨op, _, rfl⟩ := List.mem_map.mp hf
    exact hUnary op
  obtain ⟨cnotRow, hCnotRow, hc⟩ := cnotOpcode_polytime
  obtain ⟨emitCnot, hEmitCnot, hCnot⟩ := NativeTemplateStream.indexedTupleRows_polytime hCnotRow (argument (k := 4) 0)
  refine ⟨fun w => emitUnary w ++ emitCnot w, hEmitUnary.append hEmitCnot, fun n slots s i => ?_⟩
  have hFirst : emitUnary (input ![n, slots, s.val, i.val]) =
      tup (([Instr.h i, .s i, .t i, .x i].flatMap (rowParts s)).map encCirc) := by
    rw [← unaryGateList]
    simp only [emitUnary, List.flatMap_map, List.map_flatMap, tup, List.flatMap_assoc, hu]
  have hSecond : emitCnot (input ![n, slots, s.val, i.val]) =
      tup (((List.finRange n).filterMap (cnotCandidate i) |>.flatMap (rowParts s)).map encCirc) := by
    rw [hCnot]
    change (List.range n).flatMap _ = _
    rw [← TicketRows.finRange_values, List.flatMap_map]
    have h (xs : List (Fin n)) :
        xs.flatMap (fun j => cnotRow (input (Fin.snoc (![n, slots, s.val, i.val] : Fin 4 → ℕ) j.val))) =
          tup (((xs.filterMap (cnotCandidate i)).flatMap (rowParts s)).map encCirc) := by
      induction xs with
      | nil => rfl
      | cons j js ih =>
        rw [List.flatMap_cons, snoc_quad, hc n slots s i j, ih]
        cases hOp : cnotCandidate i j <;> simp [tup, hOp, List.flatMap_append]
    exact h _
  change emitUnary (input ![n, slots, s.val, i.val]) ++ emitCnot (input ![n, slots, s.val, i.val]) = _
  rw [hFirst, hSecond, localCandidates]
  simp only [tup, List.flatMap_append, List.map_append]

/-- The complete native gate interpreter's program table is uniformly
serializable from its unary data width and the number of instruction slots. -/
theorem circuit_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n slots,
      f (input ![n, slots]) = encCirc (singletonLayers (circuit n slots)) := by
  obtain ⟨localCode, hLocal, hl⟩ := localOpcodes_polytime
  obtain ⟨step, hStep, hs⟩ := NativeTemplateStream.indexedTupleRows_polytime hLocal (argument (k := 3) 0)
  obtain ⟨all, hAll, hAllSpec⟩ := NativeTemplateStream.indexedTupleRows_polytime hStep (argument (k := 2) 1)
  obtain ⟨join, hJoin, hj⟩ := joinCircuitCodes_polytime
  refine ⟨join ∘ all, hJoin.comp hAll, fun n slots => ?_⟩
  let parts := (List.finRange slots).flatMap fun s => (candidates n).flatMap (rowParts s)
  have hStepExact (s : Fin slots) :
      step (input ![n, slots, s.val]) = tup (((candidates n).flatMap (rowParts s)).map encCirc) := by
    rw [hs]
    change (List.range n).flatMap _ = _
    rw [← TicketRows.finRange_values, List.flatMap_map]
    simp only [candidates, tup, List.flatMap_assoc, List.map_flatMap]
    apply List.flatMap_congr
    intro i _
    rw [snoc_triple, hl n slots s i]
    simp only [tup, List.flatMap_assoc, List.map_flatMap]
  have hb : all (input ![n, slots]) = tup (parts.map encCirc) := by
    rw [hAllSpec]
    change (List.range slots).flatMap _ = _
    rw [← TicketRows.finRange_values, List.flatMap_map]
    simp only [parts, List.map_flatMap, tup, List.flatMap_assoc]
    apply List.flatMap_congr
    intro s _
    rw [snoc_pair, hStepExact]
    simp only [tup, List.map_flatMap, List.flatMap_assoc]
  change join (all (input ![n, slots])) = _
  rw [hb, hj]
  have hParts : parts.flatten = circuit n slots := by
    unfold circuit table NativeProgramInterpreter.circuit NativeLiteralMatch.tableCircuit
    simp only [parts, ← List.flatMap_id, List.flatMap_assoc, List.map_flatMap, List.map_map,
      Function.comp_def, List.flatMap_map]
    apply List.flatMap_congr
    intro s _
    apply List.flatMap_congr
    intro g _
    simpa only [List.flatMap_id] using rowParts_flat s g
  rw [hParts]

end

end QSampVerif.NativeProgramCode
