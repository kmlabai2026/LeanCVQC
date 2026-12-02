import Definitions.QSampVerif_SteaneEncoder
import Theorems.Lem_QSampVerif_ProverNormalization
import Theorems.Lem_QSampVerif_SourceGateRecords
import Theorems.Lem_QSampVerif_TicketPrecisionEmitter
import Theorems.Lem_QSampVerif_TicketRows
import Theorems.Lem_QSampVerif_TupleSharedHeader
import Theorems.Lem_QSampVerif_TranscriptFieldSelector

set_option autoImplicit false

namespace QSampVerif.NativeRoundSerializer

open QAlgorithms QAlgorithms.Complexity TicketWordAssembly

/-- The contiguous register starting at `base`, with its original wire order preserved. -/
def wireOffset {n m : ℕ} (base : ℕ) (fits : base + n ≤ m) : Fin n ↪ Fin m where
  toFun i := ⟨base + i.val, by have := i.isLt; omega⟩
  inj' := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

@[simp] theorem wireOffset_val {n m : ℕ} (base : ℕ) (fits : base + n ≤ m) (i : Fin n) :
    (wireOffset base fits i).val = base + i.val := rfl

private theorem readPair_polytime :
    ∃ left right : Str → Str, PolyTimeComputable left ∧ PolyTimeComputable right ∧
      (∀ a b : Str, left (tup [a, b]) = a ∧ right (tup [a, b]) = b) := by
  obtain ⟨l, hl, hsl⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨r, hr, hsr⟩ := TupleFieldEmitter.extractField_polytime 1
  refine ⟨l, r, hl, hr, fun a b => ?_⟩
  constructor
  · exact hsl [] rfl a (tup [b])
  · simpa [tup] using hsr [a] rfl b []

private theorem unaryAppend (a b : ℕ) : unary a ++ unary b = unary (a + b) :=
  (List.replicate_add a b true).symm

private theorem encodeUnaryFields_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ base i : ℕ,
      f (tup [unary base, unary i]) = selfDelim (unary (base + i)) := by
  obtain ⟨left, right, hl, hr, hs⟩ := readPair_polytime
  refine ⟨selfDelim ∘ (fun w => left w ++ right w), StringTransducers.selfDelim_polytime.comp (hl.append hr),
    fun base i => ?_⟩
  change selfDelim (left (tup [unary base, unary i]) ++ right (tup [unary base, unary i])) = _
  rw [(hs ..).1, (hs ..).2, unaryAppend]

private theorem offsetWireValues_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (base : ℕ) (indices : List ℕ),
      f (selfDelim (unary base) ++ tup (indices.map unary)) = tup (indices.map fun i => unary (base + i)) := by
  obtain ⟨pair, hp, hs⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨index, hIndex, hi⟩ := encodeUnaryFields_polytime
  obtain ⟨emit, he, ht⟩ := StackMachineComposition.TupleMap.map_polytime hIndex
  refine ⟨emit ∘ pair, he.comp hp, fun base indices => ?_⟩
  change emit (pair (selfDelim (unary base) ++ tup (indices.map unary))) = _
  rw [hs, ht]
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    change index (tup [unary base, unary i]) ++
      ((rest.map unary).map (fun field => tup [unary base, field])).flatMap index =
        selfDelim (unary (base + i)) ++ tup (rest.map fun j => unary (base + j))
    rw [hi, ih]

/-- Relocate an ordered list of input or output wires on the persistent prover core. -/
theorem offsetWireList_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n m base : ℕ) (fits : base + n ≤ m) (wires : List (Fin n)),
      f (selfDelim (unary base) ++ wireList wires) = wireList (wires.map (wireOffset base fits)) := by
  obtain ⟨f, hf, hs⟩ := offsetWireValues_polytime
  refine ⟨f, hf, fun n m base fits wires => ?_⟩
  have h := hs base (wires.map Fin.val)
  simpa [wireList, List.map_map, Function.comp_def] using h

/-- Emit all wires of a contiguous bank from its unary base and size. -/
theorem bankWireList_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n m base : ℕ) (fits : base + n ≤ m),
      f (tup [unary base, unary n]) = wireList ((List.finRange n).map (wireOffset base fits)) := by
  obtain ⟨readBase, readSize, hBase, hSize, hs⟩ := readPair_polytime
  obtain ⟨rows, hRows, hr⟩ := TicketRows.rowInputs_polytime
  obtain ⟨readIndex, hIndex, hi⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨collect, hCollect, hc⟩ := StackMachineComposition.TupleMap.map_polytime
    (StringTransducers.selfDelim_polytime.comp hIndex)
  obtain ⟨relocate, hRelocate, hRelocateSpec⟩ := offsetWireValues_polytime
  let inp (w : Str) := selfDelim (readBase w) ++ collect (rows (readSize w))
  have hp : PolyTimeComputable inp := (StringTransducers.selfDelim_polytime.comp hBase).append
    (hCollect.comp (hRows.comp hSize))
  refine ⟨relocate ∘ inp, hRelocate.comp hp, fun n m base fits => ?_⟩
  have hRow (i : ℕ) : readIndex (TicketRows.rowInput n i) = unary i := by
    have hCode : TicketRows.rowInput n i = tup [unary n] ++ selfDelim (unary i) ++ [] := by simp [TicketRows.rowInput, tup]
    rw [hCode, hi [unary n] rfl]
  have hList : collect (rows (unary n)) = tup ((List.range n).map unary) := by
    rw [hr, hc, TicketRows.rowInputs]
    simp [tup, List.flatMap_map, Function.comp_def, hRow]
  change relocate (selfDelim (readBase (tup [unary base, unary n])) ++ collect (rows (readSize (tup [unary base, unary n])))) = _
  rw [(hs ..).1, (hs ..).2, hList, hRelocateSpec]
  unfold wireList
  rw [List.map_map, ← TicketRows.finRange_values n, List.map_map]
  rfl

private def close := affineField 1 0

private theorem close_spec (n : ℕ) : close (unary n) = encNat n := by
  unfold close
  rw [affineField_spec, Nat.one_mul, Nat.add_zero]

private theorem optionalWire_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (tag : Fin 5) (wire : Str),
      f (encNat tag.val ++ tup [[], [], [], [], wire]) = if tag = 4 then wire else [] := by
  obtain ⟨f, hf, hs⟩ := TupleFieldEmitter.extractFieldWithIndex_polytime 4
  refine ⟨f, hf, fun tag wire => ?_⟩
  fin_cases tag
  · simpa [tup] using hs [] (by decide) [] (tup [[], [], [], wire])
  · simpa [tup] using hs [[]] (by decide) [] (tup [[], [], wire])
  · simpa [tup] using hs [[], []] (by decide) [] (tup [[], wire])
  · simpa [tup] using hs [[], [], []] (by decide) [] (tup [wire])
  · simpa [tup] using hs [[], [], [], []] (by decide) wire []

private theorem readOperands_polytime :
    ∃ op first second : Str → Str,
      PolyTimeComputable op ∧ PolyTimeComputable first ∧ PolyTimeComputable second ∧
      ∀ opCode i j : ℕ, op (SourceGateRecords.record opCode i j) = unary opCode ∧
        first (SourceGateRecords.record opCode i j) = unary i ∧
        second (SourceGateRecords.record opCode i j) = unary j := by
  obtain ⟨op, hOp, ho⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨first, hFirst, hi⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨second, hSecond, hj⟩ := TupleFieldEmitter.extractField_polytime 2
  refine ⟨op, first, second, hOp, hFirst, hSecond, fun o i j => ?_⟩
  exact ⟨ho [] rfl (unary o) (tup [unary i, unary j]),
    by simpa [SourceGateRecords.record, tup, List.append_assoc] using hi [unary o] rfl (unary i) (tup [unary j]),
    by simpa [SourceGateRecords.record, tup, List.append_assoc] using hj [unary o, unary i] rfl (unary j) []⟩

private theorem offsetRecord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (base : ℕ) (tag : Fin 5) (i j : ℕ),
      f (tup [unary base, SourceGateRecords.record tag.val i j]) =
        encNat 1 ++ (encNat tag.val ++ (encNat (base + i) ++ (if tag = 4 then encNat (base + j) else []))) := by
  obtain ⟨base, record, hBase, hRecord, hPair⟩ := readPair_polytime
  obtain ⟨op, first, second, hOp, hFirst, hSecond, hOperands⟩ := readOperands_polytime
  obtain ⟨choose, hChoose, hChosen⟩ := optionalWire_polytime
  let opField := close ∘ (op ∘ record)
  let iField := close ∘ (fun w => base w ++ first (record w))
  let jField := close ∘ (fun w => base w ++ second (record w))
  let jChoice := (fun w : Str => List.replicate 4 false ++ selfDelim w) ∘ jField
  let jSuffix := choose ∘ (fun w => opField w ++ jChoice w)
  let body (w : Str) := opField w ++ (iField w ++ jSuffix w)
  let decorate (w : Str) := encNat 1 ++ w
  have hClose : PolyTimeComputable close := affineField_polytime _ _
  have hpOp : PolyTimeComputable opField := hClose.comp (hOp.comp hRecord)
  have hpI : PolyTimeComputable iField := hClose.comp (hBase.append (hFirst.comp hRecord))
  have hpJ : PolyTimeComputable jField := hClose.comp (hBase.append (hSecond.comp hRecord))
  have hAlt : PolyTimeComputable jChoice := (StringTransducers.prepend_polytime _).comp
    (StringTransducers.selfDelim_polytime.comp hpJ)
  have hpSuffix : PolyTimeComputable jSuffix := hChoose.comp (hpOp.append hAlt)
  have hpBody : PolyTimeComputable body := hpOp.append (hpI.append hpSuffix)
  have hpDecorate : PolyTimeComputable decorate := StringTransducers.prepend_polytime _
  refine ⟨decorate ∘ body, hpDecorate.comp hpBody, fun b tag i j => ?_⟩
  let r := SourceGateRecords.record tag.val i j
  let w := tup [unary b, r]
  have hBaseSpec : base w = unary b := (hPair ..).1
  have hRecordSpec : record w = r := (hPair ..).2
  obtain ⟨hTag, hI, hJ⟩ := hOperands tag.val i j
  have hOpcode : opField w = encNat tag.val := by
    change close (op (record w)) = _
    rw [hRecordSpec, hTag, close_spec]
  have hLeft : iField w = encNat (b + i) := by
    change close (base w ++ first (record w)) = _
    rw [hRecordSpec, hBaseSpec, hI, unaryAppend, close_spec]
  have hRight : jField w = encNat (b + j) := by
    change close (base w ++ second (record w)) = _
    rw [hRecordSpec, hBaseSpec, hJ, unaryAppend, close_spec]
  have hSuffix : jSuffix w = if tag = 4 then encNat (b + j) else [] := by
    change choose (opField w ++ (List.replicate 4 false ++ selfDelim (jField w))) = _
    rw [hOpcode, hRight]
    simpa [tup, selfDelim, List.append_assoc] using hChosen tag (encNat (b + j))
  change encNat 1 ++ (opField w ++ (iField w ++ jSuffix w)) = _
  rw [hOpcode, hLeft, hSuffix]

private theorem offsetGateCode {n m : ℕ} (base : ℕ) (fits : base + n ≤ m) (g : Instr n)
    (f : Str → Str) (hs : ∀ (b : ℕ) (tag : Fin 5) (i j : ℕ),
      f (tup [unary b, SourceGateRecords.record tag.val i j]) =
        encNat 1 ++ (encNat tag.val ++ (encNat (b + i) ++ (if tag = 4 then encNat (b + j) else [])))) :
    f (tup [unary base, SourceGateRecords.gateRecord g]) = encLayer [Steane.embedInstr (wireOffset base fits) g] := by
  cases g with
  | h i => exact hs base 0 i.val 0
  | s i => exact hs base 1 i.val 0
  | t i => exact hs base 2 i.val 0
  | x i => exact hs base 3 i.val 0
  | cnot i j hij =>
    have h := hs base 4 i.val j.val
    simpa [SourceGateRecords.gateRecord, Steane.embedInstr, encLayer, encStr, encInstr, List.append_assoc] using h

private theorem encode_singletons {n : ℕ} (layers : Layered n) :
    encCirc (singletonLayers layers) = encNat layers.flatten.length ++ layers.flatten.flatMap (fun g => encLayer [g]) := by
  simp [encCirc, encStr, singletonLayers, List.flatMap, List.map_map, Function.comp_def]

private theorem embed_flatten {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    (Steane.embedCircuit e c).flatten = c.flatten.map (Steane.embedInstr e) := by
  simp [Steane.embedCircuit, List.map_flatten]

private theorem mapCircuitRecords_polytime {record : Str → Str} (hRecord : PolyTimeComputable record) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (n : ℕ) (metadata : Str) (layers : Layered n),
        f (tup [metadata, encCirc layers]) = encNat layers.flatten.length ++
          layers.flatten.flatMap (fun g => record (tup [metadata, SourceGateRecords.gateRecord g])) := by
  obtain ⟨readMetadata, readCircuit, hMetadata, hCircuit, hp⟩ := readPair_polytime
  obtain ⟨flatten, hFlatten, hFlatSpec⟩ := CircuitCodeParser.flattenCode_polytime
  obtain ⟨normalize, hNormalize, hNormSpec⟩ := SourceGateRecords.normalizedRecords_polytime
  obtain ⟨counter, hCounter, hCountSpec⟩ := TicketPrecisionEmitter.GateCount.countPolytime
  obtain ⟨pair, hPair, hs⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨map, hMap, hm⟩ := StackMachineComposition.TupleMap.map_polytime hRecord
  let flat := flatten ∘ readCircuit
  let count := close ∘ (counter ∘ flat)
  let input (w : Str) := selfDelim (readMetadata w) ++ normalize (flat w)
  let body := map ∘ (pair ∘ input)
  have hpFlat : PolyTimeComputable flat := hFlatten.comp hCircuit
  have hpCount : PolyTimeComputable count := (affineField_polytime _ _).comp (hCounter.comp hpFlat)
  have hpInput : PolyTimeComputable input := (StringTransducers.selfDelim_polytime.comp hMetadata).append
    (hNormalize.comp hpFlat)
  have hpBody : PolyTimeComputable body := hMap.comp (hPair.comp hpInput)
  refine ⟨fun w => count w ++ body w, hpCount.append hpBody, fun n metadata layers => ?_⟩
  let w := tup [metadata, encCirc layers]
  have hFlat : flat w = layers.flatten.flatMap encInstr := by
    change flatten (readCircuit w) = _
    rw [(hp ..).2, hFlatSpec, CircuitCodeParser.flattenCode]
  have hCount : count w = encNat layers.flatten.length := by
    change close (counter (flat w)) = _
    rw [hFlat, hCountSpec n, close_spec]
  have hBody : body w = layers.flatten.flatMap (fun g => record (tup [metadata, SourceGateRecords.gateRecord g])) := by
    change map (pair (selfDelim (readMetadata w) ++ normalize (flat w))) = _
    rw [(hp ..).1, hFlat, hNormSpec n, hs, hm, List.map_map]
    simp only [List.flatMap_map, Function.comp_def]
  change count w ++ body w = _
  rw [hCount, hBody]

/-- Relocate the instructions of any native Clifford+T circuit onto one contiguous bank.
The output uses singleton layers in the original gate order. -/
theorem offsetCircuit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n m base : ℕ) (fits : base + n ≤ m) (layers : Layered n),
      f (tup [unary base, encCirc layers]) = encCirc (singletonLayers (Steane.embedCircuit (wireOffset base fits) layers)) := by
  obtain ⟨offset, hOffset, hOffsetSpec⟩ := offsetRecord_polytime
  obtain ⟨compiler, hCompiler, h⟩ := mapCircuitRecords_polytime hOffset
  refine ⟨compiler, hCompiler, fun n m base fits c => ?_⟩
  rw [h, encode_singletons, embed_flatten, List.length_map, List.flatMap_map]
  simp only [offsetGateCode base fits _ offset hOffsetSpec]

private theorem wireLookup_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {n m : ℕ} (e : Fin n ↪ Fin m) (i : Fin n),
        f (tup [wireList (List.ofFn e), unary i.val]) = unary (e i).val := by
  obtain ⟨table, index, hTable, hIndex, hPair⟩ := readPair_polytime
  obtain ⟨lookup, hLookup, hAt⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  let input (w : Str) := close (index w) ++ table w
  have hClose : PolyTimeComputable close := affineField_polytime _ _
  refine ⟨lookup ∘ input, hLookup.comp ((hClose.comp hIndex).append hTable), ?_⟩
  intro n m e i
  let values := List.ofFn (fun j : Fin n => unary (e j).val)
  let w := tup [wireList (List.ofFn e), unary i.val]
  have hLen : values.length = n := List.length_ofFn
  have hi : i.val < values.length := hLen.symm ▸ i.isLt
  have hField : values[i.val] = unary (e i).val := by simp [values, List.getElem_ofFn]
  have hSplit : wireList (List.ofFn e) =
      tup (values.take i.val) ++ selfDelim (unary (e i).val) ++ tup (values.drop (i.val + 1)) := by
    have he : wireList (List.ofFn e) = tup values := by simp [wireList, values, Function.comp_def]
    rw [he, ← List.take_append_drop i.val values, List.drop_eq_getElem_cons hi]
    conv_lhs => rw [hField]
    simp [tup]
  have hBefore : (values.take i.val).length = i.val := List.length_take_of_le hi.le
  change lookup (close (index w) ++ table w) = _
  rw [(hPair ..).2, close_spec, (hPair ..).1, hSplit]
  simpa only [hBefore] using hAt (values.take i.val) (unary (e i).val) (tup (values.drop (i.val + 1)))

/-- Rename all operands of a parsed native gate using the supplied wire order,
and emit one singleton layer. -/
private theorem remapRecord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {n m : ℕ} (e : Fin n ↪ Fin m) (tag : Fin 5) (i j : Fin n),
        f (tup [wireList (List.ofFn e), SourceGateRecords.record tag.val i.val j.val]) =
          encNat 1 ++ (encNat tag.val ++ (encNat (e i).val ++ (if tag = 4 then encNat (e j).val else []))) := by
  obtain ⟨table, record, hTable, hRecord, hPair⟩ := readPair_polytime
  obtain ⟨op, first, second, hOp, hFirst, hSecond, hOperands⟩ := readOperands_polytime
  obtain ⟨lookup, hLookup, hAt⟩ := wireLookup_polytime
  obtain ⟨emit, hEmit, hEmitSpec⟩ := offsetRecord_polytime
  let firstTarget := lookup ∘ (fun w => tup [table w, first (record w)])
  let secondTarget := lookup ∘ (fun w => tup [table w, second (record w)])
  let token (w : Str) := tup [op (record w), firstTarget w] ++ selfDelim (secondTarget w)
  let wrap (w : Str) := selfDelim [] ++ selfDelim w
  have hL : PolyTimeComputable firstTarget := hLookup.comp (hTable.tup2 (hFirst.comp hRecord))
  have hR : PolyTimeComputable secondTarget := hLookup.comp (hTable.tup2 (hSecond.comp hRecord))
  have hToken : PolyTimeComputable token := ((hOp.comp hRecord).tup2 hL).append
    (StringTransducers.selfDelim_polytime.comp hR)
  have hWrap : PolyTimeComputable wrap :=
    (StringTransducers.prepend_polytime _).comp StringTransducers.selfDelim_polytime
  refine ⟨emit ∘ wrap ∘ token, hEmit.comp (hWrap.comp hToken), ?_⟩
  intro n m e tag i j
  let r := SourceGateRecords.record tag.val i.val j.val
  let w := tup [wireList (List.ofFn e), r]
  have hT : table w = wireList (List.ofFn e) := (hPair ..).1
  have hRcd : record w = r := (hPair ..).2
  obtain ⟨hO, hI, hJ⟩ := hOperands tag.val i.val j.val
  have hLeft : firstTarget w = unary (e i).val := by
    change lookup (tup [table w, first (record w)]) = _
    rw [hT, hRcd, hI, hAt e i]
  have hRight : secondTarget w = unary (e j).val := by
    change lookup (tup [table w, second (record w)]) = _
    rw [hT, hRcd, hJ, hAt e j]
  have hTokenSpec : token w = SourceGateRecords.record tag.val (e i).val (e j).val := by
    change tup [op (record w), firstTarget w] ++ selfDelim (secondTarget w) = _
    rw [hRcd, hO, hLeft, hRight]
    simp [SourceGateRecords.record, tup]
  change emit (wrap (token w)) = _
  have hWrapSpec (r : Str) : wrap r = tup [unary 0, r] := by simp [wrap, tup, unary]
  rw [hTokenSpec, hWrapSpec]
  simpa only [Nat.zero_add] using hEmitSpec 0 tag (e i).val (e j).val

private theorem remapGateCode {n m : ℕ} (e : Fin n ↪ Fin m) (g : Instr n)
    (f : Str → Str)
    (h : ∀ (tag : Fin 5) (i j : Fin n),
      f (tup [wireList (List.ofFn e), SourceGateRecords.record tag.val i.val j.val]) =
        encNat 1 ++ (encNat tag.val ++ (encNat (e i).val ++ (if tag = 4 then encNat (e j).val else [])))) :
    f (tup [wireList (List.ofFn e), SourceGateRecords.gateRecord g]) = encLayer [Steane.embedInstr e g] := by
  let zeroAt (i : Fin n) : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  cases g with
  | h i =>
    simpa [zeroAt, SourceGateRecords.gateRecord, Steane.embedInstr, encLayer, encStr, encInstr, List.append_assoc]
      using h 0 i (zeroAt i)
  | s i =>
    simpa [zeroAt, SourceGateRecords.gateRecord, Steane.embedInstr, encLayer, encStr, encInstr, List.append_assoc]
      using h 1 i (zeroAt i)
  | t i =>
    simpa [zeroAt, SourceGateRecords.gateRecord, Steane.embedInstr, encLayer, encStr, encInstr, List.append_assoc]
      using h 2 i (zeroAt i)
  | x i =>
    simpa [zeroAt, SourceGateRecords.gateRecord, Steane.embedInstr, encLayer, encStr, encInstr, List.append_assoc]
      using h 3 i (zeroAt i)
  | cnot i j hij =>
    simpa [SourceGateRecords.gateRecord, Steane.embedInstr, encLayer, encStr, encInstr, List.append_assoc] using h 4 i j

/-- Relocate arbitrary native gate operands using an explicitly ordered wire map.
This allows fixed gate templates to be instantiated on noncontiguous banks. -/
theorem remapCircuit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n),
      f (tup [wireList (List.ofFn e), encCirc c]) = encCirc (singletonLayers (Steane.embedCircuit e c)) := by
  obtain ⟨record, hRecord, hRenamed⟩ := remapRecord_polytime
  obtain ⟨compiler, hc, hs⟩ := mapCircuitRecords_polytime hRecord
  refine ⟨compiler, hc, fun {n m} e c => ?_⟩
  rw [hs, encode_singletons, embed_flatten, List.length_map, List.flatMap_map]
  simp only [remapGateCode e _ record (hRenamed e)]

/-- The published three-field encoding of a round step inside a prover description. -/
def roundCode {n : ℕ} (step : RoundStep n) : Str :=
  tup [wireList step.inW, encCirc step.circ, wireList step.outW]

/-- Relocate one round step onto a contiguous bank of the persistent prover register. -/
def relocateStep {n m : ℕ} (base : ℕ) (fits : base + n ≤ m) (step : RoundStep n) : RoundStep m where
  inW := step.inW.map (wireOffset base fits)
  circ := singletonLayers (Steane.embedCircuit (wireOffset base fits) step.circ)
  outW := step.outW.map (wireOffset base fits)

theorem relocateStep_valid {n m : ℕ} (base : ℕ) (fits : base + n ≤ m) (step : RoundStep n)
    (hIn : step.inW.Nodup) (hOut : step.outW.Nodup) :
    (relocateStep base fits step).inW.Nodup ∧ (relocateStep base fits step).outW.Nodup ∧
      ∀ layer ∈ (relocateStep base fits step).circ, LayerOk layer := by
  exact ⟨hIn.map (wireOffset base fits).injective, hOut.map (wireOffset base fits).injective, singletonLayers_layerOk _⟩

private theorem xmask_embedded {n m : ℕ} (embed : Fin n ↪ Fin m) (wires : List (Fin n))
    (msg : Str) (i : Fin n) : xmask (wires.map embed) msg (embed i) = xmask wires msg i := by
  apply Bool.eq_iff_iff.mpr
  simp only [xmask, List.any_eq_true, List.mem_finRange, true_and, List.get_eq_getElem,
    List.getElem_map, embed.injective.eq_iff]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨⟨j.val, by rw [← List.length_map embed]; exact j.isLt⟩, hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨⟨j.val, by rw [List.length_map]; exact j.isLt⟩, hj⟩

private theorem xmask_outside {n m : ℕ} (embed : Fin n ↪ Fin m) (wires : List (Fin n))
    (msg : Str) (j : Fin m) (hj : ¬∃ i, embed i = j) : xmask (wires.map embed) msg j = false := by
  have hNot (i : Fin n) : embed i ≠ j := fun he => hj ⟨i, he⟩
  simp [xmask, hNot]

private theorem loadX_embedded {n m : ℕ} (embed : Fin n ↪ Fin m) (wires : List (Fin n))
    (msg : Str) (x : Qubits m) (ψ : QState m) :
    (fun y => loadX (wires.map embed) msg ψ (Steane.replaceBits embed x y)) =
      loadX wires msg (fun y => ψ (Steane.replaceBits embed x y)) := by
  funext y
  unfold loadX
  congr 1
  funext j
  by_cases hj : ∃ i, embed i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [Steane.replaceBits_inside, Steane.replaceBits_inside, xmask_embedded]
  · rw [Steane.replaceBits_outside _ _ _ _ hj, xmask_outside _ _ _ _ hj,
      Steane.replaceBits_outside _ _ _ _ hj, Bool.xor_false]

/-- The relocated response acts on one bank and preserves every spectator amplitude fiber. -/
theorem relocateStep_response {n m : ℕ} (base : ℕ) (fits : base + n ≤ m) (step : RoundStep n)
    (message : Str) (ψ : QState m) (x : Qubits m) :
    let embed := wireOffset base fits
    let moved := relocateStep base fits step
    runLayered moved.circ (loadX moved.inW (padEnc message) ψ) x =
      runLayered step.circ (loadX step.inW (padEnc message) (fun y => ψ (Steane.replaceBits embed x y)))
        (x ∘ embed) := by
  dsimp only [relocateStep]
  rw [singletonLayers_run, Steane.runEmbedded_apply, loadX_embedded]

/-- A relocated round measures the same ordered report on its bank. -/
theorem relocateStep_readout {n m : ℕ} (base : ℕ) (fits : base + n ≤ m) (step : RoundStep n)
    (x : Qubits m) : (relocateStep base fits step).outW.map x = step.outW.map (x ∘ wireOffset base fits) := by
  simp [relocateStep, List.map_map]

private theorem roundCodeFields_polytime :
    ∃ input circuit output : Str → Str, PolyTimeComputable input ∧ PolyTimeComputable circuit ∧
      PolyTimeComputable output ∧ ∀ (n : ℕ) (step : RoundStep n),
        input (roundCode step) = wireList step.inW ∧ circuit (roundCode step) = encCirc step.circ ∧
          output (roundCode step) = wireList step.outW := by
  obtain ⟨input, hi, hiSpec⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨circuit, hc, hcSpec⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨output, ho, hoSpec⟩ := TupleFieldEmitter.extractField_polytime 2
  refine ⟨input, circuit, output, hi, hc, ho, fun n step => ?_⟩
  exact ⟨hiSpec [] rfl _ (tup [encCirc step.circ, wireList step.outW]),
    by simpa [roundCode, tup, List.append_assoc] using
      hcSpec [wireList step.inW] rfl (encCirc step.circ) (tup [wireList step.outW]),
    by simpa [roundCode, tup, List.append_assoc] using
      hoSpec [wireList step.inW, encCirc step.circ] rfl (wireList step.outW) []⟩

/-- Serialize the relocated input wires, native instructions, and measured wires of one round. -/
theorem offsetRoundCode_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n m base : ℕ) (fits : base + n ≤ m) (step : RoundStep n),
      f (tup [unary base, roundCode step]) = roundCode (relocateStep base fits step) := by
  obtain ⟨readBase, readRound, hBase, hRound, hp⟩ := readPair_polytime
  obtain ⟨readIn, readCirc, readOut, hIn, hCirc, hOut, hf⟩ := roundCodeFields_polytime
  obtain ⟨wire, hWire, hw⟩ := offsetWireList_polytime
  obtain ⟨native, hNative, hn⟩ := offsetCircuit_polytime
  let baseField := selfDelim ∘ readBase
  let getIn := readIn ∘ readRound
  let getCirc := readCirc ∘ readRound
  let getOut := readOut ∘ readRound
  let input := wire ∘ (fun w => baseField w ++ getIn w)
  let circuit := native ∘ (fun w => tup [readBase w, getCirc w])
  let output := wire ∘ (fun w => baseField w ++ getOut w)
  have hBaseField := StringTransducers.selfDelim_polytime.comp hBase
  have hi : PolyTimeComputable input := hWire.comp (hBaseField.append (hIn.comp hRound))
  have hc : PolyTimeComputable circuit := hNative.comp (hBase.tup2 (hCirc.comp hRound))
  have ho : PolyTimeComputable output := hWire.comp (hBaseField.append (hOut.comp hRound))
  have hPack : PolyTimeComputable (fun w => tup [input w, circuit w, output w]) := by
    have h := (StringTransducers.selfDelim_polytime.comp hi).append
      ((StringTransducers.selfDelim_polytime.comp hc).append (StringTransducers.selfDelim_polytime.comp ho))
    have he : (fun w => selfDelim (input w) ++ (selfDelim (circuit w) ++ selfDelim (output w))) =
        (fun w => tup [input w, circuit w, output w]) := by
      funext w
      simp [tup]
    rw [← he]
    exact h
  refine ⟨fun w => tup [input w, circuit w, output w], hPack, fun n m b fits step => ?_⟩
  let w := tup [unary b, roundCode step]
  have hb : readBase w = unary b := (hp ..).1
  have hr : readRound w = roundCode step := (hp ..).2
  have hInput : input w = wireList (step.inW.map (wireOffset b fits)) := by
    change wire (selfDelim (readBase w) ++ readIn (readRound w)) = _
    rw [hb, hr, (hf n step).1]
    exact hw n m b fits step.inW
  have hCircuit : circuit w = encCirc (singletonLayers (Steane.embedCircuit (wireOffset b fits) step.circ)) := by
    change native (tup [readBase w, readCirc (readRound w)]) = _
    rw [hb, hr, (hf n step).2.1]
    exact hn n m b fits step.circ
  have hOutput : output w = wireList (step.outW.map (wireOffset b fits)) := by
    change wire (selfDelim (readBase w) ++ readOut (readRound w)) = _
    rw [hb, hr, (hf n step).2.2]
    exact hw n m b fits step.outW
  change tup [input w, circuit w, output w] = _
  rw [hInput, hCircuit, hOutput]
  rfl

/-- Relocate measured or incoming wires using the same ordered lookup table as
native instructions. -/
theorem remapWireList_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n m : ℕ} (e : Fin n ↪ Fin m) (wires : List (Fin n)),
      f (tup [wireList (List.ofFn e), wireList wires]) = wireList (wires.map e) := by
  obtain ⟨table, list, hTable, hList, hFields⟩ := readPair_polytime
  obtain ⟨copyHeader, hCopyHeader, hHeader⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨lookup, hLookup, hAt⟩ := wireLookup_polytime
  obtain ⟨emit, hEmit, hOutput⟩ := StackMachineComposition.TupleMap.map_polytime
    (StringTransducers.selfDelim_polytime.comp hLookup)
  let input (w : Str) := selfDelim (table w) ++ list w
  have hInput := (StringTransducers.selfDelim_polytime.comp hTable).append hList
  refine ⟨emit ∘ copyHeader ∘ input, hEmit.comp (hCopyHeader.comp hInput), ?_⟩
  intro n m e wires
  let w := tup [wireList (List.ofFn e), wireList wires]
  have hLookupWire (i : Fin n) :
      lookup (tup [wireList (List.ofFn e), unary i.val]) = unary (e i).val :=
    hAt e i
  change emit (copyHeader (selfDelim (table w) ++ list w)) = _
  rw [(hFields ..).1, (hFields ..).2]
  unfold wireList at *
  rw [hHeader, hOutput]
  simp only [List.map_map, List.flatMap_map, Function.comp_def, hLookupWire]
  simp only [tup, List.flatMap_map]

/-- Place a round on wires in a supplied order that may be noncontiguous. -/
def remapStep {n m : ℕ} (e : Fin n ↪ Fin m) (step : RoundStep n) : RoundStep m where
  inW := step.inW.map e
  circ := singletonLayers (Steane.embedCircuit e step.circ)
  outW := step.outW.map e

theorem remapRoundCode_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n m : ℕ} (e : Fin n ↪ Fin m) (step : RoundStep n),
      f (tup [wireList (List.ofFn e), roundCode step]) = roundCode (remapStep e step) := by
  obtain ⟨table, round, hTable, hRound, hPair⟩ := readPair_polytime
  obtain ⟨readIn, readCirc, readOut, hIn, hCirc, hOut, hFields⟩ := roundCodeFields_polytime
  obtain ⟨wire, hWire, hWireSpec⟩ := remapWireList_polytime
  obtain ⟨native, hNative, hNativeSpec⟩ := remapCircuit_polytime
  let input := wire ∘ (fun w => tup [table w, readIn (round w)])
  let body := native ∘ (fun w => tup [table w, readCirc (round w)])
  let output := wire ∘ (fun w => tup [table w, readOut (round w)])
  have hi : PolyTimeComputable input := hWire.comp (hTable.tup2 (hIn.comp hRound))
  have hb : PolyTimeComputable body := hNative.comp (hTable.tup2 (hCirc.comp hRound))
  have ho : PolyTimeComputable output := hWire.comp (hTable.tup2 (hOut.comp hRound))
  refine ⟨fun w => tup [input w, body w] ++ selfDelim (output w),
    (hi.tup2 hb).append (StringTransducers.selfDelim_polytime.comp ho), ?_⟩
  intro n m e step
  let w := tup [wireList (List.ofFn e), roundCode step]
  have hT : table w = wireList (List.ofFn e) := (hPair ..).1
  have hR : round w = roundCode step := (hPair ..).2
  have hInput : input w = wireList (step.inW.map e) := by
    change wire (tup [table w, readIn (round w)]) = _
    rw [hT, hR, (hFields n step).1, hWireSpec]
  have hBody : body w = encCirc (singletonLayers (Steane.embedCircuit e step.circ)) := by
    change native (tup [table w, readCirc (round w)]) = _
    rw [hT, hR, (hFields n step).2.1, hNativeSpec]
  have hOutput : output w = wireList (step.outW.map e) := by
    change wire (tup [table w, readOut (round w)]) = _
    rw [hT, hR, (hFields n step).2.2, hWireSpec]
  change tup [input w, body w] ++ selfDelim (output w) = _
  simp [hInput, hBody, hOutput, roundCode, remapStep, tup]

private theorem offset_zero {n : ℕ} (c : Layered n) :
    Steane.embedCircuit (wireOffset 0 (show 0 + n ≤ n by simp)) c = c := by
  have he : wireOffset 0 (show 0 + n ≤ n by simp) = Function.Embedding.refl (Fin n) := by
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    exact Nat.zero_add i.val
  rw [he]
  have hGate : Steane.embedInstr (Function.Embedding.refl (Fin n)) = id := by
    funext g
    cases g <;> rfl
  simp only [Steane.embedCircuit, hGate, List.map_id_fun, List.map_id]

/-- Join any ordered collection of native circuit fragments, preserving the gate order
and producing the published singleton-layer encoding. -/
theorem joinCircuitCodes_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n : ℕ) (parts : List (Layered n)),
      f (tup (parts.map encCirc)) = encCirc (singletonLayers parts.flatten) := by
  obtain ⟨flatten, hFlatten, hFlatSpec⟩ := CircuitCodeParser.flattenCode_polytime
  obtain ⟨collect, hCollect, hCollected⟩ := StackMachineComposition.TupleMap.map_polytime hFlatten
  obtain ⟨counter, hCounter, hCountSpec⟩ := TicketPrecisionEmitter.GateCount.countPolytime
  obtain ⟨serialize, hSerialize, hSerial⟩ := offsetCircuit_polytime
  let count := close ∘ (counter ∘ collect)
  let allLayers (w : Str) := encNat 1 ++ (count w ++ collect w)
  let pack (w : Str) := selfDelim [] ++ selfDelim w
  have hCount : PolyTimeComputable count := (affineField_polytime _ _).comp (hCounter.comp hCollect)
  have hLayers : PolyTimeComputable allLayers := (StringTransducers.prepend_polytime _).comp (hCount.append hCollect)
  have hPack : PolyTimeComputable pack :=
    (StringTransducers.prepend_polytime _).comp StringTransducers.selfDelim_polytime
  refine ⟨serialize ∘ pack ∘ allLayers, hSerialize.comp (hPack.comp hLayers), ?_⟩
  intro n parts
  let w := tup (parts.map encCirc)
  have hFlat : collect w = parts.flatten.flatten.flatMap encInstr := by
    change collect (tup (parts.map encCirc)) = _
    rw [hCollected]
    induction parts with
    | nil => rfl
    | cons layer parts ih =>
      simp only [List.map_cons, List.flatMap_cons, List.flatten_cons, List.flatten_append,
        List.flatMap_append, hFlatSpec, CircuitCodeParser.flattenCode, ih]
  have hOne : allLayers w = encCirc [parts.flatten.flatten] := by
    change encNat 1 ++ (close (counter (collect w)) ++ collect w) = _
    rw [hFlat, hCountSpec n, close_spec]
    simp only [encCirc, encLayer, encStr, List.flatMap, List.map_cons, List.map_nil, List.length_cons,
      List.length_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_map]
  have hPackSpec (s : Str) : pack s = tup [unary 0, s] := by simp [pack, tup, unary]
  change serialize (pack (allLayers w)) = _
  rw [hOne, hPackSpec, hSerial n n 0 (by simp), offset_zero]
  simp only [singletonLayers, List.flatten_cons, List.flatten_nil, List.append_nil]

/-- A fixed circuit template equipped with its actual ambient wire placements. -/
structure CircuitTemplate (ambient : ℕ) where
  width : ℕ
  wires : Fin width ↪ Fin ambient
  source : Layered width

def CircuitTemplate.input {ambient : ℕ} (job : CircuitTemplate ambient) : Str :=
  tup [wireList (List.ofFn job.wires), encCirc job.source]

def CircuitTemplate.instantiated {ambient : ℕ} (job : CircuitTemplate ambient) : Layered ambient :=
  Steane.embedCircuit job.wires job.source

/-- Emit a single compiled circuit from an ordered list of fixed templates
with arbitrary injective wire placements. -/
theorem instantiateCircuitTemplates_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (ambient : ℕ) (jobs : List (CircuitTemplate ambient)),
      f (tup (jobs.map CircuitTemplate.input)) =
        encCirc (singletonLayers (jobs.map CircuitTemplate.instantiated).flatten) := by
  obtain ⟨remap, hRemap, hRenamed⟩ := remapCircuit_polytime
  obtain ⟨tasks, hTasks, hTaskSpec⟩ := StackMachineComposition.TupleMap.map_polytime
    (StringTransducers.selfDelim_polytime.comp hRemap)
  obtain ⟨join, hJoin, hJoined⟩ := joinCircuitCodes_polytime
  refine ⟨join ∘ tasks, hJoin.comp hTasks, ?_⟩
  intro ambient jobs
  have hCode : tasks (tup (jobs.map CircuitTemplate.input)) =
      tup ((jobs.map (singletonLayers ∘ CircuitTemplate.instantiated)).map encCirc) := by
    rw [hTaskSpec]
    simp only [List.map_map, List.flatMap_map, Function.comp_def, CircuitTemplate.input, hRenamed,
      CircuitTemplate.instantiated]
    simp only [tup, List.flatMap_map]
  have hSame :
      (jobs.map (singletonLayers ∘ CircuitTemplate.instantiated)).flatten.flatten =
        (jobs.map CircuitTemplate.instantiated).flatten.flatten := by
    clear hCode
    have hFlatten {n : ℕ} (c : Layered n) : (singletonLayers c).flatten = c.flatten := by
      simpa only [singletonLayers, List.flatMap] using List.flatMap_singleton' c.flatten
    induction jobs with
    | nil => rfl
    | cons j js ih =>
      simp only [List.map_cons, Function.comp_apply, List.flatten_cons, List.flatten_append, hFlatten, ih]
  change join (tasks (tup (jobs.map CircuitTemplate.input))) = _
  rw [hCode, hJoined]
  simp only [singletonLayers, hSame]

/-- A scheduled local round, together with its reserved bank in the ambient register. -/
structure ScheduledRound (ambient : ℕ) where
  width : ℕ
  base : ℕ
  fits : base + width ≤ ambient
  step : RoundStep width

def ScheduledRound.input {ambient : ℕ} (job : ScheduledRound ambient) : Str :=
  tup [unary job.base, roundCode job.step]

def ScheduledRound.relocated {ambient : ℕ} (job : ScheduledRound ambient) : RoundStep ambient :=
  relocateStep job.base job.fits job.step

/-- Relocate every round in a polynomially generated prover schedule, preserving the schedule order. -/
theorem roundSchedule_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n : ℕ) (jobs : List (ScheduledRound n)),
      f (tup (jobs.map ScheduledRound.input)) = tup (jobs.map (fun job => roundCode job.relocated)) := by
  obtain ⟨relocate, hRelocate, hr⟩ := offsetRoundCode_polytime
  obtain ⟨f, hf, hs⟩ := StackMachineComposition.TupleMap.map_polytime
    (StringTransducers.selfDelim_polytime.comp hRelocate)
  refine ⟨f, hf, fun n jobs => ?_⟩
  rw [hs]
  induction jobs with
  | nil => rfl
  | cons job jobs ih =>
    change selfDelim (relocate job.input) ++ (jobs.map ScheduledRound.input).flatMap (selfDelim ∘ relocate) =
      selfDelim (roundCode job.relocated) ++ tup (jobs.map (fun j => roundCode j.relocated))
    rw [show relocate job.input = roundCode job.relocated from hr job.width n job.base job.fits job.step, ih]

/-- The published uniform QPT condition follows from a checked schedule generator and
the unary core-width generator. Every scheduled round is serialized by the offset compiler. -/
theorem isQPTProver_of_schedule (width : ℕ → TargetCircuit → ℕ)
    (jobs : (lam : ℕ) → (C : TargetCircuit) → List (ScheduledRound (width lam C)))
    (hWires : ∀ lam C, ∀ job ∈ jobs lam C, job.step.inW.Nodup ∧ job.step.outW.Nodup)
    (hWidth : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C, f (commonInput lam C) = unary (width lam C))
    (hJobs : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = tup ((jobs lam C).map ScheduledRound.input)) :
    IsQPTProver (fun lam C => ⟨width lam C, (jobs lam C).map ScheduledRound.relocated⟩) := by
  constructor
  · intro lam C step hStep
    obtain ⟨job, hj, rfl⟩ := List.mem_map.mp hStep
    obtain ⟨hIn, hOut⟩ := hWires lam C job hj
    exact relocateStep_valid job.base job.fits job.step hIn hOut
  · obtain ⟨widthCode, hWidth, hw⟩ := hWidth
    obtain ⟨schedule, hJobs, hj⟩ := hJobs
    obtain ⟨relocate, hRelocate, hr⟩ := roundSchedule_polytime
    let steps := relocate ∘ schedule
    have hSteps : PolyTimeComputable steps := hRelocate.comp hJobs
    refine ⟨fun w => tup [widthCode w, steps w], hWidth.tup2 hSteps, fun lam C => ?_⟩
    change tup [widthCode (commonInput lam C), relocate (schedule (commonInput lam C))] = _
    rw [hw, hj, hr]
    simp [Prover.encode, roundCode, List.map_map, Function.comp_def]

end QSampVerif.NativeRoundSerializer
