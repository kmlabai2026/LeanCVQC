import Theorems.Lem_QSampVerif_ProtocolPreparationCircuits
import Theorems.Lem_QSampVerif_NativeDynamicWireList
import Definitions.QSampVerif_SteaneCompilerMachine
import Theorems.Lem_QSampVerif_NativeUnaryGateSerialization

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic NativeRoundSerializer

private def blockPrefix (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) (factor : ℕ)
    (hf : factor ≤ 3) : Fin (factor*7^v) ↪ Fin (k.physicalWires v) :=
  (Fin.castLEEmb (Nat.mul_le_mul_right _ hf)).trans (k.physicalBlock v j)

private theorem blockPrefix_val (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) (factor : ℕ)
    (hf : factor ≤ 3) (i : Fin (factor*7^v)) :
    (blockPrefix k v j factor hf i).val = j.val*(3*7^v)+i.val := by
  change i.val + (3*7^v)*j.val = j.val*(3*7^v)+i.val
  ac_rfl

/-- List the addressed data or reset rows of one resource block directly
from the unary code width and its position in the logical resource. -/
theorem blockPrefixWireList_polytime (k : PreparationTreeKind) (factor : ℕ) (hf : factor ≤ 3) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v (j : Fin k.logicalWires),
      f (tup [unary (7^v),unary j.val]) = wireList (List.ofFn (blockPrefix k v j factor hf)) := by
  let D := ℕ × Fin k.logicalWires
  let args (d : D) : Fin 2 → ℕ := ![7^d.1,d.2.val]
  let count (a : Fin 2 → ℕ) : ℕ := factor*a 0
  let wires (d : D) : Fin (count (args d)) ↪ Fin (k.physicalWires d.1) := blockPrefix k d.1 d.2 factor hf
  let value (a : Fin 3 → ℕ) : ℕ := a 1*(3*a 0)+a 2
  have hCount : HasProgram count := mul (constant factor) (argument 0)
  have hValue : HasProgram value := add (mul (argument 1) (mul (constant 3) (argument 0))) (argument 2)
  obtain ⟨f,hfP,hs⟩ := NativeDynamicWireList.wireList_polytime args hCount wires value hValue (by
    intro d i
    exact (blockPrefix_val k d.1 d.2 factor hf i).symm)
  refine ⟨f,hfP,fun v j => ?_⟩
  exact hs (v,j)

private def dataBlock (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) :
    Fin (7^v) ↪ Fin (k.physicalWires v) :=
  (Fin.castLEEmb (by omega)).trans (k.physicalBlock v j)

/-- Run the same data encoder at each of the disjoint data blocks.
The jobs retain the original increasing logical-wire order. -/
def dataEncodingJobs (k : PreparationTreeKind) (v : ℕ) : List (CircuitTemplate (k.physicalWires v)) :=
  List.ofFn fun j => ⟨7^v,dataBlock k v j,Steane.encoder v⟩

theorem dataEncodingJobs_word (k : PreparationTreeKind) (v : ℕ) :
    (k.dataEncodingJobs v).flatMap (fun j => j.instantiated.flatten) = k.dataEncoding v := by
  simp only [dataEncodingJobs,dataEncoding,List.flatMap,List.map_ofFn,Function.comp_def]
  rfl

private def blockWireBanks (k : PreparationTreeKind) (v factor : ℕ) (hf : factor ≤ 3) : List Str :=
  List.ofFn fun j : Fin k.logicalWires => wireList (List.ofFn (blockPrefix k v j factor hf))

private theorem blockWireBanks_polytime (k : PreparationTreeKind) (factor : ℕ) (hf : factor ≤ 3) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v,
      f (unary (7^v)) = tup (blockWireBanks k v factor hf) := by
  obtain ⟨block,hBlock,hb⟩ := blockPrefixWireList_polytime k factor hf
  obtain ⟨loop,hLoop,hl⟩ := NativeTemplateStream.indexedRows_polytime
    (StringTransducers.selfDelim_polytime.comp hBlock)
  let count := StringTransducers.rewriteBits (unary k.logicalWires) [] (fun _ => [])
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hCount : PolyTimeComputable count := StringTransducers.rewriteBits_polytime ..
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [ident w,count w]),hLoop.comp (hIdent.tup2 hCount),?_⟩
  intro v
  change loop (tup [ident (unary (7^v)),count (unary (7^v))]) = _
  rw [show ident (unary (7^v)) = unary (7^v) by simp [ident,StringTransducers.rewriteBits],
    show count (unary (7^v)) = unary k.logicalWires by simp [count,StringTransducers.rewriteBits],hl,
    ← TicketRows.finRange_values,List.flatMap_map]
  change (List.finRange k.logicalWires).flatMap
    (fun j => selfDelim (block (tup [unary (7^v),unary j.val]))) = _
  rw [List.flatMap_congr (fun j _ => congrArg selfDelim (hb v j))]
  simp only [tup,blockWireBanks,List.ofFn_eq_map,List.flatMap_map]

private theorem dataBlock_wireList (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) :
    wireList (List.ofFn (blockPrefix k v j 1 (by decide))) = wireList (List.ofFn (dataBlock k v j)) := by
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_ofFn,List.getElem_ofFn]
    rfl

private theorem packCircuitJobs_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (code : Str) (wires : List Str),
      f (tup [code,tup wires]) = tup (wires.map fun w => tup [w,code]) := by
  obtain ⟨join,hJoin,hj⟩ := TupleSharedHeader.prependHeader_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let order (w : Str) := selfDelim (tup [field 1 w,field 0 w])
  have hOrder : PolyTimeComputable order :=
    StringTransducers.selfDelim_polytime.comp ((hField 1).tup2 (hField 0))
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime hOrder
  refine ⟨fun w => map (join (selfDelim (field 0 w) ++ field 1 w)),
    hMap.comp (hJoin.comp ((StringTransducers.selfDelim_polytime.comp (hField 0)).append (hField 1))),?_⟩
  intro code wires
  let w := tup [code,tup wires]
  change map (join (selfDelim (field 0 w) ++ field 1 w)) = _
  rw [show field 0 w = code from hF 0 ![code,tup wires],
    show field 1 w = tup wires from hF 1 ![code,tup wires],hj,hm,List.flatMap_map]
  have hAt (p : Str) : order (tup [code,p]) = selfDelim (tup [p,code]) := by
    change selfDelim (tup [field 1 (tup [code,p]),field 0 (tup [code,p])]) = _
    rw [show field 1 (tup [code,p]) = p from hF 1 ![code,p],
      show field 0 (tup [code,p]) = code from hF 0 ![code,p]]
  simp only [tup,List.flatMap_map]
  apply List.flatMap_congr
  intro p _
  exact hAt p

private theorem dataEncodingJobs_input (k : PreparationTreeKind) (v : ℕ) :
    (k.blockWireBanks v 1 (by decide)).map (fun w => tup [w,encCirc (Steane.encoder v)]) =
      (k.dataEncodingJobs v).map CircuitTemplate.input := by
  rw [blockWireBanks,dataEncodingJobs,List.map_ofFn,List.map_ofFn]
  apply congrArg (List.ofFn (n := k.logicalWires))
  funext j
  change tup [wireList (List.ofFn (blockPrefix k v j 1 (by decide))),encCirc (Steane.encoder v)] =
    tup [wireList (List.ofFn (dataBlock k v j)),encCirc (Steane.encoder v)]
  rw [dataBlock_wireList]

/-- Compile the concrete Steane jobs from a unary block-width word. -/
theorem dataEncodingJobs_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v, 1 ≤ v →
      f (unary (7^v)) = tup ((k.dataEncodingJobs v).map CircuitTemplate.input) := by
  obtain ⟨wires,hWires,hw⟩ := blockWireBanks_polytime k 1 (by decide)
  obtain ⟨encoder,hEncoder,he⟩ := Steane.encoder_polytime
  obtain ⟨field,hField,hF⟩ := tupField_polytime (1 : Fin 2)
  obtain ⟨pack,hPack,hp⟩ := packCircuitJobs_polytime
  let code := field ∘ encoder
  have hCode : PolyTimeComputable code := hField.comp hEncoder
  refine ⟨fun w => pack (tup [code w,wires w]),hPack.comp (hCode.tup2 hWires),?_⟩
  intro v hv
  let c := encCirc (Steane.encoder v)
  have hCodeEq : code (unary (7^v)) = c := by
    change field (encoder (unary (7^v))) = _
    rw [he v hv]
    exact hF ![unary (Steane.encoderInput v).val,c]
  change pack (tup [code (unary (7^v)),wires (unary (7^v))]) = _
  rw [hCodeEq,hw,hp]
  exact congrArg tup (dataEncodingJobs_input k v)

theorem dataEncodingCode_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v, 1 ≤ v →
      f (unary (7^v)) = encCirc ((k.dataEncoding v).map (fun g => [g])) := by
  obtain ⟨jobs,hJobs,hj⟩ := dataEncodingJobs_polytime k
  obtain ⟨run,hRun,hr⟩ := instantiateCircuitTemplates_polytime
  refine ⟨run ∘ jobs,hRun.comp hJobs,?_⟩
  intro v hv
  change run (jobs (unary (7^v))) = _
  rw [hj v hv,hr]
  change encCirc (((k.dataEncodingJobs v).map CircuitTemplate.instantiated).flatten.flatten.map fun g => [g]) = _
  have hFlat : ((k.dataEncodingJobs v).map CircuitTemplate.instantiated).flatten.flatten =
      (k.dataEncodingJobs v).flatMap (fun j => j.instantiated.flatten) := by
    induction k.dataEncodingJobs v with
    | nil => rfl
    | cons j js ih => simp only [List.map_cons,List.flatten_cons,List.flatten_append,List.flatMap_cons,ih]
  rw [hFlat,dataEncodingJobs_word]

/-- Compile the initial Hadamards for just the data and zero-trap rows. -/
theorem inputResetCode_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v,
      f (unary (7^v)) = encCirc ((k.inputReset v).map (fun g => [g])) := by
  obtain ⟨blocks,hBlocks,hb⟩ := blockWireBanks_polytime k 2 (by decide)
  obtain ⟨emit,hEmit,he⟩ := NativeUnaryGateSerialization.circuit_polytime [[Instr.h 0]]
  let ident := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdent : PolyTimeComputable ident := StringTransducers.rewriteBits_polytime ..
  obtain ⟨concat,hConcat,hc⟩ := StackMachineComposition.TupleMap.map_polytime hIdent
  refine ⟨emit ∘ concat ∘ blocks,hEmit.comp (hConcat.comp hBlocks),?_⟩
  intro v
  let addresses := (List.ofFn fun j : Fin k.logicalWires => List.ofFn (blockPrefix k v j 2 (by decide))).flatten
  have hAddress : concat (blocks (unary (7^v))) = wireList addresses := by
    rw [hb,hc]
    change (List.ofFn fun j : Fin k.logicalWires => wireList (List.ofFn (blockPrefix k v j 2 (by decide)))).flatMap ident =
      wireList addresses
    have hId (w : Str) : ident w = w := by simp [ident,StringTransducers.rewriteBits]
    simp only [addresses]
    have hList {n : ℕ} (xs : List (List (Fin n))) : wireList xs.flatten = xs.flatMap wireList := by
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        simp only [wireList,List.flatten_cons,List.map_append,tup,List.flatMap_append,List.flatMap_cons] at *
        rw [ih]
    rw [hList,List.ofFn_eq_map,List.flatMap_map,List.ofFn_eq_map,List.flatMap_map]
    simp only [hId]
  change emit (concat (blocks (unary (7^v)))) = _
  rw [hAddress,he,NativeUnaryGateSerialization.h_family]
  have hEq : addresses.map Instr.h = k.inputReset v := by
    simp only [addresses,inputReset,List.map_flatten,List.map_ofFn,Function.comp_def]
    congr 2
  rw [hEq]
  change encCirc (((k.inputReset v).map (fun g => [g])).flatten.map fun g => [g]) = _
  rw [show ((k.inputReset v).map (fun g => [g])).flatten = k.inputReset v by
    simpa only [List.flatMap_map,List.flatMap] using List.flatMap_singleton' (k.inputReset v)]

end QSampVerif.PreparationTreeKind
