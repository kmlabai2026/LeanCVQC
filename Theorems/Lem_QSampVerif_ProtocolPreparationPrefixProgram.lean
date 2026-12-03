import Theorems.Lem_QSampVerif_ProtocolPreparationBlocks
import Theorems.Lem_QSampVerif_BrickworkNativeSlotEncoding

set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic NativeRoundSerializer

private theorem logicalInputWires_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v,
      f (tup [unary (7^v),unary (Steane.encoderInput v).val]) = wireList (List.ofFn (k.logicalInput v)) := by
  let args (v : ℕ) : Fin 2 → ℕ := ![7^v,(Steane.encoderInput v).val]
  let value (a : Fin 3 → ℕ) : ℕ := a 2*(3*a 0)+a 1
  have hValue : HasProgram value := add (mul (argument 2) (mul (constant 3) (argument 0))) (argument 1)
  obtain ⟨f,hf,hs⟩ := NativeDynamicWireList.wireList_polytime args (constant k.logicalWires) k.logicalInput value hValue
    (by
      intro v i
      change i.val*(3*7^v) + (Steane.encoderInput v).val =
        (Steane.encoderInput v).val + (3*7^v)*i.val
      ac_rfl)
  exact ⟨f,hf,hs⟩

/-- Place the fixed logical resource word into the input wires of the
actual concatenated encoders. A bare gadget uses its private order bit. -/
theorem logicalPreparationCode_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v, 1 ≤ v → ∀ order : Bool,
      f (tup [unary (7^v),[order]]) =
        encCirc (((k.logicalWord order).map (Steane.embedInstr (k.logicalInput v))).map (fun g => [g])) := by
  obtain ⟨wire,hWire,hw⟩ := logicalInputWires_polytime k
  obtain ⟨encoder,hEncoder,he⟩ := Steane.encoder_polytime
  obtain ⟨remap,hRemap,hr⟩ := remapCircuit_polytime
  obtain ⟨pick,hPick,hp⟩ := unaryTupleLookup_polytime
  obtain ⟨select,hSelect,hs⟩ := FiniteStateReadout.bounded_polytime 1 (fun w => unary (w.getD 0 false).toNat)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let choices := [encCirc [k.logicalWord false],encCirc [k.logicalWord true]]
  let templates := StringTransducers.rewriteBits (tup choices) [] (fun _ => [])
  have hTemplate : PolyTimeComputable templates := StringTransducers.rewriteBits_polytime ..
  let code (w : Str) := pick (tup [select (field 1 w),templates w])
  have hCode : PolyTimeComputable code := hPick.comp ((hSelect.comp (hField 1)).tup2 hTemplate)
  let layout (w : Str) := wire (tup [field 0 w,field 0 (encoder (field 0 w))])
  have hLayout : PolyTimeComputable layout :=
    hWire.comp ((hField 0).tup2 ((hField 0).comp (hEncoder.comp (hField 0))))
  refine ⟨fun w => remap (tup [layout w,code w]),hRemap.comp (hLayout.tup2 hCode),?_⟩
  intro v hv order
  let w := tup [unary (7^v),[order]]
  have hWidth : field 0 w = unary (7^v) := hF 0 ![unary (7^v),[order]]
  have hOrder : field 1 w = [order] := hF 1 ![unary (7^v),[order]]
  have hInput : field 0 (encoder (unary (7^v))) = unary (Steane.encoderInput v).val := by
    rw [he v hv]
    exact hF 0 ![unary (Steane.encoderInput v).val,encCirc (Steane.encoder v)]
  have hLayoutEq : layout w = wireList (List.ofFn (k.logicalInput v)) := by
    change wire (tup [field 0 w,field 0 (encoder (field 0 w))]) = _
    rw [hWidth,hInput,hw]
  have hCodeEq : code w = encCirc [k.logicalWord order] := by
    change pick (tup [select (field 1 w),templates w]) = _
    rw [hOrder,hs [order] (by simp)]
    have hT : templates w = tup choices := by simp [templates,StringTransducers.rewriteBits]
    rw [hT]
    cases order
    · exact hp choices 0 (by simp [choices])
    · exact hp choices 1 (by simp [choices])
  change remap (tup [layout w,code w]) = _
  rw [hLayoutEq,hCodeEq,hr]
  simp [singletonLayers,Steane.embedCircuit]

/-- The gates before the common within-block permutation initialize the
resource and prepare it in the actual data and trap coordinates. -/
def unpermutedPreparationWord (k : PreparationTreeKind) (v : ℕ) (order : Bool) : List (Instr (k.physicalWires v)) :=
  k.inputReset v ++ (k.logicalWord order).map (Steane.embedInstr (k.logicalInput v)) ++ k.dataEncoding v

theorem unpermutedPreparationSlots_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v, 1 ≤ v → ∀ order : Bool,
      f (tup [unary (7^v),[order]]) =
        tup ((k.unpermutedPreparationWord v order).map (brickworkGateSlotCode ∘ some)) := by
  obtain ⟨reset,hReset,hr⟩ := inputResetCode_polytime k
  obtain ⟨seed,hSeed,hs⟩ := logicalPreparationCode_polytime k
  obtain ⟨dataWord,hData,hd⟩ := dataEncodingCode_polytime k
  obtain ⟨slots,hSlots,ht⟩ := brickworkNativeSlots_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  refine ⟨fun w => slots (reset (field 0 w)) ++ slots (seed w) ++ slots (dataWord (field 0 w)),
    (((hSlots.comp hReset).comp (hField 0)).append (hSlots.comp hSeed)).append
      ((hSlots.comp hData).comp (hField 0)),?_⟩
  intro v hv order
  let w := tup [unary (7^v),[order]]
  have hWidth : field 0 w = unary (7^v) := hF 0 ![unary (7^v),[order]]
  change slots (reset (field 0 w)) ++ slots (seed w) ++ slots (dataWord (field 0 w)) = _
  rw [hWidth,hr v,hs v hv order,hd v hv,ht,ht,ht]
  have hFlat {n : ℕ} (g : List (Instr n)) : (g.map (fun x => [x])).flatten = g := by
    simpa only [List.flatMap] using List.flatMap_singleton' g
  simp only [hFlat,unpermutedPreparationWord,List.map_append,tup,List.flatMap_append]

end QSampVerif.PreparationTreeKind
