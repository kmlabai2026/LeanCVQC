import Theorems.Lem_QSampVerif_ProtocolPermutationSwitchPlacement
import Theorems.Lem_QSampVerif_ProtocolPreparationPrefixProgram
import Theorems.Lem_QSampVerif_BrickworkGateSlotProgram

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest

private def permutationRecords {n : ℕ} (π : Equiv.Perm (Fin n)) : Str :=
  tup ((fixedAdjacentSwitches (List.ofFn π)).map neighboringSwitchCode)

private theorem onePermutedBlock_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v (π : Equiv.Perm (Fin (3*7^v))) (j : Fin k.logicalWires),
      f (tup [tup [unary (7^v),unary j.val],permutationRecords π]) =
        tup (((fixedSecretPermutationSlots π).map (Option.map (Steane.embedInstr (k.blockWithControl v j)))).map
          brickworkGateSlotCode) := by
  obtain ⟨slot,hSlot,hs⟩ := placedSwitchSlots_polytime k
  obtain ⟨join,hJoin,hj⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime hSlot
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  refine ⟨fun w => map (join (selfDelim (field 0 w) ++ field 1 w)),
    hMap.comp (hJoin.comp ((StringTransducers.selfDelim_polytime.comp (hField 0)).append (hField 1))),?_⟩
  intro v π j
  let header := tup [unary (7^v),unary j.val]
  let word := permutationRecords π
  let w := tup [header,word]
  let ss := fixedAdjacentSwitches (List.ofFn π)
  let placed (s : {s // s ∈ ss}) :=
    (expandPermutationSwitch s.val (neighboringSlot_inBounds π s.val s.property)).map
      (Option.map (Steane.embedInstr (k.blockWithControl v j)))
  change map (join (selfDelim (field 0 w) ++ field 1 w)) = _
  rw [show field 0 w = header from hF 0 ![header,word],show field 1 w = word from hF 1 ![header,word],
    show word = tup (ss.map neighboringSwitchCode) from rfl,hj,hm,List.flatMap_map,List.flatMap_map]
  have hEach (s : {s // s ∈ ss}) :
      slot (tup [header,neighboringSwitchCode s.val]) = tup ((placed s).map brickworkGateSlotCode) :=
    hs v j s.val (neighboringSlot_inBounds π s.val s.property)
  have hAttach :
      ss.flatMap (fun s => slot (tup [header,neighboringSwitchCode s])) =
        ss.attach.flatMap (fun s => slot (tup [header,neighboringSwitchCode s.val])) := by
    change (ss.map _).flatten = (ss.attach.map _).flatten
    exact congrArg List.flatten (List.attach_map_val (l := ss)
      (f := fun s => slot (tup [header,neighboringSwitchCode s]))).symm
  change ss.flatMap (fun s => slot (tup [header,neighboringSwitchCode s])) = _
  rw [hAttach,List.flatMap_congr (fun s _ => hEach s)]
  have hOptions : (fixedSecretPermutationSlots π).map (Option.map (Steane.embedInstr (k.blockWithControl v j))) =
      ss.attach.flatMap placed := by
    simp only [fixedSecretPermutationSlots,List.map_flatMap,placed,ss]
  rw [hOptions]
  simp only [tup,List.map_flatMap,List.flatMap_map,List.flatMap_assoc]

private theorem permutationSlotsFromRecords_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v (π : Equiv.Perm (Fin (3*7^v))),
      f (tup [unary (7^v),permutationRecords π]) = tup ((k.privatePermutation v π).map brickworkGateSlotCode) := by
  obtain ⟨block,hBlock,hb⟩ := onePermutedBlock_polytime k
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let packet (w : Str) := tup [tup [field 0 (field 0 w),field 1 w],field 1 (field 0 w)]
  have hPacket : PolyTimeComputable packet :=
    (((hField 0).comp (hField 0)).tup2 (hField 1)).tup2 ((hField 1).comp (hField 0))
  obtain ⟨loop,hLoop,hl⟩ := NativeTemplateStream.indexedRows_polytime (hBlock.comp hPacket)
  let identity := StringTransducers.rewriteBits [] [] (fun b => [b])
  let length := StringTransducers.rewriteBits (unary k.logicalWires) [] (fun _ => [])
  have hId : PolyTimeComputable identity := StringTransducers.rewriteBits_polytime ..
  have hLen : PolyTimeComputable length := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [identity w,length w]),hLoop.comp (hId.tup2 hLen),?_⟩
  intro v π
  let w := tup [unary (7^v),permutationRecords π]
  let typed (j : Fin k.logicalWires) :=
    (fixedSecretPermutationSlots π).map (Option.map (Steane.embedInstr (k.blockWithControl v j)))
  have atBlock (j : Fin k.logicalWires) : block (packet (tup [w,unary j.val])) = tup ((typed j).map brickworkGateSlotCode) := by
    change block (tup [tup [field 0 (field 0 (tup [w,unary j.val])),field 1 (tup [w,unary j.val])],
      field 1 (field 0 (tup [w,unary j.val]))]) = _
    rw [show field 0 (tup [w,unary j.val]) = w from hF 0 ![w,unary j.val],
      show field 1 (tup [w,unary j.val]) = unary j.val from hF 1 ![w,unary j.val],
      show field 0 w = unary (7^v) from hF 0 ![unary (7^v),permutationRecords π],
      show field 1 w = permutationRecords π from hF 1 ![unary (7^v),permutationRecords π],hb v π j]
  change loop (tup [identity w,length w]) = _
  rw [show identity w = w by simp [identity,StringTransducers.rewriteBits],
    show length w = unary k.logicalWires by simp [length,StringTransducers.rewriteBits],hl,
    ← TicketRows.finRange_values,List.flatMap_map]
  change (List.finRange k.logicalWires).flatMap (fun j => block (packet (tup [w,unary j.val]))) = _
  rw [List.flatMap_congr (fun j _ => atBlock j)]
  simp only [privatePermutation,List.ofFn_eq_map,List.map_flatten,List.map_map,tup,List.flatMap,
    Function.comp_def,typed]
  have hFlatten (xs : List (List (List Bool))) : (xs.map List.flatten).flatten = xs.flatten.flatten := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.flatten_cons,List.flatten_append,ih]
  simpa only [List.map_map,Function.comp_def,typed] using
    hFlatten ((List.finRange k.logicalWires).map (fun j => (typed j).map (selfDelim ∘ brickworkGateSlotCode)))

/-- Select the shared code permutation using the original bounded fair
tape and compile its literal native slots on each block. -/
theorem privatePermutationSlotsFromTape_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v width (bits : Qubits ((3*7^v)*width)),
      let π := priorityOrder (priorityTapeEquiv (3*7^v) width bits)
      f (tup [unary (7^v),tup [List.ofFn bits,unary 0,unary width]]) =
        tup ((k.privatePermutation v π).map brickworkGateSlotCode) := by
  obtain ⟨records,hRecords,hr⟩ := fixedAdjacentSwitchRecordsFromTape_polytime
  obtain ⟨slots,hSlots,hs⟩ := permutationSlotsFromRecords_polytime k
  obtain ⟨length,hLength,hl⟩ := mul (constant 3) (argument (0 : Fin 1))
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let blockCount (w : Str) := length (selfDelim (field 0 w))
  have hCount : PolyTimeComputable blockCount := hLength.comp (StringTransducers.selfDelim_polytime.comp (hField 0))
  let code (w : Str) := records (tup [field 1 w,blockCount w])
  have hCode : PolyTimeComputable code := hRecords.comp ((hField 1).tup2 hCount)
  refine ⟨fun w => slots (tup [field 0 w,code w]),hSlots.comp ((hField 0).tup2 hCode),?_⟩
  intro v width bits π
  let priorityTape := tup [List.ofFn bits,unary 0,unary width]
  let w := tup [unary (7^v),priorityTape]
  have h0 : field 0 w = unary (7^v) := hF 0 ![unary (7^v),priorityTape]
  have h1 : field 1 w = priorityTape := hF 1 ![unary (7^v),priorityTape]
  have hn : blockCount w = unary (3*7^v) := by
    change length (selfDelim (field 0 w)) = _
    rw [h0]
    simpa only [input,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      using hl (fun _ : Fin 1 => 7^v)
  have hCodeEq : code w = permutationRecords π := by
    change records (tup [field 1 w,blockCount w]) = _
    rw [h1,hn]
    exact hr (3*7^v) width bits
  change slots (tup [field 0 w,code w]) = _
  rw [h0,hCodeEq,hs v π]

/-- Compile the exact brickwork angles of an encoded resource. The
permutation tape is shared across blocks and the order bit across copies. -/
theorem preparationAngleWord_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v, 1 ≤ v → ∀ width order (bits : Qubits ((3*7^v)*width)),
      let π := priorityOrder (priorityTapeEquiv (3*7^v) width bits)
      f (tup [unary (7^v),[order],tup [List.ofFn bits,unary 0,unary width]]) =
        mbqcAnglesWord (fixedGateSlotCopyPlan (k.preparationSlots v π order) none).angles := by
  obtain ⟨ordinary,hOrdinary,ho⟩ := unpermutedPreparationSlots_polytime k
  obtain ⟨perm,hPerm,hp⟩ := privatePermutationSlotsFromTape_polytime k
  obtain ⟨angles,hAngles,ha⟩ := brickworkFixedGateSlotsAngleWord_polytime
  obtain ⟨width,hWidth,hw⟩ := add (mul (constant k.logicalWires) (mul (constant 3) (argument (0 : Fin 1)))) (constant 1)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let rows (w : Str) := width (selfDelim (field 0 w))
  have hRows : PolyTimeComputable rows := hWidth.comp (StringTransducers.selfDelim_polytime.comp (hField 0))
  let slots (w : Str) := ordinary (tup [field 0 w,field 1 w]) ++ perm (tup [field 0 w,field 2 w])
  have hSlots : PolyTimeComputable slots :=
    (hOrdinary.comp ((hField 0).tup2 (hField 1))).append (hPerm.comp ((hField 0).tup2 (hField 2)))
  refine ⟨fun w => angles (tup [rows w,slots w]),hAngles.comp (hRows.tup2 hSlots),?_⟩
  intro v hv pWidth order bits π
  let seed := tup [List.ofFn bits,unary 0,unary pWidth]
  let w := tup [unary (7^v),[order],seed]
  have h0 : field 0 w = unary (7^v) := hF 0 ![unary (7^v),[order],seed]
  have h1 : field 1 w = [order] := hF 1 ![unary (7^v),[order],seed]
  have h2 : field 2 w = seed := hF 2 ![unary (7^v),[order],seed]
  have hRowsEq : rows w = unary (k.physicalWires v) := by
    change width (selfDelim (field 0 w)) = _
    rw [h0]
    simpa only [input,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      PreparationTreeKind.physicalWires] using hw (fun _ : Fin 1 => 7^v)
  have hSlotEq : slots w = tup ((k.preparationSlots v π order).map brickworkGateSlotCode) := by
    change ordinary (tup [field 0 w,field 1 w]) ++ perm (tup [field 0 w,field 2 w]) = _
    rw [h0,h1,h2,ho v hv order,hp v pWidth bits]
    simp only [unpermutedPreparationWord,preparationSlots,List.map_append,List.map_map,tup,
      List.flatMap_append,Function.comp_def]
    rfl
  change angles (tup [rows w,slots w]) = _
  rw [hRowsEq,hSlotEq,ha]
  rfl

end QSampVerif.PreparationTreeKind
