import Theorems.Lem_QSampVerif_ProtocolGadgetTerminalCNOT
import Theorems.Lem_QSampVerif_NativeTemplateStream

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeProgramEncoding UnaryTupleArithmetic

private abbrev cnotKind := PreparationTreeKind.cnotPair
private abbrev blockSize (v : ℕ) := 3*7^v

private theorem constant_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have he : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  rw [← he]
  exact StringTransducers.rewriteBits_polytime ..

private theorem gadgetTerminalMember_polytime (b : Bool) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {ambient : ℕ} (v : ℕ) (place : Fin (cnotKind.resourceRows v) ↪ Fin ambient),
        f (tup [unary (blockSize v),wireList (List.ofFn place)]) =
          (List.finRange (blockSize v)).flatMap (fun i => encLayer [gadgetTerminalInstruction v place b i]) := by
  let ctrl := if b then 29 else 13
  let tgt := if b then 31 else 15
  obtain ⟨source,hSource,hs⟩ := add (mul (constant ctrl) (argument (0 : Fin 2))) (argument 1)
  obtain ⟨target,hTarget,ht⟩ := add (mul (constant tgt) (argument (0 : Fin 2))) (argument 1)
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let width := field 0 ∘ field 0
  let bank := field 1 ∘ field 0
  let args (w : Str) := tup [width w,field 1 w]
  have hArgs : PolyTimeComputable args := ((hField 0).comp (hField 0)).tup2 (hField 1)
  let operand (pos : Str → Str) (w : Str) := lookup (tup [pos (args w),bank w])
  have hOperand (pos : Str → Str) (hp : PolyTimeComputable pos) : PolyTimeComputable (operand pos) :=
    hLookup.comp ((hp.comp hArgs).tup2 ((hField 1).comp (hField 0)))
  let word (w : Str) := encNat 1 ++ encNat 4 ++ operand source w ++ [false] ++ operand target w ++ [false]
  have hWord : PolyTimeComputable word := by
    simpa only [word,List.append_assoc,Function.comp_def] using (StringTransducers.prepend_polytime (encNat 1 ++ encNat 4)).comp
      (((hOperand source hSource).append (constant_polytime [false])).append
        ((hOperand target hTarget).append (constant_polytime [false])))
  obtain ⟨loop,hLoop,hLoopSpec⟩ := NativeTemplateStream.indexedRows_polytime hWord
  have hIdEq : StringTransducers.rewriteBits [] [] (fun b => [b]) = id := by
    funext w
    simp [StringTransducers.rewriteBits]
  have hId : PolyTimeComputable (id : Str → Str) := hIdEq ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [w,field 0 w]),hLoop.comp (hId.tup2 (hField 0)),?_⟩
  intro ambient v place
  let rows := List.ofFn place
  let header := tup [unary (blockSize v),wireList rows]
  have hHeader : field 0 header = unary (blockSize v) := hF 0 ![unary (blockSize v),wireList rows]
  change loop (tup [header,field 0 header]) = _
  rw [hHeader,hLoopSpec,← TicketRows.finRange_values,List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  let w := tup [header,unary i.val]
  have hPa : field 0 w = header := hF 0 ![header,unary i.val]
  have hPb : field 1 w = unary i.val := hF 1 ![header,unary i.val]
  have hW : width w = unary (blockSize v) := (congrArg (field 0) hPa).trans hHeader
  have hB : bank w = wireList rows := (congrArg (field 1) hPa).trans
    (hF 1 ![unary (blockSize v),wireList rows])
  have hArgs' : args w = input ![blockSize v,i.val] := by
    change tup [width w,field 1 w] = _
    rw [hW,hPb]
    rfl
  have hLookupRow (j : Fin (cnotKind.resourceRows v)) :
      lookup (tup [unary j.val,wireList rows]) = unary (place j).val := by
    have hBound : j.val < rows.length := by simpa only [rows,List.length_ofFn] using j.isLt
    have hMap : j.val < (rows.map fun i => unary i.val).length := by simpa only [List.length_map] using hBound
    change lookup (tup [unary j.val,tup (rows.map fun i => unary i.val)]) = _
    rw [hl _ _ hMap,List.getElem_map,List.getElem_ofFn]
  have hCtrl : (gadgetTerminalRow v b 0 i).val = ctrl*blockSize v+i.val := by
    rw [gadgetTerminalRow_val]
    simp [ctrl]
  have hTgt : (gadgetTerminalRow v b 1 i).val = tgt*blockSize v+i.val := by
    rw [gadgetTerminalRow_val]
    simp [tgt]
  have hSrc : operand source w = unary (place (gadgetTerminalRow v b 0 i)).val := by
    change lookup (tup [source (args w),bank w]) = _
    rw [hArgs',hs,hB]
    change lookup (tup [unary (ctrl*blockSize v+i.val),wireList rows]) = _
    rw [← hCtrl,hLookupRow]
  have hDst : operand target w = unary (place (gadgetTerminalRow v b 1 i)).val := by
    change lookup (tup [target (args w),bank w]) = _
    rw [hArgs',ht,hB]
    change lookup (tup [unary (tgt*blockSize v+i.val),wireList rows]) = _
    rw [← hTgt,hLookupRow]
  change word w = _
  simp only [word,hSrc,hDst,encLayer,encStr,List.length_singleton,List.map_cons,List.map_nil,List.flatten_cons,
    List.flatten_nil,List.append_nil,gadgetTerminalInstruction,encInstr,encNat,unary,List.append_assoc]

/-- Serialize the actual terminal gate list using only the first leaf's
ordered public physical addresses and the common block width. -/
theorem gadgetTerminalCircuit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {ambient : ℕ} (v : ℕ) (place : Fin (cnotKind.resourceRows v) ↪ Fin ambient),
      f (tup [unary (blockSize v),wireList (List.ofFn place)]) = encCirc (gadgetTerminalCircuit v place) := by
  obtain ⟨first,hFirst,h0⟩ := gadgetTerminalMember_polytime false
  obtain ⟨second,hSecond,h1⟩ := gadgetTerminalMember_polytime true
  obtain ⟨width,hWidth,hw⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨count,hCount,hc⟩ := mul (constant 2) (argument (0 : Fin 1))
  let countCode (w : Str) := count (selfDelim (width w)) ++ [false]
  have hPrefix : PolyTimeComputable countCode :=
    (hCount.comp (StringTransducers.selfDelim_polytime.comp hWidth)).append
      (constant_polytime [false])
  refine ⟨fun w => countCode w ++ first w ++ second w,(hPrefix.append hFirst).append hSecond,?_⟩
  intro ambient v place
  let w := tup [unary (blockSize v),wireList (List.ofFn place)]
  have hSize : width w = unary (blockSize v) := hw ![unary (blockSize v),wireList (List.ofFn place)]
  have hPrefix' : countCode w = encNat (2*blockSize v) := by
    change count (selfDelim (width w)) ++ [false] = _
    rw [hSize,show selfDelim (unary (blockSize v)) = input ![blockSize v] from by
      simp [input,tup],hc]
    rfl
  change countCode w ++ first w ++ second w = _
  rw [hPrefix',h0,h1,gadgetTerminalCircuit_members]
  simp only [encCirc,encStr,List.map_append,List.length_append,List.length_map,List.length_finRange,
    List.flatten_append,List.ofFn_eq_map,List.map_map,List.append_assoc]
  rw [Nat.two_mul]
  rfl

/-- Pad the public terminal program to the common interpreter command shape. -/
theorem gadgetTerminalProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {ambient : ℕ} (v : ℕ) (place : Fin (cnotKind.resourceRows v) ↪ Fin ambient) (gates reports : ℕ),
      2*blockSize v ≤ gates →
      f (tup [unary ambient,unary gates,unary reports,tup [unary (blockSize v),wireList (List.ofFn place)]]) =
        gadgetTerminalProgram v place gates reports := by
  obtain ⟨compile,hCompile,hc⟩ := gadgetTerminalCircuit_polytime
  obtain ⟨eval,hEval,he⟩ := evalProgram_polytime
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let encoded (w : Str) := tup [field 0 w,compile (field 3 w),[]]
  have hEncoded : PolyTimeComputable encoded := by
    apply tuple_polytime [field 0,compile ∘ field 3,fun _ => []]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hCompile.comp (hField 3)
    · exact constant_polytime []
  let args (w : Str) := tup [field 0 w,field 1 w,field 2 w,encoded w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,field 1,field 2,encoded]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hEncoded
  refine ⟨eval ∘ args,hEval.comp hArgs,?_⟩
  intro ambient v place gates reports hGates
  let header := tup [unary (blockSize v),wireList (List.ofFn place)]
  let a : Fin 4 → Str := ![unary ambient,unary gates,unary reports,header]
  let w := tup (List.ofFn a)
  have hA (i : Fin 4) : field i w = a i := hF i a
  have hE : encoded w = (gadgetTerminalEval v place).encode := by
    change tup [field 0 w,compile (field 3 w),[]] = _
    rw [hA 0,show field 3 w = header from hA 3,hc]
    rfl
  change eval (tup [field 0 w,field 1 w,field 2 w,encoded w]) = _
  rw [hA 0,hA 1,hA 2,hE]
  exact he ambient gates reports (gadgetTerminalEval v place) le_rfl
    ((gadgetTerminalCircuit_gateCount v place).trans_le hGates) (Nat.zero_le reports)

/-- The selected resource bank already contains the original first leaf's
public ordering and private key records. Only its public wire field is used
to prepare the terminal circuit command. -/
theorem gadgetTerminalFirstLeafProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
      (L : PreparationLeafPlacement cnotKind v base ambient sourceRounds plans)
      (keys : List Str) (hFirst : 0 < L.selected.length) (gates reports : ℕ),
      2*blockSize v ≤ gates →
      let copies := mbqcVerifierCopies 0 0 sourceRounds plans
      let bank := preparationSelectedRunBank cnotKind v base L.first copies keys L.selected
      f (tup [unary ambient,unary gates,unary reports,unary (7^v),tup bank]) =
        gadgetTerminalProgram v (gadgetTerminalFirstLeaf L hFirst) gates reports := by
  obtain ⟨compile,hCompile,hc⟩ := gadgetTerminalProgram_polytime
  obtain ⟨size,hSize,hs⟩ := mul (constant 3) (argument (0 : Fin 1))
  obtain ⟨select,hSelect,hSel⟩ := unaryTupleLookup_polytime
  obtain ⟨wires,hWires,hw⟩ := tupField_polytime (0 : Fin 2)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let block (w : Str) := size (selfDelim (field 3 w))
  have hBlock : PolyTimeComputable block := hSize.comp (StringTransducers.selfDelim_polytime.comp (hField 3))
  let first (w : Str) := select (tup [unary 0,field 4 w])
  have hFirstCode : PolyTimeComputable first := hSelect.comp ((constant_polytime (unary 0)).tup2 (hField 4))
  let data (w : Str) := tup [block w,wires (first w)]
  have hData : PolyTimeComputable data := hBlock.tup2 (hWires.comp hFirstCode)
  let args (w : Str) := tup [field 0 w,field 1 w,field 2 w,data w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,field 1,field 2,data]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hData
  refine ⟨compile ∘ args,hCompile.comp hArgs,?_⟩
  intro v base ambient sourceRounds plans L keys hFirst gates reports hGates copies bank
  let a : Fin 5 → Str := ![unary ambient,unary gates,unary reports,unary (7^v),tup bank]
  let w := tup (List.ofFn a)
  have hA (i : Fin 5) : field i w = a i := hF i a
  have hBlock' : block w = unary (blockSize v) := by
    change size (selfDelim (field 3 w)) = _
    rw [show field 3 w = unary (7^v) from hA 3]
    simpa only [input,List.ofFn_succ,List.ofFn_zero,List.map_cons,List.map_nil,tup,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,Matrix.cons_val_zero] using hs ![7^v]
  have hBank : 0 < bank.length := by
    simpa only [bank,preparationSelectedRunBank,List.length_map] using hFirst
  let i : Fin L.selected.length := ⟨0,hFirst⟩
  let place := gadgetTerminalFirstLeaf L hFirst
  let start := mbqcTerminalKeyIndex copies (L.copyIndex i).val 0
  let pads := tup ((keys.drop start).take (cnotKind.resourceRows v))
  have hRecord : bank[0]'hBank = tup [wireList (List.ofFn place),pads] := L.record_eq keys i
  have hFirst' : first w = tup [wireList (List.ofFn place),pads] := by
    change select (tup [unary 0,field 4 w]) = _
    rw [show field 4 w = tup bank from hA 4,hSel bank 0 hBank,hRecord]
  have hData' : data w = tup [unary (blockSize v),wireList (List.ofFn place)] := by
    change tup [block w,wires (first w)] = _
    rw [hBlock',hFirst',show wires (tup [wireList (List.ofFn place),pads]) = wireList (List.ofFn place)
      from hw ![wireList (List.ofFn place),pads]]
  change compile (tup [field 0 w,field 1 w,field 2 w,data w]) = _
  rw [hA 0,hA 1,hA 2,hData']
  exact hc v place gates reports hGates

end QSampVerif
