import Theorems.Lem_QSampVerif_NativeDistillationRound
import Theorems.Lem_QSampVerif_NativeTemplateStream
import Theorems.Lem_QSampVerif_UnaryTupleLookup
import Theorems.Lem_QSampVerif_UnaryVariableDivision

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.Distillation

open QAlgorithms.Complexity NativeRoundSerializer HonestSourceEval UnaryTupleArithmetic

/-- The public orientation and four physical wire lists used by one
node. The addresses are in the coordinate order of each child register. -/
def distillationColumnInput {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) : Str :=
  tup [unary n,tup (List.ofFn fun i => [pattern i]),
    tup (List.ofFn fun j : Fin 4 => wireList (List.ofFn fun i : Fin n => place (j,i)))]

private theorem gateColumnsFromInput_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient),
      f (distillationColumnInput pattern place) = distillationGateColumnWord pattern place := by
  obtain ⟨look,hLook,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose row hRow hR using (fun j : Fin 4 => tupField_polytime j)
  let address (j : Fin 4) (w : Str) := look (tup [pair 1 w,row j (field 2 (pair 0 w))])
  have hAddress (j : Fin 4) : PolyTimeComputable (address j) :=
    hLook.comp ((hPair 1).tup2 ((hRow j).comp ((hField 2).comp (hPair 0))))
  let addresses (w : Str) := tup (List.ofFn fun j => address j w)
  have hAddresses : PolyTimeComputable addresses := by
    have h := tuple_polytime (List.ofFn address) (fun f hf => by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
      exact hAddress j)
    simpa only [addresses,List.map_ofFn,Function.comp_def] using h
  let basis (w : Str) := look (tup [pair 1 w,field 1 (pair 0 w)])
  have hBasis : PolyTimeComputable basis := hLook.comp ((hPair 1).tup2 ((hField 1).comp (hPair 0)))
  let emit (w : Str) := selfDelim (tup [addresses w,basis w])
  have hEmit : PolyTimeComputable emit := StringTransducers.selfDelim_polytime.comp (hAddresses.tup2 hBasis)
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let idWord := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hId : PolyTimeComputable idWord := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [idWord w,field 0 w]),hLoop.comp (hId.tup2 (hField 0)),?_⟩
  intro n ambient pattern place
  let choices := List.ofFn (fun i : Fin n => [pattern i])
  let wireRows := List.ofFn fun j : Fin 4 => wireList (List.ofFn fun i : Fin n => place (j,i))
  let a : Fin 3 → Str := ![unary n,tup choices,tup wireRows]
  let inputWord := tup (List.ofFn a)
  have hId' : idWord inputWord = inputWord := by simp [idWord,StringTransducers.rewriteBits]
  have hN : field 0 inputWord = unary n := hF 0 a
  let result (i : Fin n) := tup [wireList (List.ofFn (fourCopyColumn place i)),[pattern i]]
  have he (i : Fin n) : emit (tup [inputWord,unary i.val]) = selfDelim (result i) := by
    let w := tup [inputWord,unary i.val]
    have h0 : pair 0 w = inputWord := hP 0 ![inputWord,unary i.val]
    have h1 : pair 1 w = unary i.val := hP 1 ![inputWord,unary i.val]
    have hChoice : basis w = [pattern i] := by
      change look (tup [pair 1 w,field 1 (pair 0 w)]) = _
      rw [h0,h1,show field 1 inputWord = tup choices from hF 1 a,hl _ _ (by simp [choices])]
      simp [choices]
    have hAddress' (j : Fin 4) : address j w = unary (place (j,i)).val := by
      change look (tup [pair 1 w,row j (field 2 (pair 0 w))]) = _
      rw [h0,h1,show field 2 inputWord = tup wireRows from hF 2 a]
      let wires := ((List.ofFn fun k : Fin n => place (j,k)).map fun k => unary k.val)
      have hw : row j (tup wireRows) = tup wires := hR j (fun k => wireList (List.ofFn fun l : Fin n => place (k,l)))
      rw [hw,hl _ _ (by simp [wires])]
      simp [wires]
    change selfDelim (tup [addresses w,basis w]) = _
    rw [hChoice]
    have hAddr : addresses w = wireList (List.ofFn (fourCopyColumn place i)) := by
      change tup (List.ofFn fun j => address j w) = tup ((List.ofFn (fourCopyColumn place i)).map fun k => unary k.val)
      rw [List.map_ofFn]
      exact congrArg (tup ∘ List.ofFn) (funext hAddress')
    rw [hAddr]
  change loop (tup [idWord inputWord,field 0 inputWord]) = tup (List.ofFn result)
  rw [hId',hN,h,← TicketRows.finRange_values,List.flatMap_map]
  change (List.finRange n).flatMap (fun i => emit (tup [inputWord,unary i.val])) = _
  rw [List.flatMap_congr (fun i _ => he i)]
  simp only [tup,List.ofFn_eq_map,List.flatMap_map]

private theorem readIndex_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ width i, f (input (![width,i] : Fin 2 → ℕ)) =
      tup [unary (i%width),unary (i/width+1),unary (if i/width = 1 then 1 else 0)] := by
  let q (a : Fin 2 → ℕ) := a 1/a 0
  have hq : HasProgram q := UnaryVariableDivision.div (argument 1) (argument 0)
  let values : Fin 3 → (Fin 2 → ℕ) → ℕ :=
    ![fun a => a 1-(a 0*q a),fun a => q a+1,fun a => if q a < 1 then 0 else if 1 < q a then 0 else 1]
  have hv (j : Fin 3) : HasProgram (values j) := by
    fin_cases j
    · exact sub (argument 1) (mul (argument 0) hq)
    · exact add hq (constant 1)
    · exact ifLt hq (constant 1) (constant 0) (ifLt (constant 1) hq (constant 0) (constant 1))
  obtain ⟨f,hf,h⟩ := repack_polytime values hv
  refine ⟨f,hf,?_⟩
  intro width i
  have hR : i-(width*(i/width)) = i%width := by
    have ht := Nat.mod_add_div i width
    omega
  have hF : (if i/width < 1 then 0 else if 1 < i/width then 0 else 1) = (if i/width = 1 then 1 else 0) := by
    by_cases hEq : i/width = 1
    · simp [hEq]
    · rw [if_neg hEq]
      by_cases hlt : i/width < 1
      · rw [if_pos hlt]
      · rw [if_neg hlt,if_pos (show 1 < i/width by omega)]
  rw [h]
  change tup [unary (i-(width*(i/width))),unary (i/width+1),
    unary (if i/width < 1 then 0 else if 1 < i/width then 0 else 1)] = _
  rw [hR,hF]

private theorem readColumnsFromGate_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient),
      f (tup [unary n,distillationGateColumnWord pattern place]) = distillationReadColumnWord pattern place := by
  obtain ⟨look,hLook,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨index,hIndex,hi⟩ := readIndex_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose col hCol hC using (fun j : Fin 3 => tupField_polytime j)
  let select (w : Str) := index (tup [pair 0 (pair 0 w),pair 1 w])
  have hSelect : PolyTimeComputable select := hIndex.comp (((hPair 0).comp (hPair 0)).tup2 (hPair 1))
  let column (w : Str) := look (tup [col 0 (select w),pair 1 (pair 0 w)])
  have hColumn : PolyTimeComputable column := hLook.comp (((hCol 0).comp hSelect).tup2 ((hPair 1).comp (hPair 0)))
  let wire (w : Str) := look (tup [col 1 (select w),pair 0 (column w)])
  have hWire : PolyTimeComputable wire := hLook.comp (((hCol 1).comp hSelect).tup2 ((hPair 0).comp hColumn))
  let flip (s : Str) : Str := [if s.length = 2 then !(s.getD 1 false) else s.getD 0 false]
  obtain ⟨basis,hBasis,hb⟩ := FiniteStateReadout.bounded_polytime 2 flip
  let bits (w : Str) := basis (col 2 (select w) ++ pair 1 (column w))
  have hBits : PolyTimeComputable bits := hBasis.comp (((hCol 2).comp hSelect).append ((hPair 1).comp hColumn))
  let emit (w : Str) := selfDelim (tup [wire w,bits w])
  have hEmit : PolyTimeComputable emit := StringTransducers.selfDelim_polytime.comp (hWire.tup2 hBits)
  obtain ⟨loop,hLoop,h⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let idWord := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hId : PolyTimeComputable idWord := StringTransducers.rewriteBits_polytime ..
  let triple := StringTransducers.rewriteBits [] [] (fun b => [b,b,b])
  have hTriple : PolyTimeComputable triple := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => loop (tup [idWord w,triple (pair 0 w)]),hLoop.comp (hId.tup2 (hTriple.comp (hPair 0))),?_⟩
  intro n ambient pattern place
  let cols := List.ofFn fun i : Fin n => tup [wireList (List.ofFn (fourCopyColumn place i)),[pattern i]]
  let hdr := tup [unary n,tup cols]
  have hId' : idWord hdr = hdr := by simp [idWord,StringTransducers.rewriteBits]
  have hThree : triple (pair 0 hdr) = unary (3*n) := by
    rw [show pair 0 hdr = unary n from hP 0 ![unary n,tup cols]]
    simp only [triple,StringTransducers.rewriteBits,List.nil_append,List.append_nil]
    have hRep (k : ℕ) : (unary k).flatMap (fun b => [b,b,b]) = unary (3*k) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [show unary (k+1) = true :: unary k from List.replicate_succ,
          List.flatMap_cons, ih, Nat.mul_succ]
        rfl
    exact hRep n
  let result (i : Fin (3*n)) := tup [unary (fourCopyReadout place i).val,[measuredPattern pattern i]]
  have he (i : Fin (3*n)) : emit (tup [hdr,unary i.val]) = selfDelim (result i) := by
    let w := tup [hdr,unary i.val]
    let q := (finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3*n)).symm i
    let flags : Fin 3 → Str := ![unary q.2.val,unary q.1.succ.val,unary (if q.1 = 1 then 1 else 0)]
    have h0 : pair 0 w = hdr := hP 0 ![hdr,unary i.val]
    have h1 : pair 1 w = unary i.val := hP 1 ![hdr,unary i.val]
    have hSelect' : select w = tup (List.ofFn flags) := by
      change index (tup [pair 0 (pair 0 w),pair 1 w]) = _
      rw [h0,h1,show pair 0 hdr = unary n from hP 0 ![unary n,tup cols]]
      change index (input (![n,i.val] : Fin 2 → ℕ)) = _
      rw [hi]
      have hMid : i.val/n = 1 ↔ q.1 = 1 := by
        change q.1.val = 1 ↔ q.1 = 1
        exact ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
      change tup [unary q.2.val,unary q.1.succ.val,unary (if i.val/n = 1 then 1 else 0)] =
        tup [unary q.2.val,unary q.1.succ.val,unary (if q.1 = 1 then 1 else 0)]
      by_cases hq : q.1 = 1
      · rw [if_pos (hMid.mpr hq),if_pos hq]
      · rw [if_neg (fun e => hq (hMid.mp e)),if_neg hq]
    have hFlag (j : Fin 3) : col j (select w) = flags j := (congrArg (col j) hSelect').trans (hC j flags)
    let wires := (List.ofFn (fourCopyColumn place q.2)).map (fun a => unary a.val)
    have hColumn' : column w = tup [tup wires,[pattern q.2]] := by
      change look (tup [col 0 (select w),pair 1 (pair 0 w)]) = _
      rw [h0,show col 0 (select w) = unary q.2.val from hFlag 0,
        show pair 1 hdr = tup cols from hP 1 ![unary n,tup cols],hl _ _ (by simp [cols])]
      simp only [cols,List.getElem_ofFn]
      rfl
    have hw : wire w = unary (fourCopyReadout place i).val := by
      change look (tup [col 1 (select w),pair 0 (column w)]) = _
      rw [show col 1 (select w) = unary q.1.succ.val from hFlag 1,hColumn',
        show pair 0 (tup [tup wires,[pattern q.2]]) = tup wires from hP 0 ![tup wires,[pattern q.2]],
        hl _ _ (by simpa [wires] using q.1.succ.isLt)]
      simp only [wires,List.getElem_map,List.getElem_ofFn]
      rfl
    have hBits' : bits w = [measuredPattern pattern i] := by
      change basis (col 2 (select w) ++ pair 1 (column w)) = _
      rw [show col 2 (select w) = unary (if q.1 = 1 then 1 else 0) from hFlag 2,hColumn',
        show pair 1 (tup [tup wires,[pattern q.2]]) = [pattern q.2] from hP 1 ![tup wires,[pattern q.2]]]
      change basis (unary (if q.1 = 1 then 1 else 0) ++ [pattern q.2]) =
        [if q.1 = 1 then !pattern q.2 else pattern q.2]
      by_cases hq : q.1 = 1
      · rw [if_pos hq,if_pos hq,hb _ (by simp [unary])]
        rfl
      · rw [if_neg hq,if_neg hq,hb _ (by simp [unary])]
        rfl
    change selfDelim (tup [wire w,bits w]) = _
    rw [hw,hBits']
  change loop (tup [idWord hdr,triple (pair 0 hdr)]) = tup (List.ofFn result)
  rw [hId',hThree,h,← TicketRows.finRange_values,List.flatMap_map]
  change (List.finRange (3*n)).flatMap (fun i => emit (tup [hdr,unary i.val])) = _
  rw [List.flatMap_congr (fun i _ => he i)]
  simp only [tup,List.ofFn_eq_map,List.flatMap_map]

/-- Compile the circuit and consumed wire list directly from the public
ordered child registers and per-coordinate CNOT orientation. -/
theorem nativeDistillationEvalCircuit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient),
      f (tup [unary ambient,distillationColumnInput pattern place]) =
        (⟨ambient,(nativeDistillationRound pattern place).circ,(nativeDistillationRound pattern place).outW⟩ :
          EvalCircuit).encode := by
  obtain ⟨gate,hGate,hg⟩ := gateColumnsFromInput_polytime
  obtain ⟨read,hRead,hr⟩ := readColumnsFromGate_polytime
  obtain ⟨circuit,hCircuit,hc⟩ := nativeDistillationRoundCircuit_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨width,hWidth,hw⟩ := tupField_polytime (0 : Fin 3)
  let gateWord := gate ∘ pair 1
  have hGateWord : PolyTimeComputable gateWord := hGate.comp (hPair 1)
  let readWord (w : Str) := read (tup [width (pair 1 w),gateWord w])
  have hReadWord : PolyTimeComputable readWord := hRead.comp (((hWidth.comp (hPair 1))).tup2 hGateWord)
  let circ (w : Str) := circuit (tup [gateWord w,readWord w])
  have hCirc : PolyTimeComputable circ := hCircuit.comp (hGateWord.tup2 hReadWord)
  obtain ⟨reports,hReports,hRep⟩ := StackMachineComposition.TupleMap.map_polytime
    (StringTransducers.selfDelim_polytime.comp (hPair 0))
  let outs := reports ∘ readWord
  have hOuts : PolyTimeComputable outs := hReports.comp hReadWord
  refine ⟨fun w => tup [pair 0 w,circ w,outs w],?_,?_⟩
  · apply tuple_polytime [pair 0,circ,outs]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hPair 0
    · exact hCirc
    · exact hOuts
  intro n ambient pattern place
  let cols := distillationColumnInput pattern place
  let w := tup [unary ambient,cols]
  have h1 : pair 1 w = cols := hP 1 ![unary ambient,cols]
  have hGate' : gateWord w = distillationGateColumnWord pattern place := by
    change gate (pair 1 w) = _
    rw [h1,hg]
  have hRead' : readWord w = distillationReadColumnWord pattern place := by
    change read (tup [width (pair 1 w),gateWord w]) = _
    rw [h1,hGate',show width cols = unary n from hw ![unary n,
      tup (List.ofFn fun i : Fin n => [pattern i]),
      tup (List.ofFn fun j : Fin 4 => wireList (List.ofFn fun i : Fin n => place (j,i)))],hr]
  have hCirc' : circ w = encCirc (nativeDistillationRound pattern place).circ := by
    change circuit (tup [gateWord w,readWord w]) = _
    rw [hGate',hRead',hc]
  have hOut : outs w = wireList (nativeDistillationRound pattern place).outW := by
    let rows (i : Fin (3*n)) := tup [unary (fourCopyReadout place i).val,[measuredPattern pattern i]]
    change reports (readWord w) = _
    rw [hRead']
    change reports (tup (List.ofFn rows)) = _
    rw [hRep]
    change (List.ofFn rows).flatMap (fun r => selfDelim (pair 0 r)) =
      tup ((List.ofFn (fourCopyReadout place)).map fun a => unary a.val)
    have hp (i : Fin (3*n)) : pair 0 (rows i) = unary (fourCopyReadout place i).val :=
      hP 0 ![unary (fourCopyReadout place i).val,[measuredPattern pattern i]]
    simp only [List.ofFn_eq_map,List.flatMap_map,List.map_map,tup,Function.comp_def,hp]
  change tup [pair 0 w,circ w,outs w] = _
  rw [show pair 0 w = unary ambient from hP 0 ![unary ambient,cols],hCirc',hOut]
  rfl

end QSampVerif.Distillation
