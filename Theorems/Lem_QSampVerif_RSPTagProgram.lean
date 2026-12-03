import Theorems.Lem_QSampVerif_RSPTagPortCompiler

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity UnaryTupleArithmetic HonestSourceEval TicketWordAssembly NativeProgramEncoding
open scoped Classical

/-- Public placement bounds and the literal tag message supplied to the
classical Bell-program compiler. -/
def tagRuntimeInput (r stride base width : ℕ) (msg : Str) : Str :=
  tup [unary r, unary stride, unary base, unary width, msg]

/-- The physical reference coordinates selected by one graph incidence. -/
def tagWireOrdinal (r stride base : ℕ) [NeZero r] (ids : List ℕ) (e : RSPTagEdge r) (b : Bool) : ℕ :=
  let p := rspTagPort r (e, b)
  stride * ids.getD (rspTagVertexOrder r p.1).val 0 + base + (p.2.val + 1)

private theorem tagAddressMessageRow_polytime (b : Bool) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (r : ℕ) [NeZero r] (stride base width : ℕ) (ids : List ℕ) (_hKeep : r * r ≤ ids.length) (e : RSPTagEdge r),
      f (tup [tagRuntimeInput r stride base width (tup [unary r, tup (ids.map unary)]),
          unary (rspTagEdgeOrder r e).val]) = unary (tagWireOrdinal r stride base ids e b) := by
  obtain ⟨address, hAddress, ha⟩ := tagAddressRow_polytime b
  choose pair hPair hp using (fun i : Fin 2 => tupField_polytime i)
  choose header hHeader hh using (fun i : Fin 5 => tupField_polytime i)
  let rCode := header 0 ∘ pair 0
  let rowCode := pair 1
  let strideCode := header 1 ∘ pair 0
  let baseCode := header 2 ∘ pair 0
  let idsCode := pair 1 ∘ header 4 ∘ pair 0
  let metadata := fun w => tup [rCode w, rowCode w]
  let frame := fun w => tup [metadata w, strideCode w, baseCode w, idsCode w]
  have hFrame : PolyTimeComputable frame := by
    apply tuple_polytime [metadata, strideCode, baseCode, idsCode]
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (hHeader 0 |>.comp (hPair 0)).tup2 (hPair 1)
    · exact (hHeader 1).comp (hPair 0)
    · exact (hHeader 2).comp (hPair 0)
    · exact (hPair 1).comp ((hHeader 4).comp (hPair 0))
  refine ⟨address ∘ frame, hAddress.comp hFrame, ?_⟩
  intro r _ stride base width ids hKeep e
  let ord := (rspTagEdgeOrder r e).val
  let list := tup (ids.map unary)
  let msg := tup [unary r, list]
  let H := tagRuntimeInput r stride base width msg
  let w := tup [H, unary ord]
  let a : Fin 2 → ℕ := ![r, ord]
  have hw : w = tup (List.ofFn (![H, unary ord] : Fin 2 → Str)) := rfl
  have hH : H = tup (List.ofFn (![unary r, unary stride, unary base, unary width, msg] : Fin 5 → Str)) := rfl
  have hm : msg = tup (List.ofFn (![unary r, list] : Fin 2 → Str)) := rfl
  have hF : frame w = tup [input a, unary stride, unary base, list] := by
    simp only [frame, metadata, rCode, rowCode, strideCode, baseCode, idsCode, Function.comp_apply, hw, hp]
    change tup [tup [header 0 H, unary ord], header 1 H, header 2 H, pair 1 (header 4 H)] = _
    simp only [hH, hh]
    change tup [tup [unary r, unary ord], unary stride, unary base, pair 1 msg] = _
    rw [hm, hp]
    rfl
  let p := rspTagPort r (e, b)
  let rank := (rspTagVertexOrder r p.1).val
  have hRow : tagPortRow a (if b then 1 else 0) = rank := by
    have h := tagPortRow_exact r e
    cases b
    · exact congrFun h (0 : Fin 4)
    · exact congrFun h (1 : Fin 4)
  have hOffset : tagPortRow a (if b then 3 else 2) = p.2.val + 1 := by
    have h := tagPortRow_exact r e
    cases b
    · exact congrFun h (2 : Fin 4)
    · exact congrFun h (3 : Fin 4)
  have hRank : rank < ids.length := (rspTagVertexOrder r p.1).isLt.trans_le hKeep
  have hIdFit : tagPortRow a (if b then 1 else 0) < ids.length := hRow ▸ hRank
  have hIdentity : ids[tagPortRow a (if b then 1 else 0)]'hIdFit = ids.getD rank 0 := by
    rw [← List.getD_eq_getElem _ _ hIdFit, hRow]
  change address (frame w) = _
  rw [hF, ha a stride base ids hIdFit, hIdentity, hOffset]
  rfl

private theorem tagRows_polytime :
    ∃ (gates reports : Str → Str), PolyTimeComputable gates ∧ PolyTimeComputable reports ∧
      ∀ (r : ℕ) [NeZero r] (stride base width : ℕ) (ids : List ℕ) (_hKeep : r * r ≤ ids.length)
        (e : RSPTagEdge r),
        let w := tup [tagRuntimeInput r stride base width (tup [unary r, tup (ids.map unary)]),
          unary (rspTagEdgeOrder r e).val]
        let a := tagWireOrdinal r stride base ids e false
        let b := tagWireOrdinal r stride base ids e true
        gates w = (encNat 1 ++ (encNat 4 ++ encNat a ++ encNat b)) ++ (encNat 1 ++ (encNat 0 ++ encNat a)) ∧
          reports w = tup [unary a, unary b] := by
  obtain ⟨left, hLeft, hl⟩ := tagAddressMessageRow_polytime false
  obtain ⟨right, hRight, hr⟩ := tagAddressMessageRow_polytime true
  let close := affineField 1 0
  have hClose := affineField_polytime 1 0
  let cnotHead := StringTransducers.rewriteBits (encNat 1 ++ encNat 4) [] (fun _ => [])
  let hHead := StringTransducers.rewriteBits (encNat 1 ++ encNat 0) [] (fun _ => [])
  let gates := fun w => ((cnotHead w ++ close (left w)) ++ close (right w)) ++ (hHead w ++ close (left w))
  have hGates : PolyTimeComputable gates :=
    (((StringTransducers.rewriteBits_polytime ..).append (hClose.comp hLeft)).append
      (hClose.comp hRight)).append ((StringTransducers.rewriteBits_polytime ..).append (hClose.comp hLeft))
  refine ⟨gates, fun w => tup [left w, right w], hGates, hLeft.tup2 hRight, ?_⟩
  intro r _ stride base width ids hKeep e
  dsimp only [gates]
  have henc (k : ℕ) : close (unary k) = encNat k := by simp [close, affineField_spec]
  have hNil (w : Str) : w.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
  rw [hl r stride base width ids hKeep e, hr r stride base width ids hKeep e]
  simp [henc, cnotHead, hHead, StringTransducers.rewriteBits, List.append_assoc, hNil]


/-- The runtime program for the honest Bell response, with the original
ordered XX/ZZ report list. -/
def rspTagEval (r n : ℕ) [NeZero r] (ports : (RSPTagEdge r × Bool) ↪ Fin n) : EvalCircuit :=
  let P := rspTagNativeStep r ports
  ⟨n, P.circ, P.outW⟩

private def tagLayerBytes (a b : ℕ) : Str :=
  (encNat 1 ++ (encNat 4 ++ encNat a ++ encNat b)) ++ (encNat 1 ++ (encNat 0 ++ encNat a))

private theorem rspTagEval_gateCode (r n : ℕ) [NeZero r] (ports : (RSPTagEdge r × Bool) ↪ Fin n) :
    encCirc (rspTagEval r n ports).circ =
      encNat (2 * (r * r * 4)) ++
        (List.finRange (r * r * 4)).flatMap (fun i =>
          let e := (rspTagEdgeOrder r).symm i
          tagLayerBytes (ports (e, false)).val (ports (e, true)).val) := by
  let jobs := List.finRange (r * r * 4)
  let word (i : Fin (r * r * 4)) := rspTagNativeWord r ports ((rspTagEdgeOrder r).symm i)
  let bytes (i : Fin (r * r * 4)) :=
    let e := (rspTagEdgeOrder r).symm i
    tagLayerBytes (ports (e, false)).val (ports (e, true)).val
  have hSize (l : List (Fin (r * r * 4))) : (l.flatMap word).length = 2 * l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
      have hw : (word a).length = 2 := rfl
      rw [hw]
      omega
  have hBytes (l : List (Fin (r * r * 4))) :
      ((l.flatMap word).map (fun g => encLayer [g])).flatten = l.flatMap bytes := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.map_append, List.flatten_append, ih, List.flatMap_cons]
      simp [word, bytes, rspTagNativeWord, pairBellWord, encLayer, encStr, encInstr, tagLayerBytes, List.append_assoc]
  simp only [rspTagEval, rspTagNativeStep, singletonLayers, List.flatten_cons, List.flatten_nil, List.append_nil]
  change encCirc ((jobs.flatMap word).map fun g => [g]) = encNat (2 * (r * r * 4)) ++ jobs.flatMap bytes
  unfold encCirc encStr
  rw [List.length_map, List.length_map, hSize, show jobs.length = r * r * 4 from List.length_finRange,
    List.map_map]
  exact congrArg (fun w => encNat (2 * (r * r * 4)) ++ w) (hBytes jobs)

private theorem rspTagEval_reportCode (r n : ℕ) [NeZero r] (ports : (RSPTagEdge r × Bool) ↪ Fin n) :
    wireList (rspTagEval r n ports).outW =
      (List.finRange (r * r * 4)).flatMap (fun i =>
        let e := (rspTagEdgeOrder r).symm i
        tup [unary (ports (e, false)).val, unary (ports (e, true)).val]) := by
  let m := r * r * 4
  let report (i : Fin (m * 2)) := unary (ports ((rspTagReportOrder r).symm i)).val
  let pair (i : Fin m) :=
    let e := (rspTagEdgeOrder r).symm i
    [unary (ports (e, false)).val, unary (ports (e, true)).val]
  have hPair (i : Fin m) :
      (List.ofFn fun j : Fin 2 => report (finProdFinEquiv (i, j))) = pair i := by
    have h (j : Fin 2) : (rspTagReportOrder r).symm (finProdFinEquiv (i, j)) =
        ((rspTagEdgeOrder r).symm i, finTwoEquiv j) := by
      apply (rspTagReportOrder r).injective
      rw [Equiv.apply_symm_apply]
      unfold rspTagReportOrder
      simp
    simp_rw [report, h]
    rfl
  have hSplit : List.ofFn report = (List.finRange m).flatMap pair := by
    rw [List.ofFn_mul (m := m) (n := 2)]
    have hh (i : Fin m) :
        (List.ofFn fun j : Fin 2 => report ⟨i.val * 2 + j.val,
          (Nat.add_lt_add_left j.isLt _).trans_le (by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right _ i.isLt)⟩) = pair i := by
      apply Eq.trans _ (hPair i)
      apply congrArg List.ofFn
      funext j
      apply congrArg report
      apply Fin.ext
      change i.val * 2 + j.val = j.val + 2 * i.val
      omega
    simp_rw [hh]
    rw [List.ofFn_eq_map]
    rfl
  change tup ((List.ofFn (ports ∘ (rspTagReportOrder r).symm)).map fun i => unary i.val) = _
  rw [List.map_ofFn]
  change tup (List.ofFn report) = (List.finRange m).flatMap (tup ∘ pair)
  rw [hSplit]
  simp [tup, List.flatMap_assoc, Function.comp_def]



/-- Uniform serialization of the complete runtime Bell word and its actual
ordered report wires. The message contains only the retained attempt IDs. -/
theorem tagProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (r : ℕ) [NeZero r] (stride base width : ℕ) (ids : List ℕ) (_hKeep : r * r ≤ ids.length)
      (ports : (RSPTagEdge r × Bool) ↪ Fin width),
      (∀ e b, (ports (e, b)).val = tagWireOrdinal r stride base ids e b) →
      f (tagRuntimeInput r stride base width (tup [unary r, tup (ids.map unary)])) =
        (rspTagEval r width ports).encode := by
  obtain ⟨gates, reports, hg, hr, hRow⟩ := tagRows_polytime
  obtain ⟨gateRows, hGateRows, hGS⟩ := NativeTemplateStream.indexedRows_polytime hg
  obtain ⟨reportRows, hReportRows, hRS⟩ := NativeTemplateStream.indexedRows_polytime hr
  choose header hHeader hh using (fun i : Fin 5 => tupField_polytime i)
  let edgeCount (w : Fin 1 → ℕ) := w 0 * w 0 * 4
  obtain ⟨count, hCount, hc⟩ : HasProgram edgeCount := mul (mul (argument 0) (argument 0)) (constant 4)
  let numEdges := count ∘ (fun w => tup [header 0 w])
  have hNum : PolyTimeComputable numEdges := by
    have he : (fun w => tup [header 0 w]) = selfDelim ∘ header 0 := by
      funext w
      simp [tup]
    unfold numEdges
    rw [he]
    exact hCount.comp (StringTransducers.selfDelim_polytime.comp (hHeader 0))
  have hIdEq : StringTransducers.rewriteBits [] [] (fun b => [b]) = id := by
    funext w
    simp [StringTransducers.rewriteBits]
  have hId : PolyTimeComputable id := hIdEq ▸ StringTransducers.rewriteBits_polytime ..
  let rows := fun w => tup [w, numEdges w]
  have hRows : PolyTimeComputable rows := hId.tup2 hNum
  let gateCode := fun w => affineField 2 0 (numEdges w) ++ gateRows (rows w)
  have hGateCode : PolyTimeComputable gateCode :=
    ((affineField_polytime 2 0).comp hNum).append (hGateRows.comp hRows)
  refine ⟨fun w => tup [header 3 w, gateCode w, reportRows (rows w)], ?_, ?_⟩
  · apply tuple_polytime [header 3, gateCode, reportRows ∘ rows]
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl
    · exact hHeader 3
    · exact hGateCode
    · exact hReportRows.comp hRows
  · intro r _ stride base width ids hKeep ports hPorts
    let msg := tup [unary r, tup (ids.map unary)]
    let w := tagRuntimeInput r stride base width msg
    let m := r * r * 4
    have hw : w = tup (List.ofFn (![unary r, unary stride, unary base, unary width, msg] : Fin 5 → Str)) := rfl
    have hN : numEdges w = unary m := by
      change count (tup [header 0 w]) = _
      rw [hw, hh]
      exact hc (fun _ => r)
    have hWidth : header 3 w = unary width := by rw [hw, hh]; rfl
    have hGate (i : Fin m) : gates (tup [w, unary i.val]) =
        tagLayerBytes (ports ((rspTagEdgeOrder r).symm i, false)).val (ports ((rspTagEdgeOrder r).symm i, true)).val := by
      let e := (rspTagEdgeOrder r).symm i
      have hi : rspTagEdgeOrder r e = i := (rspTagEdgeOrder r).apply_symm_apply i
      have he := (hRow r stride base width ids hKeep e).1
      rw [hi, ← hPorts e false, ← hPorts e true] at he
      exact he
    have hReport (i : Fin m) : reports (tup [w, unary i.val]) =
        tup [unary (ports ((rspTagEdgeOrder r).symm i, false)).val,
          unary (ports ((rspTagEdgeOrder r).symm i, true)).val] := by
      let e := (rspTagEdgeOrder r).symm i
      have hi : rspTagEdgeOrder r e = i := (rspTagEdgeOrder r).apply_symm_apply i
      have he := (hRow r stride base width ids hKeep e).2
      rw [hi, ← hPorts e false, ← hPorts e true] at he
      exact he
    have hCircuit : gateCode w = encCirc (rspTagEval r width ports).circ := by
      change affineField 2 0 (numEdges w) ++ gateRows (tup [w, numEdges w]) = _
      rw [hN, affineField_spec, Nat.add_zero, hGS, rspTagEval_gateCode, ← TicketRows.finRange_values,
        List.flatMap_map]
      congr 1
      apply congrArg (fun f => (List.finRange m).flatMap f)
      funext i
      exact hGate i
    have hOut : reportRows (rows w) = wireList (rspTagEval r width ports).outW := by
      change reportRows (tup [w, numEdges w]) = _
      rw [hN, hRS, rspTagEval_reportCode, ← TicketRows.finRange_values, List.flatMap_map]
      apply congrArg (fun f => (List.finRange m).flatMap f)
      funext i
      exact hReport i
    change tup [header 3 w, gateCode w, reportRows (rows w)] = _
    rw [hWidth, hCircuit, hOut]
    rfl



/-- The public tag header is hardwired before the literal two-field verifier
message enters the clocked classical compiler. -/
def tagProgramHeader (r stride base width gates reports : ℕ) : Str :=
  tup [unary r, unary stride, unary base, unary width, unary gates, unary reports]

/-- Generate the fixed native gate/readout records directly from the public
header and the verifier's original retained-attempt message. -/
theorem tagRawProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (r : ℕ) [NeZero r] (stride base width gates reports : ℕ) (ids : List ℕ)
      (_hKeep : r * r ≤ ids.length) (ports : (RSPTagEdge r × Bool) ↪ Fin width),
      (∀ e b, (ports (e, b)).val = tagWireOrdinal r stride base ids e b) →
      (rspTagEval r width ports).circ.flatten.length ≤ gates →
      (rspTagEval r width ports).outW.length ≤ reports →
      f (tagProgramHeader r stride base width gates reports ++ tup [unary r, tup (ids.map unary)]) =
        rawEvalProgram width gates reports (rspTagEval r width ports) (by exact le_rfl) := by
  obtain ⟨build, hBuild, hb⟩ := tagProgram_polytime
  obtain ⟨assemble, hAssemble, ha⟩ := evalProgram_polytime
  choose field hField hf using (fun i : Fin 8 => tupField_polytime i)
  choose pair hPair hp using (fun i : Fin 2 => tupField_polytime i)
  let payload := fun w => tup [field 6 w, field 7 w]
  let tag := fun w => tup [field 0 w, field 1 w, field 2 w, field 3 w, payload w]
  have hTag : PolyTimeComputable tag := by
    apply tuple_polytime [field 0, field 1, field 2, field 3, payload]
    intro h hh
    simp at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact (hField 6).tup2 (hField 7)
  let prepare := fun w => tup [field 3 w, field 4 w, field 5 w, build (tag w)]
  have hPrepare : PolyTimeComputable prepare := by
    apply tuple_polytime [field 3, field 4, field 5, build ∘ tag]
    intro h hh
    simp at hh
    rcases hh with rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hBuild.comp hTag
  refine ⟨fun w => pair 0 (assemble (prepare w)) ++ pair 1 (assemble (prepare w)),
    ((hPair 0).comp (hAssemble.comp hPrepare)).append ((hPair 1).comp (hAssemble.comp hPrepare)), ?_⟩
  intro r _ stride base width gates reports ids hKeep ports hPorts hGate hReport
  let idsCode := tup (ids.map unary)
  let E := rspTagEval r width ports
  let w := tagProgramHeader r stride base width gates reports ++ tup [unary r, idsCode]
  have hw : w = tup (List.ofFn
      (![unary r, unary stride, unary base, unary width, unary gates, unary reports, unary r, idsCode] : Fin 8 → Str)) := by
    simp [w, tagProgramHeader, tup, List.ofFn_succ, List.append_assoc]
  have ht : tag w = tagRuntimeInput r stride base width (tup [unary r, idsCode]) := by
    simp only [tag, payload, hw, hf]
    rfl
  have hPrep : prepare w = tup [unary width, unary gates, unary reports, E.encode] := by
    have h3 : field 3 w = unary width := by rw [hw, hf]; rfl
    have h4 : field 4 w = unary gates := by rw [hw, hf]; rfl
    have h5 : field 5 w = unary reports := by rw [hw, hf]; rfl
    unfold prepare
    rw [h3, h4, h5, ht, hb r stride base width ids hKeep ports hPorts]
  change pair 0 (assemble (prepare w)) ++ pair 1 (assemble (prepare w)) = _
  rw [hPrep, ha width gates reports E (by exact le_rfl) hGate hReport]
  let q := evalProgram width gates reports E (by exact le_rfl)
  change pair 0 q ++ pair 1 q = _
  have hQ : q = tup (List.ofFn (![gateProgram (NativeEvalProgram.evalWord E (by exact le_rfl)) gates,
      readoutProgram (E.outW.map (Fin.castLEEmb (by exact le_rfl))) reports] : Fin 2 → Str)) := rfl
  rw [hQ, hp, hp]
  rfl

private theorem tagWireOrdinal_log (r stride base width : ℕ) [NeZero r] (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin width)
    (hBank : ∀ i j, (bank (i, j)).val = stride * i.val + base + j.val)
    (e : RSPTagEdge r) (b : Bool) :
    let ids := log.retained.reverse.map RSPRetainedPreparation.attempt
    let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
    (ports (e, b)).val = tagWireOrdinal r stride base ids e b := by
  let p := rspTagPort r (e, b)
  let ids := log.retained.reverse.map RSPRetainedPreparation.attempt
  let keep := rspTagChosenAttempts r log hKeep hb hn
  let i := rspTagVertexOrder r p.1
  have hi : i.val < ids.length := by simpa [ids] using i.isLt.trans_le hKeep
  have hRead : ids.getD i.val 0 = (keep p.1).val := by
    rw [List.getD_eq_getElem _ _ hi]
    change (log.retained.reverse.map RSPRetainedPreparation.attempt)[i.val]'hi = _
    rw [List.getElem_map]
    rfl
  change (bank (keep p.1, p.2.succ)).val = stride * ids.getD i.val 0 + base + (p.2.val + 1)
  rw [hBank, hRead]
  rfl

/-- The same compiler accepts the exact chronological tag message of the
published verifier prefix, with all wires taken from the retained banks. -/
theorem rspTagRawProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (r stride base width gates reports : ℕ) [NeZero r] (log : RSPAttemptLog)
      (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
      (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
      (bank : (Fin log.attempts × Fin 9) ↪ Fin width),
      (∀ i j, (bank (i, j)).val = stride * i.val + base + j.val) →
      let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
      (rspTagEval r width ports).circ.flatten.length ≤ gates →
      (rspTagEval r width ports).outW.length ≤ reports →
      f (tagProgramHeader r stride base width gates reports ++ rspVerifierTagMessage r log) =
        rawEvalProgram width gates reports (rspTagEval r width ports) (by exact le_rfl) := by
  obtain ⟨f, hf, hs⟩ := tagRawProgram_polytime
  refine ⟨f, hf, ?_⟩
  intro r stride base width gates reports _ log hKeep hb hn bank hBank
  dsimp only
  intro hG hR
  let ids := log.retained.reverse.map RSPRetainedPreparation.attempt
  have hLen : r * r ≤ ids.length := by simpa [ids] using hKeep
  have hMsg : rspVerifierTagMessage r log = tup [unary r, tup (ids.map unary)] := by
    simp only [rspVerifierTagMessage, ids, List.map_map, Function.comp_def]
  rw [hMsg]
  exact hs r stride base width gates reports ids hLen _ (tagWireOrdinal_log r stride base width log hKeep hb hn bank hBank) hG hR


end QSampVerif.HNTest.NativeMeasurement
