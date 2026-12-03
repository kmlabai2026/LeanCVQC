import Theorems.Lem_QSampVerif_RSPRetainedRouting
import Theorems.Lem_QSampVerif_RSPTagProgram

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeProgramEncoding NativeEvalProgram
open HonestSourceEval UnaryTupleArithmetic

private def rspRouteHeader (stride base width targetBase : ℕ) (ids : List ℕ) : Str :=
  tup [unary stride, unary base, unary width, unary targetBase, tup (ids.map unary)]

private def routeRowBytes (width source target : ℕ) : Str :=
  gateBytes width 4 source target ++ gateBytes width 4 target source ++ gateBytes width 4 source target

/-- The tape machine emits one SWAP as three native directed CNOT records,
using the literal indexed attempt field and the affine public output index. -/
theorem rspRetainedRouteRow_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (stride base width targetBase : ℕ) (ids : List ℕ) (i : ℕ) (hi : i < ids.length),
        f (tup [rspRouteHeader stride base width targetBase ids, unary i]) =
          routeRowBytes width (stride * ids[i]'hi + base) (targetBase + i) := by
  obtain ⟨lookup, hLookup, hL⟩ := attemptField_polytime
  obtain ⟨bytes, hBytes, hB⟩ := gateBytes_polytime
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hf using (fun j : Fin 5 => tupField_polytime j)
  let header := pair 0
  let index := pair 1
  let stride := field 0 ∘ header
  let base := field 1 ∘ header
  let width := field 2 ∘ header
  let targetBase := field 3 ∘ header
  let ids := field 4 ∘ header
  let attempt (s : Str) := lookup (tup [index s, ids s])
  have hAttempt : PolyTimeComputable attempt := hLookup.comp ((hPair 1).tup2 ((hField 4).comp (hPair 0)))
  obtain ⟨affine, hAffine, hA⟩ : HasProgram (fun a : Fin 3 → ℕ => a 0 * a 1 + a 2) :=
    add (mul (argument 0) (argument 1)) (argument 2)
  obtain ⟨plus, hPlus, hP⟩ : HasProgram (fun a : Fin 2 → ℕ => a 0 + a 1) :=
    add (argument 0) (argument 1)
  let args := fun s => tup [stride s, attempt s, base s]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [stride, attempt, base]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact (hField 0).comp (hPair 0)
    · exact hAttempt
    · exact (hField 1).comp (hPair 0)
  let src := affine ∘ args
  let dst := plus ∘ (fun s => tup [targetBase s, index s])
  have hFrom : PolyTimeComputable src := hAffine.comp hArgs
  have hTo : PolyTimeComputable dst := hPlus.comp (((hField 3).comp (hPair 0)).tup2 (hPair 1))
  let op := StringTransducers.rewriteBits (unary 4) [] (fun _ => [])
  have hOp : PolyTimeComputable op := StringTransducers.rewriteBits_polytime ..
  let cnot (source target : Str → Str) (s : Str) := bytes (tup [width s, tup [op s, source s, target s]])
  have hCnot (source target : Str → Str) (hSrc : PolyTimeComputable source) (hTgt : PolyTimeComputable target) :
      PolyTimeComputable (cnot source target) := by
    have hRec : PolyTimeComputable (fun s => tup [op s, source s, target s]) := by
      apply tuple_polytime [op, source, target]
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact hOp
      · exact hSrc
      · exact hTgt
    exact hBytes.comp (((hField 2).comp (hPair 0)).tup2 hRec)
  refine ⟨fun s => cnot src dst s ++ cnot dst src s ++ cnot src dst s,
    ((hCnot src dst hFrom hTo).append (hCnot dst src hTo hFrom)).append (hCnot src dst hFrom hTo), ?_⟩
  intro s b w t rows i hi
  let x := tup [rspRouteHeader s b w t rows, unary i]
  have hHead : header x = rspRouteHeader s b w t rows := hp _
    ![rspRouteHeader s b w t rows, unary i]
  have hIndex : index x = unary i := hp _ ![rspRouteHeader s b w t rows, unary i]
  have hField' (j : Fin 5) : field j (header x) =
      (![unary s, unary b, unary w, unary t, tup (rows.map unary)] : Fin 5 → Str) j := by
    rw [hHead]
    exact hf j ![unary s, unary b, unary w, unary t, tup (rows.map unary)]
  have hSource : src x = unary (s * rows[i]'hi + b) := by
    have hVal : attempt x = unary (rows[i]'hi) := by
      unfold attempt ids
      rw [hIndex, Function.comp_apply, hField' 4]
      exact hL i rows hi
    change affine (tup [field 0 (header x), attempt x, field 1 (header x)]) = _
    rw [hField' 0, hField' 1, hVal]
    exact hA ![s, rows[i]'hi, b]
  have hTarget : dst x = unary (t + i) := by
    change plus (tup [field 3 (header x), index x]) = _
    rw [hField' 3, hIndex]
    exact hP ![t, i]
  have hWidth : width x = unary w := hField' 2
  have hOpcode : op x = unary 4 := by simp [op, StringTransducers.rewriteBits]
  change cnot src dst x ++ cnot dst src x ++ cnot src dst x = _
  unfold cnot routeRowBytes
  rw [hSource, hTarget, hWidth, hOpcode]
  let left := s * rows[i]'hi + b
  let right := t + i
  change bytes (tup [unary w, SourceGateRecords.record 4 left right]) ++
    bytes (tup [unary w, SourceGateRecords.record 4 right left]) ++
      bytes (tup [unary w, SourceGateRecords.record 4 left right]) = _
  have hLR := hB w 4 left right
  have hRL := hB w 4 right left
  change bytes (tup [unary w, SourceGateRecords.record 4 left right]) = _ at hLR
  change bytes (tup [unary w, SourceGateRecords.record 4 right left]) = _ at hRL
  rw [hLR, hRL]

private theorem native_embed_refl {n : ℕ} (g : Instr n) : Steane.embedInstr (Fin.castLEEmb le_rfl) g = g := by
  cases g <;> rfl

private theorem gateProgram_record_stream {n : ℕ} (word : List (Instr n)) :
    gateProgram word word.length = word.flatMap (fun g => List.ofFn (NativeProgramCode.record (some g))) := by
  rw [gateProgram_eq _ _ le_rfl, Nat.sub_self]
  simp [RepeatEmitter.repeatPayload]

private theorem gateProgram_exact_append {n : ℕ} (gates route : List (Instr n)) :
    gateProgram (gates ++ route) (gates.length + route.length) =
      gateProgram gates gates.length ++ gateProgram route route.length := by
  rw [← List.length_append, gateProgram_record_stream, gateProgram_record_stream, gateProgram_record_stream,
    List.flatMap_append]

private theorem retainedRouteWord_length {I : Type} {n : ℕ} (source output : I ↪ Fin n)
    (hOut : ∀ i j, source i ≠ output j) (xs : List I) :
    (retainedRouteWord source output hOut xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    change ((brickworkSwap (source i) (output i) (hOut i i)) ++ retainedRouteWord source output hOut is).length = _
    rw [List.length_append, ih]
    simp only [brickworkSwap, List.length_cons, List.length_nil]
    omega

private theorem routedRow_bytes {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    (brickworkSwap a b h).flatMap (fun g => List.ofFn (NativeProgramCode.record (some g))) =
      routeRowBytes n a.val b.val := by
  have hCnot (i j : Fin n) (hij : i ≠ j) :
      List.ofFn (NativeProgramCode.record (some (.cnot i j hij))) = gateBytes n 4 i.val j.val := by
    simpa only [native_embed_refl] using gate_code (Nat.le_refl n) (.cnot i j hij)
  simp only [brickworkSwap, List.flatMap_cons, List.flatMap_nil, List.append_nil, hCnot, routeRowBytes, List.append_assoc]

/-- Emit the exact contiguous added native gate bank in chronological
order. The target layout is a consecutive public block of vertices. -/
theorem rspRetainedRouteRows_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (r : ℕ) [NeZero r] (stride base width targetBase : ℕ) (ids : List ℕ) (hKeep : r * r ≤ ids.length)
        (source output : RSPTagVertex r ↪ Fin width) (hOut : ∀ i j, source i ≠ output j),
        (∀ v, (source v).val = stride * ids[(rspTagVertexOrder r v).val]'((rspTagVertexOrder r v).isLt.trans_le hKeep) + base) →
        (∀ v, (output v).val = targetBase + (rspTagVertexOrder r v).val) →
        f (tup [rspRouteHeader stride base width targetBase ids, unary (r * r)]) =
          gateProgram (retainedRouteWord source output hOut (rspChronologicalVertices r)) (3 * (r * r)) := by
  obtain ⟨row, hRow, hR⟩ := rspRetainedRouteRow_polytime
  obtain ⟨emit, hEmit, hE⟩ := NativeTemplateStream.indexedRows_polytime hRow
  refine ⟨emit, hEmit, ?_⟩
  intro r _ stride base width targetBase ids hKeep source output hOut hSrc hTgt
  let w := rspRouteHeader stride base width targetBase ids
  let swapped := retainedRouteWord source output hOut (rspChronologicalVertices r)
  have hLen : swapped.length = 3 * (r * r) := by
    rw [retainedRouteWord_length]
    simp only [rspChronologicalVertices, List.length_map, List.length_finRange]
  change emit (tup [w, unary (r * r)]) = gateProgram swapped (3 * (r * r))
  rw [← hLen, gateProgram_record_stream, hE, ← TicketRows.finRange_values]
  simp only [swapped, retainedRouteWord, rspChronologicalVertices, List.flatMap_map, List.flatMap_assoc]
  apply congrArg (fun fn => (List.finRange (r * r)).flatMap fn)
  funext i
  let v := (rspTagVertexOrder r).symm i
  have hIdx : rspTagVertexOrder r v = i := (rspTagVertexOrder r).apply_symm_apply i
  have hFrom := hSrc v
  have hTo := hTgt v
  rw [hIdx] at hFrom hTo
  rw [hR stride base width targetBase ids i.val (i.isLt.trans_le hKeep), routedRow_bytes]
  change routeRowBytes width _ _ = routeRowBytes width (source v).val (output v).val
  rw [hFrom, hTo]


/-- Routed geometry with the literal two-field retained-attempt packet. -/
def rspRoutedTagCompilerInput (r stride base width targetBase : ℕ) (message : Str) : Str :=
  tup [unary r, unary stride, unary base, unary width, unary targetBase, message]

/-- The native Eval description of the tag circuit and the appended route. -/
def rspRoutedTagEval {r : ℕ} [NeZero r] {N n : ℕ} (bank : (Fin N × Fin 9) ↪ Fin n)
    (keep : RSPTagVertex r ↪ Fin N) (out : RSPTagVertex r ↪ Fin n) (hOut : ∀ p v, bank p ≠ out v) : EvalCircuit :=
  let E := rspTagRoutedStep bank keep out hOut
  ⟨n, E.circ, E.outW⟩

private theorem flatten_route_layers {n : ℕ} (word : List (Instr n)) :
    (singletonLayers [word]).flatten = word := by
  change ((word ++ []).map fun g => [g]).flatten = word
  simp only [List.append_nil]
  induction word with
  | nil => rfl
  | cons g gs ih => simp [ih]

private theorem actual_route_gates {r : ℕ} [NeZero r] {N n : ℕ} (bank : (Fin N × Fin 9) ↪ Fin n)
    (keep : RSPTagVertex r ↪ Fin N) (out : RSPTagVertex r ↪ Fin n) (hOut : ∀ p v, bank p ≠ out v) :
    let ports := rspTagIncidenceWire r bank keep
    let route := retainedRouteWord (rspRetainedComputationPorts bank keep) out
      (fun i j => hOut (keep i, 0) j) (rspChronologicalVertices r)
    gateProgram (evalWord (rspRoutedTagEval bank keep out hOut) (by exact le_rfl)) (8 * r ^ 2 + 3 * (r * r)) =
      gateProgram (evalWord (rspTagEval r n ports) (by exact le_rfl)) (8 * r ^ 2) ++ gateProgram route (3 * (r * r)) := by
  let ports := rspTagIncidenceWire r bank keep
  let bell : List (Instr n) := (rspTagEval r n ports).circ.flatten
  let src := rspRetainedComputationPorts bank keep
  let apart (i j : RSPTagVertex r) : src i ≠ out j := hOut (keep i, 0) j
  let route := retainedRouteWord src out apart (rspChronologicalVertices r)
  let layers : Layered n := (rspRoutedTagEval bank keep out hOut).circ
  let word : List (Instr n) := evalWord (rspRoutedTagEval bank keep out hOut) (by exact Nat.le_refl n)
  have hBell : bell.length = 8 * r ^ 2 := rspTagEval_gateLength ports
  have hRoute : route.length = 3 * (r * r) := (retainedRouteWord_length src out apart _).trans (by
    simp only [rspChronologicalVertices, List.length_map, List.length_finRange]
    )
  have hMap (xs : List (Instr n)) : xs.map (Steane.embedInstr (Fin.castLEEmb le_rfl)) = xs := by
    rw [show Steane.embedInstr (Fin.castLEEmb (by exact le_rfl : n ≤ n)) = id from funext native_embed_refl, List.map_id]
  have hWord : word = bell ++ route := by
    change layers.flatten.map (Steane.embedInstr (Fin.castLEEmb le_rfl)) = _
    rw [hMap layers.flatten]
    change ((rspTagNativeStep r ports).circ ++ singletonLayers [route]).flatten = bell ++ route
    rw [List.flatten_append, flatten_route_layers]
    rfl
  change gateProgram word (8 * r ^ 2 + 3 * (r * r)) =
    gateProgram (List.map (Steane.embedInstr (Fin.castLEEmb le_rfl)) bell) (8 * r ^ 2) ++ gateProgram route (3 * (r * r))
  rw [hWord, hMap, ← hBell, ← hRoute, gateProgram_exact_append]

/-- Assemble exact Bell and routing gate banks and the original Bell report
bank, without inspecting encrypted report contents. -/
theorem rspRoutedTagRawProgram_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (r : ℕ) [NeZero r] (stride base width targetBase N : ℕ) (ids : List ℕ) (hKeep : r * r ≤ ids.length)
        (bank : (Fin N × Fin 9) ↪ Fin width) (keep : RSPTagVertex r ↪ Fin N)
        (output : RSPTagVertex r ↪ Fin width) (hOut : ∀ p v, bank p ≠ output v),
        (∀ v, (keep v).val = ids[(rspTagVertexOrder r v).val]'((rspTagVertexOrder r v).isLt.trans_le hKeep)) →
        (∀ i j, (bank (i, j)).val = stride * i.val + base + j.val) →
        (∀ v, (output v).val = targetBase + (rspTagVertexOrder r v).val) →
        f (rspRoutedTagCompilerInput r stride base width targetBase (tup [unary r, tup (ids.map unary)])) =
          rawEvalProgram width (8 * r ^ 2 + 3 * (r * r)) (8 * r ^ 2) (rspRoutedTagEval bank keep output hOut)
            (by exact le_rfl) := by
  obtain ⟨bell, hBell, hB⟩ := tagProgram_polytime
  obtain ⟨blocks, hBlocks, hBl⟩ := evalProgram_polytime
  obtain ⟨route, hRoute, hR⟩ := rspRetainedRouteRows_polytime
  choose field hField hf using (fun i : Fin 6 => tupField_polytime i)
  choose pair hPair hp using (fun i : Fin 2 => tupField_polytime i)
  obtain ⟨count, hCount, hC⟩ : HasProgram (fun a : Fin 1 → ℕ => a 0 * a 0) := mul (argument 0) (argument 0)
  obtain ⟨bellCount, hBellCount, hBC⟩ : HasProgram (fun a : Fin 1 → ℕ => 8 * (a 0 * a 0)) :=
    mul (constant 8) (mul (argument 0) (argument 0))
  let side := fun x => tup [field 0 x]
  have hSide : PolyTimeComputable side :=
    by simpa [side, tup, Function.comp_def] using (StringTransducers.selfDelim_polytime.comp (hField 0))
  let vertices := count ∘ side
  let slots := bellCount ∘ side
  let oldInput := fun x => tup [field 0 x, field 1 x, field 2 x, field 3 x, field 5 x]
  have hOldInput : PolyTimeComputable oldInput := by
    apply tuple_polytime [field 0, field 1, field 2, field 3, field 5]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact hField _
  let buildInput := fun x => tup [field 3 x, slots x, slots x, bell (oldInput x)]
  have hBuildInput : PolyTimeComputable buildInput := by
    apply tuple_polytime [field 3, slots, slots, bell ∘ oldInput]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hField 3
    · exact hBellCount.comp hSide
    · exact hBellCount.comp hSide
    · exact hBell.comp hOldInput
  let routes := fun x => tup [field 1 x, field 2 x, field 3 x, field 4 x, pair 1 (field 5 x)]
  have hRoutes : PolyTimeComputable routes := by
    apply tuple_polytime [field 1, field 2, field 3, field 4, pair 1 ∘ field 5]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact (hPair 1).comp (hField 5)
  let swaps := fun x => route (tup [routes x, vertices x])
  have hSwaps : PolyTimeComputable swaps := hRoute.comp (hRoutes.tup2 (hCount.comp hSide))
  let old := blocks ∘ buildInput
  have hOld : PolyTimeComputable old := hBlocks.comp hBuildInput
  refine ⟨fun x => pair 0 (old x) ++ swaps x ++ pair 1 (old x),
    (((hPair 0).comp hOld).append hSwaps).append ((hPair 1).comp hOld), ?_⟩
  intro r _ stride base width targetBase N ids hKeep bank keep output hOut hKeepIndex hBank hOutput
  let tape := tup [unary r, tup (ids.map unary)]
  let w := rspRoutedTagCompilerInput r stride base width targetBase tape
  let ports := rspTagIncidenceWire r bank keep
  let E := rspTagEval r width ports
  let source := rspRetainedComputationPorts bank keep
  let disjoint (i j : RSPTagVertex r) : source i ≠ output j := hOut (keep i, 0) j
  let word := retainedRouteWord source output disjoint (rspChronologicalVertices r)
  let h := Nat.le_refl width
  let K := r * r
  let tagSlots := 8 * r ^ 2
  have hF (i : Fin 6) : field i w = (![unary r, unary stride, unary base, unary width, unary targetBase, tape] : Fin 6 → Str) i :=
    hf i ![unary r, unary stride, unary base, unary width, unary targetBase, tape]
  have hK : vertices w = unary K := by
    change count (tup [field 0 w]) = _
    rw [hF 0]
    exact hC (fun _ => r)
  have hS : slots w = unary tagSlots := by
    change bellCount (tup [field 0 w]) = _
    rw [hF 0]
    change bellCount (input (fun _ : Fin 1 => r)) = _
    simpa only [tagSlots, pow_two] using hBC (fun _ => r)
  have hPorts (e : RSPTagEdge r) (b : Bool) : (ports (e, b)).val = tagWireOrdinal r stride base ids e b := by
    let p := rspTagPort r (e, b)
    change (bank (keep p.1, p.2.succ)).val = _
    rw [hBank, hKeepIndex]
    have hGet : ids.getD (rspTagVertexOrder r p.1).val 0 =
        ids[(rspTagVertexOrder r p.1).val]'((rspTagVertexOrder r p.1).isLt.trans_le hKeep) :=
      List.getD_eq_getElem _ _ _
    change _ = stride * ids.getD (rspTagVertexOrder r p.1).val 0 + base + (p.2.val + 1)
    rw [hGet]
    rfl
  have hBellLen : E.circ.flatten.length = tagSlots := rspTagEval_gateLength ports
  have hReportLen : E.outW.length = tagSlots := rspTagNativeStep_report_length r ports
  have hBuild : buildInput w = tup [unary width, unary tagSlots, unary tagSlots, E.encode] := by
    have hOld : oldInput w = tagRuntimeInput r stride base width tape := by
      unfold oldInput
      rw [hF 0, hF 1, hF 2, hF 3, hF 5]
      rfl
    unfold buildInput
    rw [hF 3, hS, hOld, hB r stride base width ids hKeep ports hPorts]
    rfl
  have hTagOut : old w = evalProgram width tagSlots tagSlots E h := by
    change blocks (buildInput w) = _
    rw [hBuild, hBl width tagSlots tagSlots E h hBellLen.le hReportLen.le]
  have hSwapOut : swaps w = gateProgram word (3 * K) := by
    have hRouteHeader : routes w = rspRouteHeader stride base width targetBase ids := by
      unfold routes
      rw [hF 1, hF 2, hF 3, hF 4, hF 5]
      have hIds : pair 1 tape = tup (ids.map unary) := hp 1 ![unary r, tup (ids.map unary)]
      exact congrArg (fun field => tup [unary stride, unary base, unary width, unary targetBase, field]) hIds
    unfold swaps
    rw [hRouteHeader, hK]
    apply hR r stride base width targetBase ids hKeep source output disjoint _ hOutput
    intro v
    change (bank (keep v, 0)).val = _
    rw [hBank, hKeepIndex, Fin.val_zero, Nat.add_zero]
  let gate := gateProgram (evalWord E h) tagSlots
  let report := readoutProgram (E.outW.map (Fin.castLEEmb h)) tagSlots
  have hOldP : old w = tup (List.ofFn (![gate, report] : Fin 2 → Str)) := hTagOut
  change pair 0 (old w) ++ swaps w ++ pair 1 (old w) = _
  rw [hOldP, hp 0, hp 1, hSwapOut]
  change gate ++ gateProgram word (3 * K) ++ report =
    gateProgram (evalWord (rspRoutedTagEval bank keep output hOut) h) (tagSlots + 3 * K) ++ report
  exact congrArg (fun gates : Str => gates ++ report) (actual_route_gates bank keep output hOut).symm

/-- The routed compiler consumes the actual verifier packet, with its retained
addresses taken directly from the original private chronological log. -/
theorem rspRoutedTagRawProgram_log_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (r : ℕ) [NeZero r] (stride base width targetBase : ℕ) (log : RSPAttemptLog)
        (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
        (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
        (bank : (Fin log.attempts × Fin 9) ↪ Fin width)
        (output : RSPTagVertex r ↪ Fin width) (hOut : ∀ p v, bank p ≠ output v),
        (∀ i j, (bank (i, j)).val = stride * i.val + base + j.val) →
        (∀ v, (output v).val = targetBase + (rspTagVertexOrder r v).val) →
        let keep := rspTagChosenAttempts r log hKeep hb hn
        f (rspRoutedTagCompilerInput r stride base width targetBase (rspVerifierTagMessage r log)) =
          rawEvalProgram width (8 * r ^ 2 + 3 * (r * r)) (8 * r ^ 2) (rspRoutedTagEval bank keep output hOut)
            (by exact le_rfl) := by
  obtain ⟨f, hf, hF⟩ := rspRoutedTagRawProgram_polytime
  refine ⟨f, hf, ?_⟩
  intro r _ stride base width targetBase log hk hb hn bank output hOut hBank hTarget
  let ids := log.retained.reverse.map RSPRetainedPreparation.attempt
  let keep := rspTagChosenAttempts r log hk hb hn
  have hLen : r * r ≤ ids.length := by simpa only [ids, List.length_map, List.length_reverse] using hk
  have hIdx (v : RSPTagVertex r) : (keep v).val =
      ids[(rspTagVertexOrder r v).val]'((rspTagVertexOrder r v).isLt.trans_le hLen) := by
    change (keptAtTagVertex r log hk v).attempt =
      (log.retained.reverse.map RSPRetainedPreparation.attempt)[(rspTagVertexOrder r v).val]
    rw [List.getElem_map]
    rfl
  have hMessage : rspVerifierTagMessage r log = tup [unary r, tup (ids.map unary)] := by
    simp only [rspVerifierTagMessage, ids, List.map_map, Function.comp_def]
  dsimp only
  rw [hMessage]
  exact hF r stride base width targetBase log.attempts ids hLen bank keep output hOut hIdx hBank hTarget

end QSampVerif.HNTest.NativeMeasurement
