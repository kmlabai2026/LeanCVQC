import Theorems.Lem_QSampVerif_MBQCSweepDispatch
import Theorems.Lem_QSampVerif_MBQCTrapChecks

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

set_option maxHeartbeats 500000 in
/-- Read every copy's original trap flags using the complete clipped transcript.
The replay can be run after the terminal sweep since it reads only edge reports. -/
theorem mbqcTrapSweepChecks_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (first : ℕ) (copies : List MBQCVerifierCopy) (keys : List Key) (maskTape : Str)
      (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (modes : List Str),
      (∀ p ∈ copies, ∀ r < p.layout.rows, ∀ c < p.layout.columns-1,
        ∃ h : MBQCCopyLayout.vertexIndex p.layout.rows r c p.layout.firstVertex < modes.length,
          modes[MBQCCopyLayout.vertexIndex p.layout.rows r c p.layout.firstVertex] = List.ofFn (p.choice.mode r c).bits) →
      (∀ p ∈ copies, p.layout.firstRound+p.rounds ≤ tr.length) →
      f (mbqcSweepInput first copies keys maskTape (V.view x tape tr) modes) =
        copies.map (fun p => (p.layout.replay p.choice keys maskTape V x tr).accepts p.layout.columns) := by
  obtain ⟨check,hCheck,hc⟩ := mbqcTrapChecksView_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose part hPart hP using (fun j : Fin 2 => tupField_polytime j)
  choose data hData hD using (fun j : Fin 6 => tupField_polytime j)
  obtain ⟨rowCount,hRowCount,hr⟩ := tupField_polytime (0 : Fin 5)
  let context (j : Fin 6) := data j ∘ part 0
  have hContext (j : Fin 6) : PolyTimeComputable (context j) := (hData j).comp (hPart 0)
  let current (w : Str) := lookup (tup [part 1 w,context 1 w])
  have hCurrent : PolyTimeComputable current := hLookup.comp ((hPart 1).tup2 (hContext 1))
  let coordinates := part 0 ∘ current
  have hCoordinates : PolyTimeComputable coordinates := (hPart 0).comp hCurrent
  let header (w : Str) := coordinates w ++ tup [context 3 w,context 4 w,context 5 w]
  have hHeader : PolyTimeComputable header := hCoordinates.append (by
    apply tuple_polytime [context 3,context 4,context 5]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl <;> apply hContext)
  let cellPacket (w : Str) := tup [header w,rowCount (coordinates w)]
  have hCellPacket : PolyTimeComputable cellPacket := hHeader.tup2 (hRowCount.comp hCoordinates)
  obtain ⟨stream,hStream,hs⟩ := NativeTemplateStream.indexedRows_polytime (hCheck.comp hCellPacket)
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  obtain ⟨card,hCard,hn⟩ := StackMachineComposition.TupleMap.map_polytime hOne
  let identity := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdentity : PolyTimeComputable identity := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => stream (tup [identity w,card (data 1 w)]),hStream.comp (hIdentity.tup2 (hCard.comp (hData 1))),?_⟩
  intro first copies keys maskTape V x tape tr modes hModes hFinish
  let view := V.view x tape tr
  let a : Fin 6 → Str := ![unary first,tup (copies.map MBQCVerifierCopy.code),tup (keys.map word),maskTape,view,tup modes]
  let w := tup (List.ofFn a)
  have hA (j : Fin 6) : data j w = a j := hD j a
  have hCardEq (xs : List Str) : card (tup xs) = unary xs.length := by
    rw [hn]
    induction xs with
    | nil => rfl
    | cons s xs ih => simp [one,StringTransducers.rewriteBits,unary,List.replicate_succ,ih]
  have hCount : card (data 1 w) = unary copies.length := by
    rw [hA 1]
    change card (tup (copies.map MBQCVerifierCopy.code)) = _
    rw [hCardEq,List.length_map]
  let result (p : MBQCVerifierCopy) := (p.layout.replay p.choice keys maskTape V x tr).accepts p.layout.columns
  let fallback : MBQCVerifierCopy := ⟨⟨0,0,0,0,0⟩,.trap false⟩
  have hCell (i : ℕ) (hi : i < copies.length) : check (cellPacket (tup [w,unary i])) = [result (copies.getD i fallback)] := by
    rw [List.getD_eq_getElem _ _ hi]
    let u := tup [w,unary i]
    let p := copies[i]
    let L := p.layout
    have hU (j : Fin 6) : context j u = a j := by
      change data j (part 0 u) = _
      rw [show part 0 u = w from hP 0 ![w,unary i]]
      exact hA j
    have hCur : current u = p.code := by
      change lookup (tup [part 1 u,context 1 u]) = _
      rw [show part 1 u = unary i from hP 1 ![w,unary i],show context 1 u = tup (copies.map MBQCVerifierCopy.code) from hU 1,
        hl _ _ (by simpa only [List.length_map] using hi),List.getElem_map]
    let coords : Fin 5 → ℕ := ![L.rows,L.columns,L.firstVertex,L.firstMask,L.firstRound]
    have hCoords : coordinates u = input coords := by
      change part 0 (current u) = _
      rw [hCur]
      exact hP 0 ![p.parameters,[p.choice.isReal]]
    have hRows : rowCount (coordinates u) = unary L.rows := by
      rw [hCoords]
      exact hr (fun j => unary (coords j))
    have hPacket : cellPacket u = tup [tup [unary L.rows,unary L.columns,unary L.firstVertex,unary L.firstMask,
        unary L.firstRound,maskTape,view,tup modes],unary L.rows] := by
      dsimp only [cellPacket,header]
      rw [hRows,hCoords,hU 3,hU 4,hU 5]
      change tup [tup [unary L.rows,unary L.columns,unary L.firstVertex,unary L.firstMask,unary L.firstRound] ++
        tup [maskTape,view,tup modes],unary L.rows] = _
      simp only [tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
    have hp : p ∈ copies := List.getElem_mem hi
    have hPast (r : ℕ) (hR : r < L.rows) (c : ℕ) (hC : c < L.columns-1) :
        L.firstRound+brickworkHorizontalRound L.rows r c < tr.length := by
      have hEdge := brickworkHorizontalRound_getElem? hR (show c+1 < L.columns by omega)
      have hSlot := (List.getElem?_eq_some_iff.mp hEdge).1
      have hBound := hFinish p hp
      change L.firstRound + (brickworkEdges L.rows L.columns).length ≤ tr.length at hBound
      omega
    rw [show cellPacket (tup [w,unary i]) = _ from hPacket]
    exact hc L p.choice keys maskTape V x tape tr modes (hModes p hp) hPast
  have hId : identity w = w := by simp [identity,StringTransducers.rewriteBits]
  change stream (tup [identity w,card (data 1 w)]) = copies.map result
  rw [hId,hCount,hs]
  change ((List.range copies.length).flatMap fun i => check (cellPacket (tup [w,unary i]))) = _
  rw [List.flatMap_congr (fun i hi => hCell i (List.mem_range.mp hi))]
  have hSingle (xs : List ℕ) : (xs.flatMap fun i => [result (copies.getD i fallback)]) =
      xs.map (fun i => result (copies.getD i fallback)) := by
    induction xs with
    | nil => rfl
    | cons i tail ih => simp only [List.flatMap_cons,List.singleton_append,List.map_cons,ih]
  rw [hSingle]
  apply List.ext_getElem
  · simp
  · intro i _ hi
    have hFit : i < copies.length := by simpa only [List.length_map] using hi
    rw [List.getElem_map,List.getElem_range,List.getElem_map,List.getD_eq_getElem _ _ hFit]

end QSampVerif
