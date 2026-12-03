import Theorems.Lem_QSampVerif_MBQCSweepDispatch

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

namespace MBQCVerifierCopy

def terminalRounds (p : MBQCVerifierCopy) : ℕ := if 0 < p.layout.columns then p.layout.rows else 0

theorem orderedTerminalRounds_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ plans : List MBQCVerifierCopy, f (tup (plans.map code)) = tup ((plans.map terminalRounds).map unary) := by
  obtain ⟨count,hCount,hc⟩ := ifLt (constant 0) (argument (1 : Fin 2)) (argument 0) (constant 0)
  obtain ⟨config,hConfig,hc₀⟩ := tupField_polytime (0 : Fin 2)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let dims (w : Str) := tup [field 0 (config w),field 1 (config w)]
  have hDims : PolyTimeComputable dims := ((hField 0).comp hConfig).tup2 ((hField 1).comp hConfig)
  let row := selfDelim ∘ count ∘ dims
  have hRow : PolyTimeComputable row := StringTransducers.selfDelim_polytime.comp (hCount.comp hDims)
  obtain ⟨f,hf,hs⟩ := StackMachineComposition.TupleMap.map_polytime hRow
  refine ⟨f,hf,fun plans => ?_⟩
  rw [hs,List.flatMap_map]
  have hCode (p : MBQCVerifierCopy) : row p.code = selfDelim (unary p.terminalRounds) := by
    let a : Fin 5 → ℕ := ![p.layout.rows,p.layout.columns,p.layout.firstVertex,p.layout.firstMask,p.layout.firstRound]
    have hP : config p.code = input a := hc₀ ![p.parameters,[p.choice.isReal]]
    have hA (i : Fin 5) : field i (input a) = unary (a i) := hF i (fun j => unary (a j))
    change selfDelim (count (tup [field 0 (config p.code),field 1 (config p.code)])) = _
    rw [hP,hA 0,hA 1]
    exact congrArg selfDelim (hc ![p.layout.rows,p.layout.columns])
  simp only [hCode]
  simp only [tup,List.map_map,List.flatMap_map,Function.comp_def]

end MBQCVerifierCopy

private theorem chooseFramedCopy_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (words : List Str) (sizes : List ℕ) (r : ℕ) (i : Fin words.length),
      (mbqcCopyAtRound sizes r).1 = i.val →
        f (tup [tup words,tup (sizes.map unary),unary r]) =
          tup [words[i],unary (mbqcCopyAtRound sizes r).2] := by
  obtain ⟨which,hWhich,hw⟩ := mbqcCopyAtRound_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let location (w : Str) := which (tup [field 1 w,field 2 w])
  have hLocation : PolyTimeComputable location := hWhich.comp ((hField 1).tup2 (hField 2))
  let info (j : Fin 2) := pair j ∘ location
  have hInfo (j : Fin 2) : PolyTimeComputable (info j) := (hPair j).comp hLocation
  let active (w : Str) := lookup (tup [info 0 w,field 0 w])
  have hActive : PolyTimeComputable active := hLookup.comp ((hInfo 0).tup2 (hField 0))
  refine ⟨fun w => tup [active w,info 1 w],hActive.tup2 (hInfo 1),?_⟩
  intro words sizes r i hi
  let a : Fin 3 → Str := ![tup words,tup (sizes.map unary),unary r]
  let w := tup (List.ofFn a)
  let q := mbqcCopyAtRound sizes r
  have hF' (j : Fin 3) : field j w = a j := hF j a
  have hLoc : location w = tup [unary q.1,unary q.2] := by
    change which (tup [field 1 w,field 2 w]) = _
    rw [hF' 1,hF' 2]
    exact hw sizes r
  have hI (j : Fin 2) : info j w = (![unary q.1,unary q.2] : Fin 2 → Str) j := by
    change pair j (location w) = _
    rw [hLoc]
    exact hP j ![unary q.1,unary q.2]
  have hRow : active w = words[i] := by
    dsimp only [active]
    rw [show info 0 w = unary q.1 from hI 0,show field 0 w = tup words from hF' 0,show q.1 = i.val from hi,hl _ _ i.isLt]
    rfl
  change tup [active w,info 1 w] = _
  rw [hRow,show info 1 w = unary q.2 from hI 1]

/-- The private replay returns the two-bit public correction followed by
the updated Pauli key, at the correct terminal slot of the common sweep. -/
theorem mbqcTerminalRecord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (first : ℕ) (copies : List MBQCVerifierCopy) (keys : List Key) (maskTape : Str)
      (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (modes : List Str)
      (i : Fin copies.length) (row : ℕ),
      let sizes := copies.map MBQCVerifierCopy.terminalRounds
      let p := copies[i]
      let L := p.layout
      first ≤ tr.length → mbqcCopyAtRound sizes (tr.length-first) = (i.val,row) →
      0 < L.columns → row < L.rows → L.firstRound + p.rounds ≤ first →
      L.firstVertex + L.columns*L.rows ≤ keys.length →
      let k := (L.replay p.choice keys maskTape V x tr).outputKey L.columns row
      f (mbqcSweepInput first copies keys maskTape (V.view x tape tr) modes) =
        List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand k.1 k.2))) ++
          [decide (k.1 = 1),decide (downgradePhase k.1 k.2 = 1)] := by
  obtain ⟨counts,hCounts,hc⟩ := MBQCVerifierCopy.orderedTerminalRounds_polytime
  obtain ⟨clock,hClock,hct⟩ := verifierTranscriptLength_polytime
  obtain ⟨subtract,hSubtract,hs⟩ := sub (argument (0 : Fin 2)) (argument 1)
  obtain ⟨takeOne,hTakeOne,hd⟩ := sub (argument (0 : Fin 1)) (constant 1)
  obtain ⟨select,hSelect,hsel⟩ := chooseFramedCopy_polytime
  obtain ⟨finish,hFinish,hf⟩ := mbqcDowngradeView_polytime
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose config hConfig hC using (fun j : Fin 5 => tupField_polytime j)
  let passed (w : Str) := subtract (tup [clock (field 4 w),field 0 w])
  have hPassed : PolyTimeComputable passed := hSubtract.comp ((hClock.comp (hField 4)).tup2 (hField 0))
  let address (w : Str) := tup [field 1 w,counts (field 1 w),passed w]
  have hAddress : PolyTimeComputable address := by
    apply tuple_polytime [field 1,counts ∘ field 1,passed]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hField 1
    · exact hCounts.comp (hField 1)
    · exact hPassed
  let active := select ∘ address
  have hActive : PolyTimeComputable active := hSelect.comp hAddress
  let copy := pair 0 ∘ active
  let row := pair 1 ∘ active
  have hCopy : PolyTimeComputable copy := (hPair 0).comp hActive
  have hRow : PolyTimeComputable row := (hPair 1).comp hActive
  let number (j : Fin 5) := config j ∘ pair 0 ∘ copy
  have hNumber (j : Fin 5) : PolyTimeComputable (number j) := (hConfig j).comp ((hPair 0).comp hCopy)
  let last := takeOne ∘ selfDelim ∘ number 1
  have hLast : PolyTimeComputable last := hTakeOne.comp (StringTransducers.selfDelim_polytime.comp (hNumber 1))
  let coordinates (w : Str) := tup [number 0 w,row w,last w,number 2 w,number 3 w,number 4 w]
  have hCoordinates : PolyTimeComputable coordinates := by
    apply tuple_polytime [number 0,row,last,number 2,number 3,number 4]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hNumber 0
    · exact hRow
    · exact hLast
    · exact hNumber 2
    · exact hNumber 3
    · exact hNumber 4
  let packet (w : Str) := tup [coordinates w,field 2 w,field 3 w,field 4 w,pair 1 (copy w)]
  have hPacket : PolyTimeComputable packet := by
    apply tuple_polytime [coordinates,field 2,field 3,field 4,pair 1 ∘ copy]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hCoordinates
    · exact hField 2
    · exact hField 3
    · exact hField 4
    · exact (hPair 1).comp hCopy
  refine ⟨finish ∘ packet,hFinish.comp hPacket,?_⟩
  intro first copies keys maskTape V x tape tr modes i r sizes p L hFirst hWhere hCols hR hDone hKeys k
  let view := V.view x tape tr
  let a : Fin 6 → Str := ![unary first,tup (copies.map MBQCVerifierCopy.code),tup (keys.map word),maskTape,view,tup modes]
  let w := tup (List.ofFn a)
  have hF' (j : Fin 6) : field j w = a j := hF j a
  have hPass : passed w = unary (tr.length-first) := by
    change subtract (tup [clock (field 4 w),field 0 w]) = _
    rw [show field 4 w = view from hF' 4,hct V x tape tr,hF' 0]
    exact hs ![tr.length,first]
  have hActiveEq : active w = tup [p.code,unary r] := by
    let words := copies.map MBQCVerifierCopy.code
    have hI : i.val < words.length := by simpa only [words,List.length_map] using i.isLt
    have hIdx : (mbqcCopyAtRound sizes (tr.length-first)).1 = (⟨i.val,hI⟩ : Fin words.length).val := congrArg Prod.fst hWhere
    change select (tup [field 1 w,counts (field 1 w),passed w]) = _
    rw [show field 1 w = tup words from hF' 1,hc copies,hPass,hsel words sizes (tr.length-first) ⟨i.val,hI⟩ hIdx]
    rw [congrArg Prod.snd hWhere]
    change tup [words[i.val],unary r] = tup [p.code,unary r]
    unfold words
    rw [List.getElem_map]
    rfl
  have hCopyEq : copy w = p.code := by
    change pair 0 (active w) = _
    rw [hActiveEq]
    exact hP 0 ![p.code,unary r]
  have hRowEq : row w = unary r := by
    change pair 1 (active w) = _
    rw [hActiveEq]
    exact hP 1 ![p.code,unary r]
  have hChoice : pair 1 (copy w) = [p.choice.isReal] := by
    rw [hCopyEq]
    exact hP 1 ![p.parameters,[p.choice.isReal]]
  let params : Fin 5 → ℕ := ![L.rows,L.columns,L.firstVertex,L.firstMask,L.firstRound]
  have hNum (j : Fin 5) : number j w = unary (params j) := by
    change config j (pair 0 (copy w)) = _
    rw [hCopyEq,show pair 0 p.code = p.parameters from hP 0 ![p.parameters,[p.choice.isReal]]]
    exact hC j (fun i => unary (params i))
  have hLastEq : last w = unary (L.columns-1) := by
    change takeOne (selfDelim (number 1 w)) = _
    rw [show number 1 w = unary L.columns from hNum 1]
    simpa only [input,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      hd (fun _ : Fin 1 => L.columns)
  have hCoord : coordinates w = input (![L.rows,r,L.columns-1,L.firstVertex,L.firstMask,L.firstRound] : Fin 6 → ℕ) := by
    dsimp only [coordinates]
    rw [hNum 0,hRowEq,hLastEq,hNum 2,hNum 3,hNum 4]
    rfl
  have hPast (j : ℕ) (hj : j < L.rows) (b : ℕ) (hb : b < L.columns-1) :
      L.firstRound + brickworkHorizontalRound L.rows j b < tr.length := by
    have hFit := brickworkHorizontalRound_getElem? hj (show b+1 < L.columns by omega)
    obtain ⟨hBefore,_⟩ := List.getElem?_eq_some_iff.mp hFit
    change L.firstRound + (brickworkEdges L.rows L.columns).length ≤ first at hDone
    omega
  change finish (packet w) = _
  have hPacketEq : packet w = L.runtimeInput p.choice keys maskTape view r (L.columns-1) := by
    dsimp only [packet]
    rw [hCoord,hF' 2,hF' 3,hF' 4,hChoice]
    rfl
  rw [hPacketEq]
  exact hf L p.choice keys maskTape V x tape tr r hCols hR hKeys hPast

end QSampVerif
