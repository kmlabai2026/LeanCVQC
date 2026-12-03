import Theorems.Lem_QSampVerif_MBQCCopyDispatch
import Theorems.Lem_QSampVerif_MBQCCopyRoundIndex

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

structure MBQCVerifierCopy where
  layout : MBQCCopyLayout
  choice : MBQCCopyChoice

namespace MBQCVerifierCopy

def parameters (c : MBQCVerifierCopy) : Str := input
  (![c.layout.rows,c.layout.columns,c.layout.firstVertex,c.layout.firstMask,c.layout.firstRound] : Fin 5 → ℕ)

def code (c : MBQCVerifierCopy) : Str := tup [c.parameters,[c.choice.isReal]]

def rounds (c : MBQCVerifierCopy) : ℕ := (brickworkEdges c.layout.rows c.layout.columns).length

theorem orderedRounds_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ plans : List MBQCVerifierCopy, f (tup (plans.map code)) = tup ((plans.map rounds).map unary) := by
  obtain ⟨count,hCount,hc⟩ := brickworkEdgeCount_program
  obtain ⟨config,hConfig,hc₀⟩ := tupField_polytime (0 : Fin 2)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let dims (w : Str) := tup [field 0 (config w),field 1 (config w)]
  have hDims : PolyTimeComputable dims := ((hField 0).comp hConfig).tup2 ((hField 1).comp hConfig)
  let row := selfDelim ∘ count ∘ dims
  have hRow : PolyTimeComputable row := StringTransducers.selfDelim_polytime.comp (hCount.comp hDims)
  obtain ⟨f,hf,hs⟩ := StackMachineComposition.TupleMap.map_polytime hRow
  refine ⟨f,hf,fun plans => ?_⟩
  rw [hs,List.flatMap_map]
  have hCode (p : MBQCVerifierCopy) : row p.code = selfDelim (unary p.rounds) := by
    let a : Fin 5 → ℕ := ![p.layout.rows,p.layout.columns,p.layout.firstVertex,p.layout.firstMask,p.layout.firstRound]
    have hP : config p.code = input a := hc₀ ![p.parameters,[p.choice.isReal]]
    have hA (i : Fin 5) : field i (input a) = unary (a i) := hF i (fun j => unary (a j))
    change selfDelim (count (tup [field 0 (config p.code),field 1 (config p.code)])) = _
    rw [hP,hA 0,hA 1]
    exact congrArg selfDelim (hc ![p.layout.rows,p.layout.columns])
  simp only [hCode]
  simp only [tup,List.map_map,List.flatMap_map,Function.comp_def]

end MBQCVerifierCopy

def mbqcSweepInput (first : ℕ) (copies : List MBQCVerifierCopy) (keys : List Key) (maskTape view : Str)
    (modes : List Str) : Str :=
  tup [unary first,tup (copies.map MBQCVerifierCopy.code),tup (keys.map word),maskTape,view,tup modes]

/-- Dispatch the original full-view message to the active copy of the
shared edge sweep. Empty copies consume no physical round. -/
theorem mbqcSweepNext_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (first : ℕ) (copies : List MBQCVerifierCopy) (keys : List Key) (maskTape : Str)
       (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (modes : List Str)
       (i : Fin copies.length) (edge : BrickworkEdge),
       let sizes := copies.map MBQCVerifierCopy.rounds
       let L := copies[i].layout
       let choice := copies[i].choice
       first ≤ tr.length →
       (mbqcCopyAtRound sizes (tr.length-first)).1 = i.val →
       L.firstRound = first + (sizes.take i.val).sum →
       (brickworkEdges L.rows L.columns)[(mbqcCopyAtRound sizes (tr.length-first)).2]? = some edge →
       L.firstVertex+L.columns*L.rows ≤ keys.length →
       (∀ r < L.rows, ∀ c : ℕ, c+1 < L.columns →
          ∃ h : MBQCCopyLayout.vertexIndex L.rows r c L.firstVertex < modes.length,
            modes[MBQCCopyLayout.vertexIndex L.rows r c L.firstVertex] = List.ofFn (choice.mode r c).bits) →
       f (mbqcSweepInput first copies keys maskTape (V.view x tape tr) modes) =
         (L.replay choice keys maskTape V x tr).edgeMessage edge := by
  obtain ⟨counts,hCounts,hc⟩ := MBQCVerifierCopy.orderedRounds_polytime
  obtain ⟨count,hCount,hct⟩ := verifierTranscriptLength_polytime
  obtain ⟨subtract,hSubtract,hs⟩ := sub (argument (0 : Fin 2)) (argument 1)
  obtain ⟨which,hWhich,hw⟩ := mbqcCopyAtRound_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨emit,hEmit,he⟩ := mbqcCopyNext_polytime
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let elapsed (w : Str) := subtract (tup [count (field 4 w),field 0 w])
  have hElapsed : PolyTimeComputable elapsed := hSubtract.comp ((hCount.comp (hField 4)).tup2 (hField 0))
  let index (w : Str) := pair 0 (which (tup [counts (field 1 w),elapsed w]))
  have hIndex : PolyTimeComputable index := (hPair 0).comp (hWhich.comp ((hCounts.comp (hField 1)).tup2 hElapsed))
  let row (w : Str) := lookup (tup [index w,field 1 w])
  have hRow : PolyTimeComputable row := hLookup.comp (hIndex.tup2 (hField 1))
  let column (j : Fin 2) := pair j ∘ row
  have hColumn (j : Fin 2) : PolyTimeComputable (column j) := (hPair j).comp hRow
  let packet (w : Str) := tup [column 0 w,field 2 w,field 3 w,field 4 w,column 1 w,field 5 w]
  have hPacket : PolyTimeComputable packet := by
    apply tuple_polytime [column 0,field 2,field 3,field 4,column 1,field 5]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hColumn 0
    · exact hField 2
    · exact hField 3
    · exact hField 4
    · exact hColumn 1
    · exact hField 5
  refine ⟨emit ∘ packet,hEmit.comp hPacket,?_⟩
  intro first copies keys maskTape V x tape tr modes i e
  dsimp only
  intro hFirst hIndex' hStart hEdge hKeys hModes
  let sizes := copies.map MBQCVerifierCopy.rounds
  let p := copies[i]
  let L := p.layout
  let view := V.view x tape tr
  let params : Fin 6 → Str := ![unary first,tup (copies.map MBQCVerifierCopy.code),tup (keys.map word),maskTape,view,tup modes]
  let w := tup (List.ofFn params)
  have hF' (j : Fin 6) : field j w = params j := hF j params
  have hElapsedEq : elapsed w = unary (tr.length-first) := by
    dsimp only [elapsed]
    rw [show field 4 w = view from hF' 4,hct V x tape tr,show field 0 w = unary first from hF' 0]
    exact hs ![tr.length,first]
  have hCountsEq : counts (field 1 w) = tup (sizes.map unary) := by
    rw [show field 1 w = tup (copies.map MBQCVerifierCopy.code) from hF' 1,hc]
  have hIndexEq : index w = unary i.val := by
    let j := mbqcCopyAtRound sizes (tr.length-first)
    dsimp only [index]
    rw [hCountsEq,hElapsedEq,hw sizes (tr.length-first)]
    change pair 0 (tup [unary j.1,unary j.2]) = _
    rw [show pair 0 (tup [unary j.1,unary j.2]) = unary j.1 from hP 0 ![unary j.1,unary j.2]]
    exact congrArg unary hIndex'
  have hRowEq : row w = p.code := by
    have hm : i.val < (copies.map MBQCVerifierCopy.code).length := by simpa only [List.length_map] using i.isLt
    dsimp only [row]
    rw [hIndexEq,show field 1 w = tup (copies.map MBQCVerifierCopy.code) from hF' 1,hl _ _ hm,List.getElem_map]
    rfl
  have hCol (j : Fin 2) : column j w = (![p.parameters,[p.choice.isReal]] : Fin 2 → Str) j := by
    change pair j (row w) = _
    rw [hRowEq]
    exact hP j ![p.parameters,[p.choice.isReal]]
  let earlier := (sizes.take i.val).sum
  have hIdx : (mbqcCopyAtRound sizes (tr.length-first)).1 = i.val := hIndex'
  have hOffset : (mbqcCopyAtRound sizes (tr.length-first)).2 = tr.length-first-earlier := by
    simpa only [hIdx,earlier] using mbqcCopyAtRound_offset sizes (tr.length-first)
  have hLe : earlier ≤ tr.length-first := by
    simpa only [hIdx,earlier] using mbqcCopyAtRound_prefix_le sizes (tr.length-first)
  have hStarts : L.firstRound = first + earlier := hStart
  have hBegin : L.firstRound ≤ tr.length := by rw [hStarts]; omega
  have hRelative : (mbqcCopyAtRound sizes (tr.length-first)).2 = tr.length-L.firstRound := by
    rw [hOffset,hStarts,Nat.sub_sub]
  change emit (packet w) = _
  have hp : packet w = L.dispatchInput p.choice keys maskTape view modes := by
    dsimp only [packet]
    rw [hCol 0,hCol 1,hF' 2,hF' 3,hF' 4,hF' 5]
    rfl
  rw [hp]
  exact he L p.choice keys maskTape V x tape tr modes e hBegin (hRelative ▸ hEdge) hKeys hModes

end QSampVerif
