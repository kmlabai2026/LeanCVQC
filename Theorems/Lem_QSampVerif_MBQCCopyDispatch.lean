import Theorems.Lem_QSampVerif_MBQCVerifierCommands

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

def MBQCCopyLayout.dispatchInput (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key)
    (maskTape view : Str) (modes : List Str) : Str :=
  tup [input (![L.rows,L.columns,L.firstVertex,L.firstMask,L.firstRound] : Fin 5 → ℕ),
    tup (keys.map word),maskTape,view,[choice.isReal],tup modes]

def MBQCCopyReplay.edgeMessage (B : MBQCCopyReplay) : BrickworkEdge → Str
  | .vertical .. => []
  | .horizontal row col => List.ofFn (phaseBits (B.horizontalMessage row col))

/-- Dispatch the actual next message of a copy from the public round count
and the original verifier view. Its exact earlier-report bounds follow
from the ordered graph schedule. -/
theorem mbqcCopyNext_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key) (maskTape : Str)
      (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (modes : List Str) (e : BrickworkEdge),
      L.firstRound ≤ tr.length →
      (brickworkEdges L.rows L.columns)[tr.length-L.firstRound]? = some e →
      L.firstVertex + L.columns*L.rows ≤ keys.length →
      (∀ r < L.rows, ∀ c : ℕ, c+1 < L.columns →
        ∃ h : MBQCCopyLayout.vertexIndex L.rows r c L.firstVertex < modes.length,
          modes[MBQCCopyLayout.vertexIndex L.rows r c L.firstVertex] = List.ofFn (choice.mode r c).bits) →
      f (L.dispatchInput choice keys maskTape (V.view x tape tr) modes) =
        (L.replay choice keys maskTape V x tr).edgeMessage e := by
  obtain ⟨count,hCount,hct⟩ := verifierTranscriptLength_polytime
  obtain ⟨sub,hSub,hs⟩ := UnaryTupleArithmetic.sub (argument (0 : Fin 2)) (argument 1)
  obtain ⟨edge,hEdge,he⟩ := brickworkEdgeAt_polytime
  obtain ⟨emit,hEmit,hv⟩ := mbqcHorizontalMessageView_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  choose config hConfig hC using (fun j : Fin 5 => tupField_polytime j)
  choose site hSite hS using (fun j : Fin 3 => tupField_polytime j)
  let number (j : Fin 5) := config j ∘ field 0
  have hNumber (j : Fin 5) : PolyTimeComputable (number j) := (hConfig j).comp (hField 0)
  let round (w : Str) := sub (tup [count (field 3 w),number 4 w])
  have hRound : PolyTimeComputable round := hSub.comp ((hCount.comp (hField 3)).tup2 (hNumber 4))
  let params (w : Str) := tup [number 0 w,number 1 w,round w]
  have hParams : PolyTimeComputable params := by
    apply tuple_polytime [number 0,number 1,round]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hNumber 0
    · exact hNumber 1
    · exact hRound
  let piece (j : Fin 3) := site j ∘ edge ∘ params
  have hPiece (j : Fin 3) : PolyTimeComputable (piece j) := (hSite j).comp (hEdge.comp hParams)
  let coordinate (w : Str) := tup [number 0 w,piece 1 w,piece 2 w,number 2 w,number 3 w,number 4 w]
  have hCoordinate : PolyTimeComputable coordinate := by
    apply tuple_polytime [number 0,piece 1,piece 2,number 2,number 3,number 4]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hNumber 0
    · exact hPiece 1
    · exact hPiece 2
    · exact hNumber 2
    · exact hNumber 3
    · exact hNumber 4
  let live (w : Str) := tup [coordinate w,field 1 w,field 2 w,field 3 w,field 4 w]
  have hLive : PolyTimeComputable live := by
    apply tuple_polytime [coordinate,field 1,field 2,field 3,field 4]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hCoordinate
    · exact hField 1
    · exact hField 2
    · exact hField 3
    · exact hField 4
  let command (w : Str) := emit (tup [live w,field 5 w])
  have hCommand : PolyTimeComputable command := hEmit.comp (hLive.tup2 (hField 5))
  let options (w : Str) := selfDelim [] ++ selfDelim (command w)
  have hOptions : PolyTimeComputable options := (StringTransducers.prepend_polytime _).comp
    (StringTransducers.selfDelim_polytime.comp hCommand)
  let chooseEdge := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
  have hChooseEdge : PolyTimeComputable chooseEdge := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => lookup (tup [chooseEdge (piece 0 w),options w]),
    hLookup.comp ((hChooseEdge.comp (hPiece 0)).tup2 hOptions),?_⟩
  intro L choice keys maskTape V x tape tr modes e hStart hAt hK hModes
  let B := L.replay choice keys maskTape V x tr
  let a : Fin 5 → ℕ := ![L.rows,L.columns,L.firstVertex,L.firstMask,L.firstRound]
  let f : Fin 6 → Str := ![input a,tup (keys.map word),maskTape,V.view x tape tr,[choice.isReal],tup modes]
  let w := tup (List.ofFn f)
  let i := tr.length-L.firstRound
  have hF' (j : Fin 6) : field j w = f j := hF j f
  have hN (j : Fin 5) : number j w = unary (a j) := by
    change config j (field 0 w) = _
    rw [show field 0 w = input a from hF' 0]
    exact hC j (fun k => unary (a k))
  have hRoundEq : round w = unary i := by
    change sub (tup [count (field 3 w),number 4 w]) = _
    rw [show field 3 w = V.view x tape tr from hF' 3,hct V x tape tr,hN 4]
    exact hs ![tr.length,L.firstRound]
  have hParamsEq : params w = tup [unary L.rows,unary L.columns,unary i] := by
    dsimp only [params]
    rw [hN 0,hN 1,hRoundEq]
    rfl
  obtain ⟨hi,hiEq⟩ := List.getElem?_eq_some_iff.mp hAt
  have hEdgeEq : edge (params w) = e.encode := by
    rw [hParamsEq,he _ _ _ hi,hiEq]
  have hPieceEq (j : Fin 3) : piece j w = site j e.encode := by
    change site j (edge (params w)) = _
    rw [hEdgeEq]
  have hFits : e.inGrid L.rows L.columns := by
    apply brickworkEdges_inGrid
    rw [← hiEq]
    exact List.getElem_mem hi
  have hOptionsEq : options w = tup [[],command w] := by simp [options,tup]
  change lookup (tup [chooseEdge (piece 0 w),options w]) = B.edgeMessage e
  rw [hOptionsEq,hPieceEq]
  cases e with
  | vertical r c =>
    rw [show site 0 (BrickworkEdge.vertical r c).encode = [false] from hS 0 ![[false],unary r,unary c]]
    change lookup (tup [unary 0,tup [[],command w]]) = []
    exact hl _ 0 (by change 0 < 2; decide)
  | horizontal r c =>
    rw [show site 0 (BrickworkEdge.horizontal r c).encode = [true] from hS 0 ![[true],unary r,unary c]]
    change lookup (tup [unary 1,tup [[],command w]]) = _
    rw [hl _ 1 (by change 1 < 2; decide)]
    have hCoord : coordinate w = input (![L.rows,r,c,L.firstVertex,L.firstMask,L.firstRound] : Fin 6 → ℕ) := by
      dsimp only [coordinate]
      rw [hN 0,hN 2,hN 3,hN 4,hPieceEq 1,hPieceEq 2]
      rw [show site 1 (BrickworkEdge.horizontal r c).encode = unary r from hS 1 ![[true],unary r,unary c],
        show site 2 (BrickworkEdge.horizontal r c).encode = unary c from hS 2 ![[true],unary r,unary c]]
      rfl
    have hLiveEq : live w = L.runtimeInput choice keys maskTape (V.view x tape tr) r c := by
      dsimp only [live]
      rw [hCoord,hF' 1,hF' 2,hF' 3,hF' 4]
      rfl
    have hPast (j : ℕ) (hj : j < L.rows) (p : ℕ) (hp : p < c) :
        L.firstRound + brickworkHorizontalRound L.rows j p < tr.length := by
      have hPrev := brickworkHorizontalRound_before hj hp
      have hHere : i = brickworkHorizontalRound L.rows r c := brickworkHorizontalRound_of_index hFits.1 hFits.2.2.2 hAt
      unfold brickworkHorizontalRound at hHere
      dsimp only [i] at hHere
      omega
    obtain ⟨hI,hModeEq⟩ := hModes r hFits.1 c hFits.2.2.2
    change emit (tup [live w,field 5 w]) = _
    rw [hLiveEq,show field 5 w = tup modes from hF' 5,hv L choice keys maskTape V x tape tr r c modes hI
      hModeEq hFits.1 hFits.2.2.2 hK hPast]
    rfl

end QSampVerif
