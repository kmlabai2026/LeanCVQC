import Theorems.Lem_QSampVerif_BrickworkSchedule
import Theorems.Lem_QSampVerif_FiniteStateReadout
import Theorems.Lem_QSampVerif_NativeTemplateStream
import Theorems.Lem_QSampVerif_UnaryTupleLookup

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

namespace BrickworkEdge

def encode : BrickworkEdge → Str
  | .vertical row column => tup [[false],unary row,unary column]
  | .horizontal row column => tup [[true],unary row,unary column]

end BrickworkEdge

private theorem residueReadout_polytime (m : ℕ) [NeZero m] (read : ZMod m → Str) :
    PolyTimeComputable (fun (w : Str) => read (w.length : ZMod m)) := by
  let incr (r : ZMod m) (_ : Bool) := r + 1
  have hFold (w : Str) (r : ZMod m) : w.foldl incr r = r + (w.length : ZMod m) := by
    induction w generalizing r with
    | nil => simp
    | cons b w ih =>
      rw [List.foldl_cons,ih]
      simp [incr,Nat.cast_succ,add_comm,add_left_comm]
  have hEq : (fun (w : Str) => read (w.foldl incr 0)) = fun w => read (w.length : ZMod m) := by
    funext w
    rw [hFold,zero_add]
  rw [← hEq]
  exact FiniteStateReadout.polytime incr read 0

private theorem brickworkVertical_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ row column : ℕ, f (tup [unary row,unary column]) = unary (brickworkVertical row column).toNat := by
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let rowParity (w : Str) := [decide ((w.length : ZMod 2).val = 0)]
  let colFlags (w : Str) := [decide ((w.length : ZMod 8).val = 2 ∨ (w.length : ZMod 8).val = 4),
    decide ((w.length : ZMod 8).val = 6),decide ((w.length : ZMod 8).val = 0)]
  let positive (w : Str) := [w.foldl (fun (_ : Bool) _ => true) false]
  let calcFlag (w : Str) := unary ((if w.getD 0 false then w.getD 1 false
    else w.getD 2 false || (w.getD 3 false && w.getD 4 false)) : Bool).toNat
  have hRow : PolyTimeComputable rowParity := residueReadout_polytime 2 (fun r => [decide (r.val = 0)])
  have hCol : PolyTimeComputable colFlags := residueReadout_polytime 8 (fun r =>
    [decide (r.val = 2 ∨ r.val = 4),decide (r.val = 6),decide (r.val = 0)])
  have hPos : PolyTimeComputable positive := FiniteStateReadout.polytime (fun (_ : Bool) _ => true) (fun b => [b]) false
  obtain ⟨pick,hPick,hp⟩ := FiniteStateReadout.bounded_polytime 5 calcFlag
  let flags (w : Str) := rowParity (field 0 w) ++ colFlags (field 1 w) ++ positive (field 1 w)
  refine ⟨pick ∘ flags,hPick.comp (((hRow.comp (hField 0)).append (hCol.comp (hField 1))).append
    (hPos.comp (hField 1))),?_⟩
  intro row column
  let w := tup [unary row,unary column]
  have h₀ : field 0 w = unary row := hF 0 ![unary row,unary column]
  have h₁ : field 1 w = unary column := hF 1 ![unary row,unary column]
  have hPosEq : positive (unary column) = [decide (column ≠ 0)] := by
    have hTrue (s : Str) : s.foldl (fun (_ : Bool) _ => true) true = true := by
      induction s with
      | nil => rfl
      | cons _ _ ih => exact ih
    cases column with
    | zero => rfl
    | succ n => simp [positive,unary,List.replicate_succ,hTrue]
  have hFlags : flags w = [decide (row%2 = 0),decide (column%8 = 2 ∨ column%8 = 4),
      decide (column%8 = 6),decide (column%8 = 0),decide (column ≠ 0)] := by
    dsimp only [flags]
    rw [h₀,h₁,hPosEq]
    simp only [rowParity,colFlags,unary,List.length_replicate,ZMod.val_natCast]
    rfl
  change pick (flags w) = _
  rw [hFlags,hp _ (by rfl)]
  dsimp [calcFlag]
  by_cases h : row%2 = 0
  · simp [brickworkVertical,h]
  · simp [brickworkVertical,h]

/-- Generate the exact public edge list in polynomial time. A vertical
matching precedes all horizontal edges of its column. -/
theorem brickworkEdgesWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (rows columns : ℕ), f (tup [unary rows,unary columns]) = tup ((brickworkEdges rows columns).map BrickworkEdge.encode) := by
  obtain ⟨test,hTest,ht⟩ := brickworkVertical_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨countV,hCountV,hv⟩ := sub (argument (0 : Fin 3)) (constant 1)
  obtain ⟨countH,hCountH,hh⟩ := ifLt (add (argument (2 : Fin 3)) (constant 1)) (argument 1)
    (argument 0) (constant 0)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let row := field 1
  let column := field 0
  let address (w : Str) := tup [row w,column w]
  have hAddr : PolyTimeComputable address := (hField 1).tup2 (hField 0)
  let tag (b : Bool) := StringTransducers.rewriteBits (selfDelim [b]) [] (fun b => [b])
  have hTag (b : Bool) : PolyTimeComputable (tag b) := StringTransducers.rewriteBits_polytime ..
  let record (b : Bool) := selfDelim ∘ tag b ∘ address
  have hRecord (b : Bool) : PolyTimeComputable (record b) :=
    StringTransducers.selfDelim_polytime.comp ((hTag b).comp hAddr)
  let options (w : Str) := selfDelim [] ++ selfDelim (record false w)
  have hOptions : PolyTimeComputable options := (StringTransducers.prepend_polytime _).comp
    (StringTransducers.selfDelim_polytime.comp (hRecord false))
  let candidate (w : Str) := lookup (tup [test (address w),options w])
  have hCandidate : PolyTimeComputable candidate := hLookup.comp ((hTest.comp hAddr).tup2 hOptions)
  obtain ⟨vertical,hVertical,hvs⟩ := NativeTemplateStream.indexedRows_polytime hCandidate
  obtain ⟨horizontal,hHorizontal,hhs⟩ := NativeTemplateStream.indexedRows_polytime (hRecord true)
  let geometry (w : Str) := field 0 w ++ selfDelim (field 1 w)
  have hGeo : PolyTimeComputable geometry := (hField 0).append (StringTransducers.selfDelim_polytime.comp (hField 1))
  let vInput (w : Str) := tup [field 1 w,countV (geometry w)]
  let hInput (w : Str) := tup [field 1 w,countH (geometry w)]
  have hvInput : PolyTimeComputable vInput := (hField 1).tup2 (hCountV.comp hGeo)
  have hhInput : PolyTimeComputable hInput := (hField 1).tup2 (hCountH.comp hGeo)
  let sweep (w : Str) := vertical (vInput w) ++ horizontal (hInput w)
  have hSweep : PolyTimeComputable sweep := (hVertical.comp hvInput).append (hHorizontal.comp hhInput)
  obtain ⟨run,hRun,hr⟩ := NativeTemplateStream.indexedRows_polytime hSweep
  let pack (w : Str) := tup [w,field 1 w]
  have hId : PolyTimeComputable (id : Str → Str) := by
    have hEq : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits]
    exact hEq ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨run ∘ pack,hRun.comp (hId.tup2 (hField 1)),?_⟩
  intro rows columns
  let head := tup [unary rows,unary columns]
  have hHeader : field 1 head = unary columns := hF 1 ![unary rows,unary columns]
  change run (tup [head,field 1 head]) = _
  rw [hHeader,hr]
  have hRecordEq (b : Bool) (r c : ℕ) : record b (tup [unary c,unary r]) =
      selfDelim ((if b then BrickworkEdge.horizontal r c else BrickworkEdge.vertical r c).encode) := by
    have h₀ : field 0 (tup [unary c,unary r]) = unary c := hF 0 ![unary c,unary r]
    have h₁ : field 1 (tup [unary c,unary r]) = unary r := hF 1 ![unary c,unary r]
    change selfDelim (tag b (tup [field 1 (tup [unary c,unary r]),field 0 (tup [unary c,unary r])])) = _
    rw [h₀,h₁]
    cases b <;> simp [tag,tup,StringTransducers.rewriteBits,BrickworkEdge.encode]
  have hCandidateEq (r c : ℕ) : candidate (tup [unary c,unary r]) =
      if brickworkVertical r c then selfDelim ((BrickworkEdge.vertical r c).encode) else [] := by
    let w := tup [unary c,unary r]
    have h₀ : column w = unary c := hF 0 ![unary c,unary r]
    have h₁ : row w = unary r := hF 1 ![unary c,unary r]
    have hOpt : options w = tup [[],selfDelim ((BrickworkEdge.vertical r c).encode)] := by
      rw [show options w = selfDelim [] ++ selfDelim (record false w) from rfl,hRecordEq]
      simp [tup]
    change lookup (tup [test (tup [row w,column w]),options w]) = _
    rw [h₀,h₁,ht,hOpt]
    cases hb : brickworkVertical r c
    · exact hl _ 0 (by change 0 < 2; decide)
    · exact hl _ 1 (by change 1 < 2; decide)
  have hCol (c : ℕ) : sweep (tup [head,unary c]) = tup ((brickworkColumnEdges rows columns c).map BrickworkEdge.encode) := by
    let w := tup [head,unary c]
    have h₀ : field 0 w = head := hF 0 ![head,unary c]
    have h₁ : field 1 w = unary c := hF 1 ![head,unary c]
    have hG : geometry w = input (![rows,columns,c] : Fin 3 → ℕ) := by
      change field 0 w ++ selfDelim (field 1 w) = _
      rw [h₀,h₁]
      simp [head,input,tup,List.append_assoc]
    change vertical (tup [field 1 w,countV (geometry w)]) ++ horizontal (tup [field 1 w,countH (geometry w)]) = _
    rw [h₁,hG,hv,hh,hvs,hhs]
    change ((List.range (rows-1)).flatMap fun r => candidate (tup [unary c,unary r])) ++
      ((List.range (if c+1 < columns then rows else 0)).flatMap fun r => record true (tup [unary c,unary r])) = _
    simp only [hCandidateEq,hRecordEq,if_true]
    simp only [brickworkColumnEdges,List.map_append,tup,List.flatMap_append,List.flatMap_map]
    have hVert (l : List ℕ) :
        (l.flatMap fun r => if brickworkVertical r c then selfDelim (BrickworkEdge.encode (.vertical r c)) else []) =
          (l.filter fun r => brickworkVertical r c).flatMap (fun r => selfDelim (BrickworkEdge.encode (.vertical r c))) := by
      induction l with
      | nil => rfl
      | cons r l ih => cases h : brickworkVertical r c <;> simp [h,ih]
    rw [hVert]
    by_cases h : c+1 < columns <;> simp [h,List.flatMap_map]
  change (List.range columns).flatMap (fun c => sweep (tup [head,unary c])) = _
  simp only [hCol]
  simp only [brickworkEdges,tup,List.map_flatMap,List.flatMap_assoc]

/-- The public edge count is a polynomial-time function of the dimensions. -/
theorem brickworkEdgeCount_program : HasProgram (fun a : Fin 2 → ℕ => (brickworkEdges (a 0) (a 1)).length) := by
  obtain ⟨edges,hEdges,he⟩ := brickworkEdgesWord_polytime
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  obtain ⟨count,hCount,hc⟩ := StackMachineComposition.TupleMap.map_polytime hOne
  refine ⟨count ∘ edges,hCount.comp hEdges,fun a => ?_⟩
  change count (edges (tup [unary (a 0),unary (a 1)])) = _
  rw [he,hc,List.flatMap_map]
  have hConst (edge : BrickworkEdge) : one edge.encode = [true] := by
    simp [one,StringTransducers.rewriteBits]
  simp only [hConst]
  induction brickworkEdges (a 0) (a 1) with
  | nil => rfl
  | cons _ _ ih => simpa [unary,List.replicate_succ] using ih

/-- Compute the encoded edge currently scheduled by a public round index. -/
theorem brickworkEdgeAt_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (rows columns i : ℕ) (hi : i < (brickworkEdges rows columns).length),
      f (tup [unary rows,unary columns,unary i]) = ((brickworkEdges rows columns)[i]).encode := by
  obtain ⟨edges,hEdges,he⟩ := brickworkEdgesWord_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let pair (w : Str) := tup [field 0 w,field 1 w]
  have hPair : PolyTimeComputable pair := (hField 0).tup2 (hField 1)
  refine ⟨fun w => lookup (tup [field 2 w,edges (pair w)]),hLookup.comp ((hField 2).tup2 (hEdges.comp hPair)),?_⟩
  intro rows columns i hi
  let a : Fin 3 → Str := ![unary rows,unary columns,unary i]
  let w := tup (List.ofFn a)
  have h₀ : field 0 w = unary rows := hF 0 a
  have h₁ : field 1 w = unary columns := hF 1 a
  have h₂ : field 2 w = unary i := hF 2 a
  have hi' : i < ((brickworkEdges rows columns).map BrickworkEdge.encode).length := by simpa only [List.length_map] using hi
  change lookup (tup [field 2 w,edges (tup [field 0 w,field 1 w])]) = _
  rw [h₀,h₁,h₂,he,hl _ i hi',List.getElem_map]

end QSampVerif
