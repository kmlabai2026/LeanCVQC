import Theorems.Lem_QSampVerif_BrickworkEdgeStream
import Theorems.Lem_QSampVerif_VerifierTranscript
import Theorems.Lem_QSampVerif_TicketWordAssembly

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

def brickworkHorizontalRound (rows row column : ℕ) : ℕ := (brickworkEdges rows (column+1)).length + row

/-- The literal edge stream lists all current-column vertical instructions
before its first outgoing horizontal instruction. -/
theorem brickworkEdges_split_horizontal (rows columns column : ℕ) (hc : column+1 < columns) :
    ∃ later : List BrickworkEdge, brickworkEdges rows columns =
      brickworkEdges rows (column+1) ++ (List.range rows).map (fun row => .horizontal row column) ++ later := by
  let rest := (List.range (columns-(column+1))).map ((column+1) + ·)
  refine ⟨rest.flatMap (brickworkColumnEdges rows columns),?_⟩
  have hRange : List.range columns = List.range (column+1) ++ rest := by
    conv_lhs => rw [show columns = column+1+(columns-(column+1)) by omega]
    exact List.range_add
  have hEarly : (List.range column).flatMap (brickworkColumnEdges rows columns) =
      (List.range column).flatMap (brickworkColumnEdges rows (column+1)) := by
    apply List.flatMap_congr
    intro j hj
    have hj' := List.mem_range.mp hj
    simp [brickworkColumnEdges,show j+1 < columns by omega,show j+1 < column+1 by omega]
  have hCurrent : brickworkColumnEdges rows columns column =
      brickworkColumnEdges rows (column+1) column ++ (List.range rows).map (fun row => .horizontal row column) := by
    simp [brickworkColumnEdges,hc]
  simp only [brickworkEdges]
  rw [hRange,List.range_succ (n := column)]
  simp only [List.flatMap_append,List.flatMap_singleton,hEarly,hCurrent,List.append_assoc]

/-- The horizontal report's true round in the original edge schedule. The
last-column graph with the same prefix counts all preceding vertical edges. -/
theorem brickworkHorizontalRound_getElem? {rows columns row column : ℕ} (hr : row < rows) (hc : column+1 < columns) :
    (brickworkEdges rows columns)[brickworkHorizontalRound rows row column]? = some (.horizontal row column) := by
  obtain ⟨rest,he⟩ := brickworkEdges_split_horizontal rows columns column hc
  let first := brickworkEdges rows (column+1)
  let measured := (List.range rows).map (fun r => BrickworkEdge.horizontal r column)
  change (brickworkEdges rows columns)[first.length+row]? = _
  rw [he,List.append_assoc,List.getElem?_append_right (by omega : first.length ≤ first.length+row)]
  rw [Nat.add_sub_cancel_left]
  have hMeas : row < measured.length := by simpa only [measured,List.length_map,List.length_range] using hr
  rw [List.getElem?_append_left hMeas,List.getElem?_map,List.getElem?_range hr]
  rfl

/-- Every horizontal report from an earlier column precedes the first
horizontal instruction in the current column. -/
theorem brickworkHorizontalRound_before {rows r previous col : ℕ} (hr : r < rows) (hc : previous < col) :
    brickworkHorizontalRound rows r previous < (brickworkEdges rows (col+1)).length := by
  obtain ⟨rest,he⟩ := brickworkEdges_split_horizontal rows (col+1) previous (by omega)
  unfold brickworkHorizontalRound
  rw [he]
  simp only [List.length_append,List.length_map,List.length_range]
  omega

private theorem brickworkColumn_owns {rows cols c : ℕ} {edge : BrickworkEdge}
    (h : edge ∈ brickworkColumnEdges rows cols c) : edge.left.2 = c := by
  rw [brickworkColumnEdges,List.mem_append] at h
  rcases h with hv | hh
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hv
    rfl
  · by_cases hCol : c+1 < cols
    · rw [if_pos hCol] at hh
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hh
      rfl
    · simp [hCol] at hh

private theorem brickworkColumn_nodup (rows cols c : ℕ) : (brickworkColumnEdges rows cols c).Nodup := by
  unfold brickworkColumnEdges
  let vertical := (List.range (rows-1)).filter (fun row => brickworkVertical row c)
  have hV : (vertical.map fun row => BrickworkEdge.vertical row c).Nodup :=
    ((List.nodup_range).filter _).map (fun _ _ h => congrArg (fun e : BrickworkEdge => e.left.1) h)
  by_cases h : c+1 < cols
  · rw [if_pos h]
    have hH : ((List.range rows).map fun row => BrickworkEdge.horizontal row c).Nodup :=
      List.nodup_range.map (f := fun row => BrickworkEdge.horizontal row c)
        (fun _ _ he => congrArg (fun e : BrickworkEdge => e.left.1) he)
    apply hV.append hH
    intro edge hv hh
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨u,_,he⟩ := List.mem_map.mp hh
    cases he
  · simpa only [if_neg h,List.append_nil] using hV

theorem brickworkEdges_nodup (rows cols : ℕ) : (brickworkEdges rows cols).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun c _ => brickworkColumn_nodup rows cols c, ?_⟩
  apply (List.nodup_range (n := cols)).imp
  intro a b h e ha hb
  exact h ((brickworkColumn_owns ha).symm.trans (brickworkColumn_owns hb))

theorem brickworkHorizontalRound_of_index {rows cols row col i : ℕ}
    (hr : row < rows) (hc : col+1 < cols)
    (h : (brickworkEdges rows cols)[i]? = some (.horizontal row col)) : i = brickworkHorizontalRound rows row col := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨hj,hExpected⟩ := List.getElem?_eq_some_iff.mp (brickworkHorizontalRound_getElem? hr hc)
  exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (brickworkEdges_nodup rows cols))
    (he.trans hExpected.symm) : (⟨i,hi⟩ : Fin (brickworkEdges rows cols).length) = ⟨_,hj⟩)

theorem brickworkHorizontalRound_program :
    HasProgram (fun a : Fin 3 → ℕ => brickworkHorizontalRound (a 0) (a 1) (a 2)) := by
  let args : Fin 2 → (Fin 3 → ℕ) → ℕ := ![fun a => a 0,fun a => a 2+1]
  have hArgs (j : Fin 2) : HasProgram (args j) := by
    fin_cases j
    · exact argument 0
    · exact add (argument 2) (constant 1)
  exact add (reindex brickworkEdgeCount_program args hArgs) (argument 1)

/-- Read an already completed horizontal reply from the original clipped
verifier view, including the rounds before this copy began. -/
theorem brickworkReportBit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    (∀ w, ∃ b : Bool, f w = [b]) ∧
    ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (rows row col offset : ℕ)
      (h : offset + brickworkHorizontalRound rows row col < tr.length),
      f (tup [input (![rows,row,col] : Fin 3 → ℕ),unary offset,V.view x tape tr]) =
        [((tr[offset + brickworkHorizontalRound rows row col].2).take (V.msgBound x)).getD 0 false] := by
  obtain ⟨round,hRound,hr⟩ := brickworkHorizontalRound_program
  obtain ⟨reply,hReply,hp⟩ := verifierReplyField_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let head (w : Str) := [(w.foldl (fun (s : Option Bool) b => s.or (some b)) none).getD false]
  have hHead : PolyTimeComputable head :=
    FiniteStateReadout.polytime (fun (s : Option Bool) b => s.or (some b)) (fun s => [s.getD false]) none
  have hHeadEq (w : Str) : head w = [w.getD 0 false] := by
    have hc (w : Str) (b : Bool) : w.foldl (fun (s : Option Bool) a => s.or (some a)) (some b) = some b := by
      induction w with
      | nil => rfl
      | cons _ _ ih => exact ih
    cases w with
    | nil => rfl
    | cons b w =>
      change [(w.foldl (fun (s : Option Bool) a => s.or (some a)) (some b)).getD false] = [b]
      rw [hc]
      rfl
  let index (w : Str) := field 1 w ++ round (field 0 w)
  let frame := TicketWordAssembly.affineField 2 1
  have hIndex : PolyTimeComputable index := (hField 1).append (hRound.comp (hField 0))
  have hFrame : PolyTimeComputable frame := TicketWordAssembly.affineField_polytime 2 1
  let packet (w : Str) := tup [frame (index w),field 2 w]
  have hPacket : PolyTimeComputable packet := (hFrame.comp hIndex).tup2 (hField 2)
  refine ⟨head ∘ reply ∘ packet,hHead.comp (hReply.comp hPacket),fun w => ⟨_,hHeadEq _⟩,?_⟩
  intro V x tape tr rows row col offset hn
  let params : Fin 3 → ℕ := ![rows,row,col]
  let i := offset + brickworkHorizontalRound rows row col
  let fields : Fin 3 → Str := ![input params,unary offset,V.view x tape tr]
  let w := tup (List.ofFn fields)
  have h₀ : field 0 w = input params := hF 0 fields
  have h₁ : field 1 w = unary offset := hF 1 fields
  have h₂ : field 2 w = V.view x tape tr := hF 2 fields
  have hI : index w = unary i := by
    dsimp only [index]
    rw [h₀,h₁,hr]
    exact (List.replicate_add offset (brickworkHorizontalRound rows row col) true).symm
  let past := tr.take i
  let cut := tr[i]
  let rest := tr.drop (i+1)
  have hi : i < tr.length := hn
  have hPast : past.length = i := by simp [past,Nat.min_eq_left hi.le]
  have hTr : past ++ cut :: rest = tr := by
    dsimp only [past,cut,rest]
    rw [← List.drop_eq_getElem_cons hn,List.take_append_drop]
  change head (reply (tup [frame (index w),field 2 w])) = [((cut.2).take (V.msgBound x)).getD 0 false]
  rw [hI,show frame (unary i) = encNat (2*i+1) from TicketWordAssembly.affineField_spec 2 1 i,h₂,← hPast]
  have hReplyEq := hp V x tape past rest cut.1 cut.2
  rw [Prod.mk.eta,hTr] at hReplyEq
  rw [hReplyEq,hHeadEq]

end QSampVerif
