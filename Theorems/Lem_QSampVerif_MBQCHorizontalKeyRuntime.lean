import Theorems.Lem_QSampVerif_MBQCLiveKeyRuntime
import Theorems.Lem_QSampVerif_MBQCMateRuntime

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

/-- Replay the left key after the column's vertical matching. The normalized
input is the same as for the entering-key program. All three candidate rows
are inside the original graph. -/
theorem mbqcHorizontalKeyView_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (layout : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key) (maskTape : Str)
      (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (row col : ℕ),
      row < layout.rows → col < layout.columns →
      layout.firstVertex + layout.columns * layout.rows ≤ keys.length →
      (∀ r < layout.rows, ∀ before < col, layout.firstRound + brickworkHorizontalRound layout.rows r before < tr.length) →
      f (tup [input (![layout.rows,row,col,layout.firstVertex,layout.firstMask,layout.firstRound] : Fin 6 → ℕ),
        tup (keys.map word),maskTape,V.view x tape tr,[choice.isReal]]) =
        word ((layout.replay choice keys maskTape V x tr).horizontalKey row col) := by
  obtain ⟨enter,hEnter,he⟩ := mbqcEnteringKeyView_polytime
  obtain ⟨flags,hFlags,hf⟩ := mbqcMateFlags_polytime
  obtain ⟨update,hUpdate,hu⟩ := mbqcMateKey_polytime
  obtain ⟨after,hAfter,ha⟩ := min (add (argument (1 : Fin 6)) (constant 1)) (sub (argument 0) (constant 1))
  obtain ⟨before,hBefore,hb⟩ := sub (argument (1 : Fin 6)) (constant 1)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose param hParam hP using (fun j : Fin 6 => tupField_polytime j)
  let number (j : Fin 6) := param j ∘ field 0
  have hNumber (j : Fin 6) : PolyTimeComputable (number j) := (hParam j).comp (hField 0)
  let flagInput (w : Str) := tup [number 0 w,number 1 w,number 2 w]
  have hFlagInput : PolyTimeComputable flagInput := by
    apply tuple_polytime [number 0,number 1,number 2]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl <;> apply hNumber
  let repack (select : Str → Str) (w : Str) := tup
    [tup [number 0 w,select (field 0 w),number 2 w,number 3 w,number 4 w,number 5 w],field 1 w,field 2 w,field 3 w,field 4 w]
  have hRepack (select : Str → Str) (hSelect : PolyTimeComputable select) : PolyTimeComputable (repack select) := by
    let first (w : Str) := tup [number 0 w,select (field 0 w),number 2 w,number 3 w,number 4 w,number 5 w]
    have hFirst : PolyTimeComputable first := by
      apply tuple_polytime [number 0,select ∘ field 0,number 2,number 3,number 4,number 5]
      intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hNumber 0
      · exact hSelect.comp (hField 0)
      · exact hNumber 2
      · exact hNumber 3
      · exact hNumber 4
      · exact hNumber 5
    apply tuple_polytime [first,field 1,field 2,field 3,field 4]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hFirst
    · exact hField 1
    · exact hField 2
    · exact hField 3
    · exact hField 4
  let bits (w : Str) := flags (flagInput w) ++ enter w ++ enter (repack after w) ++ enter (repack before w)
  refine ⟨update ∘ bits,hUpdate.comp ((((hFlags.comp hFlagInput).append hEnter).append
    (hEnter.comp (hRepack _ hAfter))).append (hEnter.comp (hRepack _ hBefore))),?_⟩
  intro L choice keys maskTape V x tape tr row col hRow hCol hK hReports
  let B := L.replay choice keys maskTape V x tr
  let params (r : ℕ) : Fin 6 → ℕ := ![L.rows,r,col,L.firstVertex,L.firstMask,L.firstRound]
  let fields (r : ℕ) : Fin 5 → Str := ![input (params r),tup (keys.map word),maskTape,V.view x tape tr,[choice.isReal]]
  let view (r : ℕ) := tup (List.ofFn (fields r))
  let w := view row
  have hF' (j : Fin 5) : field j w = fields row j := hF j (fields row)
  have hN (j : Fin 6) : number j w = unary (params row j) := by
    change param j (field 0 w) = _
    rw [show field 0 w = input (params row) from hF' 0]
    exact hP j (fun j => unary (params row j))
  have hFlags' : flags (flagInput w) = [mbqcHasNextRow L.rows row col,mbqcHasPreviousRow row col] := by
    change flags (tup [number 0 w,number 1 w,number 2 w]) = _
    rw [hN 0,hN 1,hN 2]
    exact hf L.rows row col
  have hEnter' (r : ℕ) (hR : r < L.rows) : enter (view r) = word (B.enteringKey r col) :=
    he L choice keys maskTape V x tape tr r col
      ((MBQCCopyLayout.vertexIndex_lt hR hCol).trans_le hK) (hReports r hR)
  have hRepack' (select : Str → Str) (r : ℕ) (hR : select (input (params row)) = unary r) :
      repack select w = view r := by
    dsimp only [repack]
    rw [hN 0,hN 2,hN 3,hN 4,hN 5,hF' 0,hF' 1,hF' 2,hF' 3,hF' 4]
    change tup [tup [unary L.rows,select (input (params row)),unary col,unary L.firstVertex,
      unary L.firstMask,unary L.firstRound],tup (keys.map word),maskTape,V.view x tape tr,[choice.isReal]] = _
    rw [hR]
    rfl
  let next := min (row+1) (L.rows-1)
  have hNext : next < L.rows := by
    have hBound : next ≤ L.rows-1 := min_le_right _ _
    omega
  have hPrev : row-1 < L.rows := (Nat.sub_le _ _).trans_lt hRow
  have hDown : repack after w = view next := hRepack' after next (ha (params row))
  have hUp : repack before w = view (row-1) := hRepack' before (row-1) (hb (params row))
  change update (bits w) = _
  rw [show bits w = flags (flagInput w) ++ enter (view row) ++ enter (repack after w) ++
    enter (repack before w) from rfl,hFlags',hDown,hUp,hEnter' row hRow,hEnter' next hNext,hEnter' _ hPrev,
    ← mbqcMateKeyBits_word,hu,MBQCCopyReplay.horizontalKey_local]
  rfl

end QSampVerif
