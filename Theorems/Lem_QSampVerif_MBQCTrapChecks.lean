import Theorems.Lem_QSampVerif_MBQCVerifierCommands

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private theorem localTrapCheck_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (mode : MBQCHorizontalMode) (mask report : Bool) (left right : MBQCPadWord.Key),
      f (List.ofFn mode.bits ++ [mask,report]) = [(mbqcHorizontalResult mode left right mask report).2] := by
  let check (w : Str) := [!(w.getD 0 false && w.getD 1 false) || (w.getD 4 false == w.getD 5 false)]
  obtain ⟨f,hf,hs⟩ := FiniteStateReadout.bounded_polytime 6 check
  refine ⟨f,hf,?_⟩
  intro mode mask report left right
  rw [hs _ (by simp only [List.length_append,List.length_ofFn,List.length_cons,List.length_nil,le_refl])]
  cases mode with
  | real _ => rfl
  | trap checked => cases checked <;> cases mask <;> cases report <;> rfl

private theorem mbqcGridRows_polytime {f : Str → Str} (hf : PolyTimeComputable f) :
    ∃ stream : Str → Str, PolyTimeComputable stream ∧
      ∀ (header : Str) (rows cols : ℕ), stream (tup [tup [header,unary rows],unary cols]) =
        (List.range cols).flatMap (fun col => (List.range rows).flatMap fun row =>
          f (tup [tup [header,unary col],unary row])) := by
  obtain ⟨rows,hRows,hr⟩ := NativeTemplateStream.indexedRows_polytime hf
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let header := field 0 ∘ field 0
  let count := field 1 ∘ field 0
  let slice (w : Str) := tup [tup [header w,field 1 w],count w]
  have hSlice : PolyTimeComputable slice :=
    (((hField 0).comp (hField 0)).tup2 (hField 1)).tup2 ((hField 1).comp (hField 0))
  obtain ⟨stream,hStream,hs⟩ := NativeTemplateStream.indexedRows_polytime (hRows.comp hSlice)
  refine ⟨stream,hStream,fun h r c => ?_⟩
  rw [hs]
  apply List.flatMap_congr
  intro j _
  let inner := tup [h,unary r]
  let w := tup [inner,unary j]
  have h₀ : field 0 w = inner := hF 0 ![inner,unary j]
  have h₁ : field 1 w = unary j := hF 1 ![inner,unary j]
  change rows (tup [tup [field 0 (field 0 w),field 1 w],field 1 (field 0 w)]) = _
  rw [h₀,h₁,show field 0 inner = h from hF 0 ![h,unary r],show field 1 inner = unary r from hF 1 ![h,unary r],hr]

/-- Evaluate the original private trap flags on every horizontal report.
The program reads the entire sweep and preserves the public schedule. -/
theorem mbqcTrapChecksView_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List MBQCPadWord.Key) (maskTape : Str)
      (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (modes : List Str),
      (∀ r < L.rows, ∀ c < L.columns-1,
        ∃ h : MBQCCopyLayout.vertexIndex L.rows r c L.firstVertex < modes.length,
          modes[MBQCCopyLayout.vertexIndex L.rows r c L.firstVertex] = List.ofFn (choice.mode r c).bits) →
      (∀ r < L.rows, ∀ c < L.columns-1, L.firstRound + brickworkHorizontalRound L.rows r c < tr.length) →
      f (tup [tup [unary L.rows,unary L.columns,unary L.firstVertex,unary L.firstMask,unary L.firstRound,
        maskTape,V.view x tape tr,tup modes],unary L.rows]) = [(L.replay choice keys maskTape V x tr).accepts L.columns] := by
  obtain ⟨mode,hMode,hm⟩ := MBQCCopyLayout.vertexFieldAt_polytime
  obtain ⟨mask,hMask,ha⟩ := MBQCCopyLayout.maskAt_polytime
  obtain ⟨reply,hReply,_,hr⟩ := brickworkReportBit_polytime
  obtain ⟨check,hCheck,hc⟩ := localTrapCheck_polytime
  obtain ⟨cols,hCols,hN⟩ := sub (argument (0 : Fin 1)) (constant 1)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  choose header hHeader hH using (fun j : Fin 8 => tupField_polytime j)
  let base := field 0 ∘ field 0
  let data (j : Fin 8) := header j ∘ base
  let row := field 1
  let col := field 1 ∘ field 0
  have hData (j : Fin 8) : PolyTimeComputable (data j) := (hHeader j).comp ((hField 0).comp (hField 0))
  have hCol : PolyTimeComputable col := (hField 1).comp (hField 0)
  let address (off : Fin 8) (w : Str) := tup [data 0 w,row w,col w,data off w]
  have hAddress (off : Fin 8) : PolyTimeComputable (address off) := by
    apply tuple_polytime [data 0,row,col,data off]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hData 0
    · exact hField 1
    · exact hCol
    · exact hData off
  let modeField (w : Str) := mode (tup [address 2 w,data 7 w])
  let maskField (w : Str) := mask (tup [address 3 w,data 5 w])
  let site (w : Str) := tup [data 0 w,row w,col w]
  have hSite : PolyTimeComputable site := by
    apply tuple_polytime [data 0,row,col]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hData 0
    · exact hField 1
    · exact hCol
  let reportField (w : Str) := reply (tup [site w,data 4 w,data 6 w])
  have hReport : PolyTimeComputable reportField := by
    apply hReply.comp
    apply tuple_polytime [site,data 4,data 6]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hSite
    · exact hData 4
    · exact hData 6
  let cell (w : Str) := check (modeField w ++ maskField w ++ reportField w)
  have hCell : PolyTimeComputable cell := hCheck.comp
    (((hMode.comp ((hAddress 2).tup2 (hData 7))).append (hMask.comp ((hAddress 3).tup2 (hData 5)))).append hReport)
  obtain ⟨grid,hGrid,hg⟩ := mbqcGridRows_polytime hCell
  let takeColumns (w : Str) := cols (selfDelim (header 1 (field 0 w)))
  let setup (w : Str) := tup [w,takeColumns w]
  have hId : PolyTimeComputable (id : Str → Str) := by
    have hEq : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext s
      simp [StringTransducers.rewriteBits]
    exact hEq ▸ StringTransducers.rewriteBits_polytime ..
  have hSetup : PolyTimeComputable setup := hId.tup2
    (hCols.comp (StringTransducers.selfDelim_polytime.comp ((hHeader 1).comp (hField 0))))
  let all (w : Str) := [w.all id]
  have hAll : PolyTimeComputable all := by
    have hEq : (fun w : Str => [w.foldl (fun a b => a && b) true]) = all := by
      funext w
      have hFold (s : Str) (b : Bool) : s.foldl (fun a b => a && b) b = (b && s.all id) := by
        induction s generalizing b with
        | nil => simp
        | cons c s ih => simp [ih,Bool.and_assoc]
      simp [all,hFold]
    exact hEq ▸ FiniteStateReadout.polytime (fun (a b : Bool) => a && b) (fun b => [b]) true
  refine ⟨all ∘ grid ∘ setup,hAll.comp (hGrid.comp hSetup),?_⟩
  intro L choice keys maskTape V x tape tr modes hModes hReports
  let B := L.replay choice keys maskTape V x tr
  let fields : Fin 8 → Str := ![unary L.rows,unary L.columns,unary L.firstVertex,unary L.firstMask,unary L.firstRound,
    maskTape,V.view x tape tr,tup modes]
  let context := tup (List.ofFn fields)
  let supplied := tup [context,unary L.rows]
  have hCount : takeColumns supplied = unary (L.columns-1) := by
    change cols (selfDelim (header 1 (field 0 supplied))) = _
    rw [show field 0 supplied = context from hF 0 ![context,unary L.rows],show header 1 context = unary L.columns from hH 1 fields]
    simpa only [input,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      hN (fun _ : Fin 1 => L.columns)
  let tested (p : ℕ × ℕ) := (mbqcHorizontalResult (B.choice.mode p.1 p.2) (B.horizontalKey p.1 p.2)
    (B.initial p.1 (p.2+1)) (B.mask p.1 p.2) (B.report p.1 p.2)).2
  have hCellEq (r c : ℕ) (hR : r < L.rows) (hC : c < L.columns-1) :
      cell (tup [tup [context,unary c],unary r]) = [tested (r,c)] := by
    let inner := tup [context,unary c]
    let w := tup [inner,unary r]
    have h₀ : field 0 w = inner := hF 0 ![inner,unary r]
    have h₁ : row w = unary r := hF 1 ![inner,unary r]
    have hColEq : col w = unary c := by
      change field 1 (field 0 w) = _
      rw [h₀]
      exact hF 1 ![context,unary c]
    have hBase : base w = context := by
      change field 0 (field 0 w) = _
      rw [h₀]
      exact hF 0 ![context,unary c]
    have hDataEq (j : Fin 8) : data j w = fields j := by
      change header j (base w) = _
      rw [hBase]
      exact hH j fields
    have hAddressEq (j : Fin 8) : address j w = tup [unary L.rows,unary r,unary c,fields j] := by
      dsimp only [address]
      rw [hDataEq 0,h₁,hColEq,hDataEq j]
      rfl
    obtain ⟨hI,hModeEq⟩ := hModes r hR c hC
    have hMode' : modeField w = List.ofFn (choice.mode r c).bits := by
      change mode (tup [address 2 w,data 7 w]) = _
      rw [hAddressEq,show data 7 w = tup modes from hDataEq 7]
      change mode (tup [input (![L.rows,r,c,L.firstVertex] : Fin 4 → ℕ),tup modes]) = _
      rw [hm _ _ _ _ _ hI,hModeEq]
    have hMask' : maskField w = [B.mask r c] := by
      change mask (tup [address 3 w,data 5 w]) = _
      rw [hAddressEq,show data 5 w = maskTape from hDataEq 5]
      exact ha maskTape L.rows r c L.firstMask
    have hReport' : reportField w = [B.report r c] := by
      have hJ := hReports r hR c hC
      change reply (tup [tup [data 0 w,row w,col w],data 4 w,data 6 w]) = _
      rw [hDataEq 0,h₁,hColEq,show data 4 w = unary L.firstRound from hDataEq 4,
        show data 6 w = V.view x tape tr from hDataEq 6]
      change reply (tup [input (![L.rows,r,c] : Fin 3 → ℕ),unary L.firstRound,V.view x tape tr]) = _
      rw [hr V x tape tr L.rows r c L.firstRound hJ]
      change _ = [(((tr.getD (L.firstRound+brickworkHorizontalRound L.rows r c) ([],[])).2).take (V.msgBound x)).getD 0 false]
      rw [List.getD_eq_getElem _ _ hJ]
    change check (modeField w ++ maskField w ++ reportField w) = _
    rw [hMode',hMask',hReport',List.append_assoc]
    change check (List.ofFn (choice.mode r c).bits ++ [B.mask r c,B.report r c]) = _
    exact hc _ _ _ (B.horizontalKey r c) (B.initial r (c+1))
  let pairs := (List.range (L.columns-1)).flatMap fun c => (List.range L.rows).map fun r => (r,c)
  have hRows : ((List.range (L.columns-1)).flatMap (fun c => (List.range L.rows).flatMap
      (fun r => cell (tup [tup [context,unary c],unary r])))) = pairs.map tested := by
    simp only [pairs,List.map_flatMap,List.map_map,Function.comp_def]
    apply List.flatMap_congr
    intro c hC
    rw [List.flatMap_congr (fun r hR => hCellEq r c (List.mem_range.mp hR) (List.mem_range.mp hC))]
    induction List.range L.rows with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  change all (grid (tup [supplied,takeColumns supplied])) = _
  rw [hCount,hg context L.rows (L.columns-1),hRows]
  simp [all,MBQCCopyReplay.accepts,pairs,tested,Function.comp_def]
  rfl

end QSampVerif
