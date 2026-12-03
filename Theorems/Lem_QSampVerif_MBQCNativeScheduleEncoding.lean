import Theorems.Lem_QSampVerif_MBQCHonestRoundTemplate
import Theorems.Lem_QSampVerif_BrickworkEdgeStream

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval NativeRoundSerializer UnaryTupleArithmetic

private def args (rows cols : ℕ) (edge : BrickworkEdge) : Fin 4 → ℕ :=
  ![rows,cols,edge.left.1,edge.left.2]

private def current (a : Fin 4 → ℕ) : ℕ := a 2 + a 0*a 3

private def right (a : Fin 4 → ℕ) : ℕ := a 2 + a 0*(a 3+1)

private def work (j : ℕ) (a : Fin 4 → ℕ) : ℕ := a 1*a 0 + (j+7*current a)

private theorem current_program : HasProgram current := add (argument 2) (mul (argument 0) (argument 3))

private theorem right_program : HasProgram right := add (argument 2) (mul (argument 0) (add (argument 3) (constant 1)))

private theorem work_program (j : ℕ) : HasProgram (work j) :=
  add (mul (argument 1) (argument 0)) (add (constant j) (mul (constant 7) current_program))

private def dataKind (e : BrickworkEdge) : Bool :=
  match e with
  | .vertical .. => false
  | .horizontal .. => true

private def VSpec := { p : ℕ × ℕ × ℕ × ℕ // (BrickworkEdge.vertical p.2.2.1 p.2.2.2).inGrid p.1 p.2.1 }

private def HSpec := { p : ℕ × ℕ × ℕ × ℕ // (BrickworkEdge.horizontal p.2.2.1 p.2.2.2).inGrid p.1 p.2.1 }

private def vPlace (d : VSpec) : Fin 2 ↪ Fin (MBQCQuantumGrid.width d.val.1 d.val.2.1) :=
  let grid := MBQCQuantumGrid.affine d.val.1 d.val.2.1
  let hr : d.val.2.2.1 < d.val.1 := d.property.1
  let hc : d.val.2.2.2 < d.val.2.1 := d.property.2.1
  let hb : d.val.2.2.1+1 < d.val.1 := d.property.2.2.1
  mbqcVerticalPlacement (grid.data (⟨d.val.2.2.1,hr⟩,⟨d.val.2.2.2,hc⟩))
    (grid.data (⟨d.val.2.2.1+1,hb⟩,⟨d.val.2.2.2,hc⟩)) (by
      intro h
      have h' := congrArg (fun q => q.1.val) (grid.data.injective h)
      change d.val.2.2.1 = d.val.2.2.1+1 at h'
      omega)

private def hPorts (d : HSpec) : MBQCHorizontalPorts (MBQCQuantumGrid.width d.val.1 d.val.2.1) :=
  let grid := MBQCQuantumGrid.affine d.val.1 d.val.2.1
  grid.horizontalPorts ⟨d.val.2.2.1,d.property.1⟩ ⟨d.val.2.2.2,d.property.2.1⟩
    ⟨d.val.2.2.2+1,d.property.2.2.2⟩ (by
      intro h
      have h' := congrArg Fin.val h
      change d.val.2.2.2 = d.val.2.2.2+1 at h'
      omega)

private theorem affineVerticalWires_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (d : VSpec), f (input (args d.val.1 d.val.2.1 (.vertical d.val.2.2.1 d.val.2.2.2))) =
      wireList (List.ofFn (vPlace d)) := by
  let spec (d : VSpec) := args d.val.1 d.val.2.1 (.vertical d.val.2.2.1 d.val.2.2.2)
  let value : Fin 2 → (Fin 4 → ℕ) → ℕ := ![current,fun a => current a + 1]
  have hP (j : Fin 2) : HasProgram (value j) := by
    fin_cases j
    · exact current_program
    · exact add current_program (constant 1)
  have hAt (d : VSpec) (j : Fin 2) : value j (spec d) = (vPlace d j).val := by
    fin_cases j
    · rfl
    · change d.val.2.2.1+d.val.1*d.val.2.2.2+1 = d.val.2.2.1+1+d.val.1*d.val.2.2.2
      omega
  exact NativeTemplateStream.wireList_polytime spec vPlace value hP hAt

private theorem affineHorizontalWires_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (d : HSpec), f (input (args d.val.1 d.val.2.1 (.horizontal d.val.2.2.1 d.val.2.2.2))) =
      wireList (List.ofFn (hPorts d).placement) := by
  let spec (d : HSpec) := args d.val.1 d.val.2.1 (.horizontal d.val.2.2.1 d.val.2.2.2)
  let value : Fin 9 → (Fin 4 → ℕ) → ℕ := ![current,right,work 6,work 0,work 1,work 2,work 3,work 4,work 5]
  have hP (j : Fin 9) : HasProgram (value j) := by
    fin_cases j
    · exact current_program
    · exact right_program
    all_goals apply work_program
  have hAt (d : HSpec) (j : Fin 9) : value j (spec d) = ((hPorts d).placement j).val := by
    fin_cases j <;> rfl
  exact NativeTemplateStream.wireList_polytime spec (fun d => (hPorts d).placement) value hP hAt

private theorem constant_word (w : Str) : PolyTimeComputable (fun _ : Str => w) := by
  have hEq : StringTransducers.rewriteBits w [] (fun _ => []) = (fun _ : Str => w) := by
    funext s
    simp [StringTransducers.rewriteBits]
  exact hEq ▸ StringTransducers.rewriteBits_polytime ..

/-- Generate one exact honest round from its public coordinates and kind. -/
theorem affineMBQCEdgeStep_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (rows cols : ℕ) (edge : BrickworkEdge) (h : edge.inGrid rows cols),
      f (tup [input (args rows cols edge),unary (dataKind edge).toNat]) =
        roundCode ((MBQCQuantumGrid.affine rows cols).edgeStep edge h) := by
  obtain ⟨mapV,hV,hv⟩ := affineVerticalWires_polytime
  obtain ⟨mapH,hH,hh⟩ := affineHorizontalWires_polytime
  obtain ⟨remap,hRemap,hr⟩ := remapRoundCode_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hf using (fun j : Fin 2 => tupField_polytime j)
  let vCode := roundCode (mbqcVerticalRound 0 1 (by decide : (0 : Fin 2) ≠ 1))
  let hCode := roundCode MBQCHorizontalPorts.standard.step
  let vert (w : Str) := remap (tup [mapV (field 0 w),vCode])
  let horiz (w : Str) := remap (tup [mapH (field 0 w),hCode])
  have hVert : PolyTimeComputable vert := hRemap.comp ((hV.comp (hField 0)).tup2 (constant_word vCode))
  have hHoriz : PolyTimeComputable horiz := hRemap.comp ((hH.comp (hField 0)).tup2 (constant_word hCode))
  refine ⟨fun w => lookup (tup [field 1 w,tup [vert w,horiz w]]),
    hLookup.comp ((hField 1).tup2 (hVert.tup2 hHoriz)),?_⟩
  intro rows cols edge hFits
  let a := input (args rows cols edge)
  let k := unary (dataKind edge).toNat
  let w := tup [a,k]
  have h₀ : field 0 w = a := hf 0 ![a,k]
  have h₁ : field 1 w = k := hf 1 ![a,k]
  change lookup (tup [field 1 w,tup [vert w,horiz w]]) = _
  rw [h₁]
  cases edge with
  | vertical r c =>
    let d : VSpec := ⟨(rows,cols,r,c),hFits⟩
    rw [show k = unary 0 from rfl,hl _ 0 (by change 0 < 2; decide)]
    change remap (tup [mapV (field 0 w),vCode]) = _
    rw [h₀,show mapV a = wireList (List.ofFn (vPlace d)) from hv d,hr]
    unfold vPlace
    rw [mbqcVerticalRound_placement]
    rfl
  | horizontal r c =>
    let d : HSpec := ⟨(rows,cols,r,c),hFits⟩
    rw [show k = unary 1 from rfl,hl _ 1 (by change 1 < 2; decide)]
    change remap (tup [mapH (field 0 w),hCode]) = _
    rw [h₀,show mapH a = wireList (List.ofFn (hPorts d).placement) from hh d,hr,MBQCHorizontalPorts.placement_step]
    rfl

theorem affineMBQCWidth_program : HasProgram (fun a : Fin 2 → ℕ => MBQCQuantumGrid.width (a 0) (a 1)) :=
  let area := mul (argument (1 : Fin 2)) (argument 0)
  add area (mul area (constant 7))

/-- Emit the entire native edge sweep from the public dimensions alone.
The same program and physical schedule handle real and trap copies. -/
theorem affineMBQCSchedule_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (rows cols : ℕ), f (tup [unary rows,unary cols]) =
      tup ((MBQCQuantumGrid.affine rows cols).schedule.map roundCode) := by
  obtain ⟨edgeList,hEdgeList,he⟩ := brickworkEdgesWord_polytime
  obtain ⟨compile,hCompile,hc⟩ := affineMBQCEdgeStep_polytime
  obtain ⟨share,hShare,hs⟩ := TupleSharedHeader.prependHeader_polytime
  choose outer hOuter hO using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let dims (j : Fin 2) := outer j ∘ outer 0
  let record (j : Fin 3) := field j ∘ outer 1
  have hDims (j : Fin 2) : PolyTimeComputable (dims j) := (hOuter j).comp (hOuter 0)
  have hRecord (j : Fin 3) : PolyTimeComputable (record j) := (hField j).comp (hOuter 1)
  let kind := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
  have hKind : PolyTimeComputable kind := StringTransducers.rewriteBits_polytime ..
  let address (w : Str) := tup [dims 0 w,dims 1 w,record 1 w,record 2 w]
  have hAddress : PolyTimeComputable address := by
    apply tuple_polytime [dims 0,dims 1,record 1,record 2]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hDims 0
    · exact hDims 1
    · exact hRecord 1
    · exact hRecord 2
  let job (w : Str) := selfDelim (compile (tup [address w,kind (record 0 w)]))
  have hJob : PolyTimeComputable job := StringTransducers.selfDelim_polytime.comp
    (hCompile.comp (hAddress.tup2 (hKind.comp (hRecord 0))))
  obtain ⟨run,hRun,hr⟩ := StackMachineComposition.TupleMap.map_polytime hJob
  let prepare (w : Str) := selfDelim w ++ edgeList w
  have hPrepare : PolyTimeComputable prepare := StringTransducers.selfDelim_polytime.append hEdgeList
  refine ⟨run ∘ share ∘ prepare,hRun.comp (hShare.comp hPrepare),?_⟩
  intro rows cols
  let header := tup [unary rows,unary cols]
  let edges := brickworkEdges rows cols
  have hStep (e : BrickworkEdge) (hFit : e.inGrid rows cols) : job (tup [header,e.encode]) =
      selfDelim (roundCode ((MBQCQuantumGrid.affine rows cols).edgeStep e hFit)) := by
    let w := tup [header,e.encode]
    have hHead : outer 0 w = header := hO 0 ![header,e.encode]
    have hEdge : outer 1 w = e.encode := hO 1 ![header,e.encode]
    have hRows : dims 0 w = unary rows := by
      change outer 0 (outer 0 w) = _
      rw [hHead]
      exact hO 0 ![unary rows,unary cols]
    have hCols : dims 1 w = unary cols := by
      change outer 1 (outer 0 w) = _
      rw [hHead]
      exact hO 1 ![unary rows,unary cols]
    have hRecordEq (j : Fin 3) : record j w = (![[(dataKind e)],unary e.left.1,unary e.left.2] : Fin 3 → Str) j := by
      change field j (outer 1 w) = _
      rw [hEdge]
      cases e with
      | vertical r c => exact hF j ![[false],unary r,unary c]
      | horizontal r c => exact hF j ![[true],unary r,unary c]
    have hKindEq : kind [dataKind e] = unary (dataKind e).toNat := by
      cases e <;> rfl
    change selfDelim (compile (tup [tup [dims 0 w,dims 1 w,record 1 w,record 2 w],kind (record 0 w)])) = _
    rw [hRows,hCols,hRecordEq 0,hRecordEq 1,hRecordEq 2]
    change selfDelim (compile (tup [input (args rows cols e),kind [dataKind e]])) = _
    rw [hKindEq,hc _ _ _ hFit]
  change run (share (selfDelim header ++ edgeList header)) = _
  rw [show edgeList header = tup (edges.map BrickworkEdge.encode) from he rows cols,hs,hr]
  simp only [List.flatMap_map,List.map_map,Function.comp_def]
  change (edges.flatMap fun e => job (tup [header,e.encode])) = _
  calc
    _ = edges.attach.flatMap (fun e => job (tup [header,e.val.encode])) := by
      conv_lhs => rw [← List.attach_map_subtype_val edges,List.flatMap_map]
    _ = _ := by
      simp only [MBQCQuantumGrid.schedule,tup,List.map_map,List.flatMap_map]
      exact List.flatMap_congr (fun e _ => hStep e.val (brickworkEdges_inGrid rows cols e.property))

end QSampVerif
