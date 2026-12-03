import Theorems.Lem_QSampVerif_NativeDistillationPhysicalReport

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity TrapCode HonestSourceEval UnaryTupleArithmetic

private abbrev Block (v : ℕ) := 3*7^v

/-- The common private permutation, physical reports and updated pad
columns of one verifier check. -/
def distillationPhysicalReportHeader {blocks v : ℕ} (π : Equiv.Perm (Positions v))
    (raw : Qubits (3*(blocks*Block v))) (x z : Fin 4 → Fin (blocks*Block v) → ZMod 2) : Str :=
  tup [unary (7^v),unary blocks,wireList (List.ofFn (flatTrapPermutation π)),
    List.ofFn raw,tup (distillationUpdatedColumns x z)]

/-- A logical check selects a consumed copy and a physical block. Both
coordinates refer to the measurement order of the native round. -/
def distillationPhysicalReportIndex {blocks : ℕ} (orientation : Fin blocks → Bool)
    (child : Fin 3) (block : Fin blocks) : Str :=
  input (![child.val,block.val,match distillationBlockBasis orientation child block with | .z => 0 | .x => 1] :
    Fin 3 → ℕ)

private theorem physicalReportCoordinates_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ b blocks child wire basis,
      f (input (![b,blocks,child,wire,basis] : Fin 5 → ℕ)) =
        input (![b,child*(blocks*(3*b))+wire*(3*b),wire*(3*b),child,basis] : Fin 5 → ℕ) := by
  let width := mul (constant 3) (argument (0 : Fin 5))
  let start := mul (argument (3 : Fin 5)) width
  let row := add (mul (argument (2 : Fin 5)) (mul (argument 1) width)) start
  let args : Fin 5 → (Fin 5 → ℕ) → ℕ :=
    ![fun a => a 0,fun a => a 2*(a 1*(3*a 0))+a 3*(3*a 0),fun a => a 3*(3*a 0),fun a => a 2,fun a => a 4]
  obtain ⟨f,hf,h⟩ := repack_polytime args (fun j => by
    fin_cases j
    · exact argument 0
    · exact row
    · exact start
    · exact argument 2
    · exact argument 4)
  refine ⟨f,hf,fun b blocks child wire basis => ?_⟩
  rw [h]
  rfl

private theorem physicalReportRow_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {blocks v : ℕ} (π : Equiv.Perm (Positions v)) (orientation : Fin blocks → Bool)
      (raw : Qubits (3*(blocks*Block v))) (x z : Fin 4 → Fin (blocks*Block v) → ZMod 2)
      (child : Fin 3) (block : Fin blocks),
      let r := nativeDistillationBlockReport orientation raw x z child block
      f (tup [distillationPhysicalReportHeader π raw x z,distillationPhysicalReportIndex orientation child block]) =
        nativeTrapReadoutRequest v r.basis π r.pad r.raw := by
  obtain ⟨assemble,hAssemble,ha⟩ := nativeDistillationBlockReportRequest_polytime
  obtain ⟨coords,hCoords,hc⟩ := physicalReportCoordinates_polytime
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let fieldAt (j : Fin 5) := field j ∘ pair 0
  have hFieldAt (j : Fin 5) : PolyTimeComputable (fieldAt j) := (hField j).comp (hPair 0)
  let coordsInput (w : Str) := tup [fieldAt 0 w,fieldAt 1 w] ++ pair 1 w
  have hCoordsInput : PolyTimeComputable coordsInput := (((hFieldAt 0).tup2 (hFieldAt 1))).append (hPair 1)
  let data (w : Str) := tup [fieldAt 2 w,fieldAt 3 w,fieldAt 4 w]
  have hData : PolyTimeComputable data := by
    apply tuple_polytime [fieldAt 2,fieldAt 3,fieldAt 4]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact hFieldAt _
  refine ⟨fun w => assemble (coords (coordsInput w) ++ data w),hAssemble.comp
    ((hCoords.comp hCoordsInput).append hData),?_⟩
  intro blocks v π orientation raw x z child block r
  let p := wireList (List.ofFn (flatTrapPermutation π))
  let bytes := List.ofFn raw
  let columns := tup (distillationUpdatedColumns x z)
  let a : Fin 5 → Str := ![unary (7^v),unary blocks,p,bytes,columns]
  let hdr := tup (List.ofFn a)
  let row := distillationPhysicalReportIndex orientation child block
  let w := tup [hdr,row]
  let basis := match r.basis with | .z => 0 | .x => 1
  have h0 : pair 0 w = hdr := hP 0 ![hdr,row]
  have h1 : pair 1 w = row := hP 1 ![hdr,row]
  have hh (j : Fin 5) : fieldAt j w = a j := (congrArg (field j) h0).trans (hF j a)
  have hCoords' : coordsInput w = input (![7^v,blocks,child.val,block.val,basis] : Fin 5 → ℕ) := by
    change tup [fieldAt 0 w,fieldAt 1 w] ++ pair 1 w = _
    rw [show fieldAt 0 w = unary (7^v) from hh 0,show fieldAt 1 w = unary blocks from hh 1,h1]
    change tup [unary (7^v),unary blocks] ++ tup [unary child.val,unary block.val,unary basis] = _
    simp [input,tup,List.append_assoc]
  have hData' : data w = tup [p,bytes,columns] := by
    change tup [fieldAt 2 w,fieldAt 3 w,fieldAt 4 w] = _
    rw [hh 2,hh 3,hh 4]
    rfl
  change assemble (coords (coordsInput w) ++ data w) = _
  rw [hCoords',hData',hc]
  have hArgs : input (![7^v,child.val*(blocks*(3*7^v))+block.val*(3*7^v),
      block.val*(3*7^v),child.val,basis] : Fin 5 → ℕ) ++ tup [p,bytes,columns] =
      tup [unary (7^v),unary (child.val*(blocks*Block v)+block.val*Block v),unary (block.val*Block v),
        unary child.val,unary basis,p,bytes,columns] := by simp [input,tup,List.append_assoc]
  rw [hArgs]
  exact ha π orientation raw x z child block

open Classical in
/-- Real report checks at a native distillation node, for either one
ciphertext or the two physical endpoints of one slot. In a gadget
the verifier passes the privately paired physical endpoint indices. -/
theorem nativeDistillationPhysicalFeedback_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    (∀ {blocks v : ℕ} (π : Equiv.Perm (Positions v)) (orientation : Fin blocks → Bool)
      (raw : Qubits (3*(blocks*Block v))) (x z : Fin 4 → Fin (blocks*Block v) → ZMod 2)
      (block : Fin blocks),
      let r (c : Fin 3) := nativeDistillationBlockReport orientation raw x z c block
      f (tup [[false],distillationPhysicalReportHeader π raw x z,
        tup (List.ofFn fun i : Fin 3 => distillationPhysicalReportIndex orientation i block)]) =
        [decide (acceptSingleDistillation (fun i => (r i).basis.decode v π (r i).pad (r i).raw))]) ∧
    (∀ {blocks v : ℕ} (π : Equiv.Perm (Positions v)) (orientation : Fin blocks → Bool)
      (raw : Qubits (3*(blocks*Block v))) (x z : Fin 4 → Fin (blocks*Block v) → ZMod 2)
      (endpoints : Fin 2 → Fin blocks),
      let r (c : Fin 3) (q : Fin 2) := nativeDistillationBlockReport orientation raw x z c (endpoints q)
      f (tup [[true],distillationPhysicalReportHeader π raw x z,
        tup (List.ofFn fun i : Fin (3*2) =>
          distillationPhysicalReportIndex orientation (finProdFinEquiv.symm i).1 (endpoints (finProdFinEquiv.symm i).2))]) =
        [decide (acceptPairDistillation (fun i q => (r i q).basis.decode v π (r i q).pad (r i q).raw))]) := by
  classical
  obtain ⟨row,hRow,hr⟩ := physicalReportRow_polytime
  obtain ⟨share,hShare,hs⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨read,hRead,hb⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hRow)
  obtain ⟨check,hCheck,hSingle,hPair⟩ := nativeDistillationFeedback_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let records (w : Str) := read (share (selfDelim (field 1 w) ++ field 2 w))
  have hRecords : PolyTimeComputable records := hRead.comp (hShare.comp
    ((StringTransducers.selfDelim_polytime.comp (hField 1)).append (hField 2)))
  refine ⟨fun w => check (tup [field 0 w,records w]),hCheck.comp ((hField 0).tup2 hRecords),?_,?_⟩
  · intro blocks v π orientation raw x z block r
    let hdr := distillationPhysicalReportHeader π raw x z
    let indices := List.ofFn fun i : Fin 3 => distillationPhysicalReportIndex orientation i block
    let w := tup [[false],hdr,tup indices]
    have hRec : records w = tup (List.ofFn fun i : Fin 3 =>
        nativeTrapReadoutRequest v (r i).basis π (r i).pad (r i).raw) := by
      change read (share (selfDelim (field 1 w) ++ field 2 w)) = _
      rw [show field 1 w = hdr from hF 1 ![[false],hdr,tup indices],
        show field 2 w = tup indices from hF 2 ![[false],hdr,tup indices],hs,hb,List.flatMap_map]
      simp only [indices,List.ofFn_eq_map,List.flatMap_map,tup,Function.comp_def]
      exact List.flatMap_congr fun i _ => congrArg selfDelim (hr π orientation raw x z i block)
    change check (tup [field 0 w,records w]) = _
    rw [show field 0 w = [false] from hF 0 ![[false],hdr,tup indices],hRec]
    have hSpec : singleDistillationReadRequest π r = tup [[false],tup (List.ofFn fun i : Fin 3 =>
        nativeTrapReadoutRequest v (r i).basis π (r i).pad (r i).raw)] := by
      unfold singleDistillationReadRequest
      rw [List.map_ofFn]
      rfl
    rw [← hSpec]
    exact hSingle π r
  · intro blocks v π orientation raw x z endpoints r
    let hdr := distillationPhysicalReportHeader π raw x z
    let indices := List.ofFn fun i : Fin (3*2) =>
      distillationPhysicalReportIndex orientation (finProdFinEquiv.symm i).1 (endpoints (finProdFinEquiv.symm i).2)
    let w := tup [[true],hdr,tup indices]
    have hRec : records w = tup (List.ofFn fun i : Fin (3*2) =>
        let s := finProdFinEquiv.symm i
        nativeTrapReadoutRequest v (r s.1 s.2).basis π (r s.1 s.2).pad (r s.1 s.2).raw) := by
      change read (share (selfDelim (field 1 w) ++ field 2 w)) = _
      rw [show field 1 w = hdr from hF 1 ![[true],hdr,tup indices],
        show field 2 w = tup indices from hF 2 ![[true],hdr,tup indices],hs,hb,List.flatMap_map]
      simp only [indices,List.ofFn_eq_map,List.flatMap_map,tup,Function.comp_def]
      exact List.flatMap_congr fun i _ =>
        congrArg selfDelim (hr π orientation raw x z (finProdFinEquiv.symm i).1 (endpoints (finProdFinEquiv.symm i).2))
    change check (tup [field 0 w,records w]) = _
    rw [show field 0 w = [true] from hF 0 ![[true],hdr,tup indices],hRec]
    have hSpec : pairDistillationReadRequest π r = tup [[true],tup (List.ofFn fun i : Fin (3*2) =>
        let s := finProdFinEquiv.symm i
        nativeTrapReadoutRequest v (r s.1 s.2).basis π (r s.1 s.2).pad (r s.1 s.2).raw)] := by
      unfold pairDistillationReadRequest
      rw [List.map_ofFn]
      rfl
    rw [← hSpec]
    exact hPair π r

end QSampVerif.Distillation
