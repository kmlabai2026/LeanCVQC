import Theorems.Lem_QSampVerif_ProtocolFrontParameters
import Theorems.Lem_QSampVerif_ProtocolPrivateCopies
import Theorems.Lem_QSampVerif_IndexedTapeSegments

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

def preparationRunCoinWidth (k : PreparationTreeKind) (ell bits : ℕ) : ℕ :=
  let n := k.copies ell
  1+n*(2*n+bits)+n

/-- Every run has its own gadget-order position, followed by its private
priority bits and its private color bits. -/
def preparationRunTapeFromWord (k : PreparationTreeKind) (ell bits : ℕ) (w : Str) :
    PreparationRunTape k ell bits where
  order := w.getD 0 false
  priorities i := w.getD (1+i.val) false
  colors i := w.getD (1+k.copies ell*(2*k.copies ell+bits)+i.val) false

private theorem preparationRunCoinWidth_program :
    HasProgram (fun a : Fin 4 → ℕ =>
      let leaves := if 0 < a 3 then a 1 else a 0
      let copies := 2*leaves
      1+copies*(2*copies+a 2)+copies) := by
  let leaves := ifLt (constant 0) (argument (3 : Fin 4)) (argument 1) (argument 0)
  let copies := mul (constant 2) leaves
  exact add (add (constant 1) (mul copies (add (mul (constant 2) copies) (argument 2)))) copies

private theorem coinWidth_byJob_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ ell bits (k : PreparationTreeKind),
      f (tup [tup [unary (4^ell),unary (14^ell),unary bits],k.code]) = unary (preparationRunCoinWidth k ell bits) := by
  obtain ⟨kind,hKind,hk⟩ := preparationKindData_polytime
  obtain ⟨width,hWidth,hw⟩ := preparationRunCoinWidth_program
  choose pair hPair hP using (fun i : Fin 2 => tupField_polytime i)
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  let flag := field 2 ∘ kind ∘ pair 1
  have hFlag : PolyTimeComputable flag := (hField 2).comp (hKind.comp (hPair 1))
  let data (w : Str) := pair 0 w ++ selfDelim (flag w)
  have hData : PolyTimeComputable data := (hPair 0).append (StringTransducers.selfDelim_polytime.comp hFlag)
  refine ⟨width ∘ data,hWidth.comp hData,?_⟩
  intro ell bits k
  let a := tup [unary (4^ell),unary (14^ell),unary bits]
  let w := tup [a,k.code]
  let d (k : PreparationTreeKind) : Fin 4 → ℕ := ![4^ell,14^ell,bits,if k = .ccz then 1 else 0]
  have hD : data w = input (d k) := by
    change pair 0 w ++ selfDelim (field 2 (kind (pair 1 w))) = _
    rw [show pair 0 w = a from hP 0 ![a,k.code],show pair 1 w = k.code from hP 1 ![a,k.code],hk]
    have hFieldEq : field 2 (input (preparationKindData k)) = unary (if k = .ccz then 1 else 0) :=
      hF 2 (fun i => unary (preparationKindData k i))
    rw [hFieldEq]
    simp only [a,d,input,List.ofFn_succ,List.ofFn_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
      tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  change width (data w) = _
  rw [hD,hw]
  cases k <;> rfl

/-- Compile one width record per preparation job, in the same order as
its geometry and eventual bank of terminal keys. -/
theorem preparationCoinWidthTable_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ ell bits jobs,
      f (selfDelim (tup [unary (4^ell),unary (14^ell),unary bits]) ++ preparationJobsCode jobs) =
        tup (jobs.map fun k => unary (preparationRunCoinWidth k ell bits)) := by
  obtain ⟨width,hWidth,hw⟩ := coinWidth_byJob_polytime
  obtain ⟨join,hJoin,hj⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨map,hMap,hm⟩ :=
    StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hWidth)
  refine ⟨map ∘ join,hMap.comp hJoin,?_⟩
  intro ell bits jobs
  change map (join (selfDelim _ ++ tup (jobs.map PreparationTreeKind.code))) = _
  rw [hj,hm,List.flatMap_map,List.flatMap_map]
  change jobs.flatMap (fun k => selfDelim (width (tup [tup [unary (4^ell),unary (14^ell),unary bits],k.code]))) = _
  rw [List.flatMap_congr (fun k _ => congrArg selfDelim (hw ell bits k))]
  simp only [tup,List.flatMap_map]

def protocolPreparationCoinWidths (lam : ℕ) (C : TargetCircuit) : List ℕ :=
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
  let n := 3*7^v
  n*(2*n+bits) :: (protocolPreparationJobs lam C).map (fun k => preparationRunCoinWidth k ell bits)


def preparationTapeHeader (μ : ℕ) : Str :=
  let v := Nat.clog 3 (μ^3)
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  tup [unary (7^v),unary (HNTest.NativeMeasurement.protocolCoinPrecision μ),unary (4^ell),unary (14^ell)]

private theorem preparationTapeHeader_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ μ,
      f (protocolNativeParameterWord μ) = preparationTapeHeader μ := by
  obtain ⟨block,hBlock,hb⟩ := TupleFieldEmitter.extractField_polytime 6
  obtain ⟨cube,hCube,hc⟩ := TupleFieldEmitter.extractField_polytime 2
  obtain ⟨four,hFour,h4⟩ := TupleFieldEmitter.extractField_polytime 7
  obtain ⟨fourteen,hFourteen,h14⟩ := TupleFieldEmitter.extractField_polytime 8
  let inc := StringTransducers.rewriteBits [true] [] (fun b => [b])
  have hInc : PolyTimeComputable inc := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => tup [block w,inc (cube w),four w,fourteen w],?_,?_⟩
  · apply tuple_polytime [block,inc ∘ cube,four,fourteen]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hBlock
    · exact hInc.comp hCube
    · exact hFour
    · exact hFourteen
  · intro μ
    let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let v := Nat.clog 3 (μ^3)
    let preceding := [unary (8*μ),unary (256*(8*μ)),unary (μ^3),unary ell,unary v,unary (3^v)]
    let size := unary (7^v)
    let quad := unary (4^ell)
    let many := unary (14^ell)
    let w := protocolNativeParameterWord μ
    have hw : w = tup (preceding ++ [size,quad,many]) := rfl
    have hBeq : block w = size := by
      rw [hw,show tup (preceding ++ [size,quad,many]) = tup preceding ++ selfDelim size ++ tup [quad,many] by
        simp [tup,List.append_assoc]]
      exact hb preceding rfl size (tup [quad,many])
    have hCeq : cube w = unary (μ^3) := by
      rw [show w = tup [unary (8*μ),unary (256*(8*μ))] ++ selfDelim (unary (μ^3)) ++
          tup [unary ell,unary v,unary (3^v),size,quad,many] by simp [w,protocolNativeParameterWord,ell,v,size,quad,many,tup,List.append_assoc]]
      exact hc [unary (8*μ),unary (256*(8*μ))] rfl (unary (μ^3)) _
    have h4eq : four w = quad := by
      rw [hw,show tup (preceding ++ [size,quad,many]) = tup (preceding ++ [size]) ++ selfDelim quad ++ tup [many] by
        simp [tup,List.append_assoc]]
      exact h4 (preceding ++ [size]) rfl quad (tup [many])
    have h14eq : fourteen w = many := by
      rw [hw,show tup (preceding ++ [size,quad,many]) = tup (preceding ++ [size,quad]) ++ selfDelim many ++ [] by
        simp [tup,List.append_assoc]]
      exact h14 (preceding ++ [size,quad]) rfl many []
    change tup [block w,inc (cube w),four w,fourteen w] = _
    rw [hBeq,hCeq,h4eq,h14eq]
    simp [preparationTapeHeader,HNTest.NativeMeasurement.protocolCoinPrecision,v,ell,size,quad,many,
      inc,StringTransducers.rewriteBits,unary,List.replicate_succ]

theorem protocolPreparationTapeHeader_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = preparationTapeHeader (protocolScale lam C.encode.length) := by
  obtain ⟨params,hParams,hp⟩ := protocolNativeParametersFromCommon_polytime
  obtain ⟨header,hHeader,hh⟩ := preparationTapeHeader_polytime
  refine ⟨header ∘ params,hHeader.comp hParams,?_⟩
  intro lam C
  change header (params (commonInput lam C)) = _
  rw [hp,hh]

set_option maxHeartbeats 4000000 in
/-- The shared permutation tape is followed by one private interval for
every run of the exact target-dependent preparation roster. -/
theorem protocolPreparationCoinWidths_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = tup ((protocolPreparationCoinWidths lam C).map unary) := by
  obtain ⟨header,hHeader,hh⟩ := protocolPreparationTapeHeader_polytime
  obtain ⟨jobs,hJobs,hj⟩ := protocolPreparationJobs_polytime
  obtain ⟨widths,hWidths,hw⟩ := preparationCoinWidthTable_polytime
  obtain ⟨widthField,hWidthField,hWf⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨precisionField,hPrecisionField,hPf⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨fourField,hFourField,h4f⟩ := TupleFieldEmitter.extractField_polytime 2
  obtain ⟨fourteenField,hFourteenField,h14f⟩ := TupleFieldEmitter.extractField_polytime 3
  let codeWidth := widthField ∘ header
  let precision := precisionField ∘ header
  let four := fourField ∘ header
  let fourteen := fourteenField ∘ header
  have hCodeWidth : PolyTimeComputable codeWidth := hWidthField.comp hHeader
  have hPrecision : PolyTimeComputable precision := hPrecisionField.comp hHeader
  have hFour : PolyTimeComputable four := hFourField.comp hHeader
  have hFourteen : PolyTimeComputable fourteen := hFourteenField.comp hHeader
  let block := mul (constant 3) (argument (0 : Fin 2))
  obtain ⟨perm,hPerm,hp⟩ := mul block (add (mul (constant 2) block) (argument 1))
  let permWidth (w : Str) := selfDelim (perm (tup [codeWidth w,precision w]))
  have hPermWidth : PolyTimeComputable permWidth :=
    StringTransducers.selfDelim_polytime.comp (hPerm.comp (hCodeWidth.tup2 hPrecision))
  let counts (w : Str) := tup [four w,fourteen w,precision w]
  have hCounts : PolyTimeComputable counts := by
    apply tuple_polytime [four,fourteen,precision]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hFour
    · exact hFourteen
    · exact hPrecision
  let runs (w : Str) := widths (selfDelim (counts w) ++ jobs w)
  have hRuns : PolyTimeComputable runs :=
    hWidths.comp ((StringTransducers.selfDelim_polytime.comp hCounts).append hJobs)
  refine ⟨fun w => permWidth w ++ runs w,hPermWidth.append hRuns,?_⟩
  intro lam C
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
  let n := 3*7^v
  let w := commonInput lam C
  let b0 := unary (7^v)
  let b1 := unary bits
  let b2 := unary (4^ell)
  let b3 := unary (14^ell)
  have hHeaderEq : header w = tup [b0,b1,b2,b3] := hh lam C
  have h0 : codeWidth w = b0 := by
    change widthField (header w) = _
    rw [hHeaderEq,show tup [b0,b1,b2,b3] = tup [] ++ selfDelim b0 ++ tup [b1,b2,b3] by
      simp only [tup,List.flatMap_cons,List.flatMap_nil,List.nil_append]]
    exact hWf [] rfl b0 (tup [b1,b2,b3])
  have h1 : precision w = b1 := by
    change precisionField (header w) = _
    rw [hHeaderEq,show tup [b0,b1,b2,b3] = tup [b0] ++ selfDelim b1 ++ tup [b2,b3] by simp [tup,List.append_assoc]]
    exact hPf [b0] rfl b1 (tup [b2,b3])
  have h2 : four w = b2 := by
    change fourField (header w) = _
    rw [hHeaderEq,show tup [b0,b1,b2,b3] = tup [b0,b1] ++ selfDelim b2 ++ tup [b3] by simp [tup,List.append_assoc]]
    exact h4f [b0,b1] rfl b2 (tup [b3])
  have h3 : fourteen w = b3 := by
    change fourteenField (header w) = _
    rw [hHeaderEq,show tup [b0,b1,b2,b3] = tup [b0,b1,b2] ++ selfDelim b3 ++ [] by simp [tup,List.append_assoc]]
    exact h14f [b0,b1,b2] rfl b3 []
  have hFirst : permWidth w = selfDelim (unary (n*(2*n+bits))) := by
    change selfDelim (perm (tup [codeWidth w,precision w])) = _
    rw [h0,h1]
    exact congrArg selfDelim (hp ![7^v,bits])
  have hSuffix : runs w = tup ((protocolPreparationJobs lam C).map fun k => unary (preparationRunCoinWidth k ell bits)) := by
    change widths (selfDelim (tup [four w,fourteen w,precision w]) ++ jobs (commonInput lam C)) = _
    rw [h2,h3,h1,hj]
    exact hw ell bits (protocolPreparationJobs lam C)
  change permWidth w ++ runs w = _
  rw [hFirst,hSuffix]
  change _ = tup (unary (n*(2*n+bits)) :: _)
  rw [show ∀ (x : Str) (xs : List Str), tup (x :: xs) = selfDelim x ++ tup xs from fun _ _ => rfl]
  rw [List.map_map]
  rfl

theorem protocolPreparationCoinLen_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = unary (protocolPreparationCoinWidths lam C).sum := by
  obtain ⟨widths,hWidths,hw⟩ := protocolPreparationCoinWidths_polytime
  refine ⟨StringTransducers.unpackTuple ∘ widths,StringTransducers.unpackTuple_polytime.comp hWidths,?_⟩
  intro lam C
  change StringTransducers.unpackTuple (widths (commonInput lam C)) = _
  rw [hw,StringTransducers.unpackTuple_tup]
  induction protocolPreparationCoinWidths lam C with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,List.flatten_cons,ih,List.sum_cons]
    exact (List.replicate_add i is.sum true).symm

end QSampVerif
