import Theorems.Lem_QSampVerif_ProtocolPreparationCircuits
import Theorems.Lem_QSampVerif_MBQCLayouts
import Theorems.Lem_QSampVerif_FiniteStateReadout

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Decode the three-bit tree kind into its logical wire count, seed gate
count, and arity-fourteen indicator. -/
def preparationKindData (k : PreparationTreeKind) : Fin 3 → ℕ :=
  ![k.logicalWires,k.logicalWordSize,if k = .ccz then 1 else 0]

theorem preparationKindData_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ k : PreparationTreeKind, f k.code = input (preparationKindData k) := by
  let advance (q : Fin 8) (b : Bool) : Fin 8 := ⟨(2*q.val+b.toNat)%8,Nat.mod_lt _ (by decide)⟩
  let kinds : Fin 8 → PreparationTreeKind := ![.zero,.plus,.hadamard,.cnotPair,.ccz,.zero,.zero,.zero]
  refine ⟨fun w => input (preparationKindData (kinds (w.foldl advance 0))),
    FiniteStateReadout.polytime advance (input ∘ preparationKindData ∘ kinds) 0,?_⟩
  intro k
  cases k <;> rfl

private def protocolGeometryArguments (b a c : ℕ) (k : PreparationTreeKind) : Fin 6 → ℕ :=
  ![b,a,c,k.logicalWires,k.logicalWordSize,if k = .ccz then 1 else 0]

private def physicalCount (a : Fin 6 → ℕ) : ℕ := a 3*(3*a 0)+1

private def slotsCount (a : Fin 6 → ℕ) : ℕ :=
  a 3*(2*a 0)+a 4+a 3*(3*(a 0-1))+a 3*((3*a 0).choose 2*49)

private def geometryData (a : Fin 6 → ℕ) : Fin 3 → ℕ :=
  ![2*(if a 5 = 0 then a 1 else a 2),physicalCount a+2,
    8*(slotsCount a*brickworkGateSlotStrips (physicalCount a))+1]

private theorem geometryData_program (i : Fin 3) : HasProgram (fun a => geometryData a i) := by
  let b := argument (0 : Fin 6)
  let q := argument (3 : Fin 6)
  let hBlock := mul (constant 3) b
  have hPhysical : HasProgram physicalCount := add (mul q hBlock) (constant 1)
  have hChoose : HasProgram (fun a : Fin 6 → ℕ => (3*a 0).choose 2) := by
    simpa only [Nat.choose_two_right] using
      UnaryVariableDivision.div (mul hBlock (sub hBlock (constant 1))) (constant 2)
  have hSlots : HasProgram slotsCount :=
    add (add (add (mul q (mul (constant 2) b)) (argument 4))
      (mul q (mul (constant 3) (sub b (constant 1))))) (mul q (mul hChoose (constant 49)))
  have hStrips : HasProgram (fun a => brickworkGateSlotStrips (physicalCount a)) :=
    mul (constant 6) (add (mul (constant 12) (add hPhysical (constant 2))) (constant 1))
  fin_cases i
  · have hEq : (fun a : Fin 6 → ℕ => 2*(if 0 < a 5 then a 2 else a 1)) =
        (fun a => geometryData a 0) := by
      funext a
      by_cases he : a 5 = 0
      · simp [geometryData,he]
      · have hPos : 0 < a 5 := Nat.pos_of_ne_zero he
        simp [geometryData,he,hPos]
    change HasProgram (fun a => geometryData a 0)
    rw [← hEq]
    exact mul (constant 2) (ifLt (constant 0) (argument 5) (argument 2) (argument 1))
  · exact add hPhysical (constant 2)
  · exact add (mul (constant 8) (mul hSlots hStrips)) (constant 1)

/-- Flatten the public dimensions of every copy in every distinct run. -/
def preparationGeometry (v ell : ℕ) (jobs : List PreparationTreeKind) : List MBQCDimensions :=
  jobs.flatMap fun k => List.replicate (k.copies ell) (k.dimensions v)

/-- Emit the equal public dimensions of all copies in one resource run. -/
theorem oneRunGeometry_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v ell (k : PreparationTreeKind),
      f (tup [tup [unary (7^v),unary (4^ell),unary (14^ell)],k.code]) =
        tup ((List.replicate (k.copies ell) (k.dimensions v)).map MBQCDimensions.code) := by
  obtain ⟨info,hInfo,hi⟩ := preparationKindData_polytime
  obtain ⟨geometry,hGeometry,hg⟩ := repack_polytime (fun i a => geometryData a i) geometryData_program
  obtain ⟨repeatWord,hRepeat,hr⟩ := RepeatEmitter.repeatPayload_polytime
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  choose pair hPair hP using (fun i : Fin 2 => tupField_polytime i)
  let data (w : Str) := pair 0 w ++ info (pair 1 w)
  have hData : PolyTimeComputable data := (hPair 0).append (hInfo.comp (hPair 1))
  let request (w : Str) := geometry (data w)
  have hRequest : PolyTimeComputable request := hGeometry.comp hData
  let close := StringTransducers.rewriteBits [] [false] (fun b => [b])
  have hClose : PolyTimeComputable close := StringTransducers.rewriteBits_polytime ..
  let dimensions (w : Str) := tup [field 1 (request w),field 2 (request w)]
  have hDim : PolyTimeComputable dimensions := ((hField 1).comp hRequest).tup2 ((hField 2).comp hRequest)
  refine ⟨fun w => repeatWord (close (field 0 (request w)) ++ selfDelim (dimensions w)),
    hRepeat.comp ((hClose.comp ((hField 0).comp hRequest)).append (StringTransducers.selfDelim_polytime.comp hDim)),?_⟩
  intro v ell k
  let header := tup [unary (7^v),unary (4^ell),unary (14^ell)]
  let w := tup [header,k.code]
  have hArgs : data w = input (protocolGeometryArguments (7^v) (4^ell) (14^ell) k) := by
    change pair 0 w ++ info (pair 1 w) = _
    have h0 : pair 0 w = header := hP 0 ![header,k.code]
    have h1 : pair 1 w = k.code := hP 1 ![header,k.code]
    rw [h0,h1,hi]
    simp only [header,input,preparationKindData,protocolGeometryArguments,List.ofFn_succ,List.ofFn_zero,
      Matrix.cons_val_zero,Matrix.cons_val_succ,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  have hComputed : request w = tup [unary (k.copies ell),unary (k.dimensions v).1,unary (k.dimensions v).2] := by
    change geometry (data w) = _
    rw [hArgs,hg]
    cases k <;> rfl
  have hCount : field 0 (request w) = unary (k.copies ell) := by
    rw [hComputed]
    exact hF 0 ![unary (k.copies ell),unary (k.dimensions v).1,unary (k.dimensions v).2]
  have hDimensions : dimensions w = (MBQCDimensions.code (k.dimensions v)) := by
    unfold dimensions
    rw [hComputed]
    have h1 := hF 1 ![unary (k.copies ell),unary (k.dimensions v).1,unary (k.dimensions v).2]
    have h2 := hF 2 ![unary (k.copies ell),unary (k.dimensions v).1,unary (k.dimensions v).2]
    change tup [field 1 (tup [unary (k.copies ell),unary (k.dimensions v).1,unary (k.dimensions v).2]),
      field 2 (tup [unary (k.copies ell),unary (k.dimensions v).1,unary (k.dimensions v).2])] =
      tup [unary (k.dimensions v).1,unary (k.dimensions v).2]
    change field 1 (tup [unary (k.copies ell),unary (k.dimensions v).1,unary (k.dimensions v).2]) =
      unary (k.dimensions v).1 at h1
    change field 2 (tup [unary (k.copies ell),unary (k.dimensions v).1,unary (k.dimensions v).2]) =
      unary (k.dimensions v).2 at h2
    rw [h1,h2]
  change repeatWord (close (field 0 (request w)) ++ selfDelim (dimensions w)) = _
  rw [hCount,hDimensions]
  rw [show close (unary (k.copies ell)) = encNat (k.copies ell) by
    simp [close,StringTransducers.rewriteBits,encNat,unary],hr]
  simp only [RepeatEmitter.repeatPayload,tup,List.map_replicate,List.flatMap]

private theorem preparationGeometry_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v ell jobs,
      f (selfDelim (tup [unary (7^v),unary (4^ell),unary (14^ell)]) ++ preparationJobsCode jobs) =
        tup ((preparationGeometry v ell jobs).map MBQCDimensions.code) := by
  obtain ⟨raw,hRaw,hr⟩ := oneRunGeometry_polytime
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime hRaw
  obtain ⟨join,hJoin,hj⟩ := TupleSharedHeader.prependHeader_polytime
  refine ⟨map ∘ join,hMap.comp hJoin,?_⟩
  intro v ell jobs
  change map (join (selfDelim _ ++ tup (jobs.map PreparationTreeKind.code))) = _
  rw [hj,hm,List.flatMap_map,List.flatMap_map]
  induction jobs with
  | nil => rfl
  | cons k jobs ih =>
    rw [List.flatMap_cons,hr,ih]
    change tup ((List.replicate (k.copies ell) (k.dimensions v)).map MBQCDimensions.code) ++
      tup ((preparationGeometry v ell jobs).map MBQCDimensions.code) =
      tup (((List.replicate (k.copies ell) (k.dimensions v)) ++ preparationGeometry v ell jobs).map
        MBQCDimensions.code)
    simp only [List.map_append,tup,List.flatMap_append]

/-- The public list of copy graphs for the literal target-preparation
circuits and the exact number of copies of every tree's arity. -/
def protocolPreparationGeometry (lam : ℕ) (C : TargetCircuit) : List MBQCDimensions :=
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  preparationGeometry v ell (protocolPreparationJobs lam C)

theorem protocolPreparationGeometry_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) := by
  obtain ⟨params,hParams,hp⟩ := protocolNativeParametersFromCommon_polytime
  obtain ⟨jobs,hJobs,hj⟩ := protocolPreparationJobs_polytime
  obtain ⟨geo,hGeo,hg⟩ := preparationGeometry_polytime
  obtain ⟨width,hWidth,hw⟩ := TupleFieldEmitter.extractField_polytime 6
  obtain ⟨four,hFour,h4⟩ := TupleFieldEmitter.extractField_polytime 7
  obtain ⟨fourteen,hFourteen,h14⟩ := TupleFieldEmitter.extractField_polytime 8
  let header (w : Str) := tup [width (params w),four (params w),fourteen (params w)]
  have hHeader : PolyTimeComputable header := by
    apply tuple_polytime [width ∘ params,four ∘ params,fourteen ∘ params]
    intro g h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact hWidth.comp hParams
    · exact hFour.comp hParams
    · exact hFourteen.comp hParams
  refine ⟨fun w => geo (selfDelim (header w) ++ jobs w),
    hGeo.comp ((StringTransducers.selfDelim_polytime.comp hHeader).append hJobs),?_⟩
  intro lam C
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let w := commonInput lam C
  let preceding := [unary (8*μ),unary (256*(8*μ)),unary (μ^3),unary ell,unary v,unary (3^v)]
  let bw := unary (7^v)
  let b4 := unary (4^ell)
  let b14 := unary (14^ell)
  have hParam : params w = tup (preceding ++ [bw,b4,b14]) := by
    change params (commonInput lam C) = _
    rw [hp]
    rfl
  have hWidthEq : width (params w) = bw := by
    rw [hParam]
    have hShape : tup (preceding ++ [bw,b4,b14]) = tup preceding ++ selfDelim bw ++ tup [b4,b14] := by
      simp only [tup,List.flatMap_append,List.flatMap_cons,List.append_assoc]
    rw [hShape]
    exact hw preceding rfl bw (tup [b4,b14])
  have hFourEq : four (params w) = b4 := by
    rw [hParam]
    have hShape : tup (preceding ++ [bw,b4,b14]) = tup (preceding ++ [bw]) ++ selfDelim b4 ++ tup [b14] := by
      simp only [tup,List.flatMap_append,List.flatMap_cons,List.append_assoc,List.flatMap_nil,List.nil_append]
    rw [hShape]
    exact h4 (preceding ++ [bw]) rfl b4 (tup [b14])
  have hFourteenEq : fourteen (params w) = b14 := by
    rw [hParam]
    have hShape : tup (preceding ++ [bw,b4,b14]) = tup (preceding ++ [bw,b4]) ++ selfDelim b14 ++ [] := by
      simp only [tup,List.flatMap_append,List.flatMap_cons,List.append_assoc,List.flatMap_nil,List.append_nil]
    rw [hShape]
    exact h14 (preceding ++ [bw,b4]) rfl b14 []
  have hHeaderEq : header w = tup [unary (7^v),unary (4^ell),unary (14^ell)] := by
    change tup [width (params w),four (params w),fourteen (params w)] = tup [bw,b4,b14]
    rw [hWidthEq,hFourEq,hFourteenEq]
  change geo (selfDelim (header w) ++ jobs w) = _
  have hJob : jobs w = preparationJobsCode (protocolPreparationJobs lam C) := hj lam C
  rw [hHeaderEq,hJob,hg]
  rfl

end QSampVerif
