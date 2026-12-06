import Theorems.Lem_QSampVerif_ProtocolRosterPlans
import Theorems.Lem_QSampVerif_FramedListRuntime

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest

def protocolPermutationTape (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) :
    Qubits ((3*7^Nat.clog 3 ((protocolScale lam C.encode.length)^3))*
      (2*(3*7^Nat.clog 3 ((protocolScale lam C.encode.length)^3))+
        HNTest.NativeMeasurement.protocolCoinPrecision (protocolScale lam C.encode.length))) :=
  fun i => raw.getD (first+i.val) false

/-- Tape interval after the shared permutation for each public roster entry. -/
def protocolPreparationRunTapes (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) : List Str :=
  (indexedTapeSegments first (protocolPreparationCoinWidths lam C) raw).tail

/-- The roster reconstructed from the original common input and the
verifier's full tape, after its source, pad, and measurement-mask prefix. -/
noncomputable def protocolRosterPlansFromTape (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) :
    List MBQCCopyPlan :=
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
  let n := 3*7^v
  let π := priorityOrder (priorityTapeEquiv n (2*n+bits) (protocolPermutationTape lam C first raw))
  preparationRosterPlans v ell bits π (protocolPreparationJobs lam C) (protocolPreparationRunTapes lam C first raw)

private theorem protocolPreparationTapeSegments (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) :
    let ss := indexedTapeSegments first (protocolPreparationCoinWidths lam C) raw
    ss = List.ofFn (protocolPermutationTape lam C first raw) :: ss.tail := by
  intro ss
  dsimp only [ss,indexedTapeSegments]
  rw [show protocolPreparationCoinWidths lam C =
    (3*7^Nat.clog 3 ((protocolScale lam C.encode.length)^3))*
      (2*(3*7^Nat.clog 3 ((protocolScale lam C.encode.length)^3))+
        HNTest.NativeMeasurement.protocolCoinPrecision (protocolScale lam C.encode.length)) ::
      (protocolPreparationJobs lam C).map (fun k => preparationRunCoinWidth k
        (Nat.clog 2 ((protocolScale lam C.encode.length)^3+2*(8*protocolScale lam C.encode.length)+1))
        (HNTest.NativeMeasurement.protocolCoinPrecision (protocolScale lam C.encode.length))) from rfl]
  simp only [List.ofFn_succ,List.tail_cons]
  rfl

theorem protocolPreparationRunTapes_length (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) :
    (protocolPreparationRunTapes lam C first raw).length =
      (protocolPreparationJobs lam C).length := by
  simp [protocolPreparationRunTapes,indexedTapeSegments,protocolPreparationCoinWidths]

theorem protocolRosterPlansFromTape_valid (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) :
    ∀ p ∈ protocolRosterPlansFromTape lam C first raw,p.Valid := by
  intro p hp
  exact preparationRosterPlans_valid _ _ _ _ _ _ p hp

theorem protocolRosterPlansFromTape_geometry (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) :
    (protocolRosterPlansFromTape lam C first raw).map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C := by
  exact preparationRosterPlans_geometry _ _ _ _ _ _ (protocolPreparationRunTapes_length lam C first raw).symm

private theorem mbqcPlans_columns_of_dimensions (plans : List MBQCCopyPlan) (ds : List MBQCDimensions)
    (hGeo : plans.map MBQCCopyPlan.dimensions = ds) (hPos : ∀ d ∈ ds, 0 < d.2) :
    ∀ i : Fin plans.length, 0 < plans[i].shape.columns := by
  intro i
  have hi : plans[i].dimensions ∈ ds := hGeo ▸ List.mem_map_of_mem (f := MBQCCopyPlan.dimensions) (List.getElem_mem i.isLt)
  exact hPos _ hi

/-- Every original graph copy has a last column, uniformly in the
decoded private rank and color tape. -/
theorem protocolRosterPlansFromTape_columns_pos (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) :
    let plans := protocolRosterPlansFromTape lam C first raw
    ∀ i : Fin plans.length, 0 < plans[i].shape.columns := by
  intro plans
  refine mbqcPlans_columns_of_dimensions plans (protocolPreparationGeometry lam C) (protocolRosterPlansFromTape_geometry lam C first raw) ?_
  intro dims h
  unfold protocolPreparationGeometry preparationGeometry at h
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp h
  rw [List.eq_of_mem_replicate hk]
  simp [PreparationTreeKind.dimensions]

theorem protocolAuthLevel_positive (lam : ℕ) (C : TargetCircuit) :
    1 ≤ Nat.clog 3 ((protocolScale lam C.encode.length)^3) := by
  have hLog : 0 < Nat.clog 2 (C.encode.length+2) := Nat.clog_pos (by decide) (by omega)
  have hμ : 2 ≤ protocolScale lam C.encode.length := by unfold protocolScale; omega
  exact (authentication_code_parameter_bounds _ hμ).1

/-- Serialize the public job roster together with its disjoint private
run intervals and the single shared permutation tape. -/
theorem protocolRosterInputFromTape_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C first (raw : Str),
      let μ := protocolScale lam C.encode.length
      let v := Nat.clog 3 (μ^3)
      let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
      let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
      let js := protocolPreparationJobs lam C
      let header := tup [runPlanHeader v ell bits,List.ofFn (protocolPermutationTape lam C first raw)]
      f (tup [commonInput lam C,unary first,raw]) =
        tup [header,preparationJobsCode js,tup (protocolPreparationRunTapes lam C first raw),unary js.length] := by
  obtain ⟨header,hHeader,hh⟩ := protocolPreparationTapeHeader_polytime
  obtain ⟨widths,hWidths,hw⟩ := protocolPreparationCoinWidths_polytime
  obtain ⟨jobs,hJobs,hj⟩ := protocolPreparationJobs_polytime
  obtain ⟨count,hCount,hc⟩ := framedListLength_polytime
  obtain ⟨split,hSplit,hs⟩ := indexedTapeSegments_polytime
  obtain ⟨firstField,hFirst,hf⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨tail,hTail,ht⟩ := framedListTail_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let widthWord := widths ∘ field 0
  let jobWord := jobs ∘ field 0
  let jobCount := count ∘ jobWord
  have hWidthWord : PolyTimeComputable widthWord := hWidths.comp (hField 0)
  have hJobWord : PolyTimeComputable jobWord := hJobs.comp (hField 0)
  have hJobCount : PolyTimeComputable jobCount := hCount.comp hJobWord
  let segments (w : Str) := split (tup [field 1 w,widthWord w,field 2 w,count (widthWord w)])
  have hSegments : PolyTimeComputable segments := by
    apply hSplit.comp
    apply tuple_polytime [field 1,widthWord,field 2,count ∘ widthWord]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hField 1
    · exact hWidthWord
    · exact hField 2
    · exact hCount.comp hWidthWord
  let πTape := firstField ∘ segments
  have hπTape : PolyTimeComputable πTape := hFirst.comp hSegments
  let runs (w : Str) := tail (tup [segments w,jobCount w])
  have hRuns : PolyTimeComputable runs := hTail.comp (hSegments.tup2 hJobCount)
  let planHeader (w : Str) := tup [header (field 0 w),πTape w]
  have hPlanHeader : PolyTimeComputable planHeader := (hHeader.comp (hField 0)).tup2 hπTape
  refine ⟨fun w => tup [planHeader w,jobWord w,runs w,jobCount w],?_,?_⟩
  · apply tuple_polytime [planHeader,jobWord,runs,jobCount]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hPlanHeader
    · exact hJobWord
    · exact hRuns
    · exact hJobCount
  · intro lam C first raw μ v ell bits js h
    let tape := protocolPermutationTape lam C first raw
    let ss := indexedTapeSegments first (protocolPreparationCoinWidths lam C) raw
    let w := tup [commonInput lam C,unary first,raw]
    have h0 : field 0 w = commonInput lam C := hF 0 ![commonInput lam C,unary first,raw]
    have h1 : field 1 w = unary first := hF 1 ![commonInput lam C,unary first,raw]
    have h2 : field 2 w = raw := hF 2 ![commonInput lam C,unary first,raw]
    have hWidth : widthWord w = tup ((protocolPreparationCoinWidths lam C).map unary) := by
      change widths (field 0 w) = _
      rw [h0,hw]
    have hJob : jobWord w = preparationJobsCode js := by
      change jobs (field 0 w) = _
      rw [h0,hj]
    have hJobN : jobCount w = unary js.length := by
      change count (jobWord w) = _
      rw [hJob,preparationJobsCode,hc,List.length_map]
    have hSn : count (widthWord w) = unary (protocolPreparationCoinWidths lam C).length := by
      rw [hWidth,hc,List.length_map]
    have hSegmentsEq : segments w = tup (List.ofFn tape :: ss.tail) := by
      change split (tup [field 1 w,widthWord w,field 2 w,count (widthWord w)]) = _
      rw [h1,h2,hSn,hWidth,hs]
      exact congrArg tup (protocolPreparationTapeSegments lam C first raw)
    have hπEq : πTape w = List.ofFn tape := by
      change firstField (segments w) = _
      rw [hSegmentsEq,show tup (List.ofFn tape::ss.tail) = tup [] ++ selfDelim (List.ofFn tape) ++ tup ss.tail by
        simp only [tup,List.flatMap_cons,List.flatMap_nil,List.nil_append]]
      exact hf [] rfl (List.ofFn tape) (tup ss.tail)
    have hTapes : ss.tail.length = js.length := protocolPreparationRunTapes_length lam C first raw
    have hRunsEq : runs w = tup ss.tail := by
      change tail (tup [segments w,jobCount w]) = _
      rw [hSegmentsEq,hJobN,← hTapes,ht]
    have hHead : planHeader w = tup [runPlanHeader v ell bits,List.ofFn tape] := by
      change tup [header (field 0 w),πTape w] = _
      rw [h0,hh,hπEq]
      rfl
    change tup [planHeader w,jobWord w,runs w,jobCount w] = _
    rw [hHead,hJob,hRunsEq,hJobN]
    rfl

/-- Generate the complete verifier-only plan table from the original
common input, the tape boundary, and the original tape. -/
theorem protocolRosterPlansFromTape_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C first (raw : Str),
      f (tup [commonInput lam C,unary first,raw]) =
        tup ((protocolRosterPlansFromTape lam C first raw).map MBQCCopyPlan.encode) := by
  obtain ⟨input,hInput,hi⟩ := protocolRosterInputFromTape_polytime
  obtain ⟨plans,hPlans,hp⟩ := preparationRosterPlans_polytime
  refine ⟨plans ∘ input,hPlans.comp hInput,?_⟩
  intro lam C first raw
  change plans (input (tup [commonInput lam C,unary first,raw])) = _
  rw [hi]
  exact hp _ (protocolAuthLevel_positive lam C) _ _ (protocolPermutationTape lam C first raw) _ _
    (protocolPreparationRunTapes_length lam C first raw).symm

end QSampVerif
