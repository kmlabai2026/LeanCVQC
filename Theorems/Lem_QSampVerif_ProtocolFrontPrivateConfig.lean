import Theorems.Lem_QSampVerif_ProtocolRosterFromTape
import Theorems.Lem_QSampVerif_RSPFrontPublicBounds

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- First private preparation position, after the source, graph pad, and
measurement mask tapes. Its offset depends only on public geometry. -/
def rspFrontPreparationOffset (S : QFHEScheme) (p : RSPPublicSetup) (plans : List MBQCCopyPlan) : ℕ :=
  rspAttemptCount p.calibration p.modes.length p.defect * rspAttemptCoinWidth S p.security p.depth p.bits +
    4*mbqcPlanVertices plans+mbqcPlanVertices plans

private def geometryPlans (ds : List MBQCDimensions) : List MBQCCopyPlan :=
  ds.map fun d => ⟨⟨d.1,d.2,none⟩,[]⟩

private theorem geometryPlans_dimensions (ds : List MBQCDimensions) :
    (geometryPlans ds).map MBQCCopyPlan.dimensions = ds := by
  induction ds with
  | nil => rfl
  | cons x xs ih => cases x; exact congrArg (List.cons _) ih

private theorem rspFrontPreparationOffset_of_dimensions (S : QFHEScheme) (C₀ d κ depth bits cap : ℕ)
    (plans qs : List MBQCCopyPlan) (h : plans.map MBQCCopyPlan.dimensions = qs.map MBQCCopyPlan.dimensions)
    (code : Str) :
    rspFrontPreparationOffset S
        (rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (plans.map MBQCCopyPlan.shape)) code) plans =
      rspFrontPreparationOffset S
        (rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (qs.map MBQCCopyPlan.shape)) code) qs := by
  have hLen := (rspSetupFromPublicGeometry_sameSizes C₀ d κ depth bits cap plans code).2
  rw [h] at hLen
  have hModes := congrFun (hLen.symm.trans (rspSetupFromPublicGeometry_sameSizes C₀ d κ depth bits cap qs code).2) 1
  have hVerts : mbqcPlanVertices plans = mbqcPlanVertices qs := congrArg (fun ds => (ds.map MBQCDimensions.vertices).sum) h
  change rspAttemptCount C₀ _ d * rspAttemptCoinWidth S κ depth bits + _ + _ =
    rspAttemptCount C₀ _ d * rspAttemptCoinWidth S κ depth bits + _ + _
  rw [show (rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (plans.map MBQCCopyPlan.shape)) code).modes.length =
    (rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (qs.map MBQCCopyPlan.shape)) code).modes.length from hModes,hVerts]

private theorem publicPreparationOffset_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (C₀ d κ depth bits cap : ℕ) (plans : List MBQCCopyPlan) (code : Str),
      let ds := plans.map MBQCCopyPlan.dimensions
      let p := rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (plans.map MBQCCopyPlan.shape)) code
      f (tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,tup (ds.map MBQCDimensions.code),code]) =
        unary (rspFrontPreparationOffset S p plans) := by
  obtain ⟨bounds,hBounds,hb⟩ := rspFrontPublicBounds_polytime hS
  obtain ⟨boundary,hBoundary,he⟩ := TupleFieldEmitter.extractField_polytime 1
  refine ⟨boundary ∘ bounds,hBoundary.comp hBounds,?_⟩
  intro C₀ d κ depth bits cap plans code ds p
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  let r := unary (2*N+1+mbqcPlanEdgeRounds plans+(ds.map MBQCDimensions.terminalRounds).sum)
  let c := unary (rspFrontPreparationOffset S p plans)
  let w := tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,tup (ds.map MBQCDimensions.code),code]
  have hBoundsEq : bounds w = tup [r,c,unary cap] := hb C₀ d κ depth bits cap plans code
  change boundary (bounds w) = c
  rw [hBoundsEq,show tup [r,c,unary cap] = tup [r] ++ selfDelim c ++ tup [unary cap] by
    simp only [tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]]
  exact he [r] rfl c (tup [unary cap])

/-- Replace the public geometry field with the full encoded private plan
word and normalize the requested source settings from the same word. -/
private theorem setupConfigWord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (C₀ d κ depth bits cap : ℕ) (plans : List MBQCCopyPlan) (geometry code : Str),
      let planWord := tup (plans.map MBQCCopyPlan.encode)
      let p := rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (plans.map MBQCCopyPlan.shape)) code
      f (tup [tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,geometry,code],planWord]) =
        tup [p.encode,planWord] := by
  obtain ⟨setup,hSetup,hs⟩ := rspSetupFromPrivatePlans_polytime
  choose pair hPair hP using (fun i : Fin 2 => tupField_polytime i)
  choose field hField hF using (fun i : Fin 8 => tupField_polytime i)
  let item (i : Fin 8) := field i ∘ pair 0
  have hItem (i : Fin 8) : PolyTimeComputable (item i) := (hField i).comp (hPair 0)
  let args (w : Str) := tup [item 0 w,item 1 w,item 2 w,item 3 w,item 4 w,item 5 w,pair 1 w,item 7 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [item 0,item 1,item 2,item 3,item 4,item 5,pair 1,item 7]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hItem 0
    · exact hItem 1
    · exact hItem 2
    · exact hItem 3
    · exact hItem 4
    · exact hItem 5
    · exact hPair 1
    · exact hItem 7
  refine ⟨fun w => tup [setup (args w),pair 1 w],(hSetup.comp hArgs).tup2 (hPair 1),?_⟩
  intro C₀ d κ depth bits cap plans geometry code planWord p
  let a : Fin 8 → Str := ![unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,geometry,code]
  let w := tup [tup (List.ofFn a),planWord]
  have h0 : pair 0 w = tup (List.ofFn a) := hP 0 ![tup (List.ofFn a),planWord]
  have h1 : pair 1 w = planWord := hP 1 ![tup (List.ofFn a),planWord]
  have hValue (i : Fin 8) : item i w = a i := by
    change field i (pair 0 w) = _
    rw [h0]
    exact hF i a
  have hSet : setup (args w) = p.encode := by
    change setup (tup [item 0 w,item 1 w,item 2 w,item 3 w,item 4 w,item 5 w,pair 1 w,item 7 w]) = _
    rw [show item 0 w = unary C₀ from hValue 0,show item 1 w = unary d from hValue 1,
      show item 2 w = unary κ from hValue 2,show item 3 w = unary depth from hValue 3,
      show item 4 w = unary bits from hValue 4,show item 5 w = unary cap from hValue 5,
      h1,show item 7 w = code from hValue 7]
    exact hs C₀ d κ depth bits cap plans code
  change tup [setup (args w),pair 1 w] = _
  rw [hSet,h1]

/-- Reconstruct the verifier's private preparation table at the end of
its actual source, pad and measurement-mask tape. The boundary is derived
from the common input before the private copy choices are evaluated. -/
theorem protocolFrontPrivateConfig_polytime {S : QFHEScheme} (hS : S.Efficient)
    {parameters : Str → Str} (hParameters : PolyTimeComputable parameters) :
    ∃ (offset config : Str → Str), PolyTimeComputable offset ∧ PolyTimeComputable config ∧
      ∀ lam C (C₀ d κ depth bits cap : ℕ) (code tape : Str),
        let x := commonInput lam C
        let first := (offset x).length
        let plans := protocolRosterPlansFromTape lam C first tape
        let p := rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (plans.map MBQCCopyPlan.shape)) code
        parameters x = tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,
          tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code),code] →
        offset x = unary (rspFrontPreparationOffset S p plans) ∧
        config (tup [x,tape]) = tup [p.encode,tup (plans.map MBQCCopyPlan.encode)] := by
  obtain ⟨boundary,hBoundary,hb⟩ := publicPreparationOffset_polytime hS
  obtain ⟨roster,hRoster,hr⟩ := protocolRosterPlansFromTape_polytime
  obtain ⟨attach,hAttach,ha⟩ := setupConfigWord_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let offset := boundary ∘ parameters
  have hOffset : PolyTimeComputable offset := hBoundary.comp hParameters
  let plans (w : Str) := roster (tup [field 0 w,offset (field 0 w),field 1 w])
  have hPlans : PolyTimeComputable plans := by
    apply hRoster.comp
    apply tuple_polytime [field 0,offset ∘ field 0,field 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hOffset.comp (hField 0)
    · exact hField 1
  refine ⟨offset,fun w => attach (tup [parameters (field 0 w),plans w]),hOffset,
    hAttach.comp ((hParameters.comp (hField 0)).tup2 hPlans),?_⟩
  intro lam C C₀ d κ depth bits cap code tape x first actual p hParametersEq
  let ds := protocolPreparationGeometry lam C
  let ref := geometryPlans ds
  let q := rspSetupFromModes C₀ d κ depth bits cap (rspCopyModes (ref.map MBQCCopyPlan.shape)) code
  have hRef : ref.map MBQCCopyPlan.dimensions = ds := geometryPlans_dimensions ds
  have hAtRef := hb C₀ d κ depth bits cap ref code
  change boundary (tup [unary C₀,unary d,unary κ,unary depth,unary bits,unary cap,
    tup ((ref.map MBQCCopyPlan.dimensions).map MBQCDimensions.code),code]) = unary (rspFrontPreparationOffset S q ref) at hAtRef
  rw [hRef] at hAtRef
  have hOffsetEq : offset x = unary (rspFrontPreparationOffset S q ref) := (congrArg boundary hParametersEq).trans hAtRef
  have hActual : actual.map MBQCCopyPlan.dimensions = ds := protocolRosterPlansFromTape_geometry lam C first tape
  have hSame := rspFrontPreparationOffset_of_dimensions S C₀ d κ depth bits cap ref actual (hRef.trans hActual.symm) code
  have hOffsetActual : offset x = unary (rspFrontPreparationOffset S p actual) := hOffsetEq.trans (congrArg unary hSame)
  have hFirst : first = rspFrontPreparationOffset S p actual := (congrArg List.length hOffsetActual).trans List.length_replicate
  have hNat : offset x = unary first := hOffsetActual.trans (congrArg unary hFirst.symm)
  refine ⟨hOffsetActual,?_⟩
  let w := tup [x,tape]
  have hx : field 0 w = x := hF 0 ![x,tape]
  have hTape : field 1 w = tape := hF 1 ![x,tape]
  have hp : plans w = tup (actual.map MBQCCopyPlan.encode) := by
    change roster (tup [field 0 w,offset (field 0 w),field 1 w]) = _
    rw [hx,hTape,hNat,hr]
  change attach (tup [parameters (field 0 w),plans w]) = _
  rw [hx,hParametersEq,hp]
  exact ha C₀ d κ depth bits cap actual (tup (ds.map MBQCDimensions.code)) code

end QSampVerif.HNTest
