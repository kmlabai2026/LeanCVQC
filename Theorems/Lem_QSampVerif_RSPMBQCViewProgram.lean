import Theorems.Lem_QSampVerif_RSPMBQCFrontInput
import Theorems.Lem_QSampVerif_RSPPrivatePlanSetup

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private theorem rspConfigurationFromView_polytime {config : Str → Str} (hConfig : PolyTimeComputable config) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)),
      f (V.view x tape tr) = config (tup [x,tape]) := by
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  refine ⟨fun w => config (tup [field 0 w,field 1 w]),hConfig.comp ((hField 0).tup2 (hField 1)),?_⟩
  intro V x tape tr
  let row := tup (tr.flatMap fun pair => [pair.1.take (V.msgBound x),pair.2.take (V.msgBound x)])
  change config (tup [field 0 (V.view x tape tr),field 1 (V.view x tape tr)]) = _
  rw [show field 0 (V.view x tape tr) = x from hF 0 ![x,tape,row],
    show field 1 (V.view x tape tr) = tape from hF 1 ![x,tape,row]]

/-- Access the internally normalized settings in every phase. Computing
them from the common input and tape gives exactly the same settings on
each clipped transcript prefix. -/
theorem rspPrivateSetupView_polytime {config : Str → Str} (hConfig : PolyTimeComputable config) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (p : RSPPublicSetup) (plans : List MBQCCopyPlan),
        config (tup [x,tape]) = tup [p.encode,tup (plans.map MBQCCopyPlan.encode)] → f (V.view x tape tr) = p.encode := by
  obtain ⟨record,hRecord,hr⟩ := rspConfigurationFromView_polytime hConfig
  obtain ⟨setup,hSetup,hs⟩ := tupField_polytime (0 : Fin 2)
  refine ⟨setup ∘ record,hSetup.comp hRecord,?_⟩
  intro V x tape tr p plans h
  change setup (record (V.view x tape tr)) = _
  rw [hr V x tape tr,h]
  exact hs ![p.encode,tup (plans.map MBQCCopyPlan.encode)]

/-- Construct the input to the staged verifier on its original clipped
view. Only the public copy dimensions are computed from common input
alone. The private configuration and pads are read from the tape. -/
theorem rspMBQCViewInput_polytime {S : QFHEScheme} (hS : S.Efficient)
    {config geometry : Str → Str} (hConfig : PolyTimeComputable config) (hGeometry : PolyTimeComputable geometry) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (p : RSPPublicSetup) (plans : List MBQCCopyPlan),
        config (tup [x,tape]) = tup [p.encode,tup (plans.map MBQCCopyPlan.encode)] →
        geometry x = tup ((plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.code) →
        let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
        let sourceBits := rspAttemptCount p.calibration p.modes.length p.defect*rspAttemptCoinWidth S p.security p.depth p.bits
        let m := mbqcPlanVertices plans
        f (V.view x tape tr) = rspPreparedMBQCInput sourceRounds (sourceRounds+mbqcPlanEdgeRounds plans) m
          (mbqcKeyTape tape sourceBits m) (mbqcMaskTape tape sourceBits m) (V.view x tape tr) plans := by
  obtain ⟨record,hRecord,hr⟩ := rspConfigurationFromView_polytime hConfig
  obtain ⟨bounds,hBounds,hb⟩ := rspPrivatePlanSourceLengths_polytime hS
  obtain ⟨input,hInput,hi⟩ := rspMBQCFrontInput_polytime
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let param (j : Fin 2) := field j ∘ record
  have hParam (j : Fin 2) : PolyTimeComputable (param j) := (hField j).comp hRecord
  let length (j : Fin 2) := field j ∘ bounds ∘ param 0
  have hLength (j : Fin 2) : PolyTimeComputable (length j) := (hField j).comp (hBounds.comp (hParam 0))
  let shapes := geometry ∘ common
  have hShapes : PolyTimeComputable shapes := hGeometry.comp hCommon
  let identity := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdentity : PolyTimeComputable identity := StringTransducers.rewriteBits_polytime ..
  let packet (w : Str) := tup [length 0 w,length 1 w,shapes w,param 1 w,identity w]
  have hPacket : PolyTimeComputable packet := by
    apply tuple_polytime [length 0,length 1,shapes,param 1,identity]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hLength 0
    · exact hLength 1
    · exact hShapes
    · exact hParam 1
    · exact hIdentity
  refine ⟨input ∘ packet,hInput.comp hPacket,?_⟩
  intro V x tape tr p plans hConfigEq hGeometryEq sourceRounds sourceBits m
  let view := V.view x tape tr
  let planBank := tup (plans.map MBQCCopyPlan.encode)
  have hP (j : Fin 2) : param j view = (![p.encode,planBank] : Fin 2 → Str) j := by
    change field j (record view) = _
    rw [hr V x tape tr,hConfigEq]
    exact hF j ![p.encode,planBank]
  have hL (j : Fin 2) : length j view = (![unary sourceRounds,unary sourceBits] : Fin 2 → Str) j := by
    change field j (bounds (param 0 view)) = _
    rw [show param 0 view = p.encode from hP 0,hb]
    exact hF j ![unary sourceRounds,unary sourceBits]
  have hGeo : shapes view = tup ((plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.code) := by
    change geometry (common view) = _
    let record := tup (tr.flatMap fun (pair : Str × Str) => [pair.1.take (V.msgBound x),pair.2.take (V.msgBound x)])
    rw [show common view = x from hc ![x,tape,record]]
    exact hGeometryEq
  have hId : identity view = view := by simp [identity,StringTransducers.rewriteBits]
  change input (packet view) = _
  dsimp only [packet]
  rw [hL 0,hL 1,hGeo,hP 1,hId]
  exact hi V x tape tr sourceRounds sourceBits plans

end QSampVerif.HNTest
