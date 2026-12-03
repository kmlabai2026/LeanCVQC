import Theorems.Lem_QSampVerif_ProtocolPreparationGeometry
import Theorems.Lem_QSampVerif_RSPPublicFrontGeometry
import Theorems.Lem_QSampVerif_RSPMessageCap

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Use a bounded fair tape for the source's rational draw probabilities. -/
def protocolCoinPrecision (μ : ℕ) : ℕ := μ^3+1

private theorem frontCap_program :
    HasProgram (fun a : Fin 5 → ℕ =>
      rspHonestMessageCap (a 0) (a 1) (a 2) (a 3) + a 4) := by
  let side := argument (0 : Fin 5)
  let n := argument (1 : Fin 5)
  have hTag : HasProgram (fun a : Fin 5 → ℕ => rspTagPacketBound (a 0) (a 1)) :=
    add (mul (constant 2) (add side (mul n (add (mul (constant 2) n) (constant 1))))) (constant 2)
  have hSquare : HasProgram (fun a : Fin 5 → ℕ => (a 0)^2) := by simpa only [pow_two] using mul side side
  exact add (add (add (add (add (add (argument 2) (constant questionCap)) hTag) (argument 3))
    (constant 9)) (mul (constant 8) hSquare)) (argument 4)

/-- The classical packet cap includes the source's largest possible
honest message and can be extended to cover the later native reports. -/
def protocolFrontCap (p : RSPPublicSetup) (source : PublicSource) (suffixCap : ℕ) : ℕ :=
  rspHonestMessageCap p.side (rspAttemptCount p.calibration p.modes.length p.defect)
    source.packetSize source.reports + suffixCap

theorem protocolFrontCap_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (p : RSPPublicSetup) (source : PublicSource) (suffixCap : ℕ),
      f (tup [p.encode,source.serialInput,unary suffixCap]) =
        unary (protocolFrontCap p source suffixCap) := by
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  choose config hConfig hC using (fun i : Fin 5 => tupField_polytime i)
  choose source hSource hS using (fun i : Fin 6 => tupField_polytime i)
  let first : Fin 3 → (Fin 6 → ℕ) → ℕ := ![fun a => a 0,fun a => a 1,fun a => a 2]
  have hFirst (i : Fin 3) : HasProgram (first i) := by
    fin_cases i
    · exact argument 0
    · exact argument 1
    · exact argument 2
  obtain ⟨attempts,hAttempts,ha⟩ := reindex rspAttemptCount_program first hFirst
  obtain ⟨cap,hCap,hc⟩ := frontCap_program
  let fields := [config 1 ∘ field 0,attempts ∘ config 0 ∘ field 0,source 3 ∘ field 1,source 2 ∘ field 1,field 2]
  have hFields : PolyTimeComputable (fun w => tup (fields.map fun g => g w)) := by
    apply tuple_polytime
    intro g hg
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact (hConfig 1).comp (hField 0)
    · exact hAttempts.comp ((hConfig 0).comp (hField 0))
    · exact (hSource 3).comp (hField 1)
    · exact (hSource 2).comp (hField 1)
    · exact hField 2
  refine ⟨fun w => cap (tup (fields.map fun g => g w)),hCap.comp hFields,?_⟩
  intro p d suffixCap
  let w := tup [p.encode,d.serialInput,unary suffixCap]
  have hFieldsEq (i : Fin 3) : field i w = (![p.encode,d.serialInput,unary suffixCap] : Fin 3 → Str) i :=
    hF i ![p.encode,d.serialInput,unary suffixCap]
  have hN : attempts (config 0 (field 0 w)) = unary (rspAttemptCount p.calibration p.modes.length p.defect) := by
    rw [show field 0 w = p.encode from hFieldsEq 0,show config 0 p.encode = input p.numerals from hC 0 p.fields,ha]
    rfl
  have hR : config 1 (field 0 w) = unary p.side := by
    rw [show field 0 w = p.encode from hFieldsEq 0]
    exact hC 1 p.fields
  have hPacket : source 3 (field 1 w) = unary d.packetSize := by
    rw [show field 1 w = d.serialInput from hFieldsEq 1]
    exact hS 3 ![unary d.data,unary d.gates,unary d.reports,unary d.packetSize,unary d.circuit.k,d.circuit.code]
  have hReport : source 2 (field 1 w) = unary d.reports := by
    rw [show field 1 w = d.serialInput from hFieldsEq 1]
    exact hS 2 ![unary d.data,unary d.gates,unary d.reports,unary d.packetSize,unary d.circuit.k,d.circuit.code]
  change cap (tup (fields.map fun g => g w)) = _
  simp only [fields,List.map_cons,List.map_nil,Function.comp_apply,hR,hN,hPacket,hReport,
    show field 2 w = unary suffixCap from hFieldsEq 2]
  exact hc ![p.side,rspAttemptCount p.calibration p.modes.length p.defect,d.packetSize,d.reports,suffixCap]

/-- Public code, QFHE requests, source dimensions, and the resource-specific
MBQC geometry of the concrete target. The padded modes used to determine
the cap contain only public size information. -/
noncomputable def protocolFrontParameters (source : PublicSource) (b lam : ℕ) (C : TargetCircuit) (suffixCap : ℕ) : Str :=
  let μ := protocolScale lam C.encode.length
  let ds := protocolPreparationGeometry lam C
  let p := rspSetupFromPublicGeometry μ (8*μ) (μ^b) protocolSourceDepth (protocolCoinPrecision μ) 0 ds source.circuit.code
  tup [unary μ,unary (8*μ),unary (μ^b),unary protocolSourceDepth,unary (protocolCoinPrecision μ),
    unary (protocolFrontCap p source suffixCap),tup (ds.map MBQCDimensions.code),source.circuit.code]

/-- Use the supplied source family to set the common preparation geometry
and the message capacity for both preparation and the continuation. -/
theorem protocolFrontParametersFromSource_polytime {S : QFHEScheme} (b : ℕ)
    (family : ℕ → TargetCircuit → PublicSource) {source : Str → Str} (hSource : PolyTimeComputable source)
    (hs : ∀ lam C,
      let μ := protocolScale lam C.encode.length
      let d := family lam C
      source (commonInput lam C) = d.serialInput ∧ d.circuit = sourceCircuit ∧
        SourcePacketsFit S (μ^b) protocolSourceDepth d.packetSize d.data d.gates d.reports)
    {suffix : Str → Str} (hSuffix : PolyTimeComputable suffix) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ lam C,
        f (commonInput lam C) = protocolFrontParameters (family lam C) b lam C (suffix (commonInput lam C)).length := by
  obtain ⟨request,hRequest,hr⟩ := protocolSourceRequest_polytime b
  obtain ⟨scale,hScale,hμ⟩ := protocolScale_polytime
  obtain ⟨native,hNative,hn⟩ := protocolNativeParametersFromCommon_polytime
  obtain ⟨geo,hGeo,hg⟩ := protocolPreparationGeometry_polytime
  obtain ⟨setup,hSetup,hSet⟩ := rspSetupFromPublicGeometry_polytime
  obtain ⟨cap,hCap,hc⟩ := protocolFrontCap_polytime
  obtain ⟨defectField,hDefectField,hDefectAt⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨cutoffField,hCutoffField,hCutoffAt⟩ := TupleFieldEmitter.extractField_polytime 2
  obtain ⟨securityField,hSecurityField,hSecurityAt⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨levelField,hLevelField,hLevelAt⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨code,hCode,hcCode⟩ := tupField_polytime (5 : Fin 6)
  let inc := StringTransducers.rewriteBits [true] [] (fun b => [b])
  have hInc : PolyTimeComputable inc := StringTransducers.rewriteBits_polytime ..
  let defect := defectField ∘ native
  let κ := securityField ∘ request
  let level := levelField ∘ request
  let bits := inc ∘ cutoffField ∘ native
  let evalCode := code ∘ source
  let null := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hNull : PolyTimeComputable null := StringTransducers.rewriteBits_polytime ..
  let base (w : Str) := tup [scale w,defect w,κ w,level w,bits w,null w,geo w,evalCode w]
  have hDefect : PolyTimeComputable defect := hDefectField.comp hNative
  have hκ : PolyTimeComputable κ := hSecurityField.comp hRequest
  have hLevel : PolyTimeComputable level := hLevelField.comp hRequest
  have hBits : PolyTimeComputable bits := hInc.comp (hCutoffField.comp hNative)
  have hEvalCode : PolyTimeComputable evalCode := hCode.comp hSource
  have hBase : PolyTimeComputable base := by
    apply tuple_polytime [scale,defect,κ,level,bits,null,geo,evalCode]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hScale
    · exact hDefect
    · exact hκ
    · exact hLevel
    · exact hBits
    · exact hNull
    · exact hGeo
    · exact hEvalCode
  let padding := (fun w : Str => unary w.length) ∘ suffix
  have hPadding : PolyTimeComputable padding := unaryLength_polytime.comp hSuffix
  let capInput (w : Str) := tup [setup (base w),source w,padding w]
  have hCapInput : PolyTimeComputable capInput := by
    apply tuple_polytime [setup ∘ base,source,padding]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hSetup.comp hBase
    · exact hSource
    · exact hPadding
  refine ⟨fun w => tup [scale w,defect w,κ w,level w,bits w,cap (capInput w),geo w,evalCode w],?_,?_⟩
  · apply tuple_polytime [scale,defect,κ,level,bits,cap ∘ capInput,geo,evalCode]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hScale
    · exact hDefect
    · exact hκ
    · exact hLevel
    · exact hBits
    · exact hCap.comp hCapInput
    · exact hGeo
    · exact hEvalCode
  · intro lam C
    let w := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let d := family lam C
    have hSourceEq : source w = d.serialInput := (hs lam C).1
    let v := Nat.clog 3 (μ^3)
    let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let rq := sourceRequest (μ^b) protocolSourceDepth
    let ds := protocolPreparationGeometry lam C
    have hScaleEq : scale w = unary μ := hμ lam C
    let tail := [unary ell,unary v,unary (3^v),unary (7^v),unary (4^ell),unary (14^ell)]
    have hNativeEq : native w = tup ([unary (8*μ),unary (256*(8*μ)),unary (μ^3)] ++ tail) := hn lam C
    have hDefEq : defect w = unary (8*μ) := by
      change defectField (native w) = _
      rw [hNativeEq]
      exact hDefectAt [] rfl (unary (8*μ)) (tup ([unary (256*(8*μ)),unary (μ^3)] ++ tail))
    have hKEq : κ w = unary (μ^b) := by
      change securityField (request w) = _
      rw [show request w = rq.serialInput from hr lam C]
      exact hSecurityAt [] rfl (unary rq.security)
        (tup [unary rq.level,unary rq.plaintextSize,unary rq.circuit.k,rq.circuit.code])
    have hLEq : level w = unary protocolSourceDepth := by
      change levelField (request w) = _
      rw [show request w = rq.serialInput from hr lam C]
      have hFrame : rq.serialInput = tup [unary rq.security] ++ selfDelim (unary rq.level) ++
          tup [unary rq.plaintextSize,unary rq.circuit.k,rq.circuit.code] := by
        simp [Request.serialInput,tup,List.append_assoc]
      rw [hFrame]
      exact hLevelAt [unary rq.security] rfl (unary rq.level)
        (tup [unary rq.plaintextSize,unary rq.circuit.k,rq.circuit.code])
    have hCutEq : cutoffField (native w) = unary (μ^3) := by
      rw [hNativeEq]
      have hSplit : tup ([unary (8*μ),unary (256*(8*μ)),unary (μ^3)] ++ tail) =
          tup [unary (8*μ),unary (256*(8*μ))] ++ selfDelim (unary (μ^3)) ++ tup tail := by
        simp [tup,List.append_assoc]
      rw [hSplit]
      exact hCutoffAt [unary (8*μ),unary (256*(8*μ))] rfl (unary (μ^3)) (tup tail)
    have hPEq : bits w = unary (protocolCoinPrecision μ) := by
      change inc (cutoffField (native w)) = _
      rw [hCutEq]
      simp [inc,StringTransducers.rewriteBits,unary,protocolCoinPrecision,List.replicate_succ]
    have hNullEq : null w = unary 0 := by simp [null,StringTransducers.rewriteBits,unary]
    have hCodeEq : evalCode w = d.circuit.code := by
      change code (source w) = _
      rw [hSourceEq]
      exact hcCode ![unary d.data,unary d.gates,unary d.reports,unary d.packetSize,unary d.circuit.k,d.circuit.code]
    have hGeoEq : geo w = tup (ds.map MBQCDimensions.code) := hg lam C
    have hCapEq : cap (capInput w) =
        unary (protocolFrontCap
          (rspSetupFromPublicGeometry μ (8*μ) (μ^b) protocolSourceDepth (protocolCoinPrecision μ) 0 ds d.circuit.code)
          d (suffix w).length) := by
      let p := rspSetupFromPublicGeometry μ (8*μ) (μ^b) protocolSourceDepth
        (protocolCoinPrecision μ) 0 ds d.circuit.code
      have hBaseEq : setup (base w) = p.encode := by
        change setup (tup [scale w,defect w,κ w,level w,bits w,null w,geo w,evalCode w]) = _
        rw [hScaleEq,hDefEq,hKEq,hLEq,hPEq,hNullEq,hCodeEq,hGeoEq]
        exact hSet μ (8*μ) (μ^b) protocolSourceDepth (protocolCoinPrecision μ) 0 ds d.circuit.code
      change cap (tup [setup (base w),source w,unary (suffix w).length]) = _
      rw [hBaseEq,hSourceEq]
      exact hc p d (suffix w).length
    change tup [scale w,defect w,κ w,level w,bits w,cap (capInput w),geo w,evalCode w] = _
    rw [hScaleEq,hDefEq,hKEq,hLEq,hPEq,hCapEq,hCodeEq,hGeoEq]
    rfl

theorem protocolFrontParametersWithSource_polytime {S : QFHEScheme} (hS : S.Efficient) (b : ℕ)
    {suffix : Str → Str} (hSuffix : PolyTimeComputable suffix) :
    ∃ (family : ℕ → TargetCircuit → PublicSource) (f encodeSource : Str → Str),
      PolyTimeComputable f ∧ PolyTimeComputable encodeSource ∧
      ∀ lam C,
        let μ := protocolScale lam C.encode.length
        let source := family lam C
        f (commonInput lam C) = protocolFrontParameters source b lam C (suffix (commonInput lam C)).length ∧
          source.circuit = sourceCircuit ∧
          SourcePacketsFit S (μ^b) protocolSourceDepth source.packetSize source.data source.gates source.reports ∧
          encodeSource (commonInput lam C) = source.serialInput := by
  obtain ⟨family,source,hSource,hs⟩ := protocolSourcePublicFamily hS b
  obtain ⟨f,hF,h⟩ := protocolFrontParametersFromSource_polytime b family hSource hs hSuffix
  refine ⟨family,f,source,hF,hSource,fun lam C => ?_⟩
  obtain ⟨hEncode,hCircuit,hFit⟩ := hs lam C
  exact ⟨h lam C,hCircuit,hFit,hEncode⟩

theorem protocolFrontParameters_polytime {S : QFHEScheme} (hS : S.Efficient) (b : ℕ)
    {suffix : Str → Str} (hSuffix : PolyTimeComputable suffix) :
    ∃ (family : ℕ → TargetCircuit → PublicSource) (f : Str → Str), PolyTimeComputable f ∧
      ∀ lam C,
        let μ := protocolScale lam C.encode.length
        let source := family lam C
        f (commonInput lam C) = protocolFrontParameters source b lam C (suffix (commonInput lam C)).length ∧
          source.circuit = sourceCircuit ∧
          SourcePacketsFit S (μ^b) protocolSourceDepth source.packetSize source.data source.gates source.reports := by
  obtain ⟨family,f,_,hf,_,h⟩ := protocolFrontParametersWithSource_polytime hS b hSuffix
  exact ⟨family,f,hf,fun lam C => ⟨(h lam C).1,(h lam C).2.1,(h lam C).2.2.1⟩⟩

end QSampVerif.HNTest.NativeMeasurement
