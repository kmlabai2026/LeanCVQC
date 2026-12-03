import Theorems.Lem_QSampVerif_ProtocolFrontProver

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval

variable {sourceFn tagFn : Str → Str}
    (B : TM2ComputableInPolyTime (id : Str → Str) id sourceFn) [∀ k, Fintype (B.tm.Γ k)]
    (M : TM2ComputableInPolyTime (id : Str → Str) id tagFn) [∀ k, Fintype (M.tm.Γ k)]

/-- Public addresses of the preparation prover's complete core and the
start of its chronological retained computation bank. -/
theorem protocolPreparationFrontLayout_polytime
    (family : ℕ → TargetCircuit → PublicSource)
    (hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit)
    {serialize : Str → Str} (hSerialize : PolyTimeComputable serialize)
    (hFamily : ∀ lam C, serialize (commonInput lam C) = (family lam C).serialInput) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ lam C, f (commonInput lam C) =
        tup [unary (protocolPreparationFrontProver B M family hCircuit lam C).n,
          unary (routedComputationBase M.toTM2ComputableAux (protocolPreparationFrontSchedule B M family hCircuit lam C))] := by
  obtain ⟨prepare,hPrepare,hp⟩ := protocolPreparationRoutedInput_polytime family hSerialize hFamily
  obtain ⟨route,hRoute,hr⟩ := rspPublicRoutedInput_polytime B M
  obtain ⟨_,encode,hEncode,he⟩ := protocolPreparationFrontProver_qpt B M family hCircuit hSerialize hFamily
  obtain ⟨span,hSpan,hs⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨base,hBase,hb⟩ := tupField_polytime (1 : Fin 3)
  have hSpanAt (a b : Str) : span (tup [a,b]) = a := hs ![a,b]
  have hBaseAt (a b c : Str) : base (tup [a,b,c]) = b := hb ![a,b,c]
  let size := span ∘ encode
  have hSize : PolyTimeComputable size := hSpan.comp hEncode
  let start := base ∘ route ∘ prepare
  have hStart : PolyTimeComputable start := hBase.comp (hRoute.comp hPrepare)
  refine ⟨fun w => tup [size w,start w],hSize.tup2 hStart,?_⟩
  intro lam C
  let x := commonInput lam C
  let front := protocolPreparationFrontProver B M family hCircuit lam C
  let d := protocolPreparationFrontSchedule B M family hCircuit lam C
  let ds := protocolPreparationGeometry lam C
  let src := family lam C
  let p := protocolPreparationPublicSetup lam C
  let t := protocolPreparationPublicAttempts lam C
  let origin := routedComputationBase M.toTM2ComputableAux d
  have hWidth : 11 ≤ src.circuit.k := by
    rw [show src.circuit = sourceCircuit from hCircuit lam C]
    decide
  have hI : prepare x = rspPublicRoutedInput src p.side t ds := hp lam C
  have hR : route (prepare x) = routedSourceMBQCInput M.toTM2ComputableAux d ds := by
    rw [hI]
    exact hr src p.side t hWidth ds
  have hStart' : start x = unary origin := by
    change base (route (prepare x)) = unary origin
    rw [hR]
    change base (tup [d.serializationInput,unary origin,tup (ds.map MBQCDimensions.code)]) = unary origin
    exact hBaseAt _ _ _
  have hSize' : size x = unary front.n := by
    change span (encode x) = _
    rw [show encode x = front.encode from he lam C]
    change span (tup [unary front.n,tup (front.steps.map NativeRoundSerializer.roundCode)]) = unary front.n
    exact hSpanAt _ _
  change tup [size x,start x] = tup [unary front.n,unary origin]
  rw [hSize',hStart']

/-- The actual prepared copy geometry fits at the public retained-bank
address within the unchanged original prover core. -/
theorem protocolPreparationFrontLayout_fits
    (family : ℕ → TargetCircuit → PublicSource) (hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit)
    (lam : ℕ) (C : TargetCircuit) (plans : List MBQCCopyPlan)
    (hGeo : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C) :
    let d := protocolPreparationFrontSchedule B M family hCircuit lam C
    let base := routedComputationBase M.toTM2ComputableAux d
    base+mbqcPlanVertices plans ≤ (protocolPreparationFrontProver B M family hCircuit lam C).n := by
  intro d base
  let ds := protocolPreparationGeometry lam C
  have hCount : mbqcPlanVertices plans = mbqcVertexCount ds := by
    unfold mbqcPlanVertices
    rw [hGeo]
    rfl
  have hFit := routedComputationBase_fits M.toTM2ComputableAux d ds
    (rspPublicRoutedSchedule_data_fit B M (family lam C) (protocolPreparationPublicSetup lam C).side
      (protocolPreparationPublicAttempts lam C) (by rw [hCircuit]; decide) ds (protocolPreparationPublic_fits lam C))
  have hAmbient : d.tag.width M.toTM2ComputableAux ≤ (protocolPreparationFrontProver B M family hCircuit lam C).n :=
    Nat.le_add_right _ _
  rw [hCount]
  exact hFit.trans hAmbient

end QSampVerif.HNTest.NativeMeasurement
