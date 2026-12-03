import Theorems.Lem_QSampVerif_ProtocolFrontVerifier
import Theorems.Lem_QSampVerif_RSPHonestMBQCPublic
import Theorems.Lem_QSampVerif_HNSourceUniformCompleteness

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeEvalProgram
open UnaryTupleArithmetic BoundedStackExecution Turing

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- Compute the public padded size from the ordered roster geometry. -/
def protocolPreparationPublicSetup (lam : ℕ) (C : TargetCircuit) : RSPPublicSetup :=
  let μ := protocolScale lam C.encode.length
  rspSetupFromPublicGeometry μ (8*μ) 0 0 0 0 (protocolPreparationGeometry lam C) []

def protocolPreparationPublicAttempts (lam : ℕ) (C : TargetCircuit) : ℕ :=
  let p := protocolPreparationPublicSetup lam C
  rspAttemptCount p.calibration p.modes.length p.defect

theorem protocolPreparationPublicSetup_valid (lam : ℕ) (C : TargetCircuit) :
    (protocolPreparationPublicSetup lam C).Valid := by
  let μ := protocolScale lam C.encode.length
  have hμ : 1 ≤ μ := by dsimp only [μ,protocolScale]; omega
  exact rspSetupFromModes_valid μ (8*μ) 0 0 0 0 _ [] hμ (by omega)

theorem protocolPreparationGeometry_columns (lam : ℕ) (C : TargetCircuit) (d : MBQCDimensions)
    (h : d ∈ protocolPreparationGeometry lam C) : 0 < d.2 := by
  unfold protocolPreparationGeometry preparationGeometry at h
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp h
  rw [List.eq_of_mem_replicate hk]
  simp [PreparationTreeKind.dimensions]

private theorem setupSameCounts (C₀ d κ depth bits cap : ℕ) (ds : List MBQCDimensions)
    (modes : List RSPComputationMode) (code : Str) (hArea : modes.length = (ds.map MBQCDimensions.vertices).sum) :
    let pub := rspSetupFromPublicGeometry C₀ d 0 0 0 0 ds []
    let priv := rspSetupFromModes C₀ d κ depth bits cap modes code
    pub.side = priv.side ∧ rspAttemptCount pub.calibration pub.modes.length pub.defect =
      rspAttemptCount priv.calibration priv.modes.length priv.defect := by
  simp only [rspSetupFromPublicGeometry,rspSetupFromModes,rspPaddedModes_length,List.length_replicate,hArea,and_self]

/-- Neither the secret real/trap choices nor the terminal reveal affect
the honest prover's public padded side or number of source attempts. -/
theorem protocolPreparationPublicSetup_sameSizes (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (suffixCap : ℕ) (plans : List MBQCCopyPlan) (hGeo : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C) :
    let pub := protocolPreparationPublicSetup lam C
    let priv := protocolPreparationFrontSetup source b lam C suffixCap plans
    pub.side = priv.side ∧ protocolPreparationPublicAttempts lam C = rspAttemptCount priv.calibration priv.modes.length priv.defect := by
  intro pub priv
  let μ := protocolScale lam C.encode.length
  let modes := rspCopyModes (plans.map MBQCCopyPlan.shape)
  let area := mbqcVertexCount (protocolPreparationGeometry lam C)
  have hArea : modes.length = area := by
    calc
      _ = mbqcPlanVertices plans := by
        change (rspCopyModes (plans.map MBQCCopyPlan.shape)).length = _
        rw [mbqcSourceModes_width]
        simp only [mbqcPlanVertices,List.map_map,Function.comp_def,MBQCCopyPlan.dimensions]
      _ = _ := congrArg mbqcVertexCount hGeo
  have hMatch := setupSameCounts μ (8*μ) (μ^b) protocolSourceDepth (protocolCoinPrecision μ)
    (protocolPreparationFrontCap source b lam C suffixCap) (protocolPreparationGeometry lam C) modes source.circuit.code hArea
  simpa only [pub,priv,protocolPreparationPublicSetup,protocolPreparationPublicAttempts,protocolPreparationFrontSetup] using hMatch

theorem protocolPreparationPublic_fits (lam : ℕ) (C : TargetCircuit) :
    mbqcVertexCount (protocolPreparationGeometry lam C) ≤ (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side := by
  let μ := protocolScale lam C.encode.length
  let m := mbqcVertexCount (protocolPreparationGeometry lam C)
  have hs : (protocolPreparationPublicSetup lam C).side = rspGridSide (max (8*μ) m) := by
    simp only [protocolPreparationPublicSetup,rspSetupFromPublicGeometry,rspSetupFromModes,List.length_replicate,μ,m,mbqcVertexCount]
  rw [hs]
  exact (Nat.le_max_right (8*μ) m).trans (rspGridSide_least _).1

private theorem protocolPreparationPublicSetup_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = (protocolPreparationPublicSetup lam C).encode := by
  obtain ⟨setup,hSetup,hSet⟩ := rspSetupFromPublicGeometry_polytime
  obtain ⟨scale,hScale,hs⟩ := protocolScale_polytime
  obtain ⟨geometry,hGeometry,hg⟩ := protocolPreparationGeometry_polytime
  let mul8 := StringTransducers.rewriteBits [] [] (fun _ => unary 8)
  have hMul : PolyTimeComputable mul8 := StringTransducers.rewriteBits_polytime ..
  let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  let args (w : Str) := tup [scale w,mul8 (scale w),empty w,empty w,empty w,empty w,geometry w,empty w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [scale,mul8 ∘ scale,empty,empty,empty,empty,geometry,empty]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hScale
    · exact hMul.comp hScale
    · exact hEmpty
    · exact hEmpty
    · exact hEmpty
    · exact hEmpty
    · exact hGeometry
    · exact hEmpty
  refine ⟨setup ∘ args,hSetup.comp hArgs,?_⟩
  intro lam C
  let μ := protocolScale lam C.encode.length
  let w := commonInput lam C
  have hEight : mul8 (unary μ) = unary (8*μ) := by
    have h (a : ℕ) : mul8 (unary a) = unary (8*a) := by
      induction a with
      | zero => rfl
      | succ a ih =>
        simp only [mul8,StringTransducers.rewriteBits,unary,List.replicate_succ,List.flatMap_cons,List.nil_append,List.append_nil] at ih ⊢
        rw [ih]
        change List.replicate 8 true ++ List.replicate (8*a) true = List.replicate (8*(a+1)) true
        rw [← List.replicate_add]
        congr 1
        omega
    exact h μ
  have hNull : empty w = [] := by simp [empty,StringTransducers.rewriteBits]
  change setup (args w) = _
  dsimp only [args]
  rw [hs,hEight,hNull,hg]
  exact hSet μ (8*μ) 0 0 0 0 (protocolPreparationGeometry lam C) []

private theorem protocolPreparationRoutedInput_polytime (family : ℕ → TargetCircuit → PublicSource)
    {serialize : Str → Str} (hSerialize : PolyTimeComputable serialize)
    (hFamily : ∀ lam C, serialize (commonInput lam C) = (family lam C).serialInput) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      let p := protocolPreparationPublicSetup lam C
      f (commonInput lam C) = rspPublicRoutedInput (family lam C) p.side (protocolPreparationPublicAttempts lam C)
        (protocolPreparationGeometry lam C) := by
  obtain ⟨setup,hSetup,hS⟩ := protocolPreparationPublicSetup_polytime
  obtain ⟨geometry,hGeometry,hG⟩ := protocolPreparationGeometry_polytime
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let first : Fin 3 → (Fin 6 → ℕ) → ℕ := ![fun a => a 0,fun a => a 1,fun a => a 2]
  have hFirst (j : Fin 3) : HasProgram (first j) := by
    fin_cases j
    · exact argument 0
    · exact argument 1
    · exact argument 2
  obtain ⟨count,hCount,hC⟩ := reindex rspAttemptCount_program first hFirst
  let side := field 1 ∘ setup
  let attempts := count ∘ field 0 ∘ setup
  have hSide : PolyTimeComputable side := (hField 1).comp hSetup
  have hAttempts : PolyTimeComputable attempts := hCount.comp ((hField 0).comp hSetup)
  refine ⟨fun w => tup [serialize w,side w,attempts w,geometry w],?_,?_⟩
  · apply tuple_polytime [serialize,side,attempts,geometry]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hSerialize
    · exact hSide
    · exact hAttempts
    · exact hGeometry
  · intro lam C p
    let w := commonInput lam C
    have hLoad : setup w = p.encode := hS lam C
    have hSideField (a : RSPPublicSetup) : field 1 a.encode = unary a.side := hF 1 a.fields
    have hHeaderField (a : RSPPublicSetup) : field 0 a.encode = input a.numerals := hF 0 a.fields
    have hNumerals (a : RSPPublicSetup) : count (input a.numerals) = unary (rspAttemptCount a.calibration a.modes.length a.defect) :=
      hC a.numerals
    have hR : side w = unary p.side := (congrArg (field 1) hLoad).trans (hSideField p)
    have hHeader : field 0 (setup w) = input p.numerals := (congrArg (field 0) hLoad).trans (hHeaderField p)
    have hN : attempts w = unary (protocolPreparationPublicAttempts lam C) :=
      (congrArg count hHeader).trans (hNumerals p)
    have hSrc := hFamily lam C
    have hGeo := hG lam C
    change tup [serialize w,side w,attempts w,geometry w] = tup [(family lam C).serialInput,unary p.side,
      unary (protocolPreparationPublicAttempts lam C),tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code)]
    rw [hSrc,hR,hN,hGeo]

variable {f tagFn : Str → Str}
variable (B : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (B.tm.Γ k)]
variable (M : TM2ComputableInPolyTime (id : Str → Str) id tagFn) [∀ k, Fintype (M.tm.Γ k)]

private theorem sourceWidth (params : PublicSource) (h : params.circuit = sourceCircuit) : 11 ≤ params.circuit.k := by
  rw [h]
  decide

/-- The actual source and routed tag prefix used by the preparation
prover has the public pad grid and source horizon. -/
def protocolPreparationFrontSchedule (family : ℕ → TargetCircuit → PublicSource)
    (hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit) (lam : ℕ) (C : TargetCircuit) :
    HonestRSPSchedule (protocolPreparationPublicSetup lam C).side :=
  rspPublicRoutedSchedule B M (family lam C) (protocolPreparationPublicSetup lam C).side
    (protocolPreparationPublicAttempts lam C) (sourceWidth (family lam C) (hCircuit lam C))

/-- The concrete honest preparation front, with both public interpreters
and all ordered native copies generated from the common input. -/
def protocolPreparationFrontProver (family : ℕ → TargetCircuit → PublicSource)
    (hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit) (lam : ℕ) (C : TargetCircuit) : Prover :=
  let p := protocolPreparationPublicSetup lam C
  let N := protocolPreparationPublicAttempts lam C
  let copies := protocolPreparationGeometry lam C
  let hWidth := sourceWidth (family lam C) (hCircuit lam C)
  let d := protocolPreparationFrontSchedule B M family hCircuit lam C
  routedSourceMBQCProver M.toTM2ComputableAux d copies
    (rspPublicRoutedSchedule_data_fit B M (family lam C) p.side N hWidth copies (protocolPreparationPublic_fits lam C))

theorem protocolPreparationFrontProver_qpt (family : ℕ → TargetCircuit → PublicSource)
    (hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit)
    {serialize : Str → Str} (hSerialize : PolyTimeComputable serialize)
    (hFamily : ∀ lam C, serialize (commonInput lam C) = (family lam C).serialInput) :
    IsQPTProver (protocolPreparationFrontProver B M family hCircuit) := by
  obtain ⟨input,hInput,hI⟩ := protocolPreparationRoutedInput_polytime family hSerialize hFamily
  obtain ⟨compile,hCompile,hC⟩ := rspPublicRoutedMBQCProver_polytime B M
  refine ⟨?_,compile ∘ input,hCompile.comp hInput,?_⟩
  · intro lam C
    let n := protocolPreparationPublicAttempts lam C
    let p := protocolPreparationPublicSetup lam C
    let hWidth := sourceWidth (family lam C) (hCircuit lam C)
    let d := rspPublicRoutedSchedule B M (family lam C) p.side n hWidth
    change (appendPlacedMBQC (d.prover M.toTM2ComputableAux) _ _ _).Valid
    exact appendPlacedMBQC_valid _ _ _ _ (d.prover_valid M.toTM2ComputableAux
      (twoStepProver_valid B.toTM2ComputableAux ((family lam C).bounds B) questionCap hWidth))
  · intro lam C
    change compile (input (commonInput lam C)) = _
    exact (congrArg compile (hI lam C)).trans (hC (family lam C) (protocolPreparationPublicSetup lam C).side
      (protocolPreparationPublicAttempts lam C) (sourceWidth (family lam C) (hCircuit lam C))
      (protocolPreparationGeometry lam C) (protocolPreparationPublic_fits lam C))

/-- The concrete prover uses the verifier's exact source, graph-edge,
and terminal horizons on every private roster of the public shape. -/
theorem protocolPreparationFrontProver_rounds (family : ℕ → TargetCircuit → PublicSource)
    (hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit) (b lam : ℕ) (C : TargetCircuit)
    (suffixCap : ℕ) (plans : List MBQCCopyPlan) (hGeo : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C) :
    let p := protocolPreparationFrontSetup (family lam C) b lam C suffixCap plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    (protocolPreparationFrontProver B M family hCircuit lam C).steps.length =
      2*N+1+mbqcPlanEdgeRounds plans+((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum := by
  intro p N
  let pub := protocolPreparationPublicSetup lam C
  let pubN := protocolPreparationPublicAttempts lam C
  let src := family lam C
  let geom := protocolPreparationGeometry lam C
  let hWidth := sourceWidth src (hCircuit lam C)
  let A := M.toTM2ComputableAux
  let d := rspPublicRoutedSchedule B M src pub.side pubN hWidth
  let hData := rspPublicRoutedSchedule_data_fit B M src pub.side pubN hWidth geom (protocolPreparationPublic_fits lam C)
  let hFit := routedComputationBase_fits A d geom hData
  let width := d.tag.width A+mbqcVertexCount geom*7
  let e : Fin (d.tag.width A) ↪ Fin width := Fin.castLEEmb (Nat.le_add_right _ _)
  let tail := placedMBQCSteps (n := width) (routedComputationBase A d) (d.tag.width A) geom hFit le_rfl
  have hSide := (protocolPreparationPublicSetup_sameSizes src b lam C suffixCap plans hGeo).2
  have hEdges : (geom.map MBQCDimensions.edgeRounds).sum = mbqcPlanEdgeRounds plans := by
    unfold mbqcPlanEdgeRounds
    rw [hGeo]
  obtain ⟨hE,hT⟩ := placedMBQCSteps_length (n := width) (routedComputationBase A d) (d.tag.width A) geom hFit le_rfl
  change (((d.prover A).steps.map (NativeRoundSerializer.remapStep e)) ++ (tail.1 ++ tail.2)).length = _
  change tail.1.length = _ at hE
  change tail.2.length = _ at hT
  have hD : (d.prover A).steps.length = 2*pubN+1 := by
    change (d.sourceSteps A ++ [d.tag.step A]).length = _
    rw [List.length_append,d.sourceSteps_length A,List.length_singleton]
    rfl
  change pubN = N at hSide
  have hEdgeLen : tail.1.length = mbqcPlanEdgeRounds plans := hE.trans hEdges
  have hTermLen : tail.2.length = ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum := hT
  calc
    _ = ((d.prover A).steps.map (NativeRoundSerializer.remapStep e)).length + (tail.1 ++ tail.2).length := List.length_append
    _ = (d.prover A).steps.length + (tail.1.length+tail.2.length) := congrArg₂ Nat.add (List.length_map _) List.length_append
    _ = (2*N+1)+(mbqcPlanEdgeRounds plans+((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum) :=
      congrArg₂ Nat.add (hD.trans (congrArg (fun k => 2*k+1) hSide)) (congrArg₂ Nat.add hEdgeLen hTermLen)
    _ = _ := (Nat.add_assoc ..).symm

/-- Choose the actual source-evaluation and routed-tag machines once.
The same finite machines witness the concrete common-input prover and
the correctness properties used in its source preparation proof. -/
theorem protocolPreparationFrontProver_exists {S : QFHEScheme} (hS : S.Efficient)
    (family : ℕ → TargetCircuit → PublicSource) (hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit)
    {serialize : Str → Str} (hSerialize : PolyTimeComputable serialize)
    (hFamily : ∀ lam C, serialize (commonInput lam C) = (family lam C).serialInput) :
    ∃ (sourceFn tagFn : Str → Str)
      (source : TM2ComputableInPolyTime (id : Str → Str) id sourceFn)
      (tag : TM2ComputableInPolyTime (id : Str → Str) id tagFn)
      (sourceAlphabet : ∀ k, Fintype (source.tm.Γ k)) (tagAlphabet : ∀ k, Fintype (tag.tm.Γ k)),
      letI : ∀ k, Fintype (source.tm.Γ k) := sourceAlphabet
      letI : ∀ k, Fintype (tag.tm.Γ k) := tagAlphabet
      SourceCompilerCorrect S sourceFn ∧ RoutedTagCompilerCorrect tagFn ∧
        IsQPTProver (protocolPreparationFrontProver source tag family hCircuit) := by
  obtain ⟨src,hs,hSource⟩ := packetCompilerWithDummy_polytime hS
  obtain ⟨rawSource⟩ := hs
  obtain ⟨route,hr,hRoute⟩ := routedTagCompiler_exists
  obtain ⟨rawTag⟩ := hr
  let source := FiniteStackAlphabet.normalize rawSource
  let tag := FiniteStackAlphabet.normalize rawTag
  let sourceAlphabet : ∀ k, Fintype (source.tm.Γ k) := FiniteStackAlphabet.normalizeAlphabet rawSource
  let tagAlphabet : ∀ k, Fintype (tag.tm.Γ k) := FiniteStackAlphabet.normalizeAlphabet rawTag
  have hCorrect : SourceCompilerCorrect S src := by
    intro n gs rs ek ct ha hn hg hRep
    have h := hSource n gs rs sourceCircuit ek ct hn hg hRep
    have hAux : ¬ (S.eval ek sourceCircuit.code ct).N < sourceCircuit.k := Nat.not_lt_of_ge ha
    rw [if_neg hAux] at h
    exact h
  exact ⟨src,route,source,tag,sourceAlphabet,tagAlphabet,hCorrect,hRoute,
    @protocolPreparationFrontProver_qpt src route source sourceAlphabet tag tagAlphabet family hCircuit serialize hSerialize hFamily⟩

end

end QSampVerif.HNTest.NativeMeasurement
