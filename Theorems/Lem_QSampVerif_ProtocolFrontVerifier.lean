import Theorems.Lem_QSampVerif_ProtocolFrontPrivateConfig
import Theorems.Lem_QSampVerif_RSPFrontClassicalVerifier

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

/-- The public cap used by the concrete source and preparation verifier. -/
noncomputable def protocolPreparationFrontCap (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (suffixCap : ℕ) : ℕ :=
  let μ := protocolScale lam C.encode.length
  let p := rspSetupFromPublicGeometry μ (8*μ) (μ^b) protocolSourceDepth (protocolCoinPrecision μ) 0
    (protocolPreparationGeometry lam C) source.circuit.code
  protocolFrontCap p source suffixCap

/-- The private source settings use the actual plan table, including both
trap colors and the angle words of the real copies. -/
noncomputable def protocolPreparationFrontSetup (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (suffixCap : ℕ) (plans : List MBQCCopyPlan) : RSPPublicSetup :=
  let μ := protocolScale lam C.encode.length
  rspSetupFromModes μ (8*μ) (μ^b) protocolSourceDepth (protocolCoinPrecision μ)
    (protocolPreparationFrontCap source b lam C suffixCap)
    (rspCopyModes (plans.map MBQCCopyPlan.shape)) source.circuit.code

theorem protocolPreparationFrontSetup_valid (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (suffixCap : ℕ) (plans : List MBQCCopyPlan) : (protocolPreparationFrontSetup source b lam C suffixCap plans).Valid := by
  let μ := protocolScale lam C.encode.length
  have hμ : 1 ≤ μ := by dsimp only [μ,protocolScale]; omega
  exact rspSetupFromModes_valid μ (8*μ) (μ^b) protocolSourceDepth (protocolCoinPrecision μ)
    (protocolPreparationFrontCap source b lam C suffixCap) _ _ hμ (by omega)

/-- The original source, graph-entangling and terminal preparation
callbacks with a fixed public source family and suffix capacity. -/
def ProtocolPreparationFrontSpec (S : QFHEScheme) (b : ℕ) (suffix : Str → Str)
    (V : ClassicalVerifier) (setup offset config encodeSource : Str → Str)
    (family : ℕ → TargetCircuit → PublicSource) : Prop :=
  ∀ lam C (tape : Str),
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let src := family lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let ds := protocolPreparationGeometry lam C
    let p := protocolPreparationFrontSetup src b lam C (suffix x).length plans
    letI : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid src b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceRounds := 2*N+1
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let keyTape := mbqcKeyTape tape sourceBits m
    let maskTape := mbqcMaskTape tape sourceBits m
    src.circuit = sourceCircuit ∧
    SourcePacketsFit S (μ^b) protocolSourceDepth src.packetSize src.data src.gates src.reports ∧
    encodeSource x = src.serialInput ∧
    p.Valid ∧ offset x = unary (rspFrontPreparationOffset S p plans) ∧
    config (tup [x,tape]) = tup [p.encode,tup (plans.map MBQCCopyPlan.encode)] ∧
    V.rounds x = sourceRounds+mbqcPlanEdgeRounds plans+(ds.map MBQCDimensions.terminalRounds).sum ∧
    V.coinLen x = rspFrontPreparationOffset S p plans+(protocolPreparationCoinWidths lam C).sum ∧
    V.msgBound x = p.messageCap ∧
    ∀ (tr : List (Str × Str)),
      setup (V.view x tape tr) = p.encode ∧
      RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape tr sourceRounds p plans (V.next (V.view x tape tr)) ∧
      (sourceRounds+mbqcPlanEdgeRounds plans ≤ tr.length →
        let raw := (tr.take sourceRounds).map fun row => row.2.take p.messageCap
        let srcAccept := rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
          (sourceFirstDecoder p.evalCode) tape raw
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) tape raw
        let keys := rspMBQCKeyList log m keyTape
        let checks := (mbqcVerifierCopies 0 0 sourceRounds plans).map
          (fun q => (q.layout.replay q.choice keys maskTape V x tr).accepts q.layout.columns)
        V.output (V.view x tape tr) = if srcAccept && checks.all id then some [] else none)

/-- Compile preparation using the same public source family as the
honest prover. The suffix capacity can depend on that prover's layout. -/
theorem protocolPreparationFrontVerifierFromSource {S : QFHEScheme} (hS : S.Efficient) (b : ℕ)
    (family : ℕ → TargetCircuit → PublicSource) {encodeSource : Str → Str}
    (hEncodeSource : PolyTimeComputable encodeSource)
    (hSource : ∀ lam C,
      let μ := protocolScale lam C.encode.length
      let d := family lam C
      encodeSource (commonInput lam C) = d.serialInput ∧ d.circuit = sourceCircuit ∧
        SourcePacketsFit S (μ^b) protocolSourceDepth d.packetSize d.data d.gates d.reports)
    {suffix : Str → Str} (hSuffix : PolyTimeComputable suffix) :
    ∃ (V : ClassicalVerifier) (setup offset config : Str → Str),
      V.IsPPT ∧ PolyTimeComputable setup ∧ PolyTimeComputable offset ∧ PolyTimeComputable config ∧
      ProtocolPreparationFrontSpec S b suffix V setup offset config encodeSource family := by
  obtain ⟨parameters,hParameters,hParams⟩ := protocolFrontParametersFromSource_polytime b family hEncodeSource hSource hSuffix
  obtain ⟨offset,config,hOffset,hConfig,hPrivate⟩ := protocolFrontPrivateConfig_polytime hS hParameters
  obtain ⟨extra,hExtra,hLen⟩ := protocolPreparationCoinLen_polytime
  obtain ⟨V,setup,hV,hSetup,hFront⟩ := uniformSourceMBQCVerifier hS hParameters hConfig hExtra
  refine ⟨V,setup,offset,config,hV,hSetup,hOffset,hConfig,?_⟩
  intro lam C tape x μ src plans ds p N sourceRounds sourceBits m keyTape maskTape
  let cap := protocolPreparationFrontCap src b lam C (suffix x).length
  let bits := protocolCoinPrecision μ
  have hParamsEq := hParams lam C
  obtain ⟨hSourceEq,hCircuit,hFit⟩ := hSource lam C
  have hPub : parameters x = tup [unary μ,unary (8*μ),unary (μ^b),unary protocolSourceDepth,unary bits,unary cap,
      tup (ds.map MBQCDimensions.code),src.circuit.code] := hParamsEq
  have hGeo : plans.map MBQCCopyPlan.dimensions = ds := protocolRosterPlansFromTape_geometry lam C (offset x).length tape
  have hValid : ∀ q ∈ plans,q.Valid := protocolRosterPlansFromTape_valid lam C (offset x).length tape
  obtain ⟨hOffsetEq,hConfigEq⟩ := hPrivate lam C μ (8*μ) (μ^b) protocolSourceDepth bits cap src.circuit.code tape hPub
  have hμ : 1 ≤ μ := by dsimp only [μ,protocolScale]; omega
  have hDefect : 0 < 8*μ := by omega
  have hSetupValid : p.Valid := rspSetupFromModes_valid μ (8*μ) (μ^b) protocolSourceDepth bits cap _ _ hμ hDefect
  have hSide : NeZero p.side := ⟨hSetupValid.2.2.2.1.ne'⟩
  have hPubActual : parameters x = tup [unary μ,unary (8*μ),unary (μ^b),unary protocolSourceDepth,unary bits,unary cap,
      tup ((plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.code),src.circuit.code] := by rw [hGeo,hPub]
  obtain ⟨hRounds,hCoins,hCap,hReplay⟩ := @hFront μ (8*μ) (μ^b) protocolSourceDepth bits cap plans
    src.circuit.code x tape hSide hPubActual hConfigEq hμ hDefect hValid
  rw [hGeo] at hRounds
  refine ⟨hCircuit,hFit,hSourceEq,hSetupValid,hOffsetEq,hConfigEq,hRounds,?_,hCap,hReplay⟩
  rw [hLen lam C] at hCoins
  exact hCoins.trans (congrArg (fun k => rspFrontPreparationOffset S p plans+k) List.length_replicate)

/-- The preparation stages on the original common input with their
original shared permutation and private per-run coins. -/
theorem protocolPreparationFrontVerifier {S : QFHEScheme} (hS : S.Efficient) (b : ℕ)
    {suffix : Str → Str} (hSuffix : PolyTimeComputable suffix) :
    ∃ (V : ClassicalVerifier) (setup offset config encodeSource : Str → Str) (family : ℕ → TargetCircuit → PublicSource),
      V.IsPPT ∧ PolyTimeComputable setup ∧ PolyTimeComputable offset ∧ PolyTimeComputable config ∧
      PolyTimeComputable encodeSource ∧ ProtocolPreparationFrontSpec S b suffix V setup offset config encodeSource family := by
  obtain ⟨family,source,hSource,hs⟩ := protocolSourcePublicFamily hS b
  obtain ⟨V,setup,offset,config,hV,hSetup,hOffset,hConfig,h⟩ :=
    protocolPreparationFrontVerifierFromSource hS b family hSource hs hSuffix
  exact ⟨V,setup,offset,config,source,family,hV,hSetup,hOffset,hConfig,hSource,h⟩

end QSampVerif.HNTest.NativeMeasurement
