import Theorems.Lem_QSampVerif_ProtocolFrontProver
import Theorems.Lem_QSampVerif_RSPPhysicalFrontTape

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

/-- The concrete cap covers the literal private source and tag messages,
with the public suffix allowance added. The private roster can be any one
of the public geometry's possible trap and real assignments. -/
theorem protocolPreparationFrontSetup_cap (source : PublicSource) (b lam : ℕ) (C : TargetCircuit)
    (suffixCap : ℕ) (plans : List MBQCCopyPlan)
    (hGeo : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C) :
    let p := protocolPreparationFrontSetup source b lam C suffixCap plans
    p.messageCap = rspHonestMessageCap p.side (rspAttemptCount p.calibration p.modes.length p.defect)
      source.packetSize source.reports + suffixCap := by
  intro p
  let pub := protocolPreparationPublicSetup lam C
  change rspHonestMessageCap pub.side (protocolPreparationPublicAttempts lam C) source.packetSize source.reports + suffixCap = _
  have h := protocolPreparationPublicSetup_sameSizes source b lam C suffixCap plans hGeo
  change pub.side = p.side ∧ protocolPreparationPublicAttempts lam C = rspAttemptCount p.calibration p.modes.length p.defect at h
  rw [h.1,h.2]

end QSampVerif.HNTest.NativeMeasurement
