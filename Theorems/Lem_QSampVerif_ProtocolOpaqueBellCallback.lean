import Theorems.Lem_QSampVerif_ProtocolNativeSourceOutput
import Theorems.Lem_QSampVerif_RSPSourceOpaqueKeeps
import Theorems.Lem_QSampVerif_RSPLoggedTagStart

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
attribute [local irreducible] protocolScale

/-- The actual public Bell request is generated on the original clock
from a protected control log. The log may use arbitrary kept labels,
including a physically reconstructed label for a challenge packet. -/
theorem protocolOpaqueBellCallback_polytime {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript) (record : RSPAttemptLog),
        let x := commonInput lam C
        let plans := protocolRosterPlansFromTape lam C (offset x).length tape
        let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
        let N := rspAttemptCount p.calibration p.modes.length p.defect
        let cap := V.msgBound x
        let raw := tr.map (fun row => row.2.take cap)
        let old := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) tape raw
        tr.length = 2*N → old.controlView = record.controlView →
        (f (rspLoggedTagStartInput p.calibration p.defect p.modes.length p.side record)).take cap =
          (V.next (V.view x tape tr)).take cap := by
  obtain ⟨f,hF,hAt⟩ := rspLoggedTagStart_polytime
  refine ⟨f,hF,?_⟩
  intro lam C tape tr record x plans p N cap raw old hLen hControl
  obtain ⟨_,_,_,hValid,_,_,hRounds,_,_,hSpec⟩ := hFront lam C tape
  have clock : front.rounds x = 2*N+1+mbqcPlanEdgeRounds plans+
      ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum := hRounds
  have hEarly : tr.length < front.rounds x := by rw [hLen,clock]; omega
  have hMessage : front.next (front.view x tape tr) =
      rspVerifierNext S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) tape raw := by
    obtain ⟨hSetup,hAt,_⟩ := hSpec tr
    rw [show raw = tr.map (fun row => row.2.take (front.msgBound x)) by simp only [raw,cap,hCap]]
    exact (hAt hValid).1 (hLen.trans_lt (Nat.lt_succ_self _)) hSetup
  have hOpaque := rspVerifierNext_after_attempts_of_controlView S p.security p.depth p.bits p.calibration p.defect p.side
    p.modes (sourceFirstDecoder p.evalCode) tape raw record (by simpa only [raw,List.length_map] using hLen) hControl
  rw [hNext lam C tape tr hEarly,hMessage,hOpaque,hAt]

end QSampVerif.HNTest.NativeMeasurement
