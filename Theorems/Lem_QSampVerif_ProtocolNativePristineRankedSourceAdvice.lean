import Theorems.Lem_QSampVerif_ProtocolNativeSourceSetupAverage
import Theorems.Lem_QSampVerif_ProtocolPreparationDecay

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12800

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

/-- At the original ranked source cut, the same prepared advice and
actual front packet bounds apply to every private roster's mode book. -/
theorem protocolNativePristineRankedSourceAdvice_eventually
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hFrontPPT : front.IsPPT) (hCap : V.msgBound = front.msgBound)
    {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ) (hSecurity : QFHEPowerSecurity S b η) :
    ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam → ∀ tape : Str,
      let x := commonInput lam C
      let pub := family lam C
      let plans := protocolRosterPlansFromTape lam C (offset x).length tape
      let p := protocolPreparationFrontSetup pub b lam C (suffix x).length plans
      Nonempty (RSPPreparedSourceAdvice S p.security p.depth (V.msgBound x)) ∧
        p.evalCode = sourceCircuit.code ∧
        SourcePacketsFit S p.security p.depth pub.packetSize pub.data pub.gates pub.reports ∧
        pub.reports ≤ V.msgBound x ∧ 9 ≤ V.msgBound x := by
  obtain ⟨threshold,correct⟩ := protocolPreparationError_eventually_with_finish (V := front) η
    (fun μ => (hη μ).le) (fun budget loss => by
      obtain ⟨t,secure⟩ := hSecurity budget loss
      exact ⟨t,fun μ hμ => (secure μ hμ).2⟩) hFrontPPT hFront
  refine ⟨threshold,?_⟩
  intro lam C hLam tape x pub plans p
  let μ := protocolScale lam C.encode.length
  have hCorrect := correct lam C hLam
  have hPrepared := protocolNativeSourcePreparedAdvice hFront hCap lam C (η μ) hCorrect.2.1 hCorrect.1
  obtain ⟨hCircuit,hPackets,_,_,_,_,_,_,hWidth,_⟩ := hFront lam C tape
  have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length tape
  have hMessage := (congrFun hCap x).trans
    (hWidth.trans (protocolPreparationFrontSetup_cap pub b lam C (suffix x).length plans hGeo))
  have hSecurityDepth : (p.security,p.depth) = (μ^b,protocolSourceDepth) := rfl
  have hSec : p.security = μ^b := congrArg Prod.fst hSecurityDepth
  have hDepth : p.depth = protocolSourceDepth := congrArg Prod.snd hSecurityDepth
  refine ⟨?_,congrArg COCircuit.code hCircuit,?_,?_,?_⟩
  · rw [hSec,hDepth]
    exact hPrepared
  · rw [hSec,hDepth]
    exact hPackets
  · rw [hMessage]
    unfold rspHonestMessageCap
    omega
  · rw [hMessage]
    unfold rspHonestMessageCap
    omega

end QSampVerif.HNTest.NativeMeasurement
