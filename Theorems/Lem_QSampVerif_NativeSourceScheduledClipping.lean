import Theorems.Lem_QSampVerif_RSPSourceSetupSeparation
import Theorems.Lem_QSampVerif_ProtocolFrontTape

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

/-- Every literal first reply is clipped beyond the ciphertext bits
read by decryption, for original test and preparation questions alike. -/
theorem rspAttemptFirstPacket_report_fit {S : QFHEScheme} {κ L bits packetSize data gates reports clip : ℕ}
    (hFit : SourcePacketsFit S κ L packetSize data gates reports) (hReports : reports ≤ clip)
    (req : RSPAttemptRequest) (coin : RSPAttemptCoins S κ L bits)
    (hFrame : (req.first.fixedCode (Question.frameWidth 9)).length = Question.frameWidth 9) :
    let msg := rspAttemptFirstPacket req coin
    (S.eval (packetEvaluationKey msg) sourceCircuit.code (packetCiphertext msg)).outW.length ≤ clip := by
  intro msg
  let x := req.first.fixedCode (Question.frameWidth 9)
  let key := S.gen κ L (List.ofFn coin.keygen)
  let enc : Qubits (S.encCoins κ x.length) := coin.encrypt ∘ Fin.cast (congrArg (S.encCoins κ) hFrame)
  have hCoins : List.ofFn enc = List.ofFn coin.encrypt := List.ofFn_congr (congrArg (S.encCoins κ) hFrame) _
  change (S.eval (packetEvaluationKey (tup [key.2,S.enc κ key.1 x (List.ofFn coin.encrypt)])) sourceCircuit.code
    (packetCiphertext (tup [key.2,S.enc κ key.1 x (List.ofFn coin.encrypt)]))).outW.length ≤ clip
  rw [packetEvaluationKey_tup,packetCiphertext_tup,← hCoins]
  exact (hFit x hFrame coin.keygen enc).2.2.2.trans hReports

/-- The original shared preparation cap suffices for the test, diagnosis
and marked preparation replay on every fair tape. -/
theorem protocolScheduledSource_report_fit {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix V setup offset config encodeSource family)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) :
    let x := commonInput lam C
    let src := family lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let p := protocolPreparationFrontSetup src b lam C (suffix x).length plans
    let clip := V.msgBound x
    (∀ coin : RSPAttemptCoins S p.security p.depth p.bits,
      let trial := sourceTrial (sampleSourceCoins (p.bits+120) coin.test)
      let msg := rspAttemptFirstPacket (.test trial) coin
      (S.eval (packetEvaluationKey msg) p.evalCode (packetCiphertext msg)).outW.length ≤ clip) ∧
    (∀ test : Qubits (p.bits+120), (sourceTrial (sampleSourceCoins (p.bits+120) test)).second.answerBits ≤ clip) ∧
    (∀ (coin : RSPAttemptCoins S p.security p.depth p.bits) (axes : Fin 9 → Axis),
      let msg := rspAttemptFirstPacket (.prepare axes) coin
      (S.eval (packetEvaluationKey msg) p.evalCode (packetCiphertext msg)).outW.length ≤ clip) := by
  intro x src plans p clip
  have hData := hFront lam C tape
  have hCircuit : src.circuit = sourceCircuit := hData.1
  have hPackets : SourcePacketsFit S p.security p.depth src.packetSize src.data src.gates src.reports := hData.2.1
  have hCap : clip = p.messageCap := hData.2.2.2.2.2.2.2.2.1
  have hCode : p.evalCode = sourceCircuit.code := congrArg (·.code) hCircuit
  have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length tape
  have hCapValue := protocolPreparationFrontSetup_cap src b lam C (suffix x).length plans hGeo
  have hReports : src.reports ≤ clip := by
    rw [hCap,hCapValue]
    unfold rspHonestMessageCap
    omega
  have hNine : 9 ≤ clip := by
    rw [hCap,hCapValue]
    unfold rspHonestMessageCap
    omega
  refine ⟨?_,fun test => (sourceSecondQuestion_fits (sampleSourceCoins (p.bits+120) test)).1.trans hNine,?_⟩
  · intro coin trial msg
    rw [hCode]
    exact rspAttemptFirstPacket_report_fit hPackets hReports (.test trial) coin
      (sourceTest_first_code_length (sampleSourceCoins (p.bits+120) coin.test))
  · intro coin axes msg
    rw [hCode]
    exact rspAttemptFirstPacket_report_fit hPackets hReports (.prepare axes) coin (sourcePrepare_code_length axes)

end QSampVerif.HNTest.NativeMeasurement
