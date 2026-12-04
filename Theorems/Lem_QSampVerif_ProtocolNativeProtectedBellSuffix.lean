import Theorems.Lem_QSampVerif_ProtocolNativeProtectedPostBellCircuit
import Theorems.Lem_QSampVerif_NativeSourceTerminalLogRealization
import Theorems.Lem_QSampVerif_ProtocolGroupedBellGuard

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate
open scoped Classical Matrix

/-- The protected post-Bell circuit accepts with the original suffix
on a realized source log and its actual passing clipped Bell reply. -/
theorem protocolNativeProtectedPostBell_realizedCircuit
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolPostBellSuffixCallbacksWith S b V suffix offset family true) (hV : V.IsPPT) :
    ∃ wires gates : Polynomial ℕ, ∀ (lam : ℕ) (C : TargetCircuit) (base : Str),
      let x := commonInput lam C
      let plans := protocolRosterPlansFromTape lam C (offset x).length base
      let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
      let K := p.modes.length
      let N := rspAttemptCount p.calibration K p.defect
      let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
      let cap := V.msgBound x
      let later := base.drop sourceBits
      let start := 2*N+1
      let after := V.rounds x-start
      let side : NeZero p.side := ⟨(hFront lam C base).2.2.2.1.2.2.2.1.ne'⟩
      ∀ {tape : ℕ} (P : Prover) (D : QDistinguisher) (_hD : D.inW.Nodup) (width budget : ℕ)
        (A : RSPPreparedSourceAdvice S p.security p.depth cap) (seed : Qubits p.bits)
        (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) (label : ℕ → Fin 9 → Fin tape)
        (bell : Template tape),
        let req := rspIndexedRequest p.calibration p.defect p.modes coins
        let data := nativeSourcePostBellData A seed x later K N req label bell
        let Q := boundedRelativeProver P start after
        rspChoosePreparation p.calibration K p.defect seed = true →
        tape ≤ budget → Q.size ≤ budget → D.size ≤ budget → after ≤ budget → cap ≤ budget →
        (data.stageInput Q 0).length ≤ budget →
        ∃ m, ∃ G : Layered m, ∃ answer : Fin m, ∃ place : Fin (P.n+tape) ↪ Fin m,
          m ≤ wires.eval budget ∧ numInstr G ≤ gates.eval budget ∧ (∀ l ∈ G, LayerOk l) ∧
          ∀ (a : Qubits tape) (actualTape : Str) (history : Transcript) (msg report : Str) (ψ : QState P.n),
            let log := nativeSourceProtectedLog K N req (fun i j => a (label i j))
            let pre := history++[(msg,report)]
            ProtocolSourceLogRealized S p cap later log (actualTape,history) →
            instantiate a bell = report.take cap →
            (rspAttemptChecks p.calibration p.defect K log && @rspTagReplyAccepted p.side side log (report.take cap)) = true →
            (∀ tail : Transcript, tail.length = after → ∀ s, V.output (V.view x actualTape (pre++tail)) = some s → s.length = width) →
            (∑ y : Qubits m, if y answer then ‖runLayered G (Steane.onRegister place (withPacket ψ a)) y‖^2 else 0) =
              acceptedExpectation D (fun s => (verifierAcceptedSuffix V P x actualTape start after pre
                (Matrix.vecMulVec ψ (star ψ)) s).re) := by
  obtain ⟨wires,gates,hCompile⟩ := protocolNativeProtectedPostBell_placedCircuit hFront hSuffix hV
  refine ⟨wires,gates,?_⟩
  intro lam C base x plans p K N sourceBits cap later start after side tape P D hD width budget A seed coins label bell
    req data Q hSeed hTape hP hDSize hAfter hCap hInput
  obtain ⟨m,G,answer,place,hm,hSize,hValid,hRun⟩ :=
    hCompile lam C base P D hD width budget A seed coins label bell hSeed hTape hP hDSize hAfter hCap hInput
  refine ⟨m,G,answer,place,hm,hSize,hValid,?_⟩
  intro a actualTape history msg report ψ log pre hReal hBell hPass hWidth
  let _ : NeZero p.side := side
  have hFlags := Bool.and_eq_true_iff.mp hPass
  have hLen : pre.length = start := by
    have h := hReal.1
    change history.length = 2*N at h
    simp only [pre,List.length_append,List.length_singleton,h,start]
  have hRaw : (instantiate a bell).length ≤ cap := by
    rw [hBell]
    exact List.length_take_le _ _
  have hLog := hReal.appendBell_log msg report
  have hTag : ∀ inst : NeZero p.side, @rspTagReplyAccepted p.side inst log (instantiate a bell) = true := by
    intro inst
    rw [hBell]
    exact hFlags.2
  have hAccept := (hReal.accepted_appendBell msg report).trans hPass
  apply hRun a actualTape pre ψ hFlags.1 hRaw hTag hLen hReal.2.1
  · exact congrArg RSPAttemptLog.retainedLabels hLog
  · intro inst
    exact hAccept
  · exact hWidth

end QSampVerif.HNTest.NativeLabel
