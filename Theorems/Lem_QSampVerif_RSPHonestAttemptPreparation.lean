import Theorems.Lem_QSampVerif_RSPHonestTagPhysicalMass
import Theorems.Lem_QSampVerif_RSPHonestRetainedExperiment

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript IndependentEnsembleHybrid
open BoundedStackExecution Turing HonestSourceEval
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (B : TM2ComputableAux Bool Bool) [∀ k, Fintype (B.tm.Γ k)]
variable {r : ℕ}

/-- When the original tape chooses preparation, the local honest state is
the physical first response with a deterministic zero second report. -/
theorem sourceAttempt_preparation_state (tag : TagRoundBounds r) (N : ℕ)
    (source : RoundBounds) (capacity : ℕ) (hK : 11 ≤ source.source.k)
    (hStride : scheduleWidth B source capacity ≤ tag.stride)
    (hBase : tag.base = source.pipeline.width B) (hData : N * tag.stride ≤ tag.pipeline.data)
    (S : QFHEScheme) (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode) (tape : Str)
    (i : Fin N) (axes : Fin 9 → Axis)
    (hReq : rspIndexedRequest C₀ depth modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i.val = .prepare axes) :
    let d := HonestRSPSchedule.fromSource B tag N source capacity hK hStride hBase hData
    let msg := rspIndexedMessage S κ L bits C₀ depth modes tape
    let packet := rspAttemptFirstPacket (.prepare axes) (rspAttemptCoinsAt S κ L bits i.val tape)
    ∀ a : Fin N → d.AttemptOutcome,
      d.attemptState msg a i (zeroState d.attempt.n) =
        if (a i).2 = (fun _ => false) then afterFirstReport B source capacity packet (a i).1 else 0 := by
  let d := HonestRSPSchedule.fromSource B tag N source capacity hK hStride hBase hData
  let msg := rspIndexedMessage S κ L bits C₀ depth modes tape
  let packet := rspAttemptFirstPacket (.prepare axes) (rspAttemptCoinsAt S κ L bits i.val tape)
  change ∀ a : Fin N → d.AttemptOutcome,
    d.attemptState msg a i (zeroState d.attempt.n) =
      if (a i).2 = (fun _ => false) then afterFirstReport B source capacity packet (a i).1 else 0
  intro a
  have hEven : msg (2 * i.val) = packet := by
    have hMod : (2 * i.val) % 2 = 0 := by omega
    have hDiv : (2 * i.val) / 2 = i.val := by omega
    simp only [msg, rspIndexedMessage, hMod, hDiv, hReq, if_true, packet]
  have hOdd : msg (2 * i.val + 1) = [] := by
    have hMod : (2 * i.val + 1) % 2 = 1 := by omega
    have hDiv : (2 * i.val + 1) / 2 = i.val := by omega
    simp only [msg, rspIndexedMessage, hMod, hDiv, hReq, one_ne_zero, if_false, RSPAttemptRequest.secondMessage]
  change d.attemptState msg a i (zeroState d.attempt.n) = _
  unfold HonestRSPSchedule.attemptState
  rw [hEven, hOdd]
  exact (attachedSecond_empty B source capacity hK packet (a i).1).2 (a i).2

end

end QSampVerif.HNTest.NativeMeasurement
