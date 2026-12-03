import Theorems.Lem_QSampVerif_ProtocolFixedBellRequest

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7800

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement HonestSourceEval
attribute [local irreducible] protocolScale

/-- Every accepted original terminal path passed the literal source score
and Bell test at the original source cutoff. -/
theorem protocolFinalAccept_implies_sourceGuard {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hCap : V.msgBound = front.msgBound)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript)
    (hLen : front.rounds (commonInput lam C) ≤ tr.length)
    (hPass : (V.output (V.view (commonInput lam C) tape tr)).isSome = true) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let raw := (tr.take (2*N+1)).map (fun row => row.2.take (V.msgBound x))
    ∀ _ : NeZero p.side,
      rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) tape raw = true := by
  intro x plans p N raw side
  let pre := tr.take (front.rounds x)
  obtain ⟨_,_,_,hValid,_,_,hRounds,_,hMsg,hSpec⟩ := hFront lam C tape
  have hClock : front.rounds x = 2*N+1+mbqcPlanEdgeRounds plans+
      ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum := hRounds
  have hPrefixLen : pre.length = front.rounds x := List.length_take_of_le hLen
  have hSourceRounds : 2*N+1 ≤ front.rounds x := by omega
  let preRaw := (pre.take (2*N+1)).map (fun row => row.2.take p.messageCap)
  have hRaw : preRaw = raw := by
    unfold preRaw pre raw
    rw [List.take_take,Nat.min_eq_left hSourceRounds]
    rw [hCap,show front.msgBound x = p.messageCap from hMsg]
  obtain ⟨_,_,hDecision⟩ := hSpec pre
  have hDec := hDecision (by change 2*N+1+mbqcPlanEdgeRounds plans ≤ pre.length; omega)
  let pass := @rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side side p.modes
    (sourceFirstDecoder p.evalCode) tape preRaw
  have hAccept := hPrior lam C tape tr hPass
  change (front.output (front.view x tape pre)).isSome = true at hAccept
  have hOutput : ∃ q : Bool, front.output (front.view x tape pre) = if pass && q then some [] else none := by
    refine ⟨_,hDec⟩
  obtain ⟨q,hOutput⟩ := hOutput
  rw [hOutput] at hAccept
  have hp : pass = true := by
    cases hP : pass with
    | false => simp only [hP,Bool.false_and,Bool.false_eq_true,if_false,Option.isSome_none] at hAccept
    | true => rfl
  unfold pass at hp
  exact hRaw ▸ hp

/-- The exact score guard can be applied immediately before the fixed
Bell round in the accepted suffix expansion. -/
theorem rspAcceptedPrefix_score {S : QFHEScheme} {κ L bits C₀ d r : ℕ} [NeZero r]
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str)
    (hPass : rspVerifierAccepted S κ L bits C₀ d r modes decode tape raw = true) :
    let N := rspAttemptCount C₀ modes.length d
    rspAttemptChecks C₀ d modes.length (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape (raw.take (2*N))) = true := by
  unfold rspVerifierAccepted at hPass
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hPass).1).2

end QSampVerif.HNTest
