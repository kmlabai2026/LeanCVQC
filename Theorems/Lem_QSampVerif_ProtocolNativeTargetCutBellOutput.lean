import Theorems.Lem_QSampVerif_ProtocolFixedBellRequest
import Theorems.Lem_QSampVerif_ProtocolNativeBellProjectedSuffix
import Theorems.Lem_QSampVerif_NativeMBQCReferenceInterleave
import Theorems.Lem_QSampVerif_ProtocolNativeTargetCutFirstResponse

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 11500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ
open scoped Classical Matrix ComplexOrder

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape protocolScale

/-- Bell acceptance can only decrease a single original source arm's
reference mass. The unrestricted raw outcomes preserve it exactly. -/
theorem originalBell_referenceMass_le {A : Type*} [Fintype A] {n r : ℕ} [NeZero r]
    (step : Option (RoundStep n)) (cap : ℕ) (log : RSPAttemptLog) (Ω : Matrix A A ℂ)
    (hΩ : Ω.PosSemidef) (K : Matrix (Qubits n) A ℂ) :
    let msg := (rspVerifierTagMessage r log).take cap
    (∑ a : Outcome step, if rspTagReplyAccepted r log ((reply step a).take cap) then
      refMass Ω (responseKraus step msg a * K) else 0) ≤ refMass Ω K := by
  intro msg
  have hAll := refMass_complete_outer Ω K (responseKraus step msg) (responseKraus_gram step msg)
  refine (Finset.sum_le_sum (fun a _ => ?_)).trans_eq hAll
  split
  · exact le_rfl
  · exact (RCLike.nonneg_iff.mp (hΩ.mul_mul_conjTranspose_same (responseKraus step msg a * K)).trace_nonneg).1

/-- At a realized original source log, expose the literal Bell Kraus
operator and the original private parity guard before the graph. Each
admitted outcome keeps that source realization and the full raw reply. -/
theorem protocolNativeTargetCutOutput_originalBell
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCap : V.msgBound = front.msgBound)
    (hAcceptFront : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, tr.length < front.rounds (commonInput lam C) →
      V.next (V.view (commonInput lam C) tape tr) = front.next (front.view (commonInput lam C) tape tr))
    {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape later : Str) (history : Transcript) (log : RSPAttemptLog)
    (decode : Str → Option O) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (o : O) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let stop := 2*N
    let step := P.steps[stop]?
    let cap := V.msgBound x
    let msg := (rspVerifierTagMessage p.side log).take cap
    ∀ (side : NeZero p.side),
    ProtocolSourceLogRealized S p cap later log (tape,history) →
    rspAttemptChecks p.calibration p.defect p.modes.length log = true →
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    protocolNativeTargetCutOutput front prior V P lam C tape stop history decode ρ o =
      ∑ a : Outcome step, if @rspTagReplyAccepted p.side side log ((reply step a).take cap) then
        let K := responseKraus step msg a
        protocolNativeTargetCutOutput front prior V P lam C tape (stop+1) (history++[(msg,reply step a)]) decode
          (K * ρ * Kᴴ) o
      else 0 := by
  intro x plans p N stop step cap msg side hReal hScore hTime hClock hPriorPass
  have hFrontPass := hAcceptFront lam C tape
  have hFrontClock : front.rounds x = stop+1+mbqcPlanEdgeRounds plans+
      ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum := (hFront lam C tape).2.2.2.2.2.2.1
  have hAfter : stop+1 ≤ front.rounds x := by rw [hFrontClock]; omega
  have hV : front.rounds x ≤ V.rounds x := by rw [hClock]; omega
  have hBell : (V.next (V.view x tape history)).take cap = msg := by
    have hScore' := (congrArg (rspAttemptChecks p.calibration p.defect p.modes.length) hReal.2.2).trans hScore
    have h := protocolOriginalBell_eq_fixed hFront hCap hNext lam C tape history hReal.1 hScore'
    exact h.trans (congrArg (List.take cap) hReal.fixedBellMessage.symm)
  rw [protocolNativeTargetCutOutput_firstResponse front prior V P lam C tape stop history decode ρ o
    hReal.1 hAfter hTime hClock hFrontPass hPriorPass,hBell]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases hTag : @rspTagReplyAccepted p.side side log ((reply step a).take cap)
  · simp only [Bool.false_eq_true,if_false]
    let weight (i : O) : ℝ := if i = o then 1 else 0
    let cut := history++[(msg,reply step a)]
    let K := responseKraus step msg a
    have hLen : cut.length = stop+1 := by
      change (history++[(msg,reply step a)]).length = _
      rw [List.length_append,List.length_singleton,hReal.1]
    have hz := protocolWeightedEffect_afterBell_zero_of_tagReject hFront hAcceptFront hCap P decode weight lam C (tape,history) later log (msg,reply step a)
    change (protocolNativeWeightedTargetCuts front prior V P lam C tape (stop+1) cut decode weight * (K * ρ * Kᴴ)).trace = 0
    rw [← protocolNativeWeightedTargetCuts_eq_literal front prior V P lam C tape (stop+1) cut decode weight
      hLen hAfter hTime hClock hFrontPass hPriorPass]
    have hZero := hz hReal (hAfter.trans hV) hV (fun side' => by
      have hSame : side' = side := Subsingleton.elim _ _
      subst side'
      exact hTag)
    rw [hZero,Matrix.zero_mul,Matrix.trace_zero]
  · rfl

end QSampVerif.HNTest.NativeMeasurement
