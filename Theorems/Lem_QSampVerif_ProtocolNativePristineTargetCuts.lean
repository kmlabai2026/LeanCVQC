import Theorems.Lem_QSampVerif_ProtocolNativeWeightedTargetCuts
import Theorems.Lem_QSampVerif_ProtocolNativePristineSourceReadout
import Theorems.Lem_QSampVerif_ProtocolGroupedSourceEffect
import Theorems.Lem_QSampVerif_ProtocolSourceGroupedTerminalKeys

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 9500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ
open scoped Classical Matrix

attribute [local irreducible] protocolScale protocolRosterPlansFromTape

/-- The grouped signed source effect uses the literal front and target
cuts of any realizing original transcript. The same guard extends it
by zero on an unrealized source log. -/
theorem protocolGroupedSourceEffect_weightedTargetCuts
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (lam : ℕ) (C : TargetCircuit) (base : Str)
    (decode : Str → Option O) (weight : O → ℝ) (log : RSPAttemptLog) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length base
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let count := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let later := base.drop count
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true) →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    protocolGroupedSourceEffect S p V x P decode weight later log =
      if h : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w then
        let w := h.choose
        protocolNativeWeightedTargetCuts front prior V P lam C w.1 (2*N) w.2 decode weight
      else 0 := by
  intro x plans p N count later hTime hTarget hAcceptFront hAcceptPrior
  by_cases h : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w
  · let w := h.choose
    have hw : ProtocolSourceLogRealized S p (V.msgBound x) later log w := h.choose_spec
    have hLength : w.2.length = 2*N := hw.1
    have hBoundary : count ≤ (offset x).length := hFront.sourceCoins_le_preparationOffset lam C base
    have hPlans : plans = protocolRosterPlansFromTape lam C (offset x).length w.1 :=
      protocolRosterPlansFromTape_eq_of_drop lam C count (offset x).length base w.1 hBoundary hw.2.1.symm
    have hp : p = protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
        (protocolRosterPlansFromTape lam C (offset x).length w.1) :=
      congrArg (protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length) hPlans
    have hPre := (hFront lam C base).2.2.2.2.2.2.1
    have hFrontTime : 2*N ≤ front.rounds x := by
      change front.rounds x = (2*N+1)+mbqcPlanEdgeRounds plans+
        ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum at hPre
      omega
    rw [dif_pos h]
    exact (hSuffix.groupedEffect_eq_literal P decode weight lam C p later log w.1 w.2 hp hw).trans
      (protocolNativeWeightedTargetCuts_eq_literal front prior V P lam C w.1 (2*N) w.2 decode weight
        hLength hFrontTime hTime hTarget (hAcceptFront w.1) (hAcceptPrior w.1))
  · simp only [protocolGroupedSourceEffect,dif_neg h]

/-- On a fixed actual tail the canonical signed output can use the
weighted front and target cuts directly in each original source term. -/
theorem protocolNativePristineSourceTailValue_weightedTargetCuts
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (reference : Question 9) (width : ℕ)
    (later : Str) (weight : Qubits width → ℝ) :
    let x := commonInput lam C
    let base := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++later
    let plans := protocolRosterPlansFromTape lam C (offset x).length base
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
    letI : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let decode (s : Str) := nativeOutputWord width (some s)
    let E (log : RSPAttemptLog) := if h : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w then
      let w := h.choose
      protocolNativeWeightedTargetCuts front prior V P lam C w.1 (2*N) w.2 decode weight
    else 0
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true) →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference width later weight =
      protocolNativePristineLowValue (S := S) P p N h.2.2.2.2 reference (fun _ => 0) (fun _ => default) E := by
  intro x base plans p h N decode E hTime hTarget hAcceptFront hAcceptPrior
  let sourceWidth := protocolNativeSourceCoinWidth S b lam C
  let blank : Str := List.replicate sourceWidth false
  have hGeometry := protocolRosterPlansFromTape_geometry lam C (offset x).length base
  have hCount : N = protocolPreparationPublicAttempts lam C :=
    (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeometry).2.symm
  have hSourceWidth : N*rspAttemptCoinWidth S p.security p.depth p.bits = sourceWidth := by
    rw [hCount]
    rfl
  have hBlank : blank.length = sourceWidth := List.length_replicate
  have hLater : base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits) = later := by
    change (blank++later).drop (N*rspAttemptCoinWidth S p.security p.depth p.bits) = later
    exact (congrArg (fun n => (blank++later).drop n) (hSourceWidth.trans hBlank.symm)).trans List.drop_left
  let actual (post : Str) := protocolGroupedSourceEffect S p V x P decode weight post
  let cut (post : Str) (log : RSPAttemptLog) := if h : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) post log w then
    let w := h.choose
    protocolNativeWeightedTargetCuts front prior V P lam C w.1 (2*N) w.2 decode weight
  else 0
  have hAtBase : actual (base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)) =
      cut (base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)) := by
    funext log
    exact protocolGroupedSourceEffect_weightedTargetCuts hFront hSuffix P lam C base decode weight log
      hTime hTarget hAcceptFront hAcceptPrior
  have hEffect : actual later = E := (congrArg actual hLater.symm).trans (hAtBase.trans (congrArg cut hLater))
  let side : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
  exact congrArg (@protocolNativePristineLowValue S P p side N h.2.2.2.2 reference (fun _ => 0) (fun _ => default)) hEffect

end QSampVerif.HNTest.NativeMeasurement
