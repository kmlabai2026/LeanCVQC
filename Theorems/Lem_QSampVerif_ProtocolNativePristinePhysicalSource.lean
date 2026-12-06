import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourcePauliReadout
import Theorems.Lem_QSampVerif_ProtocolNativePristineSourceRealization

set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 15300

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- At a fixed canonical raw source branch and one shared Pauli tape,
read the literal Bell and later verifier on the two physical arms. -/
def protocolNativePristinePhysicalSourceBranch {S : QFHEScheme} {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (plans : List MBQCCopyPlan) (hFit : mbqcPlanVertices plans ≤ p.side*p.side)
    (later : Str) (decode : Str → Option O) (weight : O → ℝ) (t : ℕ) (q : Fin t → Fin 4) :
    NativeSourceCanonicalBranchReader (S := S) P p N ℂ :=
  fun _ marks hFull _modes _hMarked path hKeep s a log _ =>
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let X₀ := path.orientationHistory hFull hKeep input hInput false
    let X := {X₀ with copied := s}
    let right (i : Fin (p.side*p.side)) := (path.retained (Fin.cast hFull.symm i) true).marked
    let trailing := cast (congrArg (fun k => Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ)
      hFull) path.trailing.2
    let x := commonInput lam C
    let b := nativeSourceMajority p.side marks (X.orientation marks)
    if hSmall : tagMinority marks (X.orientation marks) ≤ t then
      if h : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w then
        if rspAttemptChecks p.calibration p.defect p.modes.length log then
          ∑ o, (weight o : ℂ) * protocolNativeGraphSourcePhysicalPauliReadout front prior V P lam C h.choose.1 (2*N)
            (N*rspAttemptCoinWidth S p.security p.depth p.bits) h.choose.2 decode o plans hFit X marks a right trailing hSmall
            (zeroState P.n) b q
        else 0
      else 0
    else 0

private theorem sourcePauliWeightedSum {O Q : Type*} [Fintype O] [Fintype Q] (w : O → ℝ)
    (c : ℝ) (b : Bool) (phase : Q → ℂ) (Y : Q → O → ℂ) :
    (∑ o, (w o : ℂ) * (if b then star ((c : ℂ) * ∑ q, phase q * Y q o)
      else (c : ℂ) * ∑ q, phase q * Y q o)) =
    let Z := (c : ℂ) * ∑ q, phase q * ∑ o, (w o : ℂ) * Y q o
    if b then star Z else Z := by
  dsimp only
  have h : (∑ o, (w o : ℂ)*((c : ℂ)*∑ q, phase q*Y q o)) =
      (c : ℂ)*∑ q, phase q*∑ o, (w o : ℂ)*Y q o := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset O))]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun o _ => ?_
    ring
  cases b
  · exact h
  · calc
      _ = star (∑ o, (w o : ℂ)*((c : ℂ)*∑ q, phase q*Y q o)) := by
        rw [show star (∑ o, (w o : ℂ)*((c : ℂ)*∑ q, phase q*Y q o)) =
          ∑ o, (starRingEnd ℂ) ((w o : ℂ)*((c : ℂ)*∑ q, phase q*Y q o)) from map_sum (starRingEnd ℂ) _ _]
        refine Finset.sum_congr rfl fun o _ => ?_
        let z := (c : ℂ)*∑ q, phase q*Y q o
        have hReal : star (w o : ℂ) = (w o : ℂ) := Complex.conj_ofReal (w o)
        change (w o : ℂ) * star z = star ((w o : ℂ)*z)
        exact (mul_comm _ _).trans ((congrArg (star z * ·) hReal.symm).trans (star_mul _ _).symm)
      _ = _ := congrArg star h

/-- On each admitted branch the score-weighted signed sum of the
physical Pauli terms equals the original cut read by the verifier. -/
theorem protocolNativePristinePhysicalSourceBranch_amplitude
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hCap : V.msgBound = front.msgBound)
    (hAcceptFront : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (plans : List MBQCCopyPlan)
    (later : Str) (decode : Str → Option O) (weight : O → ℝ) (t : ℕ) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    (∀ log w, ProtocolSourceLogRealized S p (V.msgBound x) later log w →
      plans = protocolRosterPlansFromTape lam C (offset x).length w.1) →
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    ∀ (side : NeZero p.side) (hFit : mbqcPlanVertices plans ≤ p.side*p.side),
    let _ : NeZero p.side := side
    let physical := protocolNativePristinePhysicalSourceBranch (S := S) front prior V P lam C p N plans hFit later decode weight t
    let read (log : RSPAttemptLog) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :=
      if h : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w then
        ∑ o, (weight o : ℂ) * protocolNativeTargetCutOutput front prior V P lam C h.choose.1 (2*N) h.choose.2 decode ρ o
      else 0
    ∀ (pick : ℕ → Bool) (marks : Finset (RSPTagVertex p.side))
      (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side)
      (modes : Fin (rspSourceKeepWindows pick (p.side*p.side) N).before.length → Option SourceDefectFamily)
      (hMarked : ∀ i, (modes i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks)
      (path : NativeSourceLowFixedPath P S p.security p.depth (rspSourceKeepWindows pick (p.side*p.side) N) modes)
      (hKeep : p.side*p.side ≤ (path.log (p.side*p.side)).retained.length)
      (s : Fin (p.side*p.side) → Bool) (a : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel),
      tagMinority marks (nativeSourceCopiedOrientation marks s) ≤ t →
      let log := (path.log (p.side*p.side)).withCheckedTags p.side marks a
      let ρ := NativeSourceLowFixedPath.canonicalOrientationDensity path hFull hKeep marks s a
      let b := nativeSourceMajority p.side marks (nativeSourceCopiedOrientation marks s)
      let U := nativeSourceMinoritySites p.side marks (nativeSourceCopiedOrientation marks s)
      let scale : ℝ := 2^t/(4 : ℝ)^t
      let Y := (scale : ℂ) * ∑ q, nativeSourceMinorityPauliSign U q *
        physical q pick marks hFull modes hMarked path hKeep s a log ρ
      read log ρ = if b then star Y else Y := by
  intro x p N hPlans hTime hClock hPrior side hFit _ physical read pick marks hFull modes hMarked path hKeep s a hAdmit
    log ρ majority U scale Y
  let R := ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w
  by_cases h : R
  · let w := h.choose
    have hReal : ProtocolSourceLogRealized S p (V.msgBound x) later log w := h.choose_spec
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let X₀ := path.orientationHistory hFull hKeep input hInput false
    let X := {X₀ with copied := s}
    let right (i : Fin (p.side*p.side)) := (path.retained (Fin.cast hFull.symm i) true).marked
    let trailing := cast (congrArg (fun k => Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ)
      hFull) path.trailing.2
    have hChart := NativeSourceLowFixedPath.canonicalOrientationDensity_entry path hFull hKeep marks s a
    obtain ⟨hDen,hLog,hOrientation,hStart,hNorm⟩ := hChart
    change ρ = X.signedCoreDensity marks a right trailing at hDen
    have hSmall : tagMinority marks (X.orientation marks) ≤ t := hAdmit
    let score := rspAttemptChecks p.calibration p.defect p.modes.length log
    let branch (q : Fin t → Fin 4) (o : O) := protocolNativeGraphSourcePhysicalPauliReadout front prior V P lam C
      w.1 (2*N) (N*rspAttemptCoinWidth S p.security p.depth p.bits) w.2 decode o plans hFit X marks a right trailing hSmall
      (zeroState P.n) majority q
    have hBranch (q : Fin t → Fin 4) : physical q pick marks hFull modes hMarked path hKeep s a log ρ =
        if score then ∑ o, (weight o : ℂ)*branch q o else 0 := by
      unfold physical protocolNativePristinePhysicalSourceBranch
      dsimp only
      rw [dif_pos hSmall,dif_pos h]
      rfl
    have hScale : (scale : ℂ) = (2 : ℂ)^t * ((4 : ℂ)^t)⁻¹ := by simp [scale,div_eq_mul_inv]
    have hCut (o : O) : protocolNativeTargetCutOutput front prior V P lam C w.1 (2*N) w.2 decode ρ o =
        if score then (if majority then star ((scale : ℂ)*∑ q, nativeSourceMinorityPauliSign U q * branch q o)
          else (scale : ℂ)*∑ q, nativeSourceMinorityPauliSign U q * branch q o) else 0 := by
      rw [hDen,hScale]
      exact protocolNativeTargetCutOutput_sourcePauliReadout hFront hSuffix hCap hAcceptFront hNext P lam C w.1 later
        w.2 decode o t plans (hPlans log w hReal) side X marks a right trailing hFit hSmall (zeroState P.n) hStart hNorm
        hReal hTime hClock (hPrior w.1)
    unfold read
    rw [dif_pos h]
    simp only [show h.choose = w from rfl,hCut,Y,hBranch]
    cases score
    · simp
    · simp only [if_true]
      exact sourcePauliWeightedSum weight scale majority (nativeSourceMinorityPauliSign U) branch
  · have hZero (q : Fin t → Fin 4) : physical q pick marks hFull modes hMarked path hKeep s a log ρ = 0 := by
      unfold physical protocolNativePristinePhysicalSourceBranch
      dsimp only
      split <;> rfl
    have hRead : read log ρ = 0 := dif_neg h
    rw [hRead]
    simp only [Y,hZero,mul_zero,Finset.sum_const_zero,star_zero,ite_self]

end

end QSampVerif.HNTest.NativeMeasurement
