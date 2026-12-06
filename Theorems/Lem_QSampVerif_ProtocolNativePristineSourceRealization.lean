import Theorems.Lem_QSampVerif_ProtocolNativePristineTargetCuts
import Theorems.Lem_QSampVerif_NativeSourceCanonicalActualDensity

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12400

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass Distillation TriorthogonalCCZ
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- A realizing source transcript at a fixed post-source tape uses the
same original graph roster and the same source setup as the signed fold.
The roster fits in the computation part of that original setup. -/
theorem protocolNativePristineSourceRealized_plans
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (lam : ℕ) (C : TargetCircuit) (later : Str) (log : RSPAttemptLog) (w : Str × Transcript) :
    let x := commonInput lam C
    let base := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++later
    let plans := protocolRosterPlansFromTape lam C (offset x).length base
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    ProtocolSourceLogRealized S p (V.msgBound x) later log w →
    plans = protocolRosterPlansFromTape lam C (offset x).length w.1 ∧
      mbqcPlanVertices plans ≤ p.side*p.side ∧ 2*N < front.rounds x := by
  intro x base plans p N hReal
  let count := N*rspAttemptCoinWidth S p.security p.depth p.bits
  have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length base
  have hSizes := protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo
  have hN : N = protocolPreparationPublicAttempts lam C := hSizes.2.symm
  have hCount : count = protocolNativeSourceCoinWidth S b lam C := by
    unfold count
    rw [hN]
    unfold p protocolPreparationFrontSetup
    rfl
  let blank := List.replicate (protocolNativeSourceCoinWidth S b lam C) false
  have hBlank : blank.length = protocolNativeSourceCoinWidth S b lam C := List.length_replicate
  have hDrop : base.drop count = later := by
    change (blank++later).drop count = later
    exact (congrArg (fun n => (blank++later).drop n) (hCount.trans hBlank.symm)).trans List.drop_left
  have hBoundary : count ≤ (offset x).length := hFront.sourceCoins_le_preparationOffset lam C base
  refine ⟨protocolRosterPlansFromTape_eq_of_drop lam C count (offset x).length base w.1 hBoundary
    (hDrop.trans hReal.2.1.symm), ?_, ?_⟩
  · have hVertices : mbqcPlanVertices plans = mbqcVertexCount (protocolPreparationGeometry lam C) :=
      congrArg mbqcVertexCount hGeo
    rw [← hSizes.1, hVertices]
    exact protocolPreparationPublic_fits lam C
  · have hTime := (hFront lam C base).2.2.2.2.2.2.1
    change front.rounds x = (2*N+1)+mbqcPlanEdgeRounds plans+
      ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum at hTime
    omega

/-- The branch of the canonical source readout is one original coherent
orientation history. Its log, choice of majority and normalized input
are the inputs needed by the literal Bell and graph replay. -/
theorem NativeSourceLowFixedPath.canonicalOrientationDensity_entry
    {S : QFHEScheme} {r κ L : ℕ} [NeZero r] {P : Prover}
    {windows : RSPKeepWindows} {family : Fin windows.before.length → Option SourceDefectFamily}
    (path : NativeSourceLowFixedPath P S κ L windows family)
    (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (path.log (r*r)).retained.length)
    (marks : Finset (RSPTagVertex r)) (s : Fin (r*r) → Bool)
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) :
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let X₀ := path.orientationHistory hLen hKeep input hInput false
    let X := {X₀ with copied := s}
    let right (i : Fin (r*r)) := (path.retained (Fin.cast hLen.symm i) true).marked
    let trailing := cast (congrArg (fun k => Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ)
      hLen) path.trailing.2
    NativeSourceLowFixedPath.canonicalOrientationDensity path hLen hKeep marks s a = X.signedCoreDensity marks a right trailing ∧
      X.log.withCheckedTags r marks a = (path.log (r*r)).withCheckedTags r marks a ∧
      X.orientation marks = nativeSourceCopiedOrientation marks s ∧
      X.input = amplitudeDensity (zeroState P.n) ∧ bornWeight (zeroState P.n) = 1 := by
  intro input hInput X₀ X right trailing
  exact ⟨rfl, rfl, rfl, rfl, bornWeight_zeroState P.n⟩

end QSampVerif.HNTest.NativeMeasurement
