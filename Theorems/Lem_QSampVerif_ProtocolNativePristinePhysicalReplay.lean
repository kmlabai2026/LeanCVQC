import Theorems.Lem_QSampVerif_ProtocolNativePristinePhysicalSource

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 12500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolNativeGraphSourcePhysicalPauliReadout commonInput

/-- Evaluate an admitted original raw source branch at one target
outcome. A certified common replay may use any authenticated witness
of the same raw source log. -/
theorem protocolNativePristinePhysicalSourceBranch_replay {S : QFHEScheme}
    {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (p : RSPPublicSetup) [NeZero p.side] (N : ℕ)
    (plans : List MBQCCopyPlan) (hFit : mbqcPlanVertices plans ≤ p.side*p.side)
    (later : Str) (decode : Str → Option O) (t : ℕ) (q : Fin t → Fin 4) (o : O)
    (pick : ℕ → Bool) (marks : Finset (RSPTagVertex p.side))
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side)
    (modes : Fin (rspSourceKeepWindows pick (p.side*p.side) N).before.length → Option SourceDefectFamily)
    (hMarked : ∀ i, (modes i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks)
    (path : NativeSourceLowFixedPath P S p.security p.depth (rspSourceKeepWindows pick (p.side*p.side) N) modes)
    (hKeep : p.side*p.side ≤ (path.log (p.side*p.side)).retained.length) (copied : Fin (p.side*p.side) → Bool)
    (tags : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel)
    (log : RSPAttemptLog) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let x := commonInput lam C
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let X := {path.orientationHistory (r := p.side) hFull hKeep input hInput false with copied := copied}
    let right (i : Fin (p.side*p.side)) := (path.retained (Fin.cast hFull.symm i) true).marked
    let trailing := cast (congrArg (fun k => Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ)
      hFull) path.trailing.2
    let majority := nativeSourceMajority p.side marks (X.orientation marks)
    ∀ (hSmall : tagMinority marks (X.orientation marks) ≤ t),
      rspAttemptChecks p.calibration p.defect p.modes.length log = true →
      (∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w) →
      ∀ (read : ℂ),
      (∀ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w →
        protocolNativeGraphSourcePhysicalPauliReadout front prior V P lam C w.1 (2*N)
          (N*rspAttemptCoinWidth S p.security p.depth p.bits) w.2 decode o plans hFit X marks tags right trailing hSmall
          (zeroState P.n) majority q = read) →
      protocolNativePristinePhysicalSourceBranch front prior V P lam C p N plans hFit later decode
        (fun i => if i = o then 1 else 0) t q pick marks hFull modes hMarked path hKeep copied tags log ρ = read := by
  intro x input hInput X right trailing majority hSmall hScore hExists read hRead
  unfold protocolNativePristinePhysicalSourceBranch
  dsimp only
  rw [dif_pos hSmall,dif_pos hExists,if_pos hScore]
  have hWeight (cell : O → ℂ) : (∑ i, (((if i = o then 1 else 0) : ℝ) : ℂ) * cell i) = cell o := by
    rw [Finset.sum_eq_single o]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  exact (hWeight _).trans (hRead hExists.choose hExists.choose_spec)

end QSampVerif.HNTest.NativeMeasurement
