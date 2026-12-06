import Theorems.Lem_QSampVerif_ProtocolNativePristinePhysicalReplay
import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourcePauliReplay

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 14000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

private abbrev GraphRef (n r m : ℕ) := Qubits (r*r-m) × (Qubits n × (RSPTagVertex r × Fin 8 → Bool))
private abbrev RawArm (n r : ℕ) (I : Fin (r*r) → Type) :=
  (∀ i : Fin (r*r), Qubits 9 ⊕ (I i × Qubits 9)) ×
    ({j : Fin (nativeSourceWidth n (r*r)) // j ∉ Set.range (nativeSourceLiveCore n (r*r))} → Bool)

/-- A rejected original source score removes the complete physical
branch, including every marked sector and later graph pad tape. -/
theorem protocolNativePristinePhysicalSourceBranch_zero_of_score {S : QFHEScheme}
    {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (p : RSPPublicSetup) [NeZero p.side] (N : ℕ)
    (plans : List MBQCCopyPlan) (hFit : mbqcPlanVertices plans ≤ p.side*p.side)
    (later : Str) (decode : Str → Option O) (weight : O → ℝ) (t : ℕ) (q : Fin t → Fin 4)
    (pick : ℕ → Bool) (marks : Finset (RSPTagVertex p.side))
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side)
    (modes : Fin (rspSourceKeepWindows pick (p.side*p.side) N).before.length → Option SourceDefectFamily)
    (hMarked : ∀ i, (modes i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks)
    (path : NativeSourceLowFixedPath P S p.security p.depth (rspSourceKeepWindows pick (p.side*p.side) N) modes)
    (hKeep : p.side*p.side ≤ (path.log (p.side*p.side)).retained.length) (copied : Fin (p.side*p.side) → Bool)
    (tags : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel)
    (log : RSPAttemptLog) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hScore : rspAttemptChecks p.calibration p.defect p.modes.length log = false) :
    protocolNativePristinePhysicalSourceBranch front prior V P lam C p N plans hFit later decode weight t q
      pick marks hFull modes hMarked path hKeep copied tags log ρ = 0 := by
  unfold protocolNativePristinePhysicalSourceBranch
  dsimp only
  split
  · split
    · rw [hScore]
      rfl
    · rfl
  · rfl

/-- An admitted original source branch is read on the authenticated
representative of its own long graph seed. The two physical source
arms use the same witness, checked tags, and original graph observer. -/
theorem protocolNativePristinePhysicalSourceBranch_replayOnSeed {S : QFHEScheme}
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
    (representative : Str × Transcript) (repLog : RSPAttemptLog) :
    let x := commonInput lam C
    let r := p.side
    let windows := rspSourceKeepWindows pick (r*r) N
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let X := {path.orientationHistory (r := r) hFull hKeep input hInput false with copied := copied}
    let right (i : Fin (r*r)) := (path.retained (Fin.cast hFull.symm i) true).marked
    let trailing := cast (congrArg (fun k => Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ)
      hFull) path.trailing.2
    let majority := nativeSourceMajority r marks (X.orientation marks)
    let log := (path.log (r*r)).withCheckedTags r marks tags
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S p.security p.depth (nativeOriginalRetainedStep P windows false i.val)
    let m := mbqcPlanVertices plans
    let R := GraphRef P.n r m
    let A := RawArm P.n r I
    let E := mbqcOriginalRosterInputEquiv plans R
    let graph (P' : Prover) (w : Str × Transcript) (l : RSPAttemptLog) (ψ : Qubits m → ℂ) (η : R → ℂ)
        (left right : A → Matrix (Qubits P'.n) (MBQCOriginalRosterBasis plans R 0) ℂ) :=
      protocolNativeGraphSourcePauliSeedReadout front prior V P' lam C (2*N) bits r decode o plans w l E ψ η left right
    ∀ (hSmall : tagMinority marks (X.orientation marks) ≤ t),
      rspAttemptChecks p.calibration p.defect p.modes.length log = true →
      (∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w) →
      (∀ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w → ∀ P' ψ η left right,
        graph P' w log ψ η left right = graph P' representative repLog ψ η left right) →
      protocolNativePristinePhysicalSourceBranch front prior V P lam C p N plans hFit later decode
        (fun i => if i = o then 1 else 0) t q pick marks hFull modes hMarked path hKeep copied tags log
        (NativeSourceLowFixedPath.canonicalOrientationDensity path hFull hKeep marks copied tags) =
      protocolNativeGraphSourcePauliOnSeed front prior V P lam C (2*N) bits decode o plans hFit X marks tags right trailing
        hSmall (zeroState P.n) majority q representative repLog := by
  intro x r windows bits input hInput X right trailing majority log I m R A E graph hSmall hScore hExists hRead
  apply protocolNativePristinePhysicalSourceBranch_replay front prior V P lam C p N plans hFit later decode t q o
    pick marks hFull modes hMarked path hKeep copied tags log _ hSmall hScore hExists
  intro w h
  exact protocolNativeGraphSourcePhysicalPauliReadout_representative front prior V P lam C w.1 (2*N) bits w.2
    decode o plans hFit X marks tags right trailing hSmall (zeroState P.n) majority q representative repLog (hRead w h)

end QSampVerif.HNTest.NativeMeasurement
