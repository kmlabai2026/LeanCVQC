import Theorems.Lem_QSampVerif_ProtocolNativePristineLowMarkedTerm
import Theorems.Lem_QSampVerif_NativeSourceOriginalComputationTickets

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 13900
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- The canonical marked low term on a specified original keep
schedule and its actual verifier requests. -/
noncomputable def nativeSourceCanonicalPristineLowReadoutOnSchedule {S : QFHEScheme} {Y : Type*}
    [AddCommMonoid Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (pick : ℕ → Bool) (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ tags, sourceRequestPrepares (request tags) = pick)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (read : NativeSourceCanonicalBranchReader (S := S) P p N Y) : Y :=
  let K := p.side*p.side
  let windows := rspSourceKeepWindows pick K N
  if hFull : windows.before.length = K then
    let marks := T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding
    let family (i : Fin windows.before.length) :=
      if h : Fin.cast (hFull.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (hFull.trans hK.symm) i,h⟩) else none
    have hMarked : ∀ i, (family i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks :=
      (nativeSourceLowCanonicalGraphFamily (d := T.card+1) pick hK hFull T (Nat.lt_succ_self _) f).2.1
    let start := zeroState P.n
    let input := Matrix.vecMulVec start (star start)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star start).nonneg
    let initial : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel := fun _ => ((Z,false),(Z,false))
    nativeSourcePristineLowFold P S p.security p.depth pick reference marks hFull (sourceFirstDecoder p.evalCode)
      (nativeSourceWindowKeptAnchor windows anchor) request hRequest family hMarked initial fun path hKeep =>
      path.smallOrientationFold hFull hKeep input hInput marks t (read pick marks hFull family hMarked path hKeep)
  else 0

/-- Read a canonical marked source term using the same fixed kept
schedule for every original first-axis tape with a given keep/test
background. Only the literal original requests change across its
first-axis samples. -/
theorem nativeSourceCanonicalPristineLowReadout_axisChart {S : QFHEScheme} {Y : Type*}
    [AddCommMonoid Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (bg : Fin N → Qubits p.bits × Qubits (p.bits+120)) (axis baseline : Fin N → Qubits 2)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (read : NativeSourceCanonicalBranchReader (S := S) P p N Y) :
    let base := fun i => (bg i,baseline i)
    let coins (tags : Fin N → Fin 8 → Axis) := rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,axis i)) tags) cipher
    let pick := rspIndexedChoice p.calibration p.modes.length p.defect
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N base (fun _ _ => Z)) cipher)
    let request (tags : Fin N → Fin 8 → Axis) := rspIndexedRequest p.calibration p.defect p.modes (coins tags)
    let hRequest : ∀ tags, sourceRequestPrepares (request tags) = pick := fun tags =>
      (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes _).trans
        ((nativeSourceOriginalComputationSetup_controls bg axis baseline tags cipher p.calibration p.defect p.modes).1.trans
          (nativeSourceOriginalTagSetup_controls base tags (fun _ _ => Z) cipher p.calibration p.defect p.modes).1)
    nativeSourceCanonicalPristineLowReadout P p N hK (fun i => (bg i,axis i)) cipher reference anchor t T f read =
      nativeSourceCanonicalPristineLowReadoutOnSchedule P p N hK pick request hRequest reference anchor t T f read := by
  intro base coins pick request hRequest
  let axisPick := rspIndexedChoice p.calibration p.modes.length p.defect (coins (fun _ _ => Z))
  have hPick : axisPick = pick :=
    (nativeSourceOriginalComputationSetup_controls bg axis baseline (fun _ _ => Z) cipher p.calibration p.defect p.modes).1
  have hActual : ∀ tags, sourceRequestPrepares (request tags) = axisPick := fun tags =>
    (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes _).trans
      (nativeSourceOriginalTagSetup_controls (fun i => (bg i,axis i)) tags (fun _ _ => Z) cipher
        p.calibration p.defect p.modes).1
  have hCongr (x y : ℕ → Bool) (hx : ∀ tags, sourceRequestPrepares (request tags) = x)
      (hy : ∀ tags, sourceRequestPrepares (request tags) = y) (h : x = y) :
      nativeSourceCanonicalPristineLowReadoutOnSchedule P p N hK x request hx reference anchor t T f read =
        nativeSourceCanonicalPristineLowReadoutOnSchedule P p N hK y request hy reference anchor t T f read := by
    subst y
    rfl
  change nativeSourceCanonicalPristineLowReadoutOnSchedule P p N hK axisPick request hActual reference anchor t T f read = _
  exact hCongr axisPick pick hActual hRequest hPick

end QSampVerif.HNTest.NativeMeasurement
