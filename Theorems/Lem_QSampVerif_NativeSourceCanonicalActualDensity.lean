import Theorems.Lem_QSampVerif_ProtocolNativePristineLowMarkedTerm

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFixedTranscript TriorthogonalCCZ
open NativeLabel.MarkedSourcePrepass Distillation
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

/-- The exact coherent source density of an admitted original path,
with the original normalized prover input and both marked operator arms. -/
def NativeSourceLowFixedPath.canonicalOrientationDensity
    {S : QFHEScheme} {r κ L : ℕ} [NeZero r] {P : Prover}
    {windows : RSPKeepWindows} {family : Fin windows.before.length → Option SourceDefectFamily}
    (path : NativeLabel.NativeSourceLowFixedPath P S κ L windows family)
    (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (path.log (r*r)).retained.length)
    (marks : Finset (RSPTagVertex r)) (s : Fin (r*r) → Bool)
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) :
    Matrix (Qubits P.n) (Qubits P.n) ℂ :=
  let input := amplitudeDensity (zeroState P.n)
  let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
  let X := path.orientationHistory hLen hKeep input hInput false
  let right (i : Fin (r*r)) := (path.retained (Fin.cast hLen.symm i) true).marked
  let trailing := cast (congrArg (fun k => Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) hLen)
    path.trailing.2
  {X with copied := s}.signedCoreDensity marks a right trailing

/-- The original low readout reads the exact source density and the
rechecked log of each admitted path. This rule permits replacing its
physical continuation after proving equality on those actual inputs. -/
theorem nativeSourceCanonicalPristineLowReadout_congr_density {S : QFHEScheme} {B : Type*}
    [AddCommMonoid B] [Module ℝ B]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin p.modes.length))
    (f : ↥T → SourceDefectFamily) (left right : NativeSourceCanonicalBranchReader (S := S) P p N B)
    (agree : ∀ pick marks hFull modes hMarked path hKeep s a,
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      let log := (path.log (p.side*p.side)).withCheckedTags p.side marks a
      let ρ := NativeSourceLowFixedPath.canonicalOrientationDensity path hFull hKeep marks s a
      left pick marks hFull modes hMarked path hKeep s a log ρ =
      right pick marks hFull modes hMarked path hKeep s a log ρ) :
    nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f left =
      nativeSourceCanonicalPristineLowReadout P p N hK setupCoins cipher reference anchor t T f right := by
  unfold nativeSourceCanonicalPristineLowReadout withNativeSourceCanonicalPristineChart
  dsimp only
  split
  · simp only [nativeSourcePristineLowFold]
    refine Finset.sum_congr rfl fun path _ => congrArg (_ • ·) ?_
    simp only [NativeSourceLowFixedPath.smallOrientationFold]
    refine Finset.sum_congr rfl fun s hs => congrArg (_ • ·) ?_
    apply Finset.sum_congr rfl
    intro a _
    exact agree _ _ _ _ _ _ _ s a (Finset.mem_filter.mp hs).2
  · rfl

end

end QSampVerif.HNTest.NativeMeasurement
